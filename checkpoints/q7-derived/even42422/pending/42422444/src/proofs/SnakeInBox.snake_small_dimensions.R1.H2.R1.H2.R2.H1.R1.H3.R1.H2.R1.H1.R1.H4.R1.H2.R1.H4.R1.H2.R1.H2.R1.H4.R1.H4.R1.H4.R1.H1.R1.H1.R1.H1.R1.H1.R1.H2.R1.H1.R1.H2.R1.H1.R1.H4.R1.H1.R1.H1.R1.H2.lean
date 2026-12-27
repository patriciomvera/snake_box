import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s37741 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522881) (lf 1044936279626416164) (lf 90117)) (node (lf 123708011454623) (lf 112155958018059) (lf 123708011454623) (lf 123708011454623)) (node (lf 55531042054213) (lf 1116998268757737524) (lf 55531042054213) (lf 55531042054213)) (node (lf 7181459523) (lf 7231862344203410636812) (lf 7181459523) (lf 7181459523))) (node (node (lf 95118293049477) (lf 3539301) (lf 7969930285327948841008) (lf 95118293049477)) (node (lf 1333122667527847972) (lf 85767544340504) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 44535388921925) (lf 918839882200711232) (lf 44535388921925) (lf 44535388921925)) (node (lf 860261) (lf 7453223277486374420500) (lf 860261) (lf 860261))) (node (node (lf 14161240211) (lf 9328836632) (lf 14161240211) (lf 14161240211)) (node (lf 16040452263) (lf 123151745450008) (lf 16040452263) (lf 16040452263)) (node (lf 123159329751184) (lf 126450951569480) (lf 123159329751184) (lf 123159329751184)) (node (lf 2007269) (lf 7674566193072293806102) (lf 2007269) (lf 2007269))) (node (node (lf 1286173) (lf 112159514787892) (lf 1286173) (lf 1286173)) (node (lf 12685107373) (lf 94563637559340) (lf 12685107373) (lf 12685107373)) (node (lf 122610379350171) (lf 101166210785318) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326223) (lf 7453232287984164061210) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1335435) (lf 3293515) (lf 7969786164642314584102) (lf 1335435)) (node (lf 6644129827) (lf 126452897726548) (lf 6644129827) (lf 6644129827)) (node (lf 1630279) (lf 5772050484) (lf 1630279) (lf 1630279)) (node (lf 130307497681093) (lf 891813890684928012) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 647199) (lf 3408241) (lf 1044946176573243466) (lf 647199)) (node (lf 1417261) (lf 1035922479140667416) (lf 1417261) (lf 1417261)) (node (lf 121509793849485) (lf 1026926274868314176) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906676941) (lf 7969759133148945661972) (lf 15906676941) (lf 15906676941))) (node (node (lf 10000416900) (lf 85771235524636) (lf 10000416900) (lf 10000416900)) (node (lf 105564995961004) (lf 1117015860944044056) (lf 105564995961004) (lf 105564995961004)) (node (lf 12544308436063486623764) (lf 7114244180) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 136905775456441) (lf 7969741119849947774998) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 103914386186381) (lf 136348502523956) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953575583) (lf 8486367059599694495788) (lf 12953575583) (lf 12953575583)) (node (lf 1008927827197264028) (lf 1103500669249847366) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3326235) (lf 7969732118148251156512) (lf 3326235) (lf 3326235)))) (node (node (node (lf 11074117765) (lf 3539285) (lf 7674737338654227218470) (lf 11074117765)) (node (lf 6778363941) (lf 1008926169741606923) (lf 6778363941) (lf 6778363941)) (node (lf 5436416071) (lf 123152416636980) (lf 5436416071) (lf 5436416071)) (node (lf 108203214782563847118798918) (lf 7305586274501646270484) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1695919) (lf 3449251) (lf 8560199085085080240196) (lf 1695919)) (node (lf 103915728511141) (lf 918836583665713176) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436465227) (lf 112155958018120) (lf 5436465227) (lf 5436465227)) (node (lf 202317522337872) (lf 7305793440084505690132) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 48929945346069) (lf 85771235967004) (lf 48929945346069) (lf 48929945346069)) (node (lf 11363716796102272647188) (lf 9150422815860589019164) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 53332287348809) (lf 123152416637014) (lf 53332287348809) (lf 53332287348809)) (node (lf 16040845503) (lf 8191210135125922136086) (lf 16040845503) (lf 16040845503))) (node (node (lf 2214846487) (lf 1035930178205564986) (lf 2214846487) (lf 2214846487)) (node (lf 106115557171377) (lf 94563772039212) (lf 106115557171377) (lf 106115557171377)) (node (lf 14967070927) (lf 8191020978444014092300) (lf 14967070927) (lf 14967070927)) (node (lf 3244331) (lf 7969876233336327274528) (lf 3244331) (lf 3244331)))) (node (node (node (lf 352267) (lf 3244383) (lf 8560181056392919564330) (lf 352267)) (node (lf 385063) (lf 125351439925259) (lf 385063) (lf 385063)) (node (lf 58829979623499) (lf 1026922976333332538) (lf 58829979623499) (lf 58829979623499)) (node (lf 9076870068535266394278) (lf 6051252713483388846100) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 14027071633) (lf 85771235328024) (lf 14027071633) (lf 14027071633)) (node (lf 4228259887) (lf 112155286896664) (lf 4228259887) (lf 4228259887)) (node (lf 16040714443) (lf 125351037157448) (lf 16040714443) (lf 16040714443)) (node (lf 2023669) (lf 8560262109091584475156) (lf 2023669) (lf 2023669))) (node (node (lf 85232590957989897477251082) (lf 981879282806915083) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1414164371814629418) (lf 1008892084881096732) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 103971162662587912732344344) (lf 1117015860944126048) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3383707) (lf 6051252716781923729434) (lf 3383707) (lf 3383707))) (node (node (lf 12819095703) (lf 9060384840) (lf 12819095703) (lf 12819095703)) (node (lf 14161584323) (lf 9150593961442522431532) (lf 14161584323) (lf 14161584323)) (node (lf 123710025179297) (lf 828747003226963980) (lf 123710025179297) (lf 123710025179297)) (node (lf 3424567) (lf 7010528450110397169700) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 548883) (lf 3227973) (lf 7674737337554715590692) (lf 548883)) (node (lf 123708011454609) (lf 1035940071326973963) (lf 123708011454609) (lf 123708011454609)) (node (lf 55531042021381) (lf 119852807815220) (lf 55531042021381) (lf 55531042021381)) (node (lf 15369789603) (lf 6272640659568023879692) (lf 15369789603) (lf 15369789603))) (node (node (lf 7526974222789667537028) (lf 3457383) (lf 1044939579503476798) (lf 7526974222789667537028)) (node (lf 58827831861283) (lf 1035913683047514136) (lf 58827831861283) (lf 58827831861283)) (node (lf 1495239061920104516) (lf 1008911876090298432) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 991337) (lf 6272640663966070390804) (lf 991337) (lf 991337))) (node (node (lf 46732801122323) (lf 123151744958475) (lf 46732801122323) (lf 46732801122323)) (node (lf 4362477615) (lf 136347495596056) (lf 4362477615) (lf 4362477615)) (node (lf 6107603027) (lf 1117004865827668044) (lf 6107603027) (lf 6107603027)) (node (lf 991351) (lf 6125057705276382412822) (lf 991351) (lf 991351))) (node (node (lf 18143888187405) (lf 5771788299) (lf 18143888187405) (lf 18143888187405)) (node (lf 12684992669) (lf 1035922479140732972) (lf 12684992669) (lf 12684992669)) (node (lf 120410684874907) (lf 936842188833816618) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277077) (lf 8781397861293667696666) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597603) (lf 3440973) (lf 882806693175001126) (lf 1597603)) (node (lf 15235063971) (lf 136347495596043) (lf 15235063971) (lf 15235063971)) (node (lf 12027736546106405347394) (lf 126450682986548) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 130307497435301) (lf 7453376395475658784780) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1187975) (lf 3506545) (lf 1044953873154637912) (lf 1187975)) (node (lf 26941055082509) (lf 105557411659800) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724033677) (lf 981890277923536960) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 7674638249566820237332) (lf 1957999) (lf 1957999))) (node (node (lf 47830836387863) (lf 85770967253020) (lf 47830836387863) (lf 47830836387863)) (node (lf 105564995944592) (lf 774704901304713244) (lf 105564995944592) (lf 105564995944592)) (node (lf 52232775721031) (lf 1117012562409111636) (lf 52232775721031) (lf 52232775721031)) (node (lf 1121531563521933496) (lf 7305676347593705472022) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 121506840682645) (lf 102263910105146) (lf 121506840682645) (lf 121506840682645)) (node (lf 1581121) (lf 94563637723180) (lf 1581121) (lf 1581121)) (node (lf 53332690034719) (lf 5903624713299868942348) (lf 53332690034719) (lf 53332690034719)) (node (lf 3490077) (lf 7305658338692754096160) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221798021) (lf 3490135) (lf 8191327237512327004198) (lf 13221798021)) (node (lf 55528894341157) (lf 119853881704459) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436416069) (lf 1117018059967332404) (lf 5436416069) (lf 5436416069)) (node (lf 131407277777123) (lf 8559964871516177481748) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 2214731789) (lf 3187075) (lf 8191327254005001420868) (lf 2214731789)) (node (lf 130304007577741) (lf 1008908577555300376) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302214727) (lf 1035940071326974024) (lf 5302214727) (lf 5302214727)) (node (lf 1657385142991847472) (lf 8191237155624174780436) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 48930482233365) (lf 94561490010123) (lf 48930482233365) (lf 48930482233365)) (node (lf 1396180759832051750) (lf 9150449837458353291292) (lf 1396180759832051750) (lf 1396180759832051750)) (node (lf 48934106505241) (lf 136347495776342) (lf 48934106505241) (lf 48934106505241)) (node (lf 15973728446) (lf 7969876227838769135638) (lf 15973728446) (lf 15973728446))) (node (node (lf 4228112411) (lf 105562176553024) (lf 4228112411) (lf 4228112411)) (node (lf 869299194305118384) (lf 94565114216492) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 53332690018385) (lf 6051207673089068548108) (lf 53332690018385) (lf 53332690018385)) (node (lf 3440941) (lf 8560181050895361425440) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1400971) (lf 3375457) (lf 936849889374634032) (lf 1400971)) (node (lf 1035923583015338118) (lf 126453166194790) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291179273090748661770) (lf 9150503897146556252218) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9076870067985174806694) (lf 7010483405318030360596) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1543675923) (lf 9328558104) (lf 1543675923) (lf 1543675923)) (node (lf 7449468971) (lf 123151745351704) (lf 7449468971) (lf 7449468971)) (node (lf 1712209) (lf 1008926169741606984) (lf 1712209) (lf 1712209)) (node (lf 2023635) (lf 6272586621870053474326) (lf 2023635) (lf 2023635))) (node (node (lf 120407194837147) (lf 1026915282100977708) (lf 120407194837147) (lf 120407194837147)) (node (lf 105016045559979) (lf 1116978477548601372) (lf 105016045559979) (lf 105016045559979)) (node (lf 1835225) (lf 1103463281961631756) (lf 1835225) (lf 1835225)) (node (lf 3260681) (lf 7010483408616565243930) (lf 3260681) (lf 3260681))) (node (node (lf 35736342732825) (lf 123151745351691) (lf 35736342732825) (lf 35736342732825)) (node (lf 15235342531) (lf 102259413696564) (lf 15235342531) (lf 15235342531)) (node (lf 123709890896033) (lf 7453178237092054122508) (lf 123709890896033) (lf 123709890896033)) (node (lf 3359035) (lf 7010555471708161441828) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204357) (lf 3227975) (lf 8560226089090658467876) (lf 1204357)) (node (lf 8265006124671624773776) (lf 1117004867103031372) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 125907840311491) (lf 7114129460) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731139264581) (lf 7453232280287582666764) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 139275) (lf 3441003) (lf 972885284000301124) (lf 139275)) (node (lf 102816082665643) (lf 837764092583575576) (lf 102816082665643) (lf 102816082665643)) (node (lf 1495239061920055308) (lf 1116998268757803072) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 15638249700) (lf 7453232284685629177876) (lf 15638249700) (lf 15638249700))) (node (node (lf 46732801187861) (lf 136348502523928) (lf 46732801187861) (lf 46732801187861)) (node (lf 401453) (lf 126450683002904) (lf 401453) (lf 401453)) (node (lf 6107586627) (lf 1008918473831350348) (lf 6107586627) (lf 6107586627)) (node (lf 2040055) (lf 7674584207470803320854) (lf 2040055) (lf 2040055))) (node (node (lf 1279038238836817932) (lf 123154631229492) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 35738356244527) (lf 8412553061706957799468) (lf 35738356244527) (lf 35738356244527)) (node (lf 990912328639266970) (lf 936845487368699952) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3277079) (lf 7453250302382673575962) (lf 3277079) (lf 3277079)))) (node (node (node (lf 303109) (lf 3211601) (lf 972878685722574886) (lf 303109)) (node (lf 12013887651) (lf 123151745466379) (lf 12013887651) (lf 12013887651)) (node (lf 113263053914246) (lf 123151745466420) (lf 113263053914246) (lf 113263053914246)) (node (lf 9003074083391570215076) (lf 5682272796012252938260) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1302667) (lf 3424627) (lf 8191237178713918963774) (lf 1302667)) (node (lf 1351106279510458380) (lf 5771788312) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 130305886822541) (lf 8486484164185122619456) (lf 130305886822541) (lf 130305886822541)) (node (lf 13503516619794991923246) (lf 891813891221798932) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10256777031044749778962) (lf 85767544340491) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 3557187619) (lf 85766739230748) (lf 3557187619) (lf 3557187619)) (node (lf 103367511432038939215151174) (lf 1117015860944044116) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007229) (lf 7674638250666331865110) (lf 2007229) (lf 2007229))) (node (node (lf 6936696433977169445004) (lf 102263910203450) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1441187619047604256) (lf 1026915279751938092) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 12913153249393756454942) (lf 6493920523659648335884) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244321) (lf 7231916398394055458848) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1630343) (lf 3359067) (lf 7969786166841337839658) (lf 1630343)) (node (lf 94569074278532) (lf 1026943867054456843) (lf 94569074278532) (lf 94569074278532)) (node (lf 57730333810761) (lf 864793388674187322) (lf 57730333810761) (lf 57730333810761)) (node (lf 131407277777063) (lf 6272586620770541846548) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 401425) (lf 3416479) (lf 7969930297422576746566) (lf 401425)) (node (lf 8707709976289488486564) (lf 1116994970222805016) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449731143) (lf 119852807913544) (lf 7449731143) (lf 7449731143)) (node (lf 958515) (lf 7969885233938512265236) (lf 958515) (lf 958515))) (node (node (lf 1269787) (lf 94567060275244) (lf 1269787) (lf 1269787)) (node (lf 1573049) (lf 981870486714122268) (lf 1573049) (lf 1573049)) (node (lf 53332287332377) (lf 9150593986731289870426) (lf 53332287332377) (lf 53332287332377)) (node (lf 3227907) (lf 7969885235038023893014) (lf 3227907) (lf 3227907))) (node (node (lf 6375858207) (lf 105562176667712) (lf 6375858207) (lf 6375858207)) (node (lf 869298094524989600) (lf 1026915279752052780) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1585320401457315920) (lf 7231799293808627335180) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3375413) (lf 828753601907441700) (lf 3375413) (lf 3375413)))) (node (node (node (lf 42333143932933) (lf 3490145) (lf 7305793455477668479024) (lf 42333143932933)) (node (lf 3288653861) (lf 136347495776267) (lf 3288653861) (lf 3288653861)) (node (lf 120410282221763) (lf 9150566947541339553850) (lf 120410282221763) (lf 120410282221763)) (node (lf 57731273498697) (lf 7969714097152671875092) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10134659219) (lf 105557411430411) (lf 10134659219) (lf 10134659219)) (node (lf 11879702699) (lf 136347495497752) (lf 11879702699) (lf 11879702699)) (node (lf 6510223433) (lf 1117012562409111624) (lf 6510223433) (lf 6510223433)) (node (lf 1728691) (lf 8191048005539336503318) (lf 1728691) (lf 1728691))) (node (node (lf 102815008776339) (lf 1116987273641295883) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015911276699) (lf 9150566931048665137180) (lf 105015911276699) (lf 105015911276699)) (node (lf 1794139) (lf 1103489670912180246) (lf 1794139) (lf 1794139)) (node (lf 3244301) (lf 7969714100451206758426) (lf 3244301) (lf 3244301))) (node (node (lf 53330676293657) (lf 126452897726536) (lf 53330676293657) (lf 53330676293657)) (node (lf 1613893) (lf 105557948629044) (lf 1613893) (lf 1613893)) (node (lf 1013431976714698912) (lf 6272613637970259607564) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3506491) (lf 7674638258362913259556) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204359) (lf 3457353) (lf 828759099599880230) (lf 1204359)) (node (lf 2617548835) (lf 119852807913483) (lf 2617548835) (lf 2617548835)) (node (lf 1026932878448541828) (lf 981896874993221684) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13134604253569890156580) (lf 7231916387398939181068) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 253963) (lf 3285391) (lf 999907981276201030) (lf 253963)) (node (lf 783720904639398026) (lf 94563637493784) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 114912724082829) (lf 9150503900445091135552) (lf 114912724082829) (lf 114912724082829)) (node (lf 1630363545429098570) (lf 8560036929110215540756) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 83418980840614172431630340) (lf 774704900767711243) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4362477585) (lf 1026940568519524376) (lf 4362477585) (lf 4362477585)) (node (lf 119860928987282) (lf 1117004865827848268) (lf 119860928987282) (lf 119860928987282)) (node (lf 13872496543863466164312) (lf 828753600967917590) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 103914654638235) (lf 126453166161972) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115691405487) (lf 864785692092792876) (lf 106115691405487) (lf 106115691405487)) (node (lf 14832853149) (lf 134705745166440) (lf 14832853149) (lf 14832853149)) (node (lf 3162395) (lf 891813891624452122) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4630618117) (lf 3391829) (lf 7305793449980110340134) (lf 4630618117)) (node (lf 3557072931) (lf 126450683002891) (lf 3557072931) (lf 3557072931)) (node (lf 44535120453701) (lf 1035947767908483124) (lf 44535120453701) (lf 44535120453701)) (node (lf 61029942616103) (lf 6272568606372032331796) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1433735) (lf 3252619) (lf 7453376426261984362564) (lf 1433735)) (node (lf 97318390292621) (lf 126450682724376) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132620) (lf 9150611986836148224064) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449944145) (lf 999900282278887444) (lf 7449944145) (lf 7449944145))) (node (node (lf 10604437638) (lf 981870486713761803) (lf 10604437638) (lf 10604437638)) (node (lf 12550824083) (lf 1035913683047710748) (lf 12550824083) (lf 12550824083)) (node (lf 53332287348821) (lf 1008926169741606998) (lf 53332287348821) (lf 53332287348821)) (node (lf 134156258083004) (lf 972878684648833046) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 8117414155484147122316) (lf 1008908580441292858) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115691421857) (lf 8265060173910305767468) (lf 106115691421857) (lf 106115691421857)) (node (lf 15101321435) (lf 7305577262904345001996) (lf 15101321435) (lf 15101321435)) (node (lf 3457321) (lf 891813892027105312) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1188989885655154692) (lf 3490139) (lf 1044936280029069354) (lf 1188989885655154692)) (node (lf 1026915284114751620) (lf 123154631311456) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99135754527527676485877828) (lf 918836583665827898) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 131407143526599) (lf 7305604288900155785236) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10805715085) (lf 3539325) (lf 8191327260602071187536) (lf 10805715085)) (node (lf 8707709976289488437388) (lf 105558888153112) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14966989007) (lf 7114227784) (lf 14966989007) (lf 14966989007)) (node (lf 811091) (lf 7969903248337021779988) (lf 811091) (lf 811091))) (node (node (lf 50031738740763) (lf 94567328809004) (lf 50031738740763) (lf 50031738740763)) (node (lf 16644571321) (lf 1116978477548503068) (lf 16644571321) (lf 16644571321)) (node (lf 66526963769417) (lf 1117012562409242714) (lf 66526963769417) (lf 66526963769417)) (node (lf 3449251) (lf 7969903249436533407766) (lf 3449251) (lf 3449251))) (node (node (lf 14966595743) (lf 1116998269764829248) (lf 14966595743) (lf 14966595743)) (node (lf 5033746499) (lf 981879283881033772) (lf 5033746499) (lf 5033746499)) (node (lf 123710025212121) (lf 8559964867118130970636) (lf 123710025212121) (lf 123710025212121)) (node (lf 3506485) (lf 7969741127546529169444) (lf 3506485) (lf 3506485)))) (node (node (node (lf 81000834017446539126980612) (lf 3391845) (lf 7674737344151785357360) (lf 81000834017446539126980612)) (node (lf 401445) (lf 837755296490422296) (lf 401445) (lf 401445)) (node (lf 981897982156300426) (lf 9150593969139103825978) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 860263) (lf 6493992585651732906004) (lf 860263) (lf 860263))) (node (node (lf 10403111059) (lf 9060384792) (lf 10403111059) (lf 10403111059)) (node (lf 11745452199) (lf 1026932871938015256) (lf 11745452199) (lf 11745452199)) (node (lf 123159329751244) (lf 1117015860944044104) (lf 123159329751244) (lf 123159329751244)) (node (lf 958565) (lf 828750302432985110) (lf 958565) (lf 958565))) (node (node (lf 8043492070650799079562) (lf 105557411659787) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 855787295844221082) (lf 1116978477548781596) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1558297154224209946) (lf 909811794976522266) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211535) (lf 6494001596149522546714) (lf 3211535) (lf 3211535))) (node (node (lf 87046201075363972919820304) (lf 9329000520) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 55531042021443) (lf 981890277923356724) (lf 55531042021443) (lf 55531042021443)) (node (lf 6913040483) (lf 7305631306099873546252) (lf 6913040483) (lf 6913040483)) (node (lf 3408193) (lf 882806693040783396) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 7305766427282834440228) (lf 155653)) (node (lf 106113677893777) (lf 112159514869836) (lf 106113677893777) (lf 106113677893777)) (node (lf 55531042086981) (lf 112155286896692) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181459491) (lf 7305649320498383061004) (lf 7181459491) (lf 7181459491))) (node (node (lf 112710479093893) (lf 3359079) (lf 8191327243009885143088) (lf 112710479093893)) (node (lf 1400875) (lf 85767678558232) (lf 1400875) (lf 1400875)) (node (lf 44535388921869) (lf 105558754000960) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121032805) (lf 7674584206371291693076) (lf 8121032805) (lf 8121032805))) (node (node (lf 7748434236364146507923) (lf 119852807421963) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040583343) (lf 125351037141016) (lf 16040583343) (lf 16040583343)) (node (lf 123159329734800) (lf 1117019159478976584) (lf 123159329734800) (lf 123159329734800)) (node (lf 2023543) (lf 7969714098252183502870) (lf 2023543) (lf 2023543))) (node (node (lf 18143888236565) (lf 9060384820) (lf 18143888236565) (lf 18143888236565)) (node (lf 12685107357) (lf 981879282806980652) (lf 12685107357) (lf 12685107357)) (node (lf 122610245066955) (lf 134702523793446) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178773) (lf 7674593216869081333786) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597579) (lf 3342667) (lf 8560081975002093977638) (lf 1597579)) (node (lf 11208532131) (lf 126450682986507) (lf 11208532131) (lf 11208532131)) (node (lf 47834058006599) (lf 119852807913524) (lf 47834058006599) (lf 47834058006599)) (node (lf 130307766132933) (lf 909828289194442764) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 647215) (lf 3441009) (lf 972891881070067792) (lf 647215)) (node (lf 26941055131685) (lf 94565113888792) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886871693) (lf 1035933474257272896) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906676909) (lf 828759098391920660) (lf 15906676909) (lf 15906676909))) (node (node (lf 85771907383428) (lf 837755296490422283) (lf 85771907383428) (lf 85771907383428)) (node (lf 97318457409680) (lf 1117018059967332376) (lf 97318457409680) (lf 97318457409680)) (node (lf 102762974708232082422267924) (lf 136347495612500) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 136905775325369) (lf 8560036930209727168534) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 121506572230797) (lf 136347495333899) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819325103) (lf 864785693569187884) (lf 12819325103) (lf 12819325103)) (node (lf 1826911) (lf 936859781019861066) (lf 1826911) (lf 1826911)) (node (lf 3375389) (lf 6494001599448057430048) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221601413) (lf 3359063) (lf 7969885243834116915238) (lf 13221601413)) (node (lf 3557072901) (lf 1008926172627337306) (lf 3557072901) (lf 3557072901)) (node (lf 5973286983) (lf 1117015860944044084) (lf 5973286983) (lf 5973286983)) (node (lf 108203214782563847118798886) (lf 7453160227091591118868) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7600842271574581133446) (lf 3473785) (lf 7969930296323065118788) (lf 7600842271574581133446)) (node (lf 97318390243469) (lf 102260219002904) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465223) (lf 981896874993221704) (lf 5436465223) (lf 5436465223)) (node (lf 202317522337840) (lf 7453367392674450538516) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 2214797335) (lf 1116978477548142603) (lf 2214797335) (lf 2214797335)) (node (lf 1387172460461588500) (lf 864776895194464284) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 66526963769431) (lf 1117015860944044118) (lf 66526963769431) (lf 66526963769431)) (node (lf 16510730462) (lf 7305793441184017317910) (lf 16510730462) (lf 16510730462))) (node (node (lf 4228128799) (lf 102263910383674) (lf 4228128799) (lf 4228128799)) (node (lf 106115557171361) (lf 981879282807242796) (lf 106115557171361) (lf 106115557171361)) (node (lf 14967070879) (lf 8559955859918876213260) (lf 14967070879) (lf 14967070879)) (node (lf 3309867) (lf 8191237162221244547104) (lf 3309867) (lf 3309867)))) (node (node (node (lf 614411) (lf 3277151) (lf 882806693846089776) (lf 614411)) (node (lf 843815) (lf 1117018059967332363) (lf 843815) (lf 843815)) (node (lf 58829979639883) (lf 1035930175722291258) (lf 58829979639883) (lf 58829979639883)) (node (lf 8781695141208057757862) (lf 6125039689778361270292) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 14027202705) (lf 94560952975371) (lf 14027202705) (lf 14027202705)) (node (lf 7449485359) (lf 5637734424) (lf 7449485359) (lf 7449485359)) (node (lf 14966972615) (lf 126450683002952) (lf 14966972615) (lf 14966972615)) (node (lf 2007251) (lf 8781623037976501747732) (lf 2007251) (lf 2007251))) (node (node (lf 85232590957989897410068490) (lf 981879286095626284) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1414164371814629402) (lf 1026906483659014172) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 103972048106303450790821912) (lf 9150621013826612281444) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3178761) (lf 6125039693076896153626) (lf 3178761) (lf 3178761))) (node (node (lf 14966579351) (lf 5637734411) (lf 14966579351) (lf 14966579351)) (node (lf 15235326147) (lf 9150611975841031946284) (lf 15235326147) (lf 15235326147)) (node (lf 123710025113761) (lf 7010456379322219577356) (lf 123710025113761) (lf 123710025113761)) (node (lf 3473719) (lf 7453250307880231714852) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 9518817198302440800260) (lf 3342661) (lf 7969885242734605287460) (lf 9518817198302440800260)) (node (lf 864779649745649808) (lf 112157300195339) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 97926090784102505085681668) (lf 123151745351732) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504007331) (lf 828753600296828940) (lf 15504007331) (lf 15504007331))) (node (node (lf 7527046280383705464964) (lf 3539303) (lf 891820490707484740) (lf 7527046280383705464964)) (node (lf 90067113590792198824411146) (lf 85769020735512) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12248998395249496195084) (lf 1026926274868215872) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 860233) (lf 6494001592850987663380) (lf 860233) (lf 860233))) (node (node (lf 29139004497941) (lf 123154631229464) (lf 29139004497941) (lf 29139004497941)) (node (lf 401455) (lf 119852807929880) (lf 401455) (lf 401455)) (node (lf 5704933443) (lf 1117004865827684428) (lf 5704933443) (lf 5704933443)) (node (lf 7986798679) (lf 6272631657866327261206) (lf 7986798679) (lf 7986798679))) (node (node (lf 10477894764999764770828) (lf 9328836660) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 864795044787617948) (lf 94565113954348) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 999920078253867210) (lf 101166881873968) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3162391) (lf 6494019610548032061466) (lf 3162391) (lf 3162391)))) (node (node (node (lf 7158066364012550996100) (lf 3457357) (lf 891813892429758502) (lf 7158066364012550996100)) (node (lf 11476983971) (lf 119852807929867) (lf 11476983971) (lf 11476983971)) (node (lf 12027736550504451858498) (lf 7114227764) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 9003074085041039229124) (lf 7674737324360576057356) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1302673) (lf 3539313) (lf 1071984267011932264) (lf 1302673)) (node (lf 11068262641749675245580) (lf 4832264216) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 121510062301325) (lf 1008911876090413120) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449960551) (lf 7969786154746709934100) (lf 7449960551) (lf 7449960551))) (node (node (lf 5838675991) (lf 85771235688476) (lf 5838675991) (lf 5838675991)) (node (lf 1466419) (lf 774704903452196892) (lf 1466419) (lf 1466419)) (node (lf 52232775720983) (lf 1026943867054456916) (lf 52232775720983) (lf 52232775720983)) (node (lf 1121531563521802424) (lf 7969759134248457289750) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 103914654638221) (lf 918836583665713163) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738356162593) (lf 94563771940908) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690001999) (lf 6051198665889813790732) (lf 53332690001999) (lf 53332690001999)) (node (lf 3522845) (lf 7674593220167616217120) (lf 3522845) (lf 3522845)))) (node (node (node (lf 882795696851353733) (lf 3178841) (lf 8781695105466144456742) (lf 882795696851353733)) (node (lf 55528894275589) (lf 119856096428122) (lf 55528894275589) (lf 55528894275589)) (node (lf 57730333745221) (lf 126450951569460) (lf 57730333745221) (lf 57730333745221)) (node (lf 128108608643271) (lf 8781325800401094754324) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 3288473613) (lf 3219847) (lf 8560262135479863541828) (lf 3288473613)) (node (lf 103915460010125) (lf 1026922976333217816) (lf 103915460010125) (lf 103915460010125)) (node (lf 6375989323) (lf 112157300195400) (lf 6375989323) (lf 6375989323)) (node (lf 202317119488048) (lf 8560172037099036901396) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 5972893717) (lf 94567328546860) (lf 5972893717) (lf 5972893717)) (node (lf 1396180759832051734) (lf 918820090991411228) (lf 1396180759832051734) (lf 1396180759832051734)) (node (lf 66526426882073) (lf 8412724223781565628506) (lf 66526426882073) (lf 66526426882073)) (node (lf 135255903944894) (lf 8191237156723686408214) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 6375596059) (lf 918839882200645643) (lf 6375596059) (lf 6375596059)) (node (lf 869299194305118368) (lf 1116987273641623596) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 53332690018337) (lf 6124994649384040972300) (lf 53332690018337) (lf 53332690018337)) (node (lf 3457325) (lf 7969930276531855818784) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1663115) (lf 3408225) (lf 972878686393663536) (lf 1663115)) (node (lf 126455045701766) (lf 1117019159478976523) (lf 126455045701766) (lf 126455045701766)) (node (lf 99740291233317385788735498) (lf 1116994970223018042) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1908841) (lf 7231844334202947633172) (lf 1908841) (lf 1908841))) (node (node (lf 1812111379) (lf 102263641554968) (lf 1812111379) (lf 1812111379)) (node (lf 4228243495) (lf 125351037042712) (lf 4228243495) (lf 4228243495)) (node (lf 53331750395977) (lf 1026940568519524424) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023603) (lf 7231817313704694988822) (lf 2023603) (lf 2023603))) (node (node (lf 102814874558611) (lf 1026915279751708683) (lf 102814874558611) (lf 102814874558611)) (node (lf 105016045559963) (lf 1008892084881113116) (lf 105016045559963) (lf 105016045559963)) (node (lf 16644833497) (lf 1103472078591655956) (lf 16644833497) (lf 16644833497)) (node (lf 3326217) (lf 7231844337501482516506) (lf 3326217) (lf 3326217))) (node (node (lf 53328528777241) (lf 125353386082376) (lf 53328528777241) (lf 53328528777241)) (node (lf 14161633475) (lf 1008908577555300404) (lf 14161633475) (lf 14161633475)) (node (lf 123709622460577) (lf 7969687071156861091852) (lf 123709622460577) (lf 123709622460577)) (node (lf 3391803) (lf 7231916400593078714404) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335429) (lf 3260743) (lf 8781695104366632828964) (lf 1335429)) (node (lf 1008911880453079184) (lf 9060401236) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125907840311429) (lf 136347495497780) (lf 125907840311429) (lf 125907840311429)) (node (lf 55531981545509) (lf 828755799320117260) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 253969) (lf 3457387) (lf 909835988728627270) (lf 253969)) (node (lf 102815948431523) (lf 864785690750451736) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912724082885) (lf 918839882737614912) (lf 114912724082885) (lf 114912724082885)) (node (lf 16644907238) (lf 7674593213570546450452) (lf 16644907238) (lf 16644907238))) (node (node (lf 46732801122309) (lf 136347495104523) (lf 46732801122309) (lf 46732801122309)) (node (lf 35737416605713) (lf 7114244120) (lf 35737416605713) (lf 35737416605713)) (node (lf 6107586579) (lf 9150593979034708475980) (lf 6107586579) (lf 6107586579)) (node (lf 16712130791) (lf 7969732112650693017622) (lf 16712130791) (lf 16712130791))) (node (node (lf 1279039888305586188) (lf 125351036878859) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 4362592303) (lf 9150422824656682041388) (lf 4362592303) (lf 4362592303)) (node (lf 999919527894007962) (lf 1103509463866605616) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326231) (lf 7674611231267590848538) (lf 3326231) (lf 3326231)))) (node (node (node (lf 565253) (lf 3244369) (lf 999900283486847014) (lf 565253)) (node (lf 15235113123) (lf 123154631229526) (lf 15235113123) (lf 15235113123)) (node (lf 126457193447558) (lf 7114244148) (lf 126457193447558) (lf 126457193447558)) (node (lf 9003074085041038983332) (lf 5903633724897170210836) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1433739) (lf 3473779) (lf 7674737351848366751806) (lf 1433739)) (node (lf 1351104630041640972) (lf 119852807651352) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8707854109071898132676) (lf 981890278997311552) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040911055) (lf 909828289731313684) (lf 16040911055) (lf 16040911055))) (node (node (lf 86871553228934) (lf 85771235786780) (lf 86871553228934) (lf 86871553228934)) (node (lf 483379) (lf 981870486713958428) (lf 483379) (lf 483379)) (node (lf 103367511432038939215151126) (lf 1117018059967332436) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1941725) (lf 7969786155846221561878) (lf 1941725) (lf 1941725))) (node (node (lf 8117288054694580748428) (lf 102263910219834) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 175926222913568) (lf 1035922479140896812) (lf 175926222913568) (lf 175926222913568)) (node (lf 12913153249393488019486) (lf 828743704692031500) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3277089) (lf 7305703374689027883040) (lf 3277089) (lf 3277089)))) (node (node (node (lf 204805) (lf 3391835) (lf 891813892698193962) (lf 204805)) (node (lf 125355869642914) (lf 1035951068658057312) (lf 125355869642914) (lf 125355869642914)) (node (lf 5973352521) (lf 8043645209526441345082) (lf 5973352521) (lf 5973352521)) (node (lf 135805324288199) (lf 828747003763834900) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 663569) (lf 3441021) (lf 8560226107782356140102) (lf 663569)) (node (lf 8707655931444491223180) (lf 105557948629016) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449862223) (lf 123151745450056) (lf 7449862223) (lf 7449862223)) (node (lf 974947) (lf 8191246162823429537812) (lf 974947) (lf 974947))) (node (node (lf 32437673631771) (lf 918828887084204043) (lf 32437673631771) (lf 32437673631771)) (node (lf 16644571321) (lf 1008892084880998428) (lf 16644571321) (lf 16644571321)) (node (lf 66526426865737) (lf 1026940568922259546) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260675) (lf 8191246163922941165590) (lf 3260675) (lf 3260675))) (node (node (lf 10805829787) (lf 1026926274868150283) (lf 10805829787) (lf 10805829787)) (node (lf 1597507) (lf 1116987273641639980) (lf 1597507) (lf 1597507)) (node (lf 1585320401457315872) (lf 7305586270103599759372) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3391797) (lf 7010510435711887654948) (lf 3391797) (lf 3391797)))) (node (node (node (lf 42334217805837) (lf 3514795) (lf 7674728336952530599984) (lf 42334217805837)) (node (lf 319525) (lf 136348770959466) (lf 319525) (lf 319525)) (node (lf 120410416439491) (lf 8412724206189379584058) (lf 120410416439491) (lf 120410416439491)) (node (lf 7047274597) (lf 8560009907512451268628) (lf 7047274597) (lf 7047274597))) (node (node (lf 10403094675) (lf 9060286488) (lf 10403094675) (lf 10403094675)) (node (lf 11879702695) (lf 112155823800344) (lf 11879702695) (lf 11879702695)) (node (lf 101553310987325458780586000) (lf 1026943867054456904) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1108019663920054450) (lf 6051252714582900473878) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 120409073901723) (lf 1116987274916986924) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911211163) (lf 9150593952646429409308) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232909840411) (lf 1103490770423824406) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260685) (lf 6272631660065350516762) (lf 3260685) (lf 3260685))) (node (node (lf 53330676293649) (lf 126450682888203) (lf 53330676293649) (lf 53330676293649)) (node (lf 42336097181763) (lf 918839882200645684) (lf 42336097181763) (lf 42336097181763)) (node (lf 1013431976446263456) (lf 828750301761896460) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3522875) (lf 7969786163542802956324) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335431) (lf 3162443) (lf 7305703377987562766374) (lf 1335431)) (node (lf 2885984291) (lf 119856096297044) (lf 2885984291) (lf 2885984291)) (node (lf 125357547602052) (lf 1008918473160097844) (lf 125357547602052) (lf 125357547602052)) (node (lf 13134604255219358924836) (lf 7305703363693911605260) (lf 13134604255219358924836) (lf 13134604255219358924836))) (node (node (lf 385035) (lf 3309935) (lf 1044943977549987910) (lf 385035)) (node (lf 837765199746654346) (lf 94563771711512) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 121509793849541) (lf 105558888316992) (lf 121509793849541) (lf 121509793849541)) (node (lf 1630363545429098538) (lf 6494019607249497178132) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 85771907383428) (lf 774704907143184412) (lf 85771907383428) (lf 85771907383428)) (node (lf 106114751783085) (lf 1035947767908483096) (lf 106114751783085) (lf 106114751783085)) (node (lf 46734814781461) (lf 119852807929940) (lf 46734814781461) (lf 46734814781461)) (node (lf 1693419988264583272) (lf 7231871356900223533078) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 121506840682651) (lf 9060565044) (lf 121506840682651) (lf 121506840682651)) (node (lf 106115691405471) (lf 8043645201829859950636) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101305037) (lf 1103490773510832196) (lf 15101305037) (lf 15101305037)) (node (lf 3195163) (lf 936849887898239002) (lf 3195163) (lf 3195163)))) (node (node (node (lf 2483200005) (lf 3424597) (lf 7674728331454972461094) (lf 2483200005)) (node (lf 29140078338083) (lf 7114244107) (lf 29140078338083) (lf 29140078338083)) (node (lf 48933166964805) (lf 119853881704500) (lf 48933166964805) (lf 48933166964805)) (node (lf 57731273252903) (lf 6493929535256949604372) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1695879) (lf 3375481) (lf 7674737355146901635140) (lf 1695879)) (node (lf 130304007577771) (lf 7113965592) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707854107422429315212) (lf 9150620994035402981440) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449944113) (lf 1071957876316946452) (lf 7449944113) (lf 7449944113))) (node (node (lf 86871553228934) (lf 1008892087498440732) (lf 86871553228934) (lf 86871553228934)) (node (lf 102266595197074) (lf 85769020932124) (lf 102266595197074) (lf 102266595197074)) (node (lf 48934106603593) (lf 1117012562409111638) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577847519) (lf 999900282413105174) (lf 16577847519) (lf 16577847519))) (node (node (lf 8117414157133615890572) (lf 1026922976333217803) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115691389105) (lf 8486421102795223040044) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025195679) (lf 7453151215494289850380) (lf 123710025195679) (lf 123710025195679)) (node (lf 3522857) (lf 1044936279357980704) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1138699) (lf 3539291) (lf 8560172049193664806954) (lf 1138699)) (node (lf 125355869642884) (lf 1117015860944044043) (lf 125355869642884) (lf 125355869642884)) (node (lf 1663051) (lf 102260219117626) (lf 1663051) (lf 1663051)) (node (lf 135805726941383) (lf 7674539170375017906196) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 11879456909) (lf 3383707) (lf 8560262142076933308496) (lf 11879456909)) (node (lf 1433647) (lf 981890277923356696) (lf 1433647) (lf 1433647)) (node (lf 16040730831) (lf 136347495596104) (lf 16040730831) (lf 16040730831)) (node (lf 811059) (lf 7969930269934786052116) (lf 811059) (lf 811059))) (node (node (lf 50031738707987) (lf 94567060389932) (lf 50031738707987) (lf 50031738707987)) (node (lf 16644571321) (lf 918820091528314908) (lf 16644571321) (lf 16644571321)) (node (lf 53332287234073) (lf 9150612004428334268512) (lf 53332287234073) (lf 53332287234073)) (node (lf 3482023) (lf 7969930271034297679894) (lf 3482023) (lf 3482023))) (node (node (lf 10671579287) (lf 1116998268757737483) (lf 10671579287) (lf 10671579287)) (node (lf 6644392003) (lf 9150566939844758159404) (lf 6644392003) (lf 6644392003)) (node (lf 123710025212113) (lf 6051225687487578062860) (lf 123710025212113) (lf 123710025212113)) (node (lf 3522869) (lf 8560036937906308562980) (lf 3522869) (lf 3522869)))) (node (node (node (lf 95118293082253) (lf 3424613) (lf 7969885249331675054128) (lf 95118293082253)) (node (lf 7046832165) (lf 864776894657298456) (lf 7046832165) (lf 7046832165)) (node (lf 981896882577490058) (lf 9150611983537613340730) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7047274569) (lf 828752501322055700) (lf 7047274569) (lf 7047274569))) (node (node (lf 12013723795) (lf 5637341195) (lf 12013723795) (lf 12013723795)) (node (lf 12819226795) (lf 1035940071326973976) (lf 12819226795) (lf 12819226795)) (node (lf 1008921229322190992) (lf 1035953265466703944) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 958549) (lf 7010483406417541988374) (lf 958549) (lf 958549))) (node (node (lf 8043618172539944263818) (lf 9060286516) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 855787295844155546) (lf 837764092583641132) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1558295504352788506) (lf 1103500666297057306) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244303) (lf 828753601236353050) (lf 3244303) (lf 3244303))) (node (node (lf 87046201075363972919787536) (lf 136348502523976) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 46734412161093) (lf 1008911876090232884) (lf 46734412161093) (lf 46734412161093)) (node (lf 7181475939) (lf 7969714092754625363980) (lf 7181475939) (lf 7181475939)) (node (lf 3440961) (lf 891813892295540772) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 548869) (lf 3178821) (lf 7674728330355460833316) (lf 548869)) (node (lf 123705863938193) (lf 1008918476045942860) (lf 123705863938193) (lf 123705863938193)) (node (lf 46734412128261) (lf 5637734452) (lf 46734412128261) (lf 46734412128261)) (node (lf 15504023779) (lf 7453223273088327909388) (lf 15504023779) (lf 15504023779))) (node (node (lf 112711552966797) (lf 3408231) (lf 8560289146082511536176) (lf 112711552966797)) (node (lf 58827831877675) (lf 981870486713761816) (lf 58827831877675) (lf 58827831877675)) (node (lf 42336231399437) (lf 105558888218688) (lf 42336231399437) (lf 42336231399437)) (node (lf 7047258185) (lf 7969732111551181389844) (lf 7047258185) (lf 7047258185))) (node (node (lf 1220629) (lf 119856096296984) (lf 1220629) (lf 1220629)) (node (lf 1450033) (lf 126450682986520) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 136347495776328) (lf 1728595) (lf 1728595)) (node (lf 8121147495) (lf 8191075027137100775446) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143888236557) (lf 5637570571) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953559213) (lf 1008900880973856812) (lf 12953559213) (lf 12953559213)) (node (lf 122610245066907) (lf 1103490771497566246) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195157) (lf 7969741122048971030554) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335443) (lf 3375437) (lf 8781442903887011250214) (lf 1335443)) (node (lf 11476967587) (lf 7114227723) (lf 11476967587) (lf 11476967587)) (node (lf 56630687899719) (lf 123151745450036) (lf 56630687899719) (lf 56630687899719)) (node (lf 130307766132901) (lf 936849886958714892) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 9961593105864873607178) (lf 3457393) (lf 999913478834339920) (lf 9961593105864873607178)) (node (lf 26941055131661) (lf 1116987273641295896) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510062301381) (lf 105560230494272) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906480301) (lf 7305703368091958116372) (lf 15906480301) (lf 15906480301))) (node (node (lf 10470203524) (lf 837755301926486044) (lf 10470203524) (lf 10470203524)) (node (lf 864788446912544912) (lf 1117019159478976536) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12544308434414017740820) (lf 1008926169741606996) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 136904835801273) (lf 6494019608349008805910) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 88521223348365) (lf 136348770959412) (lf 88521223348365) (lf 88521223348365)) (node (lf 12819325087) (lf 9150449846254446313516) (lf 12819325087) (lf 12819325087)) (node (lf 53332690034775) (lf 5534689831825006821388) (lf 53332690034775) (lf 53332690034775)) (node (lf 3440925) (lf 828753601639006240) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074183301) (lf 3408215) (lf 8560181054193896308774) (lf 11074183301)) (node (lf 6778429477) (lf 1026940568519524363) (lf 6778429477) (lf 6778429477)) (node (lf 7047028807) (lf 1035953265466703924) (lf 7047028807) (lf 7047028807)) (node (lf 108203214755541699262988326) (lf 7674521155976508391444) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1187857) (lf 3506553) (lf 8191291225207982391364) (lf 1187857)) (node (lf 130304007577765) (lf 102260353220632) (lf 130304007577765) (lf 130304007577765)) (node (lf 6376005711) (lf 1008918473160097864) (lf 6376005711) (lf 6376005711)) (node (lf 1657385142991847472) (lf 7674728321559367811092) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 5972893719) (lf 1116978478823964700) (lf 5972893719) (lf 5972893719)) (node (lf 4228177943) (lf 864776895999770652) (lf 4228177943) (lf 4228177943)) (node (lf 53332287348761) (lf 1117018059967332438) (lf 53332287348761) (lf 53332287348761)) (node (lf 16510730430) (lf 7453367393773962166294) (lf 16510730430) (lf 16510730430))) (node (node (lf 6375612447) (lf 1116994970222805003) (lf 6375612447) (lf 6375612447)) (node (lf 106115557105825) (lf 1008900880974118956) (lf 106115557105825) (lf 106115557105825)) (node (lf 1008928926708908190) (lf 8781316788803793485836) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3375405) (lf 8560172043696106668064) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1155211) (lf 3318163) (lf 891813893100847152) (lf 1155211)) (node (lf 127005338427555) (lf 1117018061242564708) (lf 127005338427555) (lf 127005338427555)) (node (lf 58829979607107) (lf 102261695512634) (lf 58829979607107) (lf 58829979607107)) (node (lf 9076843046387410583718) (lf 6272613642368306118676) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 936845490254913676) (lf 94567328481304) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 3154468903) (lf 5771952152) (lf 3154468903) (lf 3154468903)) (node (lf 16040714439) (lf 7114244168) (lf 16040714439) (lf 16040714439)) (node (lf 2007219) (lf 8560289130689348747284) (lf 2007219) (lf 2007219))) (node (node (lf 87421711769747) (lf 1008900883591462956) (lf 87421711769747) (lf 87421711769747)) (node (lf 1414164371814563866) (lf 1035913683047972892) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 103972048137830297584074776) (lf 1117018059967381604) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3211529) (lf 6272613645666841002010) (lf 3211529) (lf 3211529))) (node (node (lf 14966841503) (lf 9060401224) (lf 14966841503) (lf 14966841503)) (node (lf 13624729795) (lf 9150620983040286703660) (lf 13624729795) (lf 13624729795)) (node (lf 123709890961617) (lf 7231817308207136849932) (lf 123709890961617) (lf 123709890961617)) (node (lf 3506487) (lf 7969759141945038684196) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1106053) (lf 3162439) (lf 8560181053094384680996) (lf 1106053)) (node (lf 1008894837821505680) (lf 112159515033676) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 97926681079912863791333380) (lf 125351037042740) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1035953273856082082) (lf 7010510422517748121612) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 7527046286980976582794) (lf 3359083) (lf 909834889216999492) (lf 7527046286980976582794)) (node (lf 90068884478223274941366282) (lf 1116978477548142616) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1495239061920104460) (lf 1035933474257174592) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 136904835916005) (lf 828753600833699860) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 46731190542357) (lf 126452897726488) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362477615) (lf 123151745466392) (lf 4362477615) (lf 4362477615)) (node (lf 5704933395) (lf 9150566957436944203852) (lf 5704933395) (lf 5704933395)) (node (lf 974951) (lf 6493992586751244533782) (lf 974951) (lf 974951))) (node (node (lf 1279039888305635348) (lf 119852807651339) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1564735) (lf 1116987273641361452) (lf 1564735) (lf 1564735)) (node (lf 999920078253867162) (lf 1103489672657010736) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3211543) (lf 7010528444612839030810) (lf 3211543) (lf 3211543)))) (node (node (node (lf 106501) (lf 3490125) (lf 909828290939273254) (lf 106501)) (node (lf 12013854883) (lf 119856096297046) (lf 12013854883) (lf 12013854883)) (node (lf 12027736550504854519879) (lf 136347495596084) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 9003074085041039229092) (lf 7969885229540465754124) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1433745) (lf 3359091) (lf 7305793463174249873470) (lf 1433745)) (node (lf 1351106279510458404) (lf 112155286732824) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 130306155323533) (lf 1116998268757917760) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449927727) (lf 8560081965106489327636) (lf 7449927727) (lf 7449927727))) (node (node (lf 47830836371475) (lf 918820090991050763) (lf 47830836371475) (lf 47830836371475)) (node (lf 434227) (lf 8412490002516081475612) (lf 434227) (lf 434227)) (node (lf 48934106488855) (lf 1035951066443415636) (lf 48934106488855) (lf 48934106488855)) (node (lf 3113076) (lf 828759098526138390) (lf 3113076) (lf 3113076))) (node (node (lf 121506840682637) (lf 918836587893719098) (lf 121506840682637) (lf 121506840682637)) (node (lf 175926223028272) (lf 981879282807144492) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332690001951) (lf 6124985642184786214924) (lf 53332690001951) (lf 53332690001951)) (node (lf 3178785) (lf 7969741125347505913888) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1237127) (lf 3227993) (lf 7453277332776530870314) (lf 1237127)) (node (lf 125905692565667) (lf 1117012562409111563) (lf 125905692565667) (lf 125905692565667)) (node (lf 5973286981) (lf 1117019159478976564) (lf 5973286981) (lf 5973286981)) (node (lf 135805726957799) (lf 6051225691885624573972) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 5435957261) (lf 3375485) (lf 8781695121958818873412) (lf 5435957261)) (node (lf 130303739076749) (lf 1035930175722176536) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731147) (lf 1117004865827602504) (lf 7449731147) (lf 7449731147)) (node (lf 958563) (lf 7453376399873705295892) (lf 958563) (lf 958563))) (node (node (lf 5972959257) (lf 837764098019508268) (lf 5972959257) (lf 5972959257)) (node (lf 1396180759026647062) (lf 85767544700956) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 53332287332425) (lf 8486511200076538052698) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162371) (lf 8560172038198548529174) (lf 3162371) (lf 3162371))) (node (node (lf 4228112407) (lf 105562176651328) (lf 4228112407) (lf 4228112407)) (node (lf 869299194305052832) (lf 981879282807259180) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 53332689952801) (lf 6272568601973985820684) (lf 53332689952801) (lf 53332689952801)) (node (lf 3506477) (lf 6272640672762163413028) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1155085) (lf 3440993) (lf 999900284157935664) (lf 1155085)) (node (lf 126455515504774) (lf 1117019160754192486) (lf 126455515504774) (lf 126455515504774)) (node (lf 113813212455107) (lf 1008908577555529786) (lf 113813212455107) (lf 113813212455107)) (node (lf 7047274597) (lf 7305631310497920057364) (lf 7047274597) (lf 7047274597))) (node (node (lf 3422724115) (lf 102258473893899) (lf 3422724115) (lf 3422724115)) (node (lf 7449468967) (lf 126450682888216) (lf 7449468967) (lf 7449468967)) (node (lf 5436448841) (lf 1035947767908483144) (lf 5436448841) (lf 5436448841)) (node (lf 1859795) (lf 7305604289999667413014) (lf 1859795) (lf 1859795))) (node (node (lf 120407060603027) (lf 1035922479140667403) (lf 120407060603027) (lf 120407060603027)) (node (lf 103916399583387) (lf 1116978477548617756) (lf 103916399583387) (lf 103916399583387)) (node (lf 2031833) (lf 1103489670777962516) (lf 2031833) (lf 2031833)) (node (lf 3178765) (lf 7305631313796454940698) (lf 3178765) (lf 3178765))) (node (node (lf 53330676293661) (lf 125351037042699) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235375299) (lf 102261695397940) (lf 15235375299) (lf 15235375299)) (node (lf 1013431976714764496) (lf 6051252709085342334988) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3440955) (lf 7305703376888051138596) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1597573) (lf 3342663) (lf 6494019617145101828134) (lf 1597573)) (node (lf 1008911880453062800) (lf 5772050443) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 125358017388738) (lf 112155823800372) (lf 125358017388738) (lf 125358017388738)) (node (lf 13134604255219359170628) (lf 7453250294686092181516) (lf 13134604255219359170628) (lf 13134604255219359170628))) (node (node (lf 385041) (lf 3506539) (lf 936857586492899398) (lf 385041)) (node (lf 102816082649251) (lf 94562832187416) (lf 102816082649251) (lf 102816082649251)) (node (lf 121510062301387) (lf 8486421113790339317824) (lf 121510062301387) (lf 121510062301387)) (node (lf 16644907236) (lf 7969741118750436147220) (lf 16644907236) (lf 16644907236))) (node (node (lf 83417800140907063963435012) (lf 136348770959384) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4362477613) (lf 136347495612440) (lf 4362477613) (lf 4362477613)) (node (lf 14698569923) (lf 9150611993433217990732) (lf 14698569923) (lf 14698569923)) (node (lf 2023655) (lf 8560027923010472411158) (lf 2023655) (lf 2023655))) (node (node (lf 88521223397525) (lf 125353654517812) (lf 88521223397525) (lf 88521223397525)) (node (lf 4362592287) (lf 864785691287486508) (lf 4362592287) (lf 4362592287)) (node (lf 15101305051) (lf 134703329247300) (lf 15101305051) (lf 15101305051)) (node (lf 3408153) (lf 8191120065332397817882) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1409392645) (lf 3342673) (lf 1044936279760633894) (lf 1409392645)) (node (lf 8338730055520019054755) (lf 125351037157387) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 126457663250566) (lf 136347495612468) (lf 126457663250566) (lf 126457663250566)) (node (lf 1892455) (lf 6051207677487115059220) (lf 1892455) (lf 1892455))) (node (node (lf 1695883) (lf 3506547) (lf 8560181067388035842110) (lf 1695883)) (node (lf 1351106279510409228) (lf 123151745187864) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 8117504253868195217548) (lf 9150566950839874437184) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040911023) (lf 936849887495585812) (lf 16040911023) (lf 16040911023))) (node (node (lf 86871553228934) (lf 85767678558219) (lf 86871553228934) (lf 86871553228934)) (node (lf 417827) (lf 1008892084880834588) (lf 417827) (lf 417827)) (node (lf 103367511405016791359471638) (lf 1117019159478976596) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1941693) (lf 882806692101259286) (lf 1941693) (lf 1941693))) (node (node (lf 8117414157133615939732) (lf 981886979388424203) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115691421881) (lf 94565114118188) (lf 106115691421881) (lf 106115691421881)) (node (lf 12913148743045081579550) (lf 7010429357724455305228) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3326241) (lf 7969786161343779700768) (lf 3326241) (lf 3326241)))) (node (node (node (lf 598033) (lf 3440987) (lf 909828291207708714) (lf 598033)) (node (lf 1026915284114751620) (lf 1035951066443415563) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7047094345) (lf 8265006138411358617658) (lf 7047094345) (lf 7047094345)) (node (lf 135805324288167) (lf 7010456383720266088468) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 3288604689) (lf 3473789) (lf 8560262136579375169606) (lf 3288604689)) (node (lf 8707709976289488486540) (lf 918839882200645656) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027448523) (lf 125351037141064) (lf 14027448523) (lf 14027448523)) (node (lf 974931) (lf 8560181044298291658772) (lf 974931) (lf 974931))) (node (node (lf 32437539397651) (lf 94567060373548) (lf 32437539397651) (lf 32437539397651)) (node (lf 16644571321) (lf 1026906483658915868) (lf 16644571321) (lf 16644571321)) (node (lf 48933972287513) (lf 9150612001129799385178) (lf 48933972287513) (lf 48933972287513)) (node (lf 3326211) (lf 8560181045397803286550) (lf 3326211) (lf 3326211))) (node (node (lf 10805829783) (lf 1035933474257109003) (lf 10805829783) (lf 10805829783)) (node (lf 4765294659) (lf 8265123224305089069100) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401457250336) (lf 7453160222693544607756) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3424565) (lf 7305658340891777351716) (lf 3424565) (lf 3424565)))) (node (node (node (lf 80999653353768227677749252) (lf 3539297) (lf 7969876242132420296752) (lf 80999653353768227677749252)) (node (lf 401447) (lf 774704900767711256) (lf 401447) (lf 401447)) (node (lf 8043708269824413548682) (lf 8486511182484352008250) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8121032807) (lf 6125057704176870785044) (lf 8121032807) (lf 8121032807))) (node (node (lf 12013707411) (lf 112155286503435) (lf 12013707411) (lf 12013707411)) (node (lf 12819243183) (lf 112155958018072) (lf 12819243183) (lf 12819243183)) (node (lf 123709085573325) (lf 1035951066443415624) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007157) (lf 6125039690877872898070) (lf 2007157) (lf 2007157))) (node (node (lf 120409073868947) (lf 102258474123275) (lf 120409073868947) (lf 120409073868947)) (node (lf 102816351084699) (lf 9150611967044938924060) (lf 102816351084699) (lf 102816351084699)) (node (lf 1558297154224275530) (lf 972859990736568342) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326221) (lf 6493992588950267789338) (lf 3326221) (lf 3326221))) (node (node (lf 87045020344130017658339344) (lf 9060565064) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 46734412128323) (lf 105558753935412) (lf 46734412128323) (lf 46734412128323)) (node (lf 1013430876934635680) (lf 7010483400919983849484) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3350935) (lf 8560081973902582349860) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597575) (lf 3195211) (lf 7453277330577507614758) (lf 1597575)) (node (lf 6644080675) (lf 123154631229524) (lf 6644080675) (lf 6644080675)) (node (lf 1026932878448541828) (lf 112157300195380) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 130307766132963) (lf 7969786150348663422988) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 647179) (lf 3342703) (lf 1071965575314260038) (lf 647179)) (node (lf 837764100167843978) (lf 981879282806915096) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 130305886871749) (lf 981890277923520576) (lf 130305886871749) (lf 130305886871749)) (node (lf 1630363545428901930) (lf 828755799856988180) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 85771907383428) (lf 85770967089180) (lf 85771907383428) (lf 85771907383428)) (node (lf 106114751766673) (lf 1117012562409111576) (lf 106114751766673) (lf 106114751766673)) (node (lf 48933972254741) (lf 123151745466452) (lf 48933972254741) (lf 48933972254741)) (node (lf 1693419988264583256) (lf 7305658333195195957270) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 86322065875085) (lf 7113965579) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953575611) (lf 8265006130714777223212) (lf 12953575611) (lf 12953575611)) (node (lf 15101304989) (lf 1103496271069052996) (lf 15101304989) (lf 15101304989)) (node (lf 3244315) (lf 7674737332057157451802) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4630683653) (lf 3473749) (lf 7969876236634862157862) (lf 4630683653)) (node (lf 55528894275619) (lf 9329000534) (lf 55528894275619) (lf 55528894275619)) (node (lf 4899528773) (lf 1117012562409111604) (lf 4899528773) (lf 4899528773)) (node (lf 56631493189671) (lf 828744804740546580) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1433759) (lf 3408249) (lf 7969885260326791331908) (lf 1433759)) (node (lf 95119232770189) (lf 136347495333912) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898083468) (lf 1116998268758081600) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449747505) (lf 7305766418486741418004) (lf 7449747505) (lf 7449747505))) (node (node (lf 18143619768341) (lf 1008892084880637963) (lf 18143619768341) (lf 18143619768341)) (node (lf 1387172460461703204) (lf 1116978477548339228) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 66526426882133) (lf 1026943867054456918) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577847487) (lf 1044936278686892054) (lf 16577847487) (lf 16577847487))) (node (node (lf 1302559) (lf 1026922978950807610) (lf 1302559) (lf 1302559)) (node (lf 106115691389089) (lf 918828889097732140) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101321423) (lf 7674512144379207122956) (lf 15101321423) (lf 15101321423)) (node (lf 3162411) (lf 7305766425083811184672) (lf 3162411) (lf 3162411)))) (node (node (node (lf 106507) (lf 3162463) (lf 7674737340853250474026) (lf 106507)) (node (lf 1368103) (lf 1117015862219309152) (lf 1368103) (lf 1368103)) (node (lf 50033081294923) (lf 102260353335354) (lf 50033081294923) (lf 50033081294923)) (node (lf 131407143297191) (lf 7969687075554907602964) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14026940557) (lf 85770966892568) (lf 14026940557) (lf 14026940557)) (node (lf 3288719403) (lf 1026926274868150296) (lf 3288719403) (lf 3288719403)) (node (lf 13893198023) (lf 119852807929928) (lf 13893198023) (lf 13893198023)) (node (lf 679987) (lf 8191291198819703324692) (lf 679987) (lf 679987))) (node (node (lf 85231410240267290920763402) (lf 94563771711499) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1531963) (lf 9150503880653881835548) (lf 1531963) (lf 1531963)) (node (lf 66526963769369) (lf 1035951066711900256) (lf 66526963769369) (lf 66526963769369)) (node (lf 3514795) (lf 8560226081394077073430) (lf 3514795) (lf 3514795))) (node (node (lf 12819095707) (lf 1116998270033264704) (lf 12819095707) (lf 12819095707)) (node (lf 13356277955) (lf 8412724198492798189612) (lf 13356277955) (lf 13356277955)) (node (lf 123710025212065) (lf 6125012663782550487052) (lf 123710025212065) (lf 123710025212065)) (node (lf 3359031) (lf 8781397866791225835556) (lf 3359031) (lf 3359031)))) (node (node (node (lf 112710479126669) (lf 3457381) (lf 8560181059691454447664) (lf 112710479126669)) (node (lf 860197) (lf 85766739034136) (lf 860197) (lf 860197)) (node (lf 981897982089117834) (lf 9150620990736868098106) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8121032805) (lf 7010501419716539875348) (lf 8121032805) (lf 8121032805))) (node (node (lf 14161207443) (lf 9328820248) (lf 14161207443) (lf 14161207443)) (node (lf 16040452267) (lf 1117004865827602456) (lf 16040452267) (lf 16040452267)) (node (lf 114912791199888) (lf 125351439925320) (lf 114912791199888) (lf 114912791199888)) (node (lf 958517) (lf 7231844335302459260950) (lf 958517) (lf 958517))) (node (node (lf 8043618171440365453450) (lf 4832264203) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 846779546229620890) (lf 94562832252972) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122610379350227) (lf 1103490771363348516) (lf 122610379350227) (lf 122610379350227)) (node (lf 3260687) (lf 7010510430214329516058) (lf 3260687) (lf 3260687))) (node (node (lf 106113677910173) (lf 136347495497739) (lf 106113677910173) (lf 106113677910173)) (node (lf 55530505183301) (lf 1035933474257109044) (lf 55530505183301) (lf 55530505183301)) (node (lf 7181492323) (lf 6493992581253686394892) (lf 7181492323) (lf 7181492323)) (node (lf 3473729) (lf 909828290805055524) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 286739) (lf 3195205) (lf 8560172045895129923620) (lf 286739)) (node (lf 123708011454621) (lf 1026932871938015243) (lf 123708011454621) (lf 123708011454621)) (node (lf 55530505150469) (lf 5771952180) (lf 55530505150469) (lf 55530505150469)) (node (lf 15369789635) (lf 7969732107153134878732) (lf 15369789635) (lf 15369789635))) (node (node (lf 6346382602072256233604) (lf 3424615) (lf 8781695110963702595632) (lf 6346382602072256233604)) (node (lf 58827831894059) (lf 1026906483658555416) (lf 58827831894059) (lf 58827831894059)) (node (lf 44535388872717) (lf 981890277923422272) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121032777) (lf 8191093040436098662420) (lf 8121032777) (lf 8121032777))) (node (node (lf 29139004465171) (lf 123154362794008) (lf 29139004465171) (lf 29139004465171)) (node (lf 3288719405) (lf 7114227736) (lf 3288719405) (lf 3288719405)) (node (lf 5839167571) (lf 1008918473160163404) (lf 5839167571) (lf 5839167571)) (node (lf 8121147479) (lf 8560009908611962896406) (lf 8121147479) (lf 8121147479))) (node (node (lf 15944730714125) (lf 9328820276) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953559197) (lf 1026915279751774252) (lf 12953559197) (lf 12953559197)) (node (lf 122610245001371) (lf 1071947978631921702) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227925) (lf 8560036932408750424090) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597587) (lf 3391821) (lf 855785095410728998) (lf 1597587)) (node (lf 12013838499) (lf 9329000532) (lf 12013838499) (lf 12013838499)) (node (lf 12027664488512367419458) (lf 125351037141044) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 128108474179749) (lf 7305793435686459179020) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1187979) (lf 3482023) (lf 1044949475108126800) (lf 1187979)) (node (lf 24741897609229) (lf 102258474123288) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323589) (lf 1116998268757901376) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307430383788) (lf 7453277320681902964756) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1237015) (lf 864776894657298443) (lf 1237015) (lf 1237015)) (node (lf 105564995960976) (lf 136347495776280) (lf 105564995960976) (lf 105564995960976)) (node (lf 12544308436063486509076) (lf 1026940568519524436) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1121531563521933528) (lf 828755799991205910) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 103914654638229) (lf 102259413696523) (lf 103914654638229) (lf 103914654638229)) (node (lf 864796144299262110) (lf 918828887084433452) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 53332690034767) (lf 5682263784414951669772) (lf 53332690034767) (lf 53332690034767)) (node (lf 3473693) (lf 7231871362397781671968) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221666949) (lf 3424599) (lf 7969930279830390702118) (lf 13221666949)) (node (lf 29140078338053) (lf 1035947767908483083) (lf 29140078338053) (lf 29140078338053)) (node (lf 48933703852101) (lf 125351439925300) (lf 48933703852101) (lf 48933703852101)) (node (lf 108203214782563847118569510) (lf 7969669061156398088212) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 139277) (lf 3539321) (lf 8560226106682844512324) (lf 139277)) (node (lf 103915728511117) (lf 981886979388424216) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449747535) (lf 1026932871938015304) (lf 7449747535) (lf 7449747535)) (node (lf 202317522141232) (lf 7969876226739257507860) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 2214797333) (lf 94567060111404) (lf 2214797333) (lf 2214797333)) (node (lf 1396149972701069334) (lf 8043645193033766928412) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 66526426882121) (lf 1117019159478976598) (lf 66526426882121) (lf 66526426882121)) (node (lf 16510599358) (lf 7674728322658879438870) (lf 16510599358) (lf 16510599358))) (node (node (lf 2080595991) (lf 1116994971498381370) (lf 2080595991) (lf 2080595991)) (node (lf 106115288670369) (lf 1026915279752036396) (lf 106115288670369) (lf 106115288670369)) (node (lf 1843297) (lf 5682272791614206427148) (lf 1843297) (lf 1843297)) (node (lf 3391789) (lf 7674737335355692335136) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1269899) (lf 3342687) (lf 909828291610361904) (lf 1269899)) (node (lf 95668720124038) (lf 126450951569419) (lf 95668720124038) (lf 95668720124038)) (node (lf 99739700883462732043010058) (lf 1116994970222919738) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9076870068535266164902) (lf 828750302298767380) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1204243) (lf 9060122648) (lf 1204243) (lf 1204243)) (node (lf 4228243499) (lf 119852807815192) (lf 4228243499) (lf 4228243499)) (node (lf 16040845519) (lf 136347495612488) (lf 16040845519) (lf 16040845519)) (node (lf 2023651) (lf 5903651740395191353366) (lf 2023651) (lf 2023651))) (node (node (lf 102815008792731) (lf 1008900880973791243) (lf 102815008792731) (lf 102815008792731)) (node (lf 1414162721943142426) (lf 85769021194268) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 16644833497) (lf 1117019159479009382) (lf 16644833497) (lf 16644833497)) (node (lf 3227913) (lf 828750302701420570) (lf 3227913) (lf 3227913))) (node (node (lf 1318945) (lf 123154362794056) (lf 1318945) (lf 1318945)) (node (lf 14161600707) (lf 1116987273641803820) (lf 14161600707) (lf 14161600707)) (node (lf 123709890961569) (lf 7305604284502109274124) (lf 123709890961569) (lf 123709890961569)) (node (lf 3522871) (lf 828759099465662500) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1138821) (lf 3211591) (lf 7969930278730879074340) (lf 1138821)) (node (lf 1008911880453079196) (lf 1117004865827602443) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 97926681115943860034904068) (lf 126450682888244) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1876069) (lf 7305658327697637818380) (lf 1876069) (lf 1876069))) (node (node (lf 7527046286980775231620) (lf 3391851) (lf 936856486981271620) (lf 7527046286980775231620)) (node (lf 90068884532267570048622602) (lf 94561490010136) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1495237412451287052) (lf 105560230395968) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 136355080093924) (lf 7305658332095684329492) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 46732801155093) (lf 9329000472) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362477613) (lf 125351037157400) (lf 4362477613) (lf 4362477613)) (node (lf 6107619411) (lf 8486511192379956658252) (lf 6107619411) (lf 6107619411)) (node (lf 974935) (lf 7231862349700968775702) (lf 974935) (lf 974935))) (node (node (lf 1279039888305635340) (lf 119856096297012) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 4362592315) (lf 837764093523214380) (lf 4362592315) (lf 4362592315)) (node (lf 999920078253801626) (lf 909823889604427824) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3227927) (lf 7305676349792728727578) (lf 3227927) (lf 3227927)))) (node (node (node (lf 172037) (lf 3178833) (lf 936849888703545382) (lf 172037)) (node (lf 15235080355) (lf 123154362794070) (lf 15235080355) (lf 15235080355)) (node (lf 12027736550504854511682) (lf 119852807929908) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9003056068993060733092) (lf 8781559983183671934988) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1695889) (lf 3391859) (lf 7969876249829001691198) (lf 1695889)) (node (lf 11068262641749675245580) (lf 5637570584) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 121509793800333) (lf 8265123235300205346880) (lf 121509793800333) (lf 121509793800333)) (node (lf 61030076833839) (lf 882806691967041556) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 5838659603) (lf 85770967351324) (lf 5838659603) (lf 5838659603)) (node (lf 3959857203) (lf 9150359765465805717532) (lf 3959857203) (lf 3959857203)) (node (lf 52232641372183) (lf 123152416637012) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007277) (lf 7231916392896497319958) (lf 2007277) (lf 2007277))) (node (node (lf 103914386137229) (lf 102260219002891) (lf 103914386137229) (lf 103914386137229)) (node (lf 175926223028256) (lf 1008900880974020652) (lf 175926223028256) (lf 175926223028256)) (node (lf 105784551419033653416149022) (lf 6272559594774731063308) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211553) (lf 8560036935707285307424) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1368199) (lf 3277145) (lf 7674638261661448142890) (lf 1368199)) (node (lf 125905692565637) (lf 1117012563684425818) (lf 125905692565637) (lf 125905692565637)) (node (lf 7047028805) (lf 136347495776308) (lf 7047028805) (lf 7047028805)) (node (lf 131407277777095) (lf 6125012668180596998164) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 270353) (lf 3391869) (lf 8560199086184591867974) (lf 270353)) (node (lf 6936768500368374268044) (lf 102261695397912) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6375989319) (lf 5772050504) (lf 6375989319) (lf 6375989319)) (node (lf 958547) (lf 7674737328758622568468) (lf 958547) (lf 958547))) (node (node (lf 10330573015638421454868) (lf 864785690750451723) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1396180759831953430) (lf 85767678918684) (lf 1396180759831953430) (lf 1396180759831953430)) (node (lf 66526963769429) (lf 1008926170412744794) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195139) (lf 7674737329858134196246) (lf 3195139) (lf 3195139))) (node (node (lf 6375596055) (lf 105558753935371) (lf 6375596055) (lf 6375596055)) (node (lf 869299194036617376) (lf 1008900880974135340) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 53332287299617) (lf 6493929530858903093260) (lf 53332287299617) (lf 53332287299617)) (node (lf 3522861) (lf 6494001601647080685604) (lf 3522861) (lf 3522861)))) (node (node (node (lf 42333143965709) (lf 3473761) (lf 1044936280431722544) (lf 42333143965709)) (node (lf 1035923583015338118) (lf 136348502524010) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120410416455883) (lf 1116994970223034426) (lf 120410416455883) (lf 120410416455883)) (node (lf 66527500755045) (lf 7674566191972782178324) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1812127763) (lf 102263909990424) (lf 1812127763) (lf 1812127763)) (node (lf 7449600047) (lf 7114129432) (lf 7449600047) (lf 7449600047)) (node (lf 6510223437) (lf 119853881704520) (lf 6510223437) (lf 6510223437)) (node (lf 1859763) (lf 7674539171474529533974) (lf 1859763) (lf 1859763))) (node (node (lf 120409073885339) (lf 94565113888779) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911276715) (lf 8265123215508996046876) (lf 105015911276715) (lf 105015911276715)) (node (lf 16644833497) (lf 1103490770289606676) (lf 16644833497) (lf 16644833497)) (node (lf 3195149) (lf 7453205266386399789082) (lf 3195149) (lf 3195149))) (node (node (lf 35736342700049) (lf 125353654517832) (lf 35736342700049) (lf 35736342700049)) (node (lf 8338874188302428700867) (lf 1116994970222805044) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1013431976714764448) (lf 6125039685380314759180) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3473723) (lf 7453277329477995986980) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1138823) (lf 3408201) (lf 828755801064947750) (lf 1138823)) (node (lf 1335331) (lf 9328836692) (lf 1335331) (lf 1335331)) (node (lf 112163408068740) (lf 112155958018100) (lf 112163408068740) (lf 112163408068740)) (node (lf 13134604255219359170596) (lf 7969759128750899150860) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 647185) (lf 3539307) (lf 972886383511928902) (lf 647185)) (node (lf 6862972516324592599178) (lf 918828887084204056) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130306155323595) (lf 918839884214009920) (lf 130306155323595) (lf 130306155323595)) (node (lf 61030076604459) (lf 8191102047635353419796) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 83418980732527781374738436) (lf 774704906874748956) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 532529) (lf 1008926169741606936) (lf 532529) (lf 532529)) (node (lf 14698569875) (lf 9150621000632472748108) (lf 14698569875) (lf 14698569875)) (node (lf 2039929) (lf 6494001593950499291158) (lf 2039929) (lf 2039929))) (node (node (lf 88521223397517) (lf 126450682724363) (lf 88521223397517) (lf 88521223397517)) (node (lf 4228341807) (lf 7527136367765052981292) (lf 4228341807) (lf 4228341807)) (node (lf 14832853197) (lf 134703463465030) (lf 14832853197) (lf 14832853197)) (node (lf 3490073) (lf 8781415875692177211418) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483134469) (lf 3375445) (lf 1071957877524906022) (lf 2483134469)) (node (lf 1351717) (lf 126452897726550) (lf 1351717) (lf 1351717)) (node (lf 1035941177349128326) (lf 1008926169741606964) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61029942616135) (lf 6124994653782087483412) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1302663) (lf 3539315) (lf 7969930293024530235454) (lf 1302663)) (node (lf 97318390292645) (lf 125351036878872) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707800064226900869260) (lf 9150593972437638709312) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131407076245678) (lf 972878684514615316) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10134634630) (lf 85771235803164) (lf 10134634630) (lf 10134634630)) (node (lf 12550824099) (lf 1026906483658752028) (lf 12550824099) (lf 12550824099)) (node (lf 1777753) (lf 136347495776340) (lf 1777753) (lf 1777753)) (node (lf 1810621) (lf 891813891356016662) (lf 1810621) (lf 1810621))) (node (node (lf 8117414157133615939724) (lf 981886982677020730) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115691421873) (lf 1116987273641525292) (lf 106115691421873) (lf 106115691421873)) (node (lf 123710025195727) (lf 7231790286609372577804) (lf 123710025195727) (lf 123710025195727)) (node (lf 3408169) (lf 8560081971703559094304) (lf 3408169) (lf 3408169)))) (node (node (node (lf 598041) (lf 3473755) (lf 936849888971980842) (lf 598041)) (node (lf 125355399856260) (lf 123152416636939) (lf 125355399856260) (lf 125355399856260)) (node (lf 7047159881) (lf 9150449853951027707962) (lf 7047159881) (lf 7047159881)) (node (lf 128108608413863) (lf 7231817312605183361044) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5436088337) (lf 3506557) (lf 8781695123058330501190) (lf 5436088337)) (node (lf 8707709974640019669132) (lf 105558753935384) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027448519) (lf 126450682986568) (lf 14027448519) (lf 14027448519)) (node (lf 974899) (lf 7674755343157132083220) (lf 974899) (lf 974899))) (node (node (lf 50031738724379) (lf 94563637493771) (lf 50031738724379) (lf 50031738724379)) (node (lf 2031801) (lf 85769021095964) (lf 2031801) (lf 2031801)) (node (lf 66526426865689) (lf 9150621008329054142554) (lf 66526426865689) (lf 66526426865689)) (node (lf 3350935) (lf 7674755344256643710998) (lf 3350935) (lf 3350935))) (node (node (lf 12819112095) (lf 105560230330379) (lf 12819112095) (lf 12819112095)) (node (lf 5033730115) (lf 8486484153190006341676) (lf 5033730115) (lf 5033730115)) (node (lf 1585320401054597152) (lf 7674521151578461880332) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3473717) (lf 7453232293481722200100) (lf 3473717) (lf 3473717)))) (node (node (node (lf 81000833945388945089052676) (lf 3375461) (lf 8191237171017337569328) (lf 81000833945388945089052676)) (node (lf 860199) (lf 85765396856856) (lf 860199) (lf 860199)) (node (lf 927853687049044106) (lf 1008908578226700346) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7047274569) (lf 6272631656766815633428) (lf 7047274569) (lf 7047274569))) (node (node (lf 14161191059) (lf 112159514787864) (lf 14161191059) (lf 14161191059)) (node (lf 16040468655) (lf 1008918473160097816) (lf 16040468655) (lf 16040468655)) (node (lf 123709085556881) (lf 123152416637000) (lf 123709085556881) (lf 123709085556881)) (node (lf 991349) (lf 6493974572352735019030) (lf 991349) (lf 991349))) (node (node (lf 6862900449933387776138) (lf 102263909990452) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 855787295844221098) (lf 9150620974244193681436) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1558297154224275482) (lf 765696606900404250) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162383) (lf 6272640667264605274138) (lf 3162383) (lf 3162383))) (node (node (lf 87046200935750735069642768) (lf 7114129419) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 55530505150531) (lf 105558888153140) (lf 55530505150531) (lf 55530505150531)) (node (lf 1859683) (lf 7231844329804901122060) (lf 1859683) (lf 1859683)) (node (lf 3375425) (lf 8781442902787499622436) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204363) (lf 3244363) (lf 7674638259462424887334) (lf 1204363)) (node (lf 2886000675) (lf 125351037141003) (lf 2886000675) (lf 2886000675)) (node (lf 125358017388676) (lf 1117004865827602484) (lf 125358017388676) (lf 125358017388676)) (node (lf 128108474425509) (lf 882806691430170636) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 385055) (lf 3375473) (lf 936859785516154954) (lf 385055)) (node (lf 837765199679471754) (lf 1026915279751708696) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 112713566560397) (lf 1008911876090396736) (lf 112713566560397) (lf 112713566560397)) (node (lf 1630361895557480490) (lf 7453250299084138692628) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 10470203538) (lf 85765396856843) (lf 10470203538) (lf 10470203538)) (node (lf 864788446912544912) (lf 1035951066443415576) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12544308436063486623812) (lf 125351037157460) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1693419988130267224) (lf 7674593214670058078230) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 103914386186389) (lf 9329000500) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953575599) (lf 8412580083304722071596) (lf 12953575599) (lf 12953575599)) (node (lf 14832738461) (lf 1103500669115629636) (lf 14832738461) (lf 14832738461)) (node (lf 3277083) (lf 7305649331493499338784) (lf 3277083) (lf 3277083)))) (node (node (node (lf 10000375941) (lf 3490133) (lf 8191237165519779430438) (lf 10000375941)) (node (lf 3557138469) (lf 136347495612427) (lf 3557138469) (lf 3557138469)) (node (lf 48933703852103) (lf 1026943867054456884) (lf 48933703852103) (lf 48933703852103)) (node (lf 61029808136231) (lf 7231799298206673846292) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1695903) (lf 3424633) (lf 8560181070686570725444) (lf 1695903)) (node (lf 130303739125901) (lf 102259413696536) (lf 130303739125901) (lf 130303739125901)) (node (lf 1695823) (lf 112155823800392) (lf 1695823) (lf 1695823)) (node (lf 7047094321) (lf 8560145015501272629268) (lf 7047094321) (lf 7047094321))) (node (node (lf 1677910037) (lf 1035913683047514123) (lf 1677910037) (lf 1677910037)) (node (lf 1387172460461703188) (lf 837755297430192156) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 48934106603545) (lf 1035951066443415638) (lf 48934106603545) (lf 48934106603545)) (node (lf 16577716415) (lf 1071957876451164182) (lf 16577716415) (lf 16577716415))) (node (node (lf 2214846491) (lf 1035930175722176523) (lf 2214846491) (lf 2214846491)) (node (lf 106115691323553) (lf 9150503889449974857772) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101321375) (lf 7969660049559096819724) (lf 15101321375) (lf 15101321375)) (node (lf 3195179) (lf 7305793446681575456800) (lf 3195179) (lf 3195179)))) (node (node (node (lf 221195) (lf 3211615) (lf 7969885246033140170794) (lf 221195)) (node (lf 319523) (lf 1035953265466703883) (lf 319523) (lf 319523)) (node (lf 58829174317131) (lf 981886979388538938) (lf 58829174317131) (lf 58829174317131)) (node (lf 9076870068535266394310) (lf 8559982885914686996500) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 11879587985) (lf 85763786211339) (lf 11879587985) (lf 11879587985)) (node (lf 3288719399) (lf 1116998268757737496) (lf 3288719399) (lf 3288719399)) (node (lf 14966972619) (lf 123151745466440) (lf 14966972619) (lf 14966972619)) (node (lf 13651122103079349665842) (lf 8560226080294565445652) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 85232590831888008332066826) (lf 94567328825388) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638576050203) (lf 85767679016988) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426767385) (lf 9150621011627589025888) (lf 66526426767385) (lf 66526426767385)) (node (lf 3547567) (lf 8781623039076013375510) (lf 3547567) (lf 3547567))) (node (node (lf 14966579355) (lf 112159246352456) (lf 14966579355) (lf 14966579355)) (node (lf 13624713411) (lf 1008900881645305900) (lf 13624713411) (lf 13624713411)) (node (lf 123710025179345) (lf 6272586616372495335436) (lf 123710025179345) (lf 123710025179345)) (node (lf 3408183) (lf 828755800930730020) (lf 3408183) (lf 3408183)))) (node (node (node (lf 112711552868493) (lf 3506533) (lf 8560199074089963962416) (lf 112711552868493)) (node (lf 860209) (lf 918820090991050776) (lf 860209) (lf 860209)) (node (lf 1679437) (lf 1116994970223198266) (lf 1679437) (lf 1679437)) (node (lf 7047258185) (lf 7305649324896429572116) (lf 7047258185) (lf 7047258185))) (node (node (lf 12013756563) (lf 9060401176) (lf 12013756563) (lf 12013756563)) (node (lf 12819226791) (lf 5772050456) (lf 12819226791) (lf 12819226791)) (node (lf 1008921229322190992) (lf 1117018059967332424) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2040053) (lf 7305631311597431685142) (lf 2040053) (lf 2040053))) (node (node (lf 8043618172539877081226) (lf 112155286732811) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953559227) (lf 918828887084269612) (lf 12953559227) (lf 12953559227)) (node (lf 122610379350219) (lf 1103509463061299236) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293455) (lf 7305658335394219212826) (lf 3293455) (lf 3293455))) (node (node (lf 123705863954589) (lf 136348770959432) (lf 123705863954589) (lf 123705863954589)) (node (lf 42336097181701) (lf 105560230330420) (lf 42336097181701) (lf 42336097181701)) (node (lf 6913024035) (lf 828752500785184780) (lf 6913024035) (lf 6913024035)) (node (lf 3506497) (lf 936849888569327652) (lf 3506497) (lf 3506497)))))))
set_option maxRecDepth 524288 in
private def p37741 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6cc39b81b0a4db1a94168526b8d4a12ca89ac5e3226949a601f811aa4cf069401f8124a4cb07642f0820c886f014421b52638e6e0f22411c7f5104549863b6879991921e62133c04f004a099a92fc06703be49428cec04f23394976111925b860246ca92cc1d50185440603491008efb138c33440a58efa029292bc0e309ae030a92ac50f2211494e2839102a4a3038c26c80c2a49f46fc03c524d85ee0c9a3c4c8990f11492e1d581f4a49320343b1475780c61d5c91252479156200c40083b2a48b1e6c4075243809e195c21a524188fe13f290cc3d9243148fe023811ca47b038c91c523b901e2076465881ca47301a417880c288f301ac23c523781be08328dbc0a5236e04c291ac0db246511f6035847ca467013c17980c2a4631124279522f815e48b60608322a4571c3c881426d809e09b2914c02d00f1489e0578326a44b13041ec9223888210a2910c5eb0a011e063c080a4a43f050c098521d8156486e05e8322a4331a5c23552178ece20ca90ac0bd016e099a3bbc777014922be46888af0dbd484e1ee8416a4230ea419351ab814a46ac0fd520f85420c7a8d7c00b014a46bc3a747c390ca1f0a906c0f10277013409d520b809a03c490448099172202209bc04d026d48260ea8134902b1fd440a520781e204828dfd1bf01491de63bc80a4a3630d7c05291b102b9481601780cf030601643c28114a407031c03a805924031d9c3b8428b86be0a2a8ffc50f0b4a15da8eec04f23b947f605e91f6a3f7018414551f9861e0eca3f5c8d10fd547de0558326a3eb1c941ad51f381be0c9a8f8c8350fea1dd2218c05109ae0f7421851ef808a04828f6c2f3064d47ae45f87fa96cf2d9c55d8c2b021a2cea5b3d1eb0216043c5b351eb960e044454551e985e6099a8f3c71b23cb1cb445e88d1119d478e3eb87b9914e1ee28f0c72506ad477e02680f1026d1d763ae883ea3bb0bcc8ce485391a2214a8edc317075922fe46088be8eff1dfc052483991a220e23f4c6fd065e0cfa3b0c3ad0ec21fa28ecc2070799475e197833c8f0b1e144658764a3ab142488151d389b6030a8e6c6fd239904ce02681e10265473619791cc8f7f0a3405291af0f7d1ef646487bca3a3078409c51cf8f621d9e45c87668273013409c51cd867a46141b151cb91b61fa23b7c8cb0edd440e36f872d220622b28e4c61723471b7c8d18876a38f232c3df51c5840e0f428e1c1bf030a47060528077237f1ddc464876c8eaf205405287570f011dee3bd80a4902322e440851bd87b214bc21751bb80d646e626a80c28f1f22e43c751b78f1e22e43bd478b91921e2a8d0c0a523421d8a8dac2ff2367013c133479f91321e7a3cdc8cb0f352036464880ca3631e6c8d7c8cb0ef146b63d681f6a35746843d6417b80ce05ea8d4c0f10265469e3d791a591961e128d1c8db1159096e034825aa27b01ac89e488f91a2223a12dc2fb0535094e129801304b505fe03380f902fd46864648776a33f013c17f919d8446099a452c6c30eb71d6c452519b80a20f742195199802a00a412848cd919a1cb23f3c06702fd1d7e3af87e6a30b46143f45197845a08bc3795163870e167c8b1475d8eba23128cac07d097906360ab818c8fa723443e951938df6141c29051918e16109429847d58e5a17543ea88cea31f08a401547618ec21fda8c6c225008209528c5c1f1075d46263fb87dd91b61f728c3c317222d1f56468886a8eb31f541d787590ff5461646d87d0a3070cfc8a0c72d22821f5238ec6f70e394606095834aa2ff0cb41318348916322c436f517d8f4a20ee460883aa2f71c443a247978eba1e5a8bcc85910e61fc28bbc83710a3236c4285175840e17d28b9c6df10aa23044585171906e210e46d8842a2df0de41bd8337053145b63d2916b91821f528b4c025004e18328b3c59f00fa08140db516584660bf414c5163840601f40db51618e1e15140958532a2bf0e1c39c431985f60a5a0f7c31903de0eca281c2f9053113e627c80af0a05457637d853b0a0e147a8adc011004e105a8acc37906fa01a411282fb0531455e1ce8378a2ab03d408d512387ca448a8a9c06b09ba0f9423e515187020df28a7c0ab015e17128a6c3850e71452e02884308f2322643c851498c96194c379413b83c604ea8a3c0b5017600aa8a2c6f90c36450e396887b228323044694229844e08a4379513f80a21374218513d89be11f22b7c7250add44ee27380c2a27303dc28c51378b3612e289ac4d9226707642e25131804e048a42ec8c910b908562cd84bc841f0854055820ea25f1a9439c512d8dfe1c44395512b8bc644a626c8500a24f037c1e38326a24b13cc40688c9105d448e03584dd08e944862f48738a23f176c39c511d83b208342ee8738a23701ac1ef849309aa11d288cc4d70861445e39683ad119e23443fc51158e12157438e51138d4a1b8c888c59f221f0e2439c510d8dc60e1c885c59f0e71442623091078aea441639688512207236c466510185fa0a6a87fc4610d3943f637b871b0c2e43ee45e887991a221e287cc2ad21ef1cb43e588a711a943d637186a521e7166c39c50f188c215ea877c10102f143b637b87090e3943ae18a86caa1d30ccc1c7836084df08ac17c826ea1cf1694872c50f0ae9438e18a82aca1c3098c14047198dee1c6286fc4ed09e2344a86ec42508b1) (ReplayFast.packedGroup 6 0x4d96031806126914d66031805d112a224c416935926c71a8452f86f9116d4d8627386b6a6bf22fc448535d94721c4453585430dee1c0c9add1e50e394d66504935789de12329aac73f06f14d4602f805d26a14d4e02f805d070624fc9a8c1ed031d4d368ff934d10a94d3e3f6934d917e1c729a5c05f00c20d9a9a4c5fb0d3d4d1e284857aa68b019406c80c2a687004412853418b3e458c1c380c300ca06da99fc7350e6e12ca456c643111222b299ec0430111085623c847d07be085299dc04504ad4ce63b7880ea66f062403a53358e02095a999c0cb090a00e403c53318196121401c88d6a65f16740dd532d806610f4214932ba492016283ace2f20f611348384e2f887a110c83a4e299c5e18fc714532985ee4c9e26d86b6a64b03e40d9532383b603e40bb53218d4a12ea877c58521dd4c7e17a8322a59b01d496681f6a63b03cc0e9819502ed4c6e0668039090e01e298cc17702f604042c5531786464c5606084fca62700fc090531181c60c8a7acc5710b89196e32c865b0de53b6676c813f02963d6276cce43028a3b62987c2f506490fa61f483e70de546c603082e723614c362f584f8a6170bd41dd92fca6130f8420b5305835a4c14983c3c50e714c160d59121064e0ca4060808509fd4c0e26b8436a5070b24941530185ea037c1df831ea5ff171c28052fd81c60c9a96fc0df25bd4bee2628776a5f3189c34a52f787821ce297ac02d0892121c979c05925e3480403b5189a3120eb2977c2f7063d4bb617b8322a4b3013492c52eb817a082a974c0e309f94b9e1df92e585ea47ca971c2e90ef54b8606084faa5bf0efc19352dd83ca0e9a96dc5eb0add236e16388daa5b30eec17a8326a5af0bd40f29250a277079489d52d587aa109a969c049082d49ee0f0804d24f54b4609a802722954b3e0fb8077259b1dbc3d752cb87c2106a964c4e3086d44ee181913aa58f138c21a52c58f0e1dc2961d21709e54b068e781f6a57f0f7495ec4e322954aee0128120a4531d9c3c3878f2452016295cc32f06c14ade2438076a56b02b405583a6a567106c3509136a5630cf43e987f907594abe2e781f6a55b193c21b52ab82621e443a948db81b2236a954c6270e4a1a52953c2cd05961ce2952c33306c64a8e8e588cca5430f748a5529fa39a04528d6c77723594a762ef8500a537147408b52998302048a943d287074d4a5e3c48752a52b0f7421b529380360942948c35d074d4a3e1ae815ca51b08a412c528b8eaa1f42944c81508514a1e1818742a50b0f542145283895a022a169c8010e590b3e1698735059d4a0641784f2a4ff06ac043526f90a215d292bc62704a5493e06e84a9011548c63e1828ca453045c29d8130a447038410643e38e5a20041d743e187c60f84379521f80820b34258808aa433072c3bb520591a6480e43885d0a38720b446951bd8e4a1a4a46dc50124de13f246cc0152261235e02e924e91ab03248e1475789921d5a145c061051523460699230919f018c90c48cb899646f2464c0eb2409230602e92029173014492b48b18382487a453c4c32445227602e92289137011412846198df218620aec05f02b901e602e8078851b0184146415f80be057a0b1c05f02c501d602e807488d3018c234416180be0582233c06308cd01de02e8076913313bc24443418dfa0d0219fc6fd067d0d0e37e83428a471bec29145278df6149a292c6fb0a49148637d8520867b1bf419e446b80c611aa38dc6f70e351c7e37b871e8a3f1bec28f428f80c20a3a30dc6f90c35185637c86148c2f1be430b4887918222c243dc8c1110d211e46088468fc323043f04873918221ea426c8d1119d209e46888268f8f23443e3475191721d4240dc8b910991e1e45c87868eef23243bb474d91921d32401c8c91035200640188008fe7200c3f947db90061f6a3e7c8030f9d1eee40187ba8f57200c3d5487190e621c242cc87310b121264398848907f21cc41f482d90e620b23d4c8730f51224e45388929113229c444482b914e20aa40cc8a7103121f6453887c8eab236c3aa488d91b62232441c8db11051fd63fa889c90cf1fd443348358fea20d2405c7f510152196432889a90c72264431484f9132213a3d9c8990f651d3e465874e900f232c403472d91b21cb2469c8d70e59233e467872c916f235439648b591a61cb236fc8b70dbd22ce45a86de915b22cc36f4755915a1b7a005c75500151d4e3a9800a8ea31d44005474f8e9e002a3a6c74d001549f6022811aa4eb06fc93a524389ae490a8f4c04f23d1475e37e91d6a2cb01a48b2450380d2140a18cc069063145560229154a233014488c512b81c244aa23ac06b08e9023e032808e81170194045462d8e0218b223bc06b08ed11ee035847a84d7013c1354269809e09a214fc069053d0a5e0348296853301a414c429b80d20a6a14ec06905391c9e37f872681130194044408780ca021a046c065011904d602681348c571c0431546338e0218ca317c7010c5d18c638086308e531bfc394472b8dfe1caa877c06721dd05e6033817882ef019c0bb417d80ce05f2219c051086510d60288434a27f0f9489f426f809e09ba93dc30323a549e63508738a4ef05340fb51a9809a46a293ac05f01d6060c0ae5273895213f2938c7d70f97229c3e5526f895a4482904c1d5027106ce02692088363)) (q (ReplayFast.packedGroup 6 0x38c477381891b8d50d6058801f026950ce32486f2a86301940338f631c9e06246ee542f916e1d6c360542d80d2019c1b38d77254550ae14283670d36224c3f748a5914a22daa14c8b710fa1852728c06500d2019c6ef8f6503123942a13c8930d35508605980a7064d5046007802104ad3da652f869a9beb22dc3ad86c69bc701940338df51bc539a638494209beb504473481871be9378e6f18f68a84b0b141914e558fb63952a11c06500ce3d9c6f081891ca550861a5871d0ebe231aa0fc32f2305507600f800f024548060168059240222723aec75d0a41506e18286c6a83302cc0538322a82f1d6c45b534ba69622d2a0ad3850a3d504e39b83d0a6e71bdc9b94e55918e1c6a6f1ce550312378aa08c183030a36d26fdc1871bf5503e021808aa81b1b4c36c8530a8170a1446691cb06c108ce11882330de5502603082dd0efd501e1118268a80b4e341c48088a80702ac27f446b89920f64217923b08d5500607184fea7ff08643a653fd899a0f6431f842ea7f703bc8db53f980c6132c3bb53f784fe40d27e1c2eb03a21dea7e0cfc10b92173c7e14fc1a19217347e053f581b60ae404553f383ba0dcc0bb53f181be4fbe0eb80c2a7db037c9f5c1d901854fa675a84491d5d4f9e2728434a7cb0bc419153e389ae13f29f0c225052d4f7e0eb82f5077e0e9a9eec5090aed4f6e2fd8618a7b3012496553d7a782030c033837ca657120c2408db69ebf47948764f2b862a445a771c6c31db31d6c4614ea1a656109a725ced91c9604fc0a58f5f0d2e3caa725cea1028a38e434b8e4a9d433a8434b8ee2a7ab36fc0a28da4869f0d443954347868e1b5c1a753d3805a120c03b53d18ae6119a9e7c45308923d229e6c65d04d14f2e3cf877300ed4f260e380ef02b94f1e17a83a6a78b142488453c390e2234a94dc03d25354f0603482fb01851e16226851d00b21e1408b53bf8bba06b410853bd81fe1f9a9ddc0492773189c12b53b785ba086c151828ca76b134431b8428a767076c07c8134a76307741b982fb074d4ebe1b98318a75b0b24194c0db01150c8619480ad06414eae1e581a90e714ea616882d5035a4a9a9d3c59f010a06ea9d2c6890d0231229d0d3a107a14e8e33c86c2a7434b5c2fa539f8bf2185a9cec5070a7214829cdc88310ed47262fc91c8a73303cc0bb411f824a004408f53978df622da9cac7ab0321122e1fe848aa72721cc448536d86821b6c30c448b89da4d949b6848a883f1bf445b4415882a005420f5391916e4e3e3ad86caa71b0374045538b8086127c1ef8416a7131c9c373862ca70f0cb43ed833ca70b20fc46953839056123a9c0c83910f2185436c851ea6ff165c042816f03714df6466888d0d394dde45b88930d3d4dd63f6916b0fd14dc610383caa6df16649ae536d911a20929b1c86b0ba14d760b7858ca6b318240155353907e231438e534f80be018c9a3850910aa4d2e41d852094cf201c4184a55917a1c72523c3170d9528e6369861494471824303802a94131ba42c546f5a6ea1bd24f9c3810e7127568f583ae937f08140ff80c2932f0c5415846f58dea29544cb806300ba01844ea8a470b7226fc5048a230b161ba43a186a914ce1a7444a882d091a13b44f94a2394461bd452a85b9147129ae08881909473018c0308a6726961aa4270869d0d6e224418188bf0e8e1c0c3888a3914d614f438e534b8df61d0c3818711147229ac6bdc53d26b526fe51186f514aa16e46bd858d26961d0c37087030e2228e4535853d269e26fa9a5c6f514aa16e46bd858b14ce11bc2c6806300c21aa435b869d0606225c3a387f30dc21c444df8a6a9af71bd452a85b90dd21d1c3a183031af611bc35b4d7b8dea29542dc86e90e8e1d0c18186a90a0a288c031806114ce1adc34e84db1122224c2f6883b0a6e147c1f89363096526fe37b86f514aa16e453389bf14bf224c45b49bf80c6018434e869f26ca1aa436d8a5f0e921a8439c934b06d626fa4eac05f00c64dc24cbc05f00c616549b88a46927f0e341d747a7a3961e8a37ad3590b8e017c9ae936f148e4ddc4ea936d137e1e9c39c86f50dfe288c535854f12da4d4449f816f0ad635ea4b6c7ab0e591e9e02e806126a60e043d3896d132e1f2c11f82b2a6db4db402f806126f94dde02f806126ee26fc4cb937b8dfa4dea9bec99726f7233419791cb06cd4dde9ac935d06fe1ce437a86ff0e02288c5358a5f1472153c383867d26e7479438c536fa6ba4d649b7893f00be018c9b987390dea23345118851268d4dce02f806326e64dd42bd537380be018436786dd119a1cb48e587ab06ce4d444df837f13a94dbe9ae935900be018c9b79371a68e288a9b7c05f00c2216c42887f3119a1b4437a83670e720e0c4df535da6ba4dcc49f535da6ba275402f806326a21e9c3d187ab105621449b88a470af61b3c396535da6ba017c031936f137e0e743a385a326ee291c2cb85810afe28246bc9379a3864da29bbc05f00c615e49bac85926da234a9b9c05f00c616642cf8a23148e28249a393691056215a9b7d35d00be018c030936f06ca0d9c1c686d10e8e22dc46685a3105621442bc8a4726e34da42cb8a08a6df1fcc396936d8df6288a9b5c32f06cd4d9e1128298a6b34d649b3936914121a84533936514bd4da6031805d26ad4d9e03180611056299c34f86cd116d) (q (ReplayFast.packedGroup 6 0x249680b902d0d2e40da3dcc0b3004246cc3dc8a6d14e6098c35590368f731c2438d88bd11861f4c3dc91d721c2266247ec8ef121602d4059806b00d223f482c90a10d6e29a434b90aa91fb23bc48580b3004246cc47e491b90e6228a47ec263206923be485866b11de23f43948689121f19e453648fd8d1223bc33c871114d923be38a8689121619ac394811d0e560e14032806906661a0453286a305ae269411b86fd11c11b163898728823b1cac1c2890b00d601940348977023a0b3c16b83050d4a1a8c4d689c3137a1a042fd82450c2e3ff46ff8fdf10f2120c34b88a10d890476472890b11de26f405a80a7004604744dc89b311ee1a344d48501229627042788425212923de388872891df003c010860f04ad238645a916b06791cae39588e111cb38e44e348e18e56242ca16811d0e221ca447089c1129a02d405980a700d601a4191831104c6407480a89c30d6e1a5c81248e19372253405a80b3014e003c010868d13520c8c28089bd04aa0c4412084f11fe10476a1a806b00ca007c0078067130224944d988e1136204744778507021a04aca1e8e311c8628cc2d185730bce163c4db48e1921644b2395c90b286a29744c088fd0e56257c896891b00d6019400f800f00ce04744ac88e50a0e0434095943d1c62390c51985a30ae6179c2c789628e57242c4c094350e5624dc4a0828500d223840958f268e57242c4c094350e56055c896806700ca3784039801f001e01a408e94230bce17ac4828a0d140623dc142812b1dd1241603580650046003c95984b48e57242c4c0943514361cac142806b00ce292c51e85950b1e164451385a30a0a50f4487472b803e003c48287110e56179c08e899494370e34a1689810e22371c39585e10e8d241619983610fda20ec50e8a2d14362414527c10d288523f652e898111fa242c4b989451c26166c7288a1d149d39464b98981128a0ccc0ab8e5114e5384e50880731c260a145394e1380ca01a47094a5d91fa511c4b9890b14e6297405a80a70a0201a482b84f113fd515638685fd2205514e381838d0e89415e1429056a8a3090430d544f820a1482a26c5f90df2440aa25c06b00ce16642c75449a892375c2408dd0a893120c2428f46a88f242ca20c7110ad21caaa16c0b314b300848d94a0589de4812495c33b0de524869e185d291fb24ac47e890b140a248452c82850666019400f800f00d250b47098187023a3a7252cca270e121bdc42688bd0e3a155c4874a438d521d22502c98100d601a4a20859f0b3228145218a59050a118482a5445907e147aa20c3872863019400f800f00ce507609081b891fb171c47e94118a9e1bdc7af53a98b3e12e2495d4351255394e7338e53030a36ca4a5c595143924ae4a588e50666007c007806900ce2564090810f067e1f443ee892b12bd378e19f87db118e1c726e3d41d132a378c1af8dc6a72b019403482d5059e1a8ca0851158cfa1c2487e504f90fa1f5a7f4c32d067d26061c3806500ce26027f0ce61030a36aa7b9d3950e59371e03280671b8e378a732d14123ad24864908709047e475c3ed88c7131d3946142942c9217242c1ab4e398e1226426f8c5fb0c2d287603580670b72163a4cac0691ca226540c281871cc92656728806500d236bc0c18df093231bdc8f2898f8d121c6a4c0c59d040e06da47ec6f711fa28748f29114921750d4059806b00ca003c03480210dfe46cc48583871eea0f1c1de82071c7225dc7f0825112963dcc1208995133e0a144c887390b3e16644c0898f08c23854154904c9323264405a80a700d21a844c084ff09de0c448274f7380d23dca7f0c3c7070e01a47f093a89c730e1c7ba83bd040e0f1c71c4fe1801e0084a1886a304ad3f4e23086989ee73dcc7f0835f1fa609d47f44fe19fc23c2c1a28fcc9cfb1a0430b4e3980ca007c00780690042019c09081b90e66166416a82511c72286c4828963021e08fc71a8e75068a39f271cc32d1c7223bc4d889b9287f043c19f9437131538e61968e390fd20cf4a1f810f047e2392a1fc23f12b138e637e9140942f11842ba498b8aa2261e284852092570ccc495490b921624ce499898711d2044447e4987821a042c4c3493391c2248408789329217242c00f800f023650d4034806711fa26c44c38333067e1f443ee8a1712571c3c0958e390695242e48588e100ae24aa485c90b11de015c4d4490b803e003c08d80b3004246cca1a890b131528ce7188da5030a38ca4c5ca33066601a4033898b067e1f44a1f8e3902560d1451681571c9d38e671c835f1c61262e033898f1316055c0958e30a87f0ccc3ee91cb06c6055c51691818e1e4602519c33300ce23a4482833f02ae1f447188e4f23960d141b1490b816600848d9806b00ce50fc2c785910b4614142dc8333003e003c08d80b1014e08344859441067e1f6441f939d0a421544480490b921650f4519543f8666007c007811b0162029c2ca820d287e242c4c8833f0fb220fc51994438a0e14fc290543f866602cc01091b328820cfc3ec883f273a50fc480544191d250fe2a881eb1ce2398c39282771ce550f6387812b0a7e043429991710a4150ee230869ea8730cfca1bc7db10813dd6032801f001e019c09081b09ee7019403480671bb63dcc1528f74a8630e1c032806900ce0b3c16b83c70e6606da6e3d431068a) (ReplayFast.packedGroup 6 0x64006811a93a3274418a895aa96b007400687010835525e25384fca16702ec054849709f942c68178445214f429c96290b29dcb014402784411dc93a0ea378e82a0ef42c49859076a92b13f43508694a16709cc7ff4ee5a056115484d92c525653b8636b833e9da70d148594e93a97209cc7494ec980a2013c8218e9788a64102749d00b08a64022743ce8708a6115486a4e87a1a2115c8694e839d0601447438ecf08aa3b54a4b8e7f809e3a3c96282731cfd3a1e0288e831da6013472091710bbe3b440a288ff0a7623e2741c0bb0152110422284431d063b8476f929d1dc93a0e7419171087a1104a5a4e83887a110c220804f1d0e3a5c7498e831d893a5e2ef8ec7009e4b14a4a4e87809e3a5c76492c504e63a1aa64c0bb015213f2a63c1851ed95316302862ca9870064006859f0245530605c80a90d2a1a8c19154bf80be2352a5ed047218652e4a5dc273201d52e6313933a8ccf140476f46638cce1b9c33154b7816e02a410954b59d8a013c7498e83a58a09cc7414d6d803a0034380841b1ad942a685484570886426a854d097088a42a2a59d095296310f4847542da84650b2a57c019001a067c09152c58c4e49827b6c05d005a01dc3b682610eed37e60c492c49bcf379c7b681871bf1379e0c481831bcd52b6163831ea9571a9404284bca95324342b354a787b2119a9fdc1c727f5529605b801902f2361c3f354a3917a52863e9833ca93f09148eb549d8492186a962c077258a045a3acc7590fd151a61c19468a93700cc02c840d100e1d92a4cc5072321525e028844108923b02a47c04d1ccd5206220844921154ce699c8076a8f71a8c8a6547788824262486c5691219518e12b8a538d461ce2486d471291e3f2c486804f009a23cca3b8a5328c63c82a3bd4911f96013c006801b225a095ca40947b28ee3f62a40c27304ea52041e38ff2a92b3a541398e84a927043c293549186a244b2a47c90d00ae241e2788906a91b141c28f548b865a4ac2a42c7f9280f0c5c1d94a538d1a501c2788a529e1314b4784532d87aa4cb280fc051009e3fc67ea8279203524362b48711121a1c9c7f89484945f407c4f3853b145d407e29c854d13c93fc67f880b901520144027917120820c9c221901f29130c5c4e4528ba5160cf27f8d48929161a347f8548b94a6150451b5489a80e3fc6006801b04ae02e4054832704e609d48b88ff0a80f1a34a0354858ad22434a425487a73e480e827833c9153480c4545475a8ea3f62a42c0bb017202a402783270a02520e823827521015206026947f9e26050c7d0547d84ea052c73c547b809e0134a3ccf2102863eb2486c569009e24347e59171208d51de1e3947584f24082a20c04f009a05140a58e36921b24347e5cfcb288228bc2ad89e4a88315142a489e69f97241c479854111fd28861318a20921b51042b49171009a3d6c006801b0e2209d413987272102403c1e382571f961a340a1890ca8e709d479954718e221c9a841d2fd2105294e1318a529df3051447f4a3784c628da733ce670286051c71e4e679cce04fc77c546f80320034090546d84260e1c106546b801a006c35086a504b14e9e1c493a6a8d316640b781b4a8cf1f4c19f486990d24582a32c143028e39129ccd3990835518e09589e4921b098c48654618b3e105aa2fc051009e111413b9040a8bb02e405483269f4709dc13f8fa2a8b70e74497c37f0799247648e892ea8b3166439c54579d5a09dc7455447a86e1fa2a1ac90d11e6109447f542d809e406413c8fd0a84709d41398fe6a80f098c4f8539980a2013c9b6c6050cc94ace02882731ff54986006801b04ad47664b1936290d3210c4345171817602a4280510b8a0e442c8b89160a217043c9ce5059a2f61c441dd8728a0af1da44098441084e001402c50258dda1bc411a501d87020de2718c0cd0396061c2b992b724c238c280ac59903753ff61ea843b084d3f7e8a384369e4f139421b4ee98cae501a732cfb704ea3eba728c0bf015e084a721c49f1c6b0f7c23a4e3181d6061c0af4e1385c6032c3bd4dff8b0a1f9a6e3d1972365361e1c1910a96c715cc0b14a6987da1bca52ec5872245292e023841c947b03f409a4a33833a4e62516c20909ee17c2513c389036e4cbc07987e6943b13841f68476943726fc4cc4a0d916e224c34c4a039126215a4fcc15106c5270e4e189f9150e043c5b149f98216044458149c3956e2cdc0868c26925f237447c811111cd24764e1891d021e24ba4e1c10d0216260a4e0ce7f1d0a14b471a49bd809e09a401080c293730dfc39c49b78e2a1d0a4d9c7050e31148e20089b30a461b6436e8619209e0cfa4d9c83d108221f43ed936c936310044d4c5fb0c2926662ce85f0932b1cd48ec497783ae4f024b1c54d0cfe10049c0495f916e20ac2484959a38622624a6c6ab0bfa1a6247ec3890d4a021416a47b98086023a08ec72b023a0e1403280690f7223f435182d7133224de11b88ef8dfa39923dcc11d0666242c39588ef0f721bfc059802123660e1405a80650046007c034870d04c623f435186b7126e0b5c19d87290c4e187c21b86f30a0a253435585fd1b0e22b24a6c9f9128340a421e902a91fb242c3dc88fd126f1c443dc48fd8d221ca23dcc8ef016604743958385121602d4032806911fa1a3c35186b705aa0b5c18282370f71)))) (q (q (ReplayFast.packedGroup 6 0x422e2b781c1009a01440e28f531ae6048c0a3810522e2447c2ed905311aa06ec46e456f817602a42b78500a03f03a412f87509c431cdc3988051252638847f64f0f817202a4a564d7da9a6014480f456f8246051c08280a9001a42cc3d8856f1e1e35f4a0288dd017202a4028800d00364e9c1918251259d35f67878147019e00bc028804f009a35f478e8d8501d248a451790429afb3c3c0a38105017602a413a82731afa28bc46e84fd017202a402893a709520c8c83a4a2f8bca28ba6bec051001a006c99a8d7c8adf048c0a381050ade4cbc82988dc8adf048c067802f0f5e1dbc05d80a9211615bc9208076a59f534c80fd0d9203d4a4e00692929c4302e405492f7063d15be39b87310e6a014405c804f1c42383c13a856f1c35422e05c80b7015201440278019030206246f38e0f02ee09d41bf8381211542ce2e38123028e033c82981f6a1170c7c70d505382463c3e0c0891c9d7f062406480769d5b081c1ad4ea5a26e105a749c035030e045a741c7870f3938c601e8e309cff06249674df9801a006c95382509adf00d40648df8945f1ce446ac0bb015212b427e456fa5ee4bf2091c051009e15bc091946f1d1d048e2b78a2f00a2048c46a8e7f0bca35bc7588d970e7252e4006801b071209449594d6f8bca02e4028946f1d2635bc97b8e829d274bf4741c2751d4939fe8b888d591aa11242b7805128de3b3a091ce7f11aa00cc224856f024628bc74180bb017202a4028804d003652cc79b90b31c82073c27e90931f7211fc35284ad0996033c14c8e2120a60b9446b82a50646419273fc8d5089e15bc73f80b90152014413a827320fa50948064e7f945e2354224856f00a21c94a6094e9017602a4a4a4e5f855201e2720c5eb22e123562b78123145e014446a90bb08aa014484591e1217d235605d80a90a020144091856f009e40e413b88d49c7f181431548d5824615bc028804d1e8628bc2f58fbf028613a48458537217e116439288191222230c38f456f80ae15ba333c2df11a915be7418a2f024610f422084450ade199c475c52f11fd199e29b80bb0152013c0268019001a3cd46b88f471c7e3c6c7a687251222140438f859b117a1f4c08d88e70fd223ac1c1873904e651ac787456f888210f40918e83017602a4026805711fe14bc27e8f4682470074006841700320034090847f1d0639042678123296a28bc2d180b9016e02a40278e7f0ade166c33381cf295e111476f8e99225e124c25485eb1b8639cc39c8e9304ea0d1472f8ead1d7e0dac97b8325274e4c62a57ca2f024652bc2b754bd84ea36c2a57d4b50b361c9485886950c4e523ea47804f1ceb09d413c8e74a91f013c86ace8b04e639e2858d4c11d99199e2cd94b501720134722912f0e72199ca658e3a8ccf013402782751c6d15be73f8e41024628bc222856f0ccd3b3697b945c8ccf02ec05486669cff1104720c0511c8251bc767805108aa3b540288e7e9c8328bc741917128de179402894b5225e1ce42f5801d001a39b472084169d7b02dc00c87e7070605e2720c051009a39040a180cf039e013c74785c70b4602dc23f849309523b346dc84cb005a3a4c72c8ebd263206049674ebd80a20134720804f1d1e0dac1a28ebc9d27033ca634123a96a28bc74180bb01520144026801d001a048c749912f082e11fc24984a921623ac479b90931c42073c26590d50a01520e3ed8342a1ab0144063804f205617ac7dc8739295e531c7cc50b1a8de3a4c5178e83017602a40268e3d0a5e14042f5948f11fd3b9675884411d693a4e0278e932162110474945b38f26219c2d94e9380a23b9484a412380a2048ca378eb08247007400684170b3e129400c844102463ad26b6c443089a422a517cd6d003a00640068a2f0b36167420b8e93024643527e5c7070e393a4e00c800d02460144221844d1d8128be5178d6d017602a427d84a51d263f2c86ac0511da210f47634e939ada28bc05d80a9298613ea517cd6d1d06014400d90d5290652f47648e87145e43442248e93217928be028804d145e114c7a7852b142552f6a4194bd145e14a450954bda9be013c00d843d088252f2a41c019001a167408d4d6d9ada534402894831d92539422994e984ea41e2a72c0511d9209d483d54d19d0653ac6b69171087a110ca7494d104ea3aaaa68c5a329a2539471754e98b46013c74a94e9207953ae74191710b46014402794eb20863a3c22694d129ca40e2a75ce831ada45c42d1805104ea3a9483a94e9a9a2539282fc2a520bd539e13a906aa9cb52d48978738a9a353442f74ef98e720f0c2f74d6da8de435405c80a91df210f42218d6d1d8e4bf4897914d06453be67418051009a390477c8ed0a9c714ac47f50d580a2435476884531d9d435622184411db53be62958ef8a147435422184412145435684b8453212936866d090bd08ae42fa6d0c44d089e43526cdcda1089a366aa70c43d088a110c86554df8886110422290daa9bb367c05d80b90152424497e83c109f938be13a8e2ea9b73ccc13a8f20a9b30d0ca6bd04f0c35367ea5a8d9ea907110c220804f2905525e1399008a25f02ec054949687830f048978322a9ab09d481c49cd862a2732a69c30504ea407a86cc2731fd9420e84190d8a9a3006400681a70235533e00e800d0b36105aa66c38102ed532e1e092fca973) (q (ReplayFast.packedGroup 6 0x13447f82611e363d346be82751e5d0986026804f04c237646e58d7d04ea373a47fc147019e00bc2e38e7f08fe5322475c36d0ade2374026804f088211147ae8f1f258a09cc78848dd809a10f42208f468adf27442b7805506da10f422084451bd623fc863872511ba013c81d827511d641cc86294c10bb2374a4e8d4a90add23fe2b78e410ade52a4091813f06da111421e8deb0ade03a402a80b9009e171c2ef85e51ae6033c475903f04ea274447f48eb824604fc475836c9ae7013c7d38fc51afa35ca701c197011137ae2b7805523c237aa6fcc5090a3d37ae091813f0ade01541b6801d001a37ac3919399286937ae2b6856e9ba74bdc1ad4d9f8eda0f649ff4d9d862e07ea6cdd3c30bad365e2c381789b1b14046c2c5e50e7135f605d80b901521c9497e94c10a021a5419185e50e0245326b9c2751f6123fe0e080e911fe1e3c3d881f703f606241d492fd1c3127462e381c1019e02e4054800d04c223fc3c787b103ee07ec13981810752021c1938d8d254e3faa47fc8d5068a41da46ed4b51b39176e28c86f28adf27441b68441088610f42ed90c3299e01542fa88dd0ade420246ec04f04ea411a2edc9d1024604fc1b688eb1ae6176c21e8443009e35f41b689d1024604fc47f88eb1ae6110c21e8d9f0172013c130912f223e361446e8fad25fa09d47da48dd827e23742dc8ebc91bb04140d888dd1b2b06240c18dea9b0b0e1c48e4d7386da110c21e8d9f00aa432489794cf1df235ca47fc9d106da110c21e8d9f024604fc02a85e90bc636148978ef911fe14bc6b94d8593a217a41b6843d0886013c6bed03d29ba38ba6b9c36d0882110c05c804f209209d484149d1817602a4280836d0882110c21e90c3009e411ca6f92c52975098605d80a924e5015602a8260939b007400684af082d09861b684450882014402782612966429c817426186da10f422180bb017202a4027826121223654814827304ea3fe4831832325fa0b1428085e5229909861308965258a50b24b2d12f296a02ec05c80a925fa13f419184a5229909861b68445017602a413090a112ab124c27e426186da1114091804f206a013479e8051215200bc03184c907b239047dd81c1203e09843bd48d5839e14bc098436d817602a4028836d11aa25544b29481139925964aa805111aa0db405d80a912ca426c22a89cda44242524b2c05111aa013c815800d003609cc9dc8ffa92ab048c026805111aa3cdc09f836d2146425c8b885e329c6426246ac36d00a215bc46a895512ca41ec22b907d00a2013c80d8273258a3fb24b2c95511aa0db4028804f12ca35cc22b896984ea41124b2c56f12c9255646a836d0ade39044aa8965a58a35f24aac56f00a2013c4aa904504ea41f24aac45528bd23561b6805111aa3684720893a91ab0144091836d11aa478448348d58ade014405d80b90152006c720907522e2259446a84fd0d421a9414c8d8513a227344b48955080214ec85e49cd80a2273429d905f1c593616103891c92cb45c42f185e900a236147208ef912c9361696d8d9a9ae701440278d8492cb15bc028804f12ca41d46b98d8584ea410a6b9c051009e1134a6a49658bd652da49dc93b0892113c869493ba176115485f491785824a4a483c90708a6113485d4907a17a1124868456f878e51720d5c1ab0e710db6028836d1f7215bc7d98051009a3bfc0278fa904e60d1413b8f9f1f7a3f24962930b1f7e11247e3456f86da013c02882751f510db62b7836d00a2013c48b8051009e112422a8d7d120e09d481c92c52089241e0289071258a41f21b6c36d0246014408280a9009e24ec4b28d731b2e40ac48394810b3a4cbc959921f0e7135ce6b983bb06a135ce4b2844908aa15bc49d8d8508a6374c6b94d8580a2013c00e800d1d92361481c8df9208935ce028804d003a00346b98f431ea23d546fcc72528c242c26e9c051068a09cc85690b5258a400a4b2c56f00a2013c026909520823d3ca2e83bb1da524ee8298123028e237248bd4e920810db62b7812300a202a400687350e621cdc1b685f1122e25940c081831ba6112449d8de7010e0b2c7cc8ecd1af9374e0288e2b1dda3e724b2c123028e23741c38389017202a46e9493b8e6a014400e800d1d7a3bb42c38ea51c4d245e2b7873706da17c439a8123028e041405b801d00320034036818911ba0e0c0d887e70b0e44dc7a98449082e06240678051009e013481c8f432172070424184c11ed90db62b78123028e00bc1b6806d0312259479484f1009e0144820891704ea4a4c160907886db15bc483836d024604140288df90362379c71584f1127537e639b87310e6a37e46be92f71e1d245e028804f292e41021b6c051009e3bb41b68e0f122e09d470d4917809e014470787370e621cd405c80a925ee0c7c13982c11c05241e2b78123028e0144483909486db048c0c48eed12ca1cd40a3802f016e014400c8f2909e23d4c0bb838106da245c710905c9ea7013c0289041017202a41c4838704ea0c7c83c4f298382033c05c80a9259a24ec15083871ba70c7c9498d7c92cb048c028804d1e6e3d3c6e984f112c93bb605b80a9003200340d094cd010d259639a80b900a2013400d818912760e0c1c4829712ca3ca4710c2a5054e38822b7c0bb01520144026856f038206fc0e28eed1ea6422c75e85b90a01) (ReplayFast.packedGroup 6 0x2242801c6f70df630b27f8c1d301853fb645a916b1fd13f1e1228681228925ee02a897a9f7b0c5c9c84fbb85e20c9a494c05512513ee6293943706853ece02a89e09f631be47a84fad8cfe26c27d3c54d0a7232127d1c54d0a72301a7cfc1f114ed3e7611582f9053d3dce3a487470e2a375a7b8c0ad01560a7c01281769edb1c443a34f5d8a9a153c29c8ce69eab153429c8ae48423074c1084f538a421b7419f4f518bf64dda7a7c6fb02223dca7a5c54326b53d1e2a7855115793d0e0f68d9a9e8310044bd4f378cda521a513c59d144d3cc606492cc9e5f07248d84119807a0462794c0d320ad39967d18e649c2701747094e93819e49da3abc0d30ead37463838dd09b3f13a46cf4e5f81d63a4a01bc0371cbd3686a708da0920b166c4824b6383962d8a788c0cd256d3c3e07193e29e0b07649df4eff85ea4fc277ec50728793bee01a93369deb0e0c9bf4ef1819a4bd2145c2e70515233e26488ce9193051c46448c1805a2302715c5991c55259626089649ddf0bcc46e4eed83be365a24dc0db09353afe01a8ebe9dd7167ca554ee78cda4e7a769c30127993b2606e94049d7b0374941489d818e2272752c37f22ad28be0ef8a2e9d0f077c87749f793ee39f40454e7f88f211dc01483eb26ba0a7273ec013002a390614c80c108ed38be39987430e921ba41b9858c9c5b1b642bd4e2b82de163a6ffc7350e6629460b78a3b8b1a1bc41be4a0780be01849b549f7815a02bc14c802908ed274e27382fd0185272e8b6833e935713bc2e8496b89c21d0a4b3c6eb06ed254e3a483cd0d52506a245c48b055d20a612482b28917254c2458a2513ee018c02e84ed07f61234414883b22ba28ea4b0c2071331254e24589530dfa018c030896b26ca1a744a6869f0d521bd436c89b712c2168c45b9109105629149b485b914a125864db85a30d4622dc884882b12c24da42dc8966933b1a34330865f05fe138c950919d0c5d25ae37e8a5e92a71bf4031806126fa018c02e806121ee0ac435e88b710561232245c6fd00c60174030896b0d461a84505895314be1a744a6869f0d521bd436d87150e8a122c4b7d0f70561122e1c683151396502c245496b92de1bf402e8061140e1a944b58a6121ee0ac418a89d314be017c03180610d3a253434f86a90dea1b6c466871523961d141b3839d137525be4d5896f0d4a267450549ab80c2017412482b30f9e1bf4396496f92de26769b2897f8bf6224443987c692fb043ca2147c7848a39f2245c39d13550abe15787c712fa018c02e86a30d4a264c4ce848b12fd1f1e1888948855f267471688970f9e1f1c15786f48f8f38b444788a10d564e8a157ce2d112221cc15789490d461a944c9897f0bf61a047158614855f1f1c4d1805d00c237fc15788f704821a344c94e2d8f8e268c031894d26ca1bd44c9868d0d4623dc6ff89489c57100c4c247c7933a1f1c44888bf131e1c1c4c447c780c6017403093650d3e264c36986a3131e1f1c4a44dff80c601740308dff13460ac43e487c5117e22344c786d30d3d1f1e45e87c70561389e1ce87449bff0a8402e806106a237fc44b87cf056137fe397805f00c6018434e894d26ca1a7c35486f5132617dc3468713136e41643a2866103ca0e741cf85032366465c7c580251bfd19ce3398241273d3886179826c8233147408c4e1b804a004412b4e1981b249fa6fdc22304d537ae9af871c9bb31bbc3324dd789c20bf435b4dd388064f6a6e8c53d0a0e14d26cacd951bf63dc26cfc441127535f61be82b722b135ce6068cd502222d526b8d4df1d0d2cde345868919fd2cb630d8a6792361b0a517c1011bfd27461128254939b153c9b9496587ae120423348ff8c9e3c9a281c22b0a0523ae7f8827521b12376328826c8ccf199c59482451659199e11f8241166d15be2b78c9f0a7a32da2b7c5390a86329a24dc2b906db010c043436b888e121c01c80cd09860f541b58ffd101e2044403883308161544279436b888e121c01c80cd0a7e15142058a6709e509c629f85450a9634c2094c3d50986121c01c931b11ae1dc40948811084d09868a6820a82470cb48814055809a0154027856f06da110c79084411eb610f47a4896528e501562b7805506da098409180bb0152007400688eb087a110413880b7015201342cf836b041a3c021b5c04d1c82129477e4271817602a4280843d06d61114220804d009e237478f8f5d258a1c948588f1104e23cc2091c261009a15bc02a836d0246013c017843d088211141b588ff139a126c8b88f1f1eba1c9485889d0893711fc1b5804d009e1ccc2cb94a50936129424a8f1b1e9a37447758f451afa017426486671e5d126e23f804f009a237478f8f5d1bae3bbc24d92c500ba3afc0758f571b3e3c424e6c8ff145e273425588dc945f02ec0548501087a0dac220804d009e237478f84b11d9a274613a8f3091ff02ec054801d001a23ae27d841711b91c7e2cf81ba876b479438f42618ade01541b6812311d610f4130836b005e17942ef85eb0b8e013405d80a90e7228bc8978efd1e9637440678147038a490473f436b809a52d46b842618bbe17ac05c80b7009a09841da81bf03860714778836b1e810ed602680b9016e3c140e581d11dce3bec1b5c36b076a0e9a130c4450bd6013402782611dea3c1c6be82751ded0986222843d009e))) (q (ReplayFast.packedGroup 6 0xcf438d82370cd642ec1f8862f0c0a2534abf50bb88c2122424785c9054e42ec2ba535baa2e32fa228c6fd1a0e34c46698d251a5e1c24230935b11a6213441688bd08a21c6a9a9d3531bf11d4e0ae879f0ea511462258450ab1744149ee5589836a06e406c808aaa63344c67c8d6107f654c2ac3c50921e156160098029082d560e349862aab031044318557f99ae1564696557d8b3e1a8400a808308264ddaabdc311272155ce18882acaadf1bbc30494f8aac735442848d30aaaf555c609956f1885555eab18f470ab23012a94c0b12a5152ce28394149ebb01544794295aaa20dda11ac01b046a0a540614271a9663d74aab8b0904e2348aa59d57b296655caabdcd1d2af334c42a38cd2aaef019c01094f8aaeb153c7af557399f214ec6a154e7a9ce40c2ab8c4ef09e2300aab7c5411869550e388839d2a7245ec27385c50162550aab6c4792ad7137c2709496aabb0544aae55698bfa1aac34d55678a8a301aab2c5411561558e55a854b186155861c194f9036a06e4009820301150ed637b83b4aabf0de41bd80692aa155762d1941aaab70cb48c1555980ce01a41bd55578aba150c2ac8ae4aaab0e0caa8802b2aa705aca7c5531aa623542aa8c337067200aaaa7c06700ca06e2aa0c37b06f201a43759540a837506ca9c554d873a0f2a8c1c6fd2305552e27890eaaa9306d40dc80d90425551e18a8be6a66f118499b5377a6ee12eaaa2c2f10531550e0ef9528aa830e748b7d16f06f654fe17e8744aa7b0ddc8b286f2aa77045c8d381f6aa730e743a35537919a2144878553587be11daa98c6fd1a2654c467c53378b4a4cdc873553384060f32a98c8b708c220aca97c4ed091154b633286612a5713948a5445188a21222a94c0bd03ca45baa93c237290d54960a8857aa13342643e45523871a079c1d8541da83a030aa90c3b32a3f04140f381b4aa3b09248b59486aa3708fca4355198e021a846c355178ab2545638493f0aa2754040c955118d521b0aa87d16b2a1b04447f451598cd618ba720c59914a23904350915885a70b4c1d9550b85520d0aa84c1eb1241541e3e98844aa0b211c42a54cd8cfa1a1c67e4f7386fe3dcca664d5399662f646a983150492522aa50d0fd117a1b6ca5046d78dae480aa81c249270d540637e896ca9ff08fc87054fda92a2f6aa7dc60b0de519be44888bf0cdd53e61be837905f60a62a7bc4eb0ba153d613a902e93970cb408589cb032153ce37e9386a9e3143c5e054ef8a1e348aa76d0e7184153ae122948aa88b51144d449b1880226c4a22d44510fd53a628494e58a0e34ea8cac59f2329538e37d884ca9c3450c4d454df8806100466554dd821e1482308c611220553562019414a9a7012420d54d18a12505273fc249277d38be06c80869bff1ccc6ff8e7f09c238baa67c283269153361ce8966a99350e42935425822250949ed54c782e60e942c694c38dd21d1a323c2630c8d530644188baa977079c49f54b9865a1c343aa53598c6618b42099358a96f413c1a151598706165ca0f846f02de29442c686ed0de245641bc863105f6127c2098299036e507400d8976a96b20048fc5049a0924e72a59c53d0aa6337aa0ac6fb282952b637d94ad11a552be0878a7ca7474e8c8765473870605bca39541d80fa5072a56c83f12f952aea1c897ca94b079c1d954a383da07a455a54978e221d0a337c7050cdd52561249487865a0cf27a8c4030df6234c45a8f51105a21cc24782a71ba529462cc838314a129a61f58a68a907520c3964e7d86fe41c2720ce411cfa27dc1c1816f283951ce2c686e30e714e1e9c3872ca8d7138406154618dd21632720c025004e3902a2fc04101112d7e2a18b5ea84b21fc44087db107e50941a0543d860a0b42a1ac4d50bd950a629c8d0aa84b1b74292541f8a2e05d42c6541b8dd63a92a02c4d508ed4ffe03682d88cdf19bc38d53f18dfa4d6a9e6d3850a4d4f0e1f284dd08ed259e4b3874696d714f45b553bf8bf6450c30b53a3865a528a506c5fb14194e66088934ea6ff45f49ce537788fa135425e53698cfa19fc6825363870a41c29afc6f70df231224fdc05513f5272602a89c893eb01544fa4f4b8e0e3d2a9aec2f1053d4cde4299362a5eb05449b552db804e005409052cf804a1f9a966c151036d4b162838886a56f13c4959c68b0d814a0e087833ea4ff223444f527787da11f2939c0e1036d490627486c0a3d7461495c51e58dfa507a8d8c83f10fd45c627082fd22e138b671686cd0d9e1a7c501857a9c5b23349bb88511c5945c614f802908f937ae3828deb1299455e29e855319c944be2a7853d1a8126ce33a89b2a1ef076c07c8178a1df439c8bb939ca1b303842804f73873a3dca862c53d186542fe33e83b49dc3213445a88bd22d63b8438d50bb8db24dda85cc68d0c0a426a85ac1ed032542ce4b68192a16317e433694289c7f1a3471f50ada70a1492854c4f11b35429e44790a391421b0280fc70d203d42862fd87c6a1371c4c32f5099a2d60d0a7aac5511ea9422e7d1853b1861420e284934722ee147a53dc111021e29ea840d1eb0e3541ee00a8256a0f31b8439c50778cfa43f2839c31d05b141c637f8738a0bf0b4c1d8505da6d646148eb5059884a190282bc40122b9414e8a58668a09321043ed8fe8a07f044439693770fb61b6c19f501f910e) (q (ReplayFast.packedGroup 6 0x51125fdd17b05fa0a62364c3110d912dfe087943893ef4e0c42b486f836a4c4c0db486d821e3ee238ec3011b8d14c6196943e88a318ac024825082bb1c745fd8c2517f6114438e815d070616640b7956f0e0228ec5fa8c212a321ce43878b7f0b4614c42a08c048a6330542778b81062a27dc2e886cf10da21bc423875b0a6243ac36384210cd618dc354909b18511ede3db8ccf0a8a2b8a5fdc71d17f630648458c0a98332fec1c184510b321c7437d816f0e0228ec61895190e72141c5bf85c311a620fc29081052a912c365868cdf0a7e2ba25fdd51908a21c747d183830b321c0439c8b7f0b461bec2cc816f0706234c4fb8921107e079c0da8105273a13bc60b4b7f8b3205bc6ff858e88a3546422847fd8eb61ff2228c71d070605742288c41186e306c61285090df6550c5bf4bf38aaa302a5bfcb8517f60c5464b4451aa86114460e8b8b18562ffc27783150df621349c88ba110d619ac3549471292e14dc8ac4451aada11446118bf51702305418a846109de44bc6d18d8f2802038c060832488a31c4437d845118322e0c5fc84ef17421aa4355917b292e30e44cec6051339114637d845117e62dfc8b08aac88a3142437d84ef08a22fc45be8ba12212548635485a3292d547e27385c4992f213488487f90b46325c1d6551781fa04daa76c31529d921a643485d0a9ff1c543a254ed9742445c95dc6a9071a45ea95bd50521cd45860f88fa7a96a1cb2720c3110d8537d642881512b0d2ef68d2880e97470c544524ba1862a37d25cec8510aed2c3629d855516191ede2a0855b15fd1c761c187b72a321c740b785991c822e74a7c956100264aea5cec59902de0e0c37883390b22137c23b80150242562238ec71d0f6e0e0caa14b9790aa20ec6fc47b782ba343c5ce815d2a322e84346866b0dfa2e8c42687b7172e13bc4fb8fa71906150464d4ba3973a0574a8c868d0cd61bf45de8ba297430574a8c8b9d17423252658c5a3192f0e347b64c9586a223da5ebd589008606e25ddc50f0b4a45825d0c66b0d1a1bf45d1884d11422e845dd8cb1256e321a5ddcbbb09de1b0487586ab17ad2e8637e88cd111a21343db8bbd172e1184277894d27220c445d04b97972e325411f831121c12ef642688a129da2eee5de8ba7256e2eea5dec31521d61b0c27886ab19912e8e37e8bbd192e2e8c277957a977b21344508bbd29db13bc7de4bbd977a552c66554ab87f6505295bc6ab256d529601280290a312e760ae8383173a344651d816f2a852e760ae8b9d1a1f15a4a384cab821e52aa5dcc6fd0a152e76a8c86fd0cd61a34655884d0f6e2ee45ce884d11424e4436184ed0d5633d25dccbb91a2253fc687535b9106227a688c311177132ae5ef8d11062232aa9a9c30f0d8532ae335939109da33da5cec311062e2e7264fc10f23050576a8c815d0e3a400c64f8c1f185a310c2778f4713ed327e38e9003193e55d47a58c20993f1c7461290031cbd1c760ae816f07061c7451dc39d2a811c7637e951902ba0e0c0b785990e3a32ac9a98a3b193232b4277853913ed28eea8c838302ba05bc38e8cab0b321bf49a98c9f09de21343fc89f70a722f4c18a832d0766547c8c149f7909a21ac0b785990706366c2e881e70b4606dc51d89f70b1d327e37e8c9f177d4d4e37e8bcb193e329a655c71d0dfa05740b7859907062f8464f8cb693d3137c23b471d82ba1c744f48caa9bc704140da4cab8dfa05bc2cc83832a2a150c64d8c9f17811c761c1815d0b3205bc37e87090e3a4fc429e8cab179e327e1968315109a460c3fc95208e3b0e0c0ae816f0b321c245e28c9f1a3a0c5419695790e3a378c4638105100252940da529787f64572720c16f0b3239042c751598b461742897cc1508c2234c42c94eca1771aa43a14f5f866a4a5c08a4e5f905a30c24c5c10f13151f0610d87510f8247ea674c2252a8927f6302862e905b1c1c6bd47538b461d1a2d4c4830d8d14362d187428a1722d48b5951a87eb03ac3a9415daa320574aab850b0a1a307c6098c2d187a313c284846107e915662ba955d0af514360ae955720063d7a285d5571836302c6218c250ab230da0aed51902b9114628484610a9a0fd61fd84eb0a3e12241f9c82b107905761ae818107e6114437e89e9109a234c396886b105a20fc3ed815d19e235645268bdb1a1a15341fd84eb282a149c8ae8d9b0ba21224285850d0226071422f85b51cbe21820aec6fd0e5a1f6c4698859107e060467482710a121bf41ae852129a2042408983fb07ea27f45db8d05221243c42d4815d0f3a397e3a8823b290d33a628486fd0e5a1f6c42688a110d62efc68c8ccd0a9a0cb4a68945507e2345c38a860521be17442d195391932521c875823722b127a637e95748ab30fec384935288a354c437e872d0fb6234c42c95150aa644bc6628ce9175e27a4230832d0e1214249a39183067a442488180eb022608ec0e586010ea50ffe2d1953887e7114437e88d3105a15646948cdb1a6e2f2c5148d09065a13ac2308489091a0ffc1f990bb0ab61bf439687db23060cf411d82a71c5a03ac94b8e5ea17734a437e88d31a1234dc230882d091a01b4196872d0fb6366c0f3948723060a9c0828e2d02a206c22acd35b0ab2545c66845598dfa213445e88cd111a1cb43ed88d310b220b4a8a855917523364196870908c2) (ReplayFast.packedGroup 6 0x1aac19a4bcf94aa55ac23e4b9782ce0e0c3748519003a0f841f58a5514cb0e8ca9f837694ab167450184b5032e01f44cc85bd0185280e27b84f501851b5e07683832aee16740b785b906f253e4a638e2b28e60e8c00d8dff22ce55240614603940643c22d5c6f71e95142e082955a87271be447043138dae185a11dd20327b507ce2d190ba82bb092419695ae821301b424740ed81da05740f981091a561bdc4168d3c83e704240ae80ed2822309c37b850b178d04260768d1102ba0e0c6ad8d330df6042451d815102de355488291ff1a8904260ae8d111892356c5f18d650df60c4c6aa85090b5621343fc88b522d6234c42c8cb914c62994196948728aa460c123823b1ac6042438a83151e560ecc1c9839503e6180c0a89593268d180e1c1916e8b57295465c43138df621343fc88d310e220fc45a8cb914c60e0c0b785991a8a14e4283939d2b3e041408981090c02180c0da875103ce0ebc2e983b307260e542d583130ef529561c68f2a8c2747c4279456fa28253f2204d495183d0fe6401876c866b1be442688cd277e228444686c30546566a076c335070615bc51d816f01da1be41fc8709081235046188d390bf60cb48ea44098ade03b41c18a3b02de0cd41fc853d2a2a0cd42b78383147605bc07683f90a7a1c246208b85048243ea1fcc6f91a2235846a18c432ac6573219ac3830ade28ec0b780ed0df234446978d31178a347469285fb0e12143c9458c2481db15bc3098b970a9e54542a78383147605bc0a8839d0df21c240768c33185e17ec2848a5510a6223c45785770656168c1bb874905061aa434d40ed8a9e4d3461d85fb0a0e153c1ce86f90706263487688bd1072223c457939d0a3e0cac19a80ed08060fe4204837700160a0c411869b0d3e13342334b978c2615bc1c18a3b02de054437c8d1103022e5c5e7950317a52f3e28386f92b5217ecaba8d58972f1be461a8c3d1346313c7a385070b4a47fc2fd870f2b862e5ca82885507f21024097883b110e3d7c9ce46138ade0e0c51d816f02a21be43098bcf0df23d2c37c950317812f3e6118c210a8647fc42a88bf21d9184e1c18a3b1a22572c691456f8ade34443098cad1bc61be445a882d22d652545e74de38ade34443098cad0df2397a656c6f91a2235845f08c430d0239fa4e6c5070bf61be4ad446139a5e34c45e28c2521fa34722b7c56f0df2184c2a790be8c2715bc37c8d110706273465688b522d621cc30985391a922f4c12493db0a3a0d0a309c6f91a220e0c65688b522d653f46f194d10c26521a6f1c6f9116a45aca7e8509290e567c1248bd2995b1be45c68c35187a3d1c62788d30b4a3d4441f885912424f7460f939d03ce05442cf8de2939b27342b78d11070605bc65692c517ce551c19682492916571c19e52c59a2215bc65686f90bf622d48b5948704924b145e94cad8df230d47a38c4f0e1e141c2fd94152206100c195941d183d27362b78cad0cfa1c244e64cad8ade1be46888cad197a300428395cd8bf656a22b7cd110ade5744ae650fd849217ec33e870721f9574637c95cf0a8630846908bc10cfa39faae7c6f9217d50760b7941cab9b1be41c18d23179630b412495cb062a5722ae5c15102de55d469455c9a916521cae3c38d0fae0dec3e58283055915be6538c9b17ea2e64652856f0e0e092487dc67d0e3243ec6f855c58df24412ae1c70f0256570aadfc70f2b7d570e2d29504ab832e743e855bf82565412aded533018533162018cc4a1c309248705505aa0a15da662c4011989438619685fb0a0e56ba3ddc8810f764382937d26f10ed541e19f95070a6556ee0b395aaab73029443185aea1471be48518a0c94cf1a0418b8a671be156de440887910022284adac3ad25761b0a945c249065a4a2aad9c8392885554e1c180252aa556c621c8534ab5f1c3c94555ad8eaa21dc6f855ab9eda55742e255a9ab3e22d2ad3c66b19295696041871eab4721cc7735283865a4a0aad0c5392965567e196870f110d4b16196870f258952d60a881b4a3b315348ec4f5188c23d42871c4ef1b3522aea5a88aaa147116c18a86f90e5a1f3c15a806d21c622dc43e93db0d2e0fc48518ba09f6f1c947db559d827e3ccaacdc5fb0d354266124909905655666122904eaaff0c544b74d1187063444abf559795ce422c66855958fbe22841a592bb0d81413ea43904f1be1564e2318465235d5646124958fa40637c2923d2470d9543ae18a90eb0ffa0eb248dc91b0d95563618a8f2b109a0e344509511aa2245ea8ecc4f123b1428e27484b492c7258c8514bfb866e0dbc5fd558985fa45eaa13c8b70bf6509aabfc7110ad20d3aabdc10f15b155e62d1886f03ce24823cac7d30f2955d688291feaadf17f438686ab2ac3098c321555da2f6139c7b6541d8b3e55241c1957729f20df41bc80130036009417d83a5283955262e0846f0b1d5416a828532aa87137c2e2554189c229a423e5531a68e533e5018698a87f14948d889a891c309244704b97972e4f72a1cc671273d4e0e2308488a2b32ed4a818c10a25f1004a68508b821e556a841c461080637e4841883d02a2224ca67837c9e6f09141968f369f73100ca594dd38df239fa6d1c5a50ba5325ea7c837d004a325a6c7c3e9086d325e0148519046530e637c93be986f46c430d4c1b8df6450c6e94c198806))))) (q (q (q (ReplayFast.packedGroup 6 0xdf61bc94f919860df2204c383185a329c12483152b9205bc4ec433782ba0cdc4e68f4b162614ec577433782ba14dc07694710cd60e0c2ce90710df217ec3fb8b9708121bc4195833917f622ccac88d190a120cdc2f785f50b4612b40db81bb02a204142bb943f10aa1004443870f180d0cde28485fb28e219ac2ce838303fe0cdc65983a322f60dec4b386a902a2065c2d191352a6215dc22d8855096a21cc6a04b978df225ec02a90e113c91fde2fd815d0a6e03b4a38866b0df23ecc20486f1065622ccac887f71845102638886ff07061b5c5cb8409192d3d467a88a9b0a762a527a8c5550a7e2eaa7a5c5550a7e33927a0cd231612152466d4e7f95e214ec58a4e5f97962f4c29f8aa4972f1b5caa983832aee03b43748b97192d37fe6948d3b0a7e2c726a9d4d7067935061f889a892a301544a84d3982de1642661c01b278132ce2ce8a0317b317b42fa85bd137d0fbe1f79550979b19fc6094bc38bf61a6252ad5c50aed260e0768619870618620aed5cf02b908d6201898282bb08d40ae832b0de203b4459894713b2295419e833f0492043c5524a558df245024eccd23179634dc694850f13b1251e37c8c3d189e30d46f183938bf648aa0aec15d128d0cde00781212a9d05760ae80ed07060ce419b86ef0dd61bc44598a55040e0e741c94a55939a29545e185091a712f0e6598bd919de092418a84010cfe56dc30d4a559866141c69c49cd994a33645e48c2b062a19fc124949529161f5c1c6875b2a210576076838306720cdc37786eb02ba081c661837107270f2c1e691e90b3a45ecaae82f70d6e0c8c03e84f7265e17d40908725002a54b20aec15d01da0cac37888b3139a14241c98a550a1217ec37c94d1116a1004acf8baa94ab29545be4393872614242fd86f9225e48ac60349cd8bf61be44e68bcd17862eb24e6cd1904922734827867f19b934662fd86f9185e30245e1c5070e1e468c7d648b38b724dba0aec32b1a8217ec37c815d17862e245e08b810e1e1d5443b87c6913f1aac82c415d82ba354a3fbcc2117ea0c54287870f0eaa1fdc44f95b482bb22cc68c815d04920c5433f95b71be105762fd815d199d22ce2fd86f918422fd46028aaf062a143c387867f025622cc45795b72b2a2124ad889a89aa7308c124904f0cfe33420aec50f02b9346664d8c830a1e19fc68c4d4181da0e0c2ce90710dd61bc40b7936f0b22128c0db834f8bc20d3a69cc6f9282a10048ac4d2597b630f46788249065a100411d4d198e1e32b2688c38302ce54a25cecb9d119914ce283870f025656fc2998151108a06d441c944e998703b410383830b3a21ba656c5fb0df2092419695ac97fb301c8458ae4979f143cadf4a6f83ce0b4a52ac4010cfe5112204c3830dfe1c4469283a308121bca4ecc5fb02b926861c183a502ce0de20aec6f902b9260e2008ccc92b7100434294508adf100c2b7460d9e6a1c947a6440982ce1bfc36b83832aee03b46a08dff0c1a004c20d8bce846b08d41c1895b128e10245e58be721062efa204c95b046a251c6f186f9070626842fd89830e5a22d43ed89d9210610224eccde32b3e348a4d0cd3729aa34624c1c95b046a251c1c18c2d2106307a4adc2350dae251c6948d3b1f7234324a3c38301da167435390708adf100466142358dae251c11a87111a22378c2b74619840e0e741ab83ca8adf1c4438186f90ade2f9c2fd81228adf1be4a8142b387460ddc17e8748846b1b5c0769553070655dc11a89470ade256c1598bcb17a652b455242b38df2233442888b70f9621f46f186d701da554c1c1957704920acc0a881670aee15ec2d1845b0e8e1d0c1d186a90c321cbc4c189fb1405260e2ce8999032e12e230cc1670b3a2e5c37985f70c320fc452a8a6f21462762159c6d701da0e0cabb837929f20df48b38c9707460e9400d828327821cbc50182b30b7a01b43a184e1226d256e36b80ed2aa60e0cabb86f90dfe325c5cb86f30bee260c5c489a12b52256a4d0c38301da1bfcabb95530dae325c5cb86f30bee059c69283a313062e246a08dff0c1a004c4d04b898a1253c24d0c1510df22334428857b08b6106c52a49838df2092445b887d2b4e185a2b7c9470dae1be42b786d701da554c1c195770df21bfc64b8b971a4a1bcc1c685f71aa6260c5e18bcd065a1c3c92949838df239fc33f9596928f1b5c0769553070655dc4c18947046b081c51d839d2a720f340b383770e8a16f428182f122ca0a6400d8029044a08d4501851908fa01f4692872f226d260e3888715189e2e346568c4c928f34e407683832aee1be42ce8947185a2e344d08de31802234c41f8859109a534429087f907e2041418a898302a2059c9a3857708b6168c52a83a30e8d260e1c183792a4606d24a3c6d701da554c1c195770dfe325c0a88167172e349437983a30bee260c5c58b81128e14246a08dff171219b435594451cbe54c24c1c38301da1bfcabb95530dae325c5cb8d2507460e34379898317f9397e1f8845b14a9260e4c18f4129a12ff60b3838301da1bfc36b95770df235046ff8f2b17fe32b45fe4dff81da059c50183830c1655540418dff0b7a26fc93b871f008e29526ffc74313321acc4df4de38a1253ba6a0c3e107da295269cc6d7185e308c283941508023022692d53d0e89344638887151ab22f6c6ab8cad8cda) (ReplayFast.packedGroup 6 0x575601880589e6705340a18f32905b053441655d3805a01d2ae8c0ef02615736077815eab970e1c0db55c984660a5aae3c4df0b0e38d2ae1cedf08823b52adfc1c10286473aadac62704b156c626a84fca3570b848d555af87b2132421455ad805a0162ad4c0ab017e13f2ad3c0731549565e1998362ab2b077c0bb559383c604e2ac8c06100be377a690c029004e3482405c80b0ee955de351862a87df0fbc1bb52af81ae4abaabac6050d1a18b2ab1c22b05f246caaaac4dd07ca10daaa9c3df13d1553e2ca85b90b195286180826ca8cf043ca3354358b6e50d42c5516da2da0632189d4a10da60c4aa50d4a10e3509660248258aa9b1bb42c6859107da27a2aa4c4df08e916be2d7815f0f36217aaa3c37f06f60f340e993fa848f091c8eb50a7a14e1a62a9fc0491c2d45e68bc8576a84f1be4a134d7b8a7222641f9948c993f327c6bd5531852203b28dcc1d300ce03848dc552983a605da0d5c1ad0355548e3528320a34700bc0758183019e057c8d180589ffb133c7fe5515898614b47fe551189920f64213550b81d606fc0af52f3889a12149794e938b960714749550581f23bb2a54c089002a11da3c2c02f0f093ce61dc873893cf051c0a18e3a92c713bc3ea491189e2258a40bc839102d150e2a194f8905b050c7894543921a279c2a18f39025620b22a1c5430a8a244279cd4a9009a0d5c79c48e78fd250dc9ce4753871a1d4a416c8e7105a244247cc121220920b637e882d11f1540e0b786f106f14d5637586e902de4dbc1c19354a9fb05bc1c18378a9f301544f24f739ee6162a944c32f06c5002e944800a86930ccc1a451cf819e07d48e78058a9e310f48634ed99db21c6a3aac32f0ea953be71b804d04ee39223aec75d0e315396199838f069132ce3028051009e32caa3ec0bb01721ada4f3c05513cd3a8609e8ea0992f021464b4d398b3234e29afc5972a9100de06580369e0b03647824efb81923bea52ac59914a9459e3519166a4531bf49af41238dfa048a0a0c14124514eae37c8920a60b0e1c9d54f2981ba4c124cec27328f912de389899c896b12dc39984b49d43070488a48b1889200cc02c400382863ca42208791116200240018ea0a9af213445a87f922d6542c1d953cd8df64f32a6ac31d0636030a93bc59524ed2dfe4be832f16fd522e1ce83cd063a28eaa44c7110e860c0c7b65473a2b6346a959d297107a1d6c95954518d823b64a27c7070a961c62a22c7150d6a1d12994d3290e91508e08887e8a83b011c20b54118b7e17c29fdc0e123a54f6e0c6916d0fd14efe3a282fd14ca0dec07f8178a753082496249d593aa1c6a1d8c31507614e46237858aa69b1424086852122fa06329a1c3c9259f0bdc9f652c587420e7c061528b873e1d1417b8994a4ef16e42f8525386fe5532927c1ed0ba548ae75b813f1e7141ce03d9072a407019403584baa3ab019c0358590a3871ba437581028c6718cc3168607082d468e3cd8764a2df0e1c103932e8a4b142429251678c120934316512f83a61f9a828c1bb036e03cc8f74fef83ae06c2683c02b02d6557a2aec55d1a0d0ab614282ac8487090c8eb4fe385064ae2702ce051fde0a947f14fe589d6470c2444e1da59e0a5a70bc06b225d381e70390511c3a0a9c7f94e079c0e0a8c1548e169c0f381c1528fe494ab05b452a5165850a0d828acc0490c553c4601c8f10853b089414e44518dde089c228515783ba1f9a8a3c025268544be1ef802aa20b441473881431c8d44560748130a20b04fc0a38f02a1fb0bec14f4f419e822e32146c69705190fbe37886ef07dd400e37e9002a1f70bfc134416582ca06d40ea8102a1c314bc9fd50bb8b32145c0b690bb13d2164285dc5991842163423b816d228d428e6f194e51a51420e0b4858ca0ef14bc66f50598dd254b2827c02f00b13ee611f905c9a4b3494a118fd09ebf0cbca054281847e0a027a8c23f23ad3d2e07e86f29e832fbc1428c4e9cff010c9274d2584f2349272fc4d909f537fe18082689b2305b42c84d7ba0de09d481a4d41810a4ea23dbcf550f6d3496a1190189a430cec1f04d1b808e048268cc59d20e1344607a80f70de5330e1a8872899671a343898664993f09fc13b9018992f167c9904c218b32162a5fdcd9127212f2603d81b6972f26fc061807b144d2b6602a948894ab145c2c649d98dee35ea452c3171149260e18b8c008daf1b5c29e86d70aae2b623fbd36f1c560ace28a847682bb0574159853701da167410385f509ee0e0c1ce83cd0fee260a4e6c2f70e891fde976917a88db3d0473f85550a7e339a10ad137042a11b489e42b385661fdc0ae49478aa6157c57f47f78fee251c29e85571535251e5e0854b15311fde4e689470bf61fda4a3c9471842092488a49cd8a7a155c5898ab10cfa374a4a3c7070a962abc124907691c3455c3fbccd90a8e348236bcc830a8e326a204c4090aa614f466e44099a36151c668437d892e1ce219bc53b0aaa2ac2159c15d0566397c159815d0a6e51c43358f51179256645c042b382ba1be419b82b32a06313a159c0ed08120acc378832b1166251c64f8e7e856703b43fb89fb09ea13dc20483832aee1b5c4d0837d140634940a882b31bc6168c52a47f781da14dc37c859d070617b42fa85a31a2216f42dc82051bfe378cae2857702a20df419588e1128d)) (q (ReplayFast.packedGroup 6 0x2b4a04964910ca204435886bb0d2e370c6dd86571b7210bc1ea962fac5e13f2b2ac2f31b620c04b1e5653868a36d2b23c6512c8d3d2e07d8f4aa8af038c6de965304e636b405694571b725954134545781be36a40a181c100c2038c6de80c50882000c29795d51b821d8c3b387772c920ba4a2b8db4acab00a40578436aca713042618dbb2aaa36e2b28c1432c81593e2979640ac9b0adc190564b83860b843bb564980c20b9c3bd523d85be0b946d8923d1b5d590e1f29118a8af1d046e25211a42207ea96fc2791b613bbe0e781cb28ad11ae132822d0456088c167838106ee4b7c115822307020b5c3528733045a45441678daf04ca18d401480250042013c0dd81790ae23bbc6de80e324a2501452c8dc11b76136c09a8dc51b4a1a5c297846a9ddf08ac0128da9054236bc1ae82170986035c7778dc505d2590a777c22b04460b3c6d58eef2c8f09f46e15645877636cab21c06123f6471c3bc81c12c8304d46d2563f878e36cab1ec6bd1b8958ee35e8dbcac7317842b45637838607340e48da91b4a4c946d3563589be0faab19cdaf2762369aa2bd4571b4958c635d8dc2ac5f124c6db562d8b0e454ab15c3830e3d533e13c8daaa8af4ecc6d35433837a04e2995d3752511481e1618e7ea4031934a194e53871201ec0dd4e33887a11048614de19bc2394a6e7c145029605347194dc99b920a9c1518dce9b9337241528f0ca107329c5a48111180140062cf811e94eb29d48008b2b021e2ca2800c10b021a2e0253aca9914ea04445474fe18b32420a7edc50f1c993f5e2cf84b29d8b4cac7624fd59faa3b5c2428dbc9fab121c2408dba9da71394769865d005210da7e7c0c724013f3629e8ce09f0300242134b6596ca4004139903496cb09dc13e8fd096732a245b2810f16713826a2b8e0904ea3a627bec0ff02ed243e4878fda9ec30cbca334259883600a412c4e8b808e481a4ecc70713b13a2627785d68a43141c29e85209cbb04448c14d959b2a397273cc59d0e71005e34480169cc311848264e4f8b4a4812726c461299e15d2706c455089e3b12704c27704fe3a2a6f6c2a7054a39e2506c6f9141929ce3529110802f005c05a80232295271e37586ef0cbd1d86142876092770e141bf872a82a719ac222893a802f005c0a949459fc23932362cded1ec2061c7304017802e1b141a84017802e02c405a80a701662964362866b0166029c53946c58cd6251448586c50239243e13b827f04fa3f3a0a9c0b5016602c400b80a700d2019c33581531c12260470689c701da454452c8dd9121d383613e88ef1349054e0a989c7128a382605a80b30162005c053866b14b20d4c539c327193d25161ce962482a729cc13e8277016600848d9835d128a02cc058806500b6019c7278fd51f0213241ec8e09050e0a2448583a713ba0e3c7068f7d018e00b40a94e0980ca007c03480671eee38247e6818724fa3a227c0c06b00ca007c0338fd71c223e040c3927d1d213f56032801f00ce383c7bf8fd5030e49f4747415382a605548d74e4f80d6019402d806900ce40b47058f7b2056405c063802d02a6055426483d9050e0a248d74def830e37ba6f3cde71c9d58a605980b10e560e9a6ecc6eb1bb1589e0c281f6ac4b01a40339244ac4701a4033838106f549161bf837a9197232c9228b62a6b31a849ac56218052009c19d55f98d4218aaa7dc6052bf11a0e38a94fa86271a0c18955bd871256f2b0fc3812c3e0a4c14a561f805605d4aaf561d88de16dc2c5561b880626a2b0ccb2109de2bf2b0bd6171859311633e86751889585e2018c1eac2b161c8994e558e123954a434c3f989209045c64b85987e09045c24bdd848a08fc5ee56138db60cf2445c75f11155846406884aab7b5354ade5249a4925442ad8c49901ba56c2b07c2070bdd58362e384feac1712a499e560981a622c2b03c6ff19b6304c0888b5893ab1c244ea560596e604446985603957a0924591560196d2043c59e4a8395622a0c0888afeaac30cbc1428366a3c71c34ab04f3da06a3cf41a290888503478c14055ff83b2074ca0d5343873a55747b6917b06fe4d0aafec8830fa14d0e9a19252a87b0e3c87483ad050650f2afdc5fb024557e6ab186688b0709046f843eb87d6160c23e55f7873a0f22804c443201157d617f8dc68627091418955f38d4618b225bd17b096e525a967c4ed0d95408e27392ce9237246c30d434984c60d2244fc677113d3fd638081ab09621a8ca074fdb9fb609d41398ff49fb73f6c13c902283f317340fc55f181a20b7405255ef8e661cd40db55ed8052008400d801307060a52af5d49725ae45eaa9dc0e9038254eaaf4c5950b3a05e25c8c04127192dee5c8824516f549be28485fb08061854230926eabcf143c50b55e58e12263a7b3c6fb0dfa2aba6f0d5e51ece37829fdc06905fa4feaaf2c1891bc137760c481831bb9578e0e180d70f01578635b84e70e8d577e17e829ea9cb1c3413194e4abbb135c21a4761a1d20e3c3b04f6ba58a1d1a731c5ed01c217ba6fbc67d29c137966f28187030637da6f2cde503123daa727ce4f1b7137ce6f98dac9cbb36fc72e81851ce1396672b81851cd5393e73681851cb137ce72781851cc537866f981831bc1576e01381349ecf061c7b355d78d12575aaecc23f04823122aebc6810cf2358a52cca590185) (q (ReplayFast.packedGroup 6 0x4046dc809b0032007c09382f706324c2c06180df01c636a46de8143098643846e083450e8236d2985c1631b8a08646d281c700be04046dc809b097e138427384db0f0236ec6e08dbd102a515a948c1631b8a08646d281c700be04046dc809b1b6203449488781102a4c2c27084e709b636ec6e08dbd28af0f642978441084d4c2e0808db9043236940b18dc51b6208ac6d683451b6a1d046e0852f01a2071c04d805f25221e0443380270b6a15c42b9930aa52308646d2822b1b5a0d146da81631b8a04046dc84cf0e8237020b1c22b1b5a08646d2816311970d14b1b8db482c704046dc822b1b5a18fc10c8da501ce006400f812702c6031406980d1018636f46d8834509b213546da8db31b8236ec1dd92911195058e1158dad297a08646d2822b1b5a36cc1a28db5020236e426881c70136017c3c088150ef21e6c31f80e7004e049c1dd83a706ba058c2b8832725fa02bc6de847d238748946dd422b845635f6012826a8cbf13642ef85c4845700948da86351b6a08ac6e18651020236e46e284d1043236940e3805f0136039c013802527aa36c406891b32ac61de43bf80c11b5e1e6c432835f02c615c423e8dbb0c971a5c358422b843204040a8866b04560c04133422ba386271c32f86ed0205040610c8da5045636b46d983451b6a515c01380110032007c0938d692c6e09d46d883bb074e1c54aa8827704e6370c6d5864b0de6040419083811af958de17a94bc8457515c012865d0cae47a411554cb8432369400c801f024e4b5c0718db524665962a2bc02708654f561798266a61711f46dd4b63a61636ca3a8c47d08ee165c2c643198032007c09380c501a6030c26d8dbc8433049c09c409b85b600948d980270022006400f8dad05d60b7c1728db51b6236bc04d955106e60da46be82731b55026e6d682df1b62049c00f82db01360bac6da801901860b946d7802506320c741d3409b9b5a0bb46e284e11b7613946dc83d909ce37041728daf05be36c41758db501360b6c073802505320a7c15b835d06e636ac6d3821916c61e740188750a47b0bb46e2812709b648f245cc4c709a213346de8db91b7601ac45c52ff81a635a44588db707c2016422084551b72370c32b8432a5cb36bc03087630eee4b0eb1b8db4a3a70bdc8e952a9819e053402c51bd858a0b0489082128d771aec0e881c51b6a36a4b2292e48d7713441748061255246f431f86baa37b018417484d101a61e0440a8441024e46f2954c0d30f02205422081270c6a46f690a81391b490a36174828c8d7738846d6422f85ee1ada115cdb11b861aec6e24127824e4bfc6de92a91b7202fc22493d4824f4bfc6de822b1b5a049c2628dc103c60794b314127845636b4093805f1b4e076c0ee9662824f08ac6d694cb2cce36a497f8dbd01a64aa46dc822b1b5a02fc0938dc50c9e4a546db822f05d60b946da8daf03ca515c6eb8dc111623f542e692c2845f02fc9548db9024e371432792951b6e4bfc6de80d3037a1dec3b388b11b6646f41174127a5fe36f406992a91b7208ac6d681bd017e049c176877b0ece22c49ea5667845636b40ea81d72cc7594c6d2565d84c636b2a65c2771b854aa61158dad299636940f08db505d606f40ed8da700be4bfc6de81d51b52035c22084c30ef62044b2e9663085209cc13b83d51b5636cc6e192a91b6d598ea658da5045636b40f081e30c6a18ec6e18f6d0d25598621c92d4acbb4bfc6de94cb1b4a07546d481e31b8217346df85f3087e14a466f54cb845636b4a65852f1b820794b2954cba5fe36f4a658da92c8f130c06b8002a99708ac6d681d72ca54bfe1158dad25fe36d46d9930b29794bfeb238dc3045636b40de80bf015602f4175965d1b4a076c0f181d51b4e37046d4805f019e532cb308db12cc6599c3d692feaccf06f49fc87771b76134c2678dc51b7259961f288feacc70ea497e56618456597e13a8daca5ff4bfc0fd54cb845636b46b48127045e37146d994bd2b5202fc0558501017a532c97686a51b0959761159659868a36b2b23c22b04ee36b2a2bc1d703c236a40a18da4a7ab4a846db468384660a7a115c0bd2366088c11581270d06371296fc4d11b8908ae05580bd2366088c6d582791b620c9c6d982791b620f1c1dd822b1b511a0e6d5827d0d06370a8f0d1b31b59049e093822f9b7e4f540a681d51b51049e0938dc323c236ca093c0bd04ee36b409396591b49049e0a18da91b66049c11793d4a42b14bc216422f817e02ac05e91271b621af49108dbc845708ac6e180cf1b6a06f405f80ab017a35a48ce91b32ac609b46d98dab002600a4117822d1b5e18d432b86550ca209e43798db91b8a36c42689649265a1d9c6db95d5088236f4a658417064643d42804683817e02f432886b687d70adc191422ba42a09f41118daa825b08ac6d78061044636ac6d2945705fe14bc6e081e5042e18d46b4964707d636ec0968dbd01c64b7a1f5c0af045a0fac34156479b5636942978dc1042e008400d80c309b2137c6de8dbb025b0f6401892250eae203c096874ea8af08ac6d782231b5600a4010801b05d23714a2b913b1b8214bc6dc865d1e4d515e1748dc505ba36c4b239456acb7137c6e05659a366009409b5657a3ba36aa92cc0df24b1595626083d708d1502631a96551b7a0be46d782f31b620c046e282db0182) (ReplayFast.packedGroup 6 0x474c6e1825f043e36b432b8e20843f08ac6de8db104be0144093821f04ce131c2608dc51b760bdc03580c284cf087c6d98db104be014409382671b8a0bdc92680c312160eecb1242679b62087c12f80510136049c1338dbb00d6237406142679b62497c1338daf05ca08ac6de80d3051601843c087f50c950a2e6d98db125b24b0a10fc2671b5e087c172822b1b7a034c6d8825f018212fc27184dd09ca37046dd8dc51dde01843bf87c31af9099e1398ecc845736c409391d31b86097c26b828b1b5a099c1158f0f2a460c841398dab058236cc838835285170bcc32b89bc84cf474c12f84d704ce37140938051247236bc174822b1e1e11fc92f9285092e129c6dd8db7099a1a5c1eb846910422194358425fa4be474c6b48db905160fac1338dc505da13f411588cb04be11fc26882f11b5e4a1424b84a71b7636dc34b843d08d248ec21448cb87b20f54b178dba8d7713f4115846b8d4a4532176d12707d60a2c6dc82ed1b7625546db843d1b72474c14583eb05da36ec4aa8db707aa099c6e284d124be10a44088b6308d60c9c6da8da905e2033c465446b87d6049c6b48273064246f46d542ed9b72474c1f582671b8a1344145925f07b20bb40678da908d610a440791c7064e0c8417882a11b5e087c146446b888614042f58dbe85db018c8e983eb04ce37141768db909a22d8c193832105e20a849618daf0efe1a5c10f923087d70a2c6dc925f024e36f41f58dbb08d636bc0349239246636b435d804d1b4a3f0c3ab82eb122d3f0e0e081cd1fbd11ae6dc925f1b7a0fac6dd8fc3238636b4172846b0eae50cc6d251c38516049c02782f314b13f0e1f58dbb1b7236f47e19127a3da36b27e1d25f244a203c8e3821f05ca1d5c9268dc525860a3417a920e87d736f4145809b024e01ac9198dad07d60c9c46ec2f51b6a0d14b2046bb824e517491c43eb8516049c03592331b5a36e41f58dc505ee030c0268da508d736cc1dd965287d7130c22080d324be026c09382ed04e636ac6d983c7077636a46da81c307d636bc9729649102210a4002965100b10a2e6dc80c105160c9c91684bf24be474c2358dad2c7e36a406791271b7a1aec6e284e709c223746e08dbb1022018c7e18917ac8a36d235dc2ed04e636ac6d982b7077636bc96186bb0eae245a893d63f1b52033c25f80c1017602d404d812704ce494426a923d1b8a37046dd81c500c61dec408964f27f9237613384e1238636f2235d22d0e6e1cccab191dd05ad0a2e6dc80c1064612fc060809b024e0a849488735064e0aec1628daf1b56018410d82731b5a36cc89383bb1b5206ec6da80cf03860b9c3bf8e2123d21f0c235828b11b94a460608327250b35a497b8db29fbf3f7c6da525facba18d471051d384ee09f4b2b8daca1c3465c1344fdf877e36a2766cdb11b560fae17883ea9b4f0b8c3bd4d7d86460a841464917acb636ea46ec1771b4d233e2618439250910de71084e31b6210dc0148dff2c79232e6d781c32c91099e46582671b62370cb2f80ad11b9232e1338db11b86136c093965f060219444de43c181c2136c910431987ba23fa133c4db1ad2038c17b84fd0456097e6d980e307824bf2115c4fd0b361402108c445276905d60e293f882db038c8e94101820205b46d880511b7213246dd804f1b5a36cc05c80a9097e35a41398dab0646245c1628ecd223e125427f410182ea049c08082f724a105d604d8021001e008c03580171b76370c2648db90c9e3f7a0b6c04f2cbd04066d882751b5a04040b1d19d299d0406180965e8137009c0808db902c6369c04d84bf099e13246be8dc0813705d46e0816d0632026c0b18da7020236e410c8da5003208446d8925f1b7a08ac0018da8845705b41088db104323694133822b1b590846133965e82db099c6d682191196369204dc1751b82026c06980d1063236f46d880c12995026e0808db9043236942968dbf04ce36b40ba8dc102c6369c00c801f013607040e68da91b6a17840b682751b624fb41df8e5082db178405680c122660e7c0b682108137099c6d690e11b6a58dc46782671b5a36cc8708db502c6369c04d81270ef2471c12f82751b620eec9d883a71b5e0d748fd82a10641438610c8da504ce5962467c1751b82058c6d3802700c636ec26f88ce9afb36ec467c58708f9099e0ba8dc1020236e410c8da50136049c13380c105f20bfc17983011b5e36d46d88dc500c2073406887811046233c8708da91afa14b42e285e11b7d35f66be82191b4a099c1798db101a20bfc6da81cd281143861338d7d02ea370417c8daf06023714030809b05e636c406882191b4a0bfc6da81cd0f02208c46787770f5a030409383ab281207342e285c7025607ea467c1631b4e04046dc85710b0e233c6dd435989be585218cc019003e049c06280d3018613646de4175804a05d46d691b51b6a05d46d693d51b62034410c8da5039e04046dc852f004a09aca0491b282eb08646d283451b6a09d46d881750b4636cc1dd949706b108ae1a28db51b660eec8f9417584ea36c410c8da502c6369c09382f702ea08ac1a28da91b6a0efc06f83a702d6082a0bac1631b4e009c012806100c636bc0ba8dba845709d46d882f7063208646d281cf020236e4297809b01ce050c8db417589c20a7c0ba847c82c74a440b18dc5045636b410c8da500be)))) (q (q (ReplayFast.packedGroup 6 0x4ac1a38dd118550d1e2af8bc10d522aec095853721da22ec3ee88c30eb6108484086c1071a1cf4335867d086e0d1c623825d26d939a618b8bfe9783157c29b8749136e312c4d988bb0fba210c55d85e998660e343848717025647441a391810dba0ccc29a8bed0c7e0e741aa8f3e8abf266c4cf85e91cc617bc2f684e917822ffc55d8c33025642041c6839d21662fb4a4b8c110666313c2af8e68a1033db43a48db1189e1aa421b9450978317a42f684e9178217a42f685ef1cc6266c4cf90b32102525c6275081933e266c2f48e630bde17b485987430e0626dc8568437210142ce26d8264a15b17a4a5d85ee97833db43a387491b62313c38186a9086e2f022f4c59d0b3630ac37d85e90be642b462788b5117e5792856cc1d18562ceca44949728e2136c35b868d182210541fd8abb023e04342aa8ec68bd317a455d475d985616542cd956d08f2313c6e08c4b218a26ca2f4cc2b0b2a30ec284859d1676166c08685e92ada11e46278dc10aae10dc62587050eb917a62ce8b3b185604340f386fb0bd201b485945e98b3a047c59d8c2b021a17a42ca8c3b0a12166c60e86fb1faa42b2338c507186519062fc86710c8148c633d8263208948b62dc9496a457398c27e85ec9b9b04442934d1d80920962580c4db0a01251e37c86fb19a9182e305829e8a97152c2a389468a972c042a58557199d2c06571853d15c91ede3db8b0d19a62c042a48d1c8f7f01843df4dc9808e106a6dccdb91b923732912c0df0425483e131812b06991e560958794a3db19e4ab751e7a96e3b9a3e3c245296e1f1a8f0cfa502863c628eed01706be409a301c4610c061a628e9c6fb2695470e0c189209b7f36fc3a351bd8df6417c6588920a34f465c6ff51a38e12449e37b91e69fbb0e746df95389db307b492345418a823f7476c504b848a185a7f7c37f2bed3f7e19988ae9fbb154454a4fc3914621ec8f14ed98a822ea25e0ced90d8115062a6854117813d1601c840b101601da30bc6fd116e1cb443e87db0c2d3c9612488790fa6185eb0986169e1f043c5e34f0b8a720bb2777c1c103ed05260a492ae9dd3052494d4ecd828e468a6e2c10b021e2d1236fc5f90e161b7a6a9c32f1aa5370e32894a09b831c542de86b30e8536fe1e583c920461d123fec4df0ff905f60bb817d03be162a6ded4491e8936ee02392db083536e60368dc91e160aa47924db7819a00b499c92249b6b0fa48a54db385fe4b72614c0ad25d52ce601280292b0a4d6420d484b808e4b2a40dcb39103604340888ab890372c140858c288ac3036404640978ac2212c40d880d0f62109c050809703ed36c638a87469b5f4a1c3a34dad82924abc8d3929a9b5703ac3c24da989964f426d3c0bf280536960db803f036925b614295689117100ca1f43498692222c8f1418d92da06326bec0f302f11e56085814f0f2a3fa26b4c5bb1fc13506370846a96c700e406481852796057a4dec4ef0d81255637e9116922f245c82582732025245e13b827d1fb923761ce955c9197100c30a48b983d20f8a36ac6d5269522c61c481b490cb1a9416782d90e6e0e048b884b8904312f425c87fd87be11f21d8c31507621ff436147f5821a4d2a3e1c06b009e0c04a35478189aa126423c477f80d6137c9f546b183be550a32ed22b028a052c71e465595e62bdc2a78afc8c970e1c9b8451f870e0dfc0bb44dd8d4a13f221bc67518950fae19782492ac20a14414818706810d66351863085f309145f542ed8a0e100c28f42e58d4a03b216fc6fb2b150a2e3528d4084cf13140e8877684cb0c0c9f7425f823e399a116c0d51b4d08661c383cc800b131406684830ae6057c3d0879f10461dcc233800500ed04b60ee8fee824f12649c680152809040606b92fa814712d435291530b2e12f204dc0431c2d00c606d82b927c9000e04d80031b5a0b7c17582e504e636c46da8daf1b5636cc1dd964c8007026c05180031b6a0b840188db08007026c05180028137026c6d882751b5a026c6d8812d0432533a04dc12d020236e404d80af015a049c07188b91b7a3714260822d1b7636b41f28277255a370a116c1011b7213142638dc11b8a197421b4101898613442678dbd1b8a04046e042198446026c0568269043236c413f8dc31dd2194496f8db88433026c056812701c622e46de8dc5098619746dc412d845a097c6d680038432369404d80c5015a46cc136919f1b5609e413e8db11b86038c06f86571b7a36a46dc812d0005097e11682191b4a026c06280af04ea36c46d980e301be0eec6de8da90286070413387770ef61d8c40888b104ca36dc0028263114e097a133c06100be58ca132c09b018a02bc45880591b6e110412fd2a11b7108b610c8da51b6a596412f8db11b6a00c68ee8dab0062026c71082191b4a037c6d4814301c636f40e680c504fa47a4ab18dc3045a36bc32a96490ece4bfa12fc27904ea097c6d582231b59097e04d80ad04ea4782115c5e106b1087e26a895482c7177c894409b843e597c10f816306023714b1d81630602371410f96310136490c6dc409b8136087c6fd94ce8137058c1808dc505f236bc03082ff1b6a0b6c060821f04ca08ac6dd89551b6e0f5404d422b9b8a36bc03083d9013718d426880d10136049c13c8dab277636dc21e8429102204d43bd81cd1b49058e0b1821f9b62) (q (ReplayFast.packedGroup 6 0x1d4c2e950bb819a42ea7a1c4f11e8544460eb8dae93ab0e3c4ea510f80ca0b3a875c26904de0bcc16750dd82ae57043f450c5a2f2565a85dc4830982235a859ce63041617ba856c7e903d245b284ac0d904154206a238986a0e741ccb00810d021630b2839cb09151a044455e4f07871e0f8a5e6c38f2b2d257e33e8bcc89d7538c43586fb07f613ac2a693cd0bae06244af4e739ce604fc7835059865e0914ac75053822247922aec5570ab90bae39b87352a9a18c2173c2eb05ce405a7feca1d0b153fd6a1b83409fcb1bac37286f10d0504ce07d8132967706fc59d4fb781c242ca766c1bf1d993cfe26792149dc70e1ca994edd80c257c2754c595286930460128c109cd30e1c8394bff8dda2ffa0aec60f02b9396e13a93f69c8b1324a534e3389025952580c0e3160135062cd8d409c3b130cb304e03857a46326e8c0e325dd361e2ca961c9aeb019491a4d07818e56b2627c5291ff9312e0c1950a945b166c5164c4780ba56420bfc1db02fd310606e960a98770e8c9df4c338df63f92094c43902510506074814098570e0c6834c1d8e26414a608c01121752ffe28a90588a971bf4acf446d8a9611b2586cf55161928ee1bf8a3a97f7170ca634bed81b24cf25e0c6f70dfa30f25cec0d91c051ac62c386b0971701148c74b3b8192589a55dc1c72ba1294e15295d2933f0dcc05580ad22ae38740798e52933707749e043b7876e1ce2483c2fd26cd22ee48384431c65209ea4090948f2f0bfc1364671829e1e5c627414f9822209c0a78c1d18560fec3389414829f30ac0a78c471822100437c8827116e505443e86d90d0a18523dfc8c501d910de33d8436829f304445d86a10dfe053c62087bf17fe13c48888b8b18561beca7648bb904e22ec0a787bf041e2aec5ff8c41167607b4615811f021a39c2322c6850e1e10942fc82630c8923163528d8685a70c5c16948bb829e15a2413cc33029e31042a28aba8f7f30cc0a78c41157615143df85a3104e21ac2e884f11821209e42686fb18551efe619814f18821e5c6278abb0a8a3db48e8812b0f7e21342b48d748f7f1e5c62787112a722fb47b687df0f7d206637886e92a72161475247bf98660e34529464786fe522a299c20307a10d3e38990b926da4974a62414f98660d3c59d814f0b462aec77e8c2a886f1c3c2128646869f0d3c3458c10869f1e5c6278711069e1efc21b8735118910de3df853317fe10dc5f6814f0b7230ec1a7859d10322e2c45d81b68f7f053c2dc8c3b0b461efa21bc14f0b7230ec2d184370f7f054416f8c2a886f1e5c62786ff0b3a0e0c39c8819086e14cc3df8bff062e0d3c0db8da5104e304221bc6a1086d209e60e938d09da2fea40cc797189e1bfc2ce87390a662ffc18b814f186616e461d850f069e168c35186a5188e307460884ed07fa1b2c450882710a612442bb806d25991efe3cb8c4f0dfe167439c853317fe0c5c0a78c330b7230ec287834f0b460c84a9182c9183a06dc0a88c110aee13b49c788568a67053c2dc8c3b18661e5c62787110b7a16fc1a7859d0dfe168c4cd899f070e1ce455d928b01861efc1ce821901c614ca3dfc14f0b7a16fc4cd899f0f2e313c38886ff0b3a0e1c39c928b01862aec3df88190b720d3c5cb87e7171603cc188916f01ba036c73389e71f6e17d21a7c797189e1c441038797189e0d3c0a74a5386664602462c59d0f2e313c37f88c50e71264626f92db08f923164628b8b0b3a0e1c1c18bff17da294c61d8b9d020a30ec619850f132214dc8e98c2a93231e5c627838f13212e761c38bff07062fb45c581b1117701b445d4a538b72053a4c8c7270bea19ac27490ea9177053c2d188bb185523162ce8797189e1bfc88747bf870e16741038da52b961e5c62786ff029e168c4cd899f0b7216fc2de87110e7230cc61d87bf25162aec9a0938d0a6717d429b85331855230e25189e891771bec16f957f06be3caa40cd593029d1fee2ce83872742192a3fac15717391efea6a8207043206dc03d92c48f2f30cc3aec70713211c6e771871a8c8316748ba45e98a12261c2bb855f820a52d221bc15d188d108e37d87f488431674b0743478d4a27ca0f7c70114a5053e2af8537029e16742cd85950bca30ac59d8c1d18762aec0868987107222f43ae81ef09da30420f7cc3b167630ac55d811f021a3b7476b85731cb643dc722812b1865053e2af85371336267c0a78c4f1eda5224a4b8c11157630ac1c686a918661bec2838421068e4acc60e8a03037a0e841d28bff17da1c3c095833306961f7c3f287e10fd622bc42487fb21d2088429a81ef075a0b7421183150f7d0d1e210855f029e313c61994970d5230ac6088f6d0a6e17c421b8dc1068e312c60e8677252e0fec41e881921b910de2f88421029e313c6158abb29123db44cd899f27523bfc50d8bff1676047c08683171d5110860a78c4f18561bec61994970d523db455d8c112912266c4cf84e909da17c460e834714362cec086938528850d1e37f80af1b8255ac625870b084a19dc1a38c470bf21004320939b0c290d1e0eb86a11e7212cc25c8ff50415053e619834709d217c42af853715761a24a27814f11761aa43ee88430e9226dc2f48c4a829f157c6158537289e230c462875b0f2e1b0c73481e7040e2cec095810d029d0d1e619855f0a6e2aec87688bb1086) (ReplayFast.packedGroup 6 0x26dc6e0874701520c0c50d8285137e56a427e80dd144e2ec2510c00d0e2a26dc6e087470d520c0c9208a1a942731946308c5f18ce142433e811b183127ee4fd8403216234046fb8d0293f733ac67e8cff19f611847e68dea93e32b848458c0293d748f460149df93be4dca4f2c38507a1278634888f693bf14f466049c981ba13f24bdc3832a0634e2494c38328b108d666d823519fd247600685b912964b0c46348f38a5e56e2463c5b90e851b6e2f094968a8754e437485951ee514867e189bc852716e42f7411b98ba14f462d40bb9fc236ba05bc00d14a24dbc1498dd481531c546d88743071a1aa41b086db0d35015689781ba80a31a44a38404f83a60654105404d86e605ea00ec0df1f75006e071923280333d2c09a400d9eba015400689e50a7e2782006c00d016e0064090801d0a86006c02691051392081c48e948e803b007402a8521009e013400c800d0e4a23cc4f0897b29f20484087812b29dd007602a80508037150c00d800d0a42095c659805513e2003400d852104ae094450980a9118e166c044946f123a000c05d801d0b2a11d402a811b046e013c4bd892913c2277c19682631fea1214748405180a223ca08dc5430a420064006801b00aa094412b8a13023623cc2908cb32882288429f8a36913f17f444f49e787aa102a4e4c0b7009a19741e3910491f3141c8e94557870e4712290c9fb1eba3ecc2ab8055016e15b44f28fcb117a20e4290892911f2081c2a148f9809a006400688f892a326ac0f989bc918f003400d8251016e0e14006801b266a518a44dc10d1c6d154e21290408a8f04ac196950680a33ecc02a89e5016e02a4028804d00320034090897b0a86154c32e810f040e4994463431f8a7e523205bc54713ce47d405b40b9ab3a3aaa05bc54328ba02dc7ae85470032006c05c831f027e2b6470c8eab24fa4cec509835a863f013c02694da817302dc4e483171eba05140a6814b0a8e013400d8e191c763bdc99d939306b502de7ae89c9017202a4026831f12a20c3c79980b71dee05147da40b793d627244a8830f015202e418f801b016e226c70ccf5d009e38640a28ff304e6408270cc04f009a27d678682731e2d27ae4e48951061e02a405c831f1eba0154026800d003609544f582411e1a05147f940b7816e02a4105895101720c7c7ae804d001a006c94989f50706386414b8e079c0e05146dc49f58a8e02e47ae80bb009a007400d835b19663464350847705321adc72589f493cf006c00689e7009e02a405c831f26d1279e02780b901520c9c7ae85471392013418b926106b64e4c732946f13cd4e4e05b80a90427084c509820aa4c3013c05c80a9064e498448747058cea1c12781c57102bd1c6e0958f028e0b1c1438d538f8d5619c238dc6ab0e354dc61c480850d4a0b629b4c251121d284e1c486a31a31024e04980588c231844a0a490d838a07da463ce3d1d6214bc75c45478a8e51bc2a9454783ce24344fd89c90a8e25ec87688c710024e8c1d98237060a50b22a9c04d1cce3d722a3d3690aa6151c509536993ca14f44f0490d91ee243434680b901520c9c027800d00364da2486c711225a013400c800d28fa1d0c48685e11eba0484733536984ae34929acc6ab0d8118562fc866d0c292f261018bc8a1631be485843eb90ee22048e587cf0fb60faa869c6f306ea57227eec37f073a55647ee4d9f8e1e339a4e3d2c51b7d1c766cf94f121a5199637786eb0de2199438e89c6a69b33f4a058bb09fcb0bec7f253399fce1c947f9425d84ba0d32985d59325ff47447b652fba3da4d6c3614521821a1482111c609044618b2976c48311392e164d48503a7262f0a1b4cf9d0a060da416c44bd8e3e167c39a84bc928b2f745c246c58d8a25127f8d4cd26d235926edc0671fe11b1636281890306376a975c5950a31366659b8d98a5cb1f3c1564b378d022cda96fc07300053fd66e681111fe937a602e80631bd105d62e68174a5bb0e041bb52d98d2e38ca8f8c4c1090613cc8f88078a59b1bcc6eac5170a2a00aa6ded4491b7a37542438f56a59713bc36586c70cd61aa4a3894970a6e168c4d54e4d8bfa1aac72652c38e8e17bc7db85eca47f49f491f8630a56712bc99e52b18dfa0444a4152af89c211da4e9c06913a5486602f9218a50314ac55d41758982035c0ba92809efb07741b88f7ca49b038c97684db0d764932956c0ab017e1402866c39d21830dfc1bb505ba19a416c34b90c0a52309244774ded9bda000a943c74520461d1a80ad01503614a160d881bb0b32455a80ad01502fd497e03082dd0ef549760718500902f0e7410c46618dd61bbc33045f787122db438785f688b314ec8ae881708b117de1c4838516920e045a0838f07122da45b68b590a76141c2fb941507122d641c28b4916d22cf41c08b41065e0fc42008b750c0a0d6418b8237256117de1c48b6916b22db42838b3d07022d0419786fd0e6a2ddca268b7524ba0fc4ac185f72205497629d94b29aa709143408d52a48f36d4334523d8d02412a840c7270a6e420291ac1eb0aa24d325f9d23b246a2fcc612523b9556559455a5189871e4624a7252358ab6559a90ac6f929c1463e0ef817aa31b3fa48c28bcc922319fc488518b862e53aa770c4ef0d951bde37b8ee0a2f3153c4c3516d90d61fe40f8916d231545d63028358a2db))) (q (ReplayFast.packedGroup 6 0xd8c0a885930b1a116c2cc83e31132060c5a945a796a214dc36088cd2396169c7b6838d0b2a0d8c0a8954f0b1e1454ab584768d833db41c688cd23961aeca0a840302b2330235dc5050dba27e4aa74159916a20ec28382ed02b118461a08cd487270c5c965434199c22baca568c0c817727bc054894713f61b4c2cb86c119b602ec1a085a30b7233e41388ce71242141c42681e7269621ac2e88d0507262edc14294270d720ccc4ef4393820a11ac9d3960686830d041998cdb0b2e0e4c2358bb704e2339c283870f0c22277c68243938b2e1b8c370858b0e861b5c6824341801a0ccc4ff8597145a0d043fa8d03148617e427a92c51ed61aec3a486e9176e1aa4aa781512856341205dccdb192202ec67c884d116a1cb4435883b0f9e0e4c2d1827119ce24842e8924f273a52340f384e916b204141f884bd274e01b46828bb7050a265a1c9c8cd2396165c1998bcd02a2163467385050726341205dccdb0b2e02ec5ac87190e0624743f685370da91fb60888c128177336c648838f01762edc68287ed0a0e339a3f6c5fb050a1fb205dc5b914e6444c37080ba8e33324445a88cd23960ccc5e681512a9e141468285fb110d1b064fd86c104e2573a36bc6a916ad1b0600689fb0cfa02a436985970b72252c36b8a2d148613d43608f6b258a228445186e90e061d2444788bf0b161aa438c845b17862382521c5b913ab15b42f646c1801a28b427484f50d824b1452146d7815227bc36985b913f619f42cb8c5b0a6e17bc0f389d50dad316eae789fa9873165c35b846f26be12d40cb931896af116c5064b518b2a16e45ab46d393f62d443694b57923a48ac3748ea896a327ec5a88947116a20ec5ab8ccd19f23c2c6734b57928e09c485f4b5193f6284c0548595128e333411a90b1116a340c41d8715123a14dc1768ce6942719f48d149fb891233523fac00d0e2a37047b5472b8d4a4d8a1f5c403270221ac45089ab2a4226f21a0c00d0dc21b8c2dc8d87145a3daa17dc29f2bbe0bec3a2418d8712021464b81b908b6549208dc5a3220d02a605489470236284c1a08c5b19aa2b8c6028cd1031a4a445d4418d8dfe0e143528a7321e62d34669810b03d606321a0c7f513f629441f58c09175a2b9c197810f04920d043eb887d214233ba1f5c9470152046c50987f513f629443958b51152a2aac53e83eb15dd2d465a88b7f17562d3c67283eb87d642825a8cb3116fa19c4603810d0d0209046f891b128851cae284872b06662afc469872d107e1f6c56c898b292a2a5256ccb7d0ce21a044ef4abf981633dc4f6c6812b311cae00683870b3e41c439585090e22081c94589ed2aba3db44ca85bf06464d0403e87e701e645ba528cc0d15d62dfc67049fb98c22fa46328abf0bf6043c3e347f59426046c37f80a9070a1a9453990f314a22b644fd86ff14e6251c28487f516622d3c45a854b0bf62d5a56ccceb16aa33cc91a8aea94a31bfc5398b3f17d228e61968e5c9427284c51bccd5247a3012509c11b015228dc51c86810dfe251c6758a1314e6322c5d8838f1e5528e63408c60946f046c054894713de28dc51c8a51172a2fc4124861694a31cb43ed958d293e2df251ccc8b176230345d1832f0d5245ec1c6934c946f1bfc5398a3713f730248298b508feb055c46687f5239627ea51bc6ff14e6284c23f8947146e055c28488b7119a1fd43ad88512396168c9a394971eda1aa41c6942f0d864a241b282dd17e205d41f14a378dfe29cc513d23d1661284e6458d73181a2d540ab918c8c0318046f849fb9962565a4f7cc61247a2fa24f6c00d073e0e84501800d073e0e841c682071332168c2de90c502a24d023f6c33306c21fb46cf888693bf17ec19a940b22061aa4a29411b82361c2666a86d399b60c4c602411b82361b4c675411b966e251c08d84890e123414a7083331826277c28e918293bf234c41f8c130a125374578498f8d4a021416b4709928e122437b90bf0a7a301a37bc8b710fa1bdc51c91268def1bdc28e90be89132cdc67f84890769046e4a3811b18c11b4e678867d08131c2420493728237319c08d90be8c034b9444045a7865e30122b7c6a9141914ce2308b8489133f3467f40a98152332c6638681187209146014405801a36fc1d089c729aa14ca0acd34b15c2043c60140a9928e02a40ac8cd10ade33bc0adc68129c105660548489128e05643378461119a283442886a90da6525a0acc0a909123364a6f8509029f505429b94710cd64514122814e815312244c7894719aa33f467584610a1227b446688b711a654dc88491cb111a20ac3ad887102ae05640ad85a3129a2d54a4b8cfb0d5202a44f7869905120a1c679860112b2169c9ab92cb080a032c8d749a989de427a4c7cc6518c2316c62f866f8d02100c230926f2a422e12244c489199a32fc663867d13be1c1c6604489928e12246688cd919aa336c230866f19ae1c544668a0d10a21aa43a186d38b464394667466f8cde2532244c94713f6284c5138403091233c46fb8cee8913251c4fd8a13144e100c46688b7116a223443e882b117e1b4c7f8846117861ae424446d3880626a44658d050da6263a513ccfd19fe33ac2308509119a54dc45b88b511a644248e5888d02a2055c415883b10e2168c5aa89ef19e6153c8bc8e8926ae04140f3806d036127be00689ef0e2a) (q (ReplayFast.packedGroup 6 0xacc7b6917b11ba1c4437f962506fe150c2df86651876030c10483cd1132149c32346658016056c1ce82b31eda16fc2a1962513f645ec46e87110dfe0dfc68c8207251626544df80c305a6036c392916f2bde4b6c079952b0a3254f433286b685670acc3844a59873a54e4a8f87448e3f20647b942e5873a0dfc3df82e50dca1b8486089a12a721d1400682031dc6038c03e91951b761c7a293ce8702f20ce4a9e42d38842149c2df82d28a8716e42a145278b3a149a383c707224d0e4e1c98ae094a3300c604866f0ce1291e66f8cc515d2274e0958f48801b00344e94a43801a376a4e3c00d138d289e00692cc944700346ea4a21801a3f7250dc00d258528260068b8a9407003494349fb801a4d0a4fcc00d1f6d266e006899a8ff700343fd49f1801a36fa3bfc00d0efd27be0068b3893d7003450d49e3801a46ea04dc00d0135277e006953e82db00340b64265801a09924dfc00d2b7925de006961e92bf00345114921801a3daa470c00d2bd5232e00693fa852b003414a43ef801a0fba45cc00d14b1226600694d4911f00349624873801a4ea2424c00d23711fde00690228fdb0034aa347eb801a30aa3f2c00d1c2d1d7e0068a028eb300345cb4719801a557a37bc00d12ed1b7e00692388daf00349f646d5801a4f02369c00d27ad1b060068efe8d7700349a24615801a26fa1f5c00d26810d8e006913a85db003496b42d3801a4942061c00d018500ae006802a8443223c442415b946e251c0ad82d3191208840ad82d319160acc37f800b0f7e32042018fc717e10b4e0ad8c8b0566002c5f882ed15a6251c9c282d285db2b4c37f859d084632042018c8512fa20f443e8615191a370437f859d08463204647866f190e16e43fb42d396860434a218c8482b70bb40ad894706c6289c55f81ed05a50d8e176815b128e33cc6b988b510764e74670419383da501a0adc2ed05661bfc00589470682056c2cd834711a620fc3d48363032648f4555419383d204340c99443180e535c5d5436394fa2d3ca568b3082b7056c1a0431f82220434555415b928e234c41f89f10806056c672831f15dd0d066068d73128e3fb2176c2b30dfe002c17687bf0682251c4f5868106c648f47d18c0a86c70fac1b1439395de19bc57343418dfe002c3df894719e6331c469884d10e222841c942ed8566002c37f859d0682108c4a389f111a620fc1768537292119f63358fbc85db0bb45fe461188062b822d3ccc119ca19bc66e453d8cd6291a29ac8b522d6521c7f48237020a4dc49d3830514dd12260f690e28567251c24482b30a6a48f460945358e0e14f49f8895f26e5149e0068bd888470d1c0ae42b399ce19f437b8c06829f16e4aa782b30b1d02ee50488c68017002c51b40a983d2042c3ac400b817602a40058597029e1cac4f78947084622d48b585270a6a525460345358a0e0ccca4a8ad88a4f165c3958bb50d0256645be442393de251c5d88cfd050a1cb43e79573047e3032110c8d3107e2d0c5f88111273a32120a7c14f13de251c2118b430e5a1f6ca118bf0829f02ec005814f13de251c11084230dfe29cc5ca929117e1108e4a389ef080f0e3c8c342218dfe29cc6458cf317620c54a76872d11a613a43e7883f19c21bfc5398bb10a7252349ce91bd07e204140f384bd19fa01b414282b0829f02ec054800b13de053c4a386810e2216e43a3838d0b2e247429b8221080e321457288b9169d101e38885b90e8e0e3491686a90a0e50bc274927703ce0f8c56984231685088638885b90e8e0e3437f8a73044232147958baa84431c442cb891d0a6e16e4a44922d0a0e1aa44a585b9109a50bca0a88a109d20fc4510927703fe30e20a7c7110b721d1c1c68597123a14dc37f8c8b19c22bac283842316aa29cc5d88315075a1fe47b08c0c801728dc00580bb13de053c2d184070f6e08843084407928e331c6798ce109de14e4902422188061a046a983eb1815053e110814f0176002c4f78f6d292e13e420a87b70ad24744896947100a20ef4327840708061842203cf492186432485e8fc120ed088652889ee8017053c20a80bb0e2227bc05489470b72252c2ca922d16a21d1c8e88537071a0e842d389e319aa32fc6678ae30256149c5a686c10015055698c858e80171c3c199812b0b723cec79a918107ee101c3ef87e50ebe1fac42486bb2b2e0d8429a8fdf0dbe055411084cf00151b065a68ae30e4a301408f868102163922293c387040e258429384db09fa1c9406e8c0520a21a041228f148b4f2d4429b8a510b4e18466608ae116fe300a2d3c4030b4e354c60345a788061c442dc8747071a0bb441b87dd0666354c8c08aaa8a4f00344b0816d0aad056600680bf2b52286a0a7c0bb0152251c0ac85b9109a21ac45085270176184405481590b72168c4a385a70a6e51c433589eb116a21cc20188cb29c21b640a745a7916a20ec426886b13d60bb44d58cde82b3184405d89ef0152251c2d3884d10d622840ac8527997e320c1c98cd282b318444a380a913de02ec2d394970d5221343fc8f6d071a056429b94710cd650bc1b184ef0b9e0ebc6404363998a538467b4159928e02a44f780bb0c22169ca4b86a9109a22840ac8c8119121a044de4159815227bc05d8611128e169c0ac8cc1116e20ac46691cb116a20ec7b6838d0806505429385050dba) (ReplayFast.packedGroup 6 0xa40358a2708f134567ef8d3307f6100468a4fdf87fa10046844cffa1be33fa7eec1eb03d232da7eacb2103da2b7a7e6d4e923a53f062838c189f6f1a0c1674f61a45e4972762cfc11ec13b0e2fa85ef01c6136427e4e73a8fe09cca3c4e49a16e112485741439ce6051c0a18e489cd73f3422b8fb69513098c5444e579bce10f46f280031cd6061472b4e6d9faa3b147614e6b9cd610f47364fcd9f6e113422990c69f97009c20d4f4d9f8a050c7a64fc7a50a0f327e1d3cf1eb53ede7db8449089e436a6cfc4e50e8533fe66684ef19f12ba64478d9e95c32b842778ae88d8b1b141398cfe95ef13c42768af69ccb209c0054d6d8e561a5231dd031028a3c6231ccd6d1cc918de31b86390c76427231bd02b0c6e40da7e0c453089a40ea7ddd02b088240ba7dbd0cb08aa430a7dad1e9236a0f327d9d47504e609d47f94fa3a01e110480540b99f4609d405c4fa39d2a04fc7904fa1882a22ea7cfc62711753dce89092229ed710544134f639ff611047ff4f61a07a112482342598c4e0962153cfd11c160a9c80b4e9788863a5a7aed0430882411a7a5d065087a418a7a4c6531b693cee83a82751e6b40f421e90429e6702b405e820c99d30adc6744f1789ae497278ad21b0419140e2818df09dff00bc01680028e3b033c0fd415382a61c7277bc4d90bdd3bce07193169dc7435c867869720c1209e413948129613aa696393e7292d3a468e895930e8d39967329090829f16540a748a991521b2a743d4772149399621e9096986f100461b90569223011c8988dc883e724440f991d89c9719dc27683fb08b138ee2cc81ee9c4b009c0bb4e2386021d12149c595052506364c38df9020a06325e1c06900ca0b5a3e0d36517864d2417487c09c3f1bacaef8e170e89123e24784b49c3316e44db4dc5880614ca6dbc6a31cf130a6122948698230b5c9ae82d894f729ec6e28ad68b4f13c49ac431f863e169c5984bc998521aea59ad4a31669056605e815882cb04dc09c80fb02c905c60638db6803f007c0b845bb8b2a16ea3aac6fd0ea926561ce8994816f512c05b44238b3e108a529c385179127be0638a52804300844f743ed8dda0fb20fcc0d703f128ee3758a3a809b07740264607804e3042208c607082137a602f8de89c2f0dbc7f24df78352047a6f9c6fd29ad0d2638683488fdb58943f643efaab20fba61dc0bd187536de01c92f28b5f072c2d74c3387f630ca094c0cd025105060178140869f1a341a74dab890636da4f7c01313dd2d860a58daa8ea30354b254101838a0402002c1cb00090fb61f6875096bf1bf4a5c41f9838a07e23c2c14b0f0925deb118976852b556414a489f8e16227a59acf9f1669153e5b0854f16bd0ace37482b294771bc451d954e8cc7577c3314def88020ff4579404b8106012a369c3a507461b4a6f5d1110e8d37761ce8b529bb7081c2ce916f01e6572a0c6c3f1031937561c181ba86530b0c19445b78e2a16da6dfc39d1b61367e99483cc9ae7136426d87428cc31bc43758dc70cc105c61c0802700220a5438c829102e2030a67fcdf31bba37bc7b14cfd866650aa50bc509142d16ee10085ba891f005404343f387e6123a66ac59519a9320664082d099ab1b9c66a4cfb81b20b5251dc5b91efa1d1a293c37f0e2a0e7451d85432a721d140ef852699ef0374a2f4cf38e021a848794ceb931e05a42dc8dae99bf348420b4cdd823e000a66ac6ed0b723ff44634cd3871207ba667cf2725921d0a208c4112bf1331e8a3919904a214641144cc5913208241c283cc996718149b683dd2a5932c62ce915e991f288c2c540f781ee346a646c0ad25c1322e19080e4991316542ddc5bb0be12dae056808896c32dac5b04c81a8be0b52228c6ef08a218b2632c11123a531862ca873898bf00a400a825498b700440454c399b4a022cae54c2b87ba54aa606c4d71b6924760f280c28b6f165448e44738b6e162c6c3896108e650125fec4e7137d2fce35a86b301852f661708266972f0c145cb4bb189de33225cbc38d16a904f609e953a9717166c2fa4b7f871202142cf81b696af079c4584b55840e08623fdc20713021fec210418d8b3e0632339c7bb0ce51e560f585450f292d4eaf0874496a321dc446959a969f1c545104a1b94361d0a5a1c0ad26292ce6ad48dae961b319c1c78c9095cb1d240eb83a695b302bc05f820a95a7080c0fe9133001a05bc9224abf873a0b2415f8817032e491253ec20303fa0ef4aae9445018520b64168fa1028a3bca537c23f04823032528d31f0795291e26d84b4946f0efc50147c78bf21f1a4fdc0e5111d27ae4f589fb0906120470f49fba11a121c71149eb9c4a427c242908e932b58a4447498fa2ae1f9c2df874680ab01540dc494786ae0f423acc7e72b951c262de85bf073e1d62332c2850d5655a493f93528a8f1c3c2a343938712263a1a0cdaf025a1d1a172d6211b690ace37686f1248d056e4f5861501860374997400b946e002c0ad839d05663db42d189470cca0b941a0870917e60e4a384c5a70e1214dca38866b20951c268c186dd2695169e18f94ae8727302c5988aab03d64eaa172c6650016056c159839d2c4a0b9420a8f6d0b46237458685692b260144a2280ed137e170c38489950726291c88585a6932b33cc670910b15d51c261598a5118191996005815b073a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26742ee95ab1c7647c42be823319f5419683e8c8520c2338472a839d06fe49e45d581ef250a0f348328ce70e2245ec7b68b530bba2b4c799506599ca39548328ce2a50b339483e8c851caa338c182831b16a61c143888ce6a4f3395467182818cf20c4413182812a3549c619f86dd29b93d461878f50a0fb339472a8ce30d561bf433c88a4a0c3183c0054e559caa338491e8c06a0371bf4426500986223d4272ace5517562ee46034e559caa1a348044e558d46181480d95f30c56459c11b8c071caa339c389925b196539563448e548f9354743e4501b801612dc804ce3919cd3d4611f82ad24e23d427d1c4b700153bfe220896893bf0c5c4ef4b9f9f46114c80449df86222e7a4b4ceff00b1153e2a7906084ef09dc13f896884ef41f413b901a84531bcc11480ff13bd49ce06c945ea4df018c264877aa4d71a34af952279b86489a613cbc7047e309a608c04900863042932c0ed0535498673593031b410a76076829c9f7f113c7df47098b721c2292ec5070a7652aa34bc6970d8d494611f88eea48f1a2c967523fa27e57748cd84b285cb0b948a552398dfa520a91acaa5050a2b42916d1ed2bfa3fa2764c0411d922e44166911ea24b121c89288cea45712d499f926b036a021a882c64f27cd3eae260848111a10dc61b893bc9f03200c4b24f098f16203429784cf1f02235271bc03300b258240678faa892b5294114437d892a0df24fac9f511d609e413a8f08933b075c0ec8f6c828b052c4ce81451c6d373e6e79104a3ef0c5c1888b98999f0fa466749f591d614b44fa50b7a78e0bd48fb4fb78bc254a485b4c0d9b6a30347db5227a2f636cca4b4fbf888a3efa86cc0c1244d2a5e54e8a9708c22a8a7e5d225017a47ca728ce09029602e26ded5631c420b3a664c0111f9529a653484749983394486c4cbf85ea45ea5a5c797294245ea44dcdbd169632fc664889b19813c06131812b1c6d39be737813f1e013e667cd84411f313abe758843d1d5d488e96393e70e8546560719194a437136ca4b5205ac062a923bec4e70ef947d681584cf20653d7e37e8f5e8e531a343944fb789c617c268acd15292d182687d8dff22f50f2e7db83ca849b1a8c304824d0c6133ee67d8c80a3e3165c3954e4b8dfe29ca421c4251c95143629d88cd1746210c354850d293102360468aa49a07340c6a38d35252e345a046cafd023e41cc04692df151947a62fe8f688b4f19dc2d351d9a82e3902870c59f24f11f9613494a521c112e63f284b8a2d307548b4505f860a417a8e4cbcb02222cba7dbd23707913a6e61c8fb69bdb01fc0724b83848a09045c14003800637b41548e9aa38b09041228a8ea37b055c61e51bb961234c40f58b68a2d300648b48134a3731cd41e84b8588022e124d8c66d1899246e283853b1361227e276891a8b4f169c9ad889ea3631be48e4518d80d2019416a4f178dca29ca051cf170145361e2cd91d51b0e030a887c069221d45f604283890b3e4e9c8af81b688e71ba42394bfd8b824e42532d14b2232138c4b0496b8efe25aa4d0c387073a2684532953917fa1d128bcc5c10d6626da8afc0f31a3541ee96d8d1b26ed1c264c08207070e258451687f509ea2ba2169c70906360b4a32ac02920f5157638b855d0ca91c26103898108422d5414988170e11157e3f4855f251130e6953905082b3077c0ac475998721d643f34225844a0bea308cdef0c21387e1188e1e87db13841f64ad389ce2b4a202c385080933160538cc485a72604169499f933e01325b1c1bf16c538967129404a27706ec0799156a26351843a1512f91320b42893c403284935a64c0859d08e635a2888c11129b1440e0098fb4a1bf0c4415a50db870e0d5c1e450d7ac4229a2867c38728b138ee1c48e3a991f1f9464750cb8e864c9c4cc50c9819a47c277bcef70be9316e28387548eb3316c3ac4c39840e16741c38c38a18f344491f50c58d2657ca3acc2070b3a376c3ac4987ab0e157c4c350c189da55c460550bf8b7e030a85ec73705b142de2ca858ca16301ec93950afa94a465a84ecb1d08c22bf284bc4db09b21d2283ac31720e92d465a88df0a12331e4635853918dd254641c886b11422542194c041065108ce11982faa11f0e7ca22508d9a2650a4684507788c2088283ac311174931ee3408c7a8c0717f40ab86028443253411091eca0cb5794a6091ec9833141c29c8c189db30c5c76c5063a852344a6adc70d0e1e351a65ccbd300e6342a5bacd5b16ea07b465c506196e62da429c8b6ca0a70e840bb49fb93f60f3244dc2630256226a825c3332899410e8be8a4ea0831aac7b4503d90a2439281dd5a31169408e18293fea0434c3c3a4500f8026021a306c12b0c193456a4486b695f30fec57c42359a2a08d2175c73505d618c4033895e9ffb11847164e59979634240398b689bcb379472c80029c4709a487d8e229ff717846f54de7888a379a12dd10104b61d127fac1d70e8d3f868ab87e703be1d227eec17b03ba077c3a34e778b863f82570caf715c1176e6f68e7687c30f842ed4b4991062332321c5f90c8507c67ee8b4903e22dca5a4cadf1fba2d227f8cd05199a11846784f9d909a1cb43fc87f32879198e7ce86629ad335a40614dbd9cda04fc6de4fe5818209a26dcc13f1b713f567958ade95d73f54546461195c618445754fdf802a) (ReplayFast.packedGroup 6 0x3d5e20c902f0d7a1afc81b96652069365e20c902f206613146b380c5015e01747ab8f19039e1ddc41784f3090e365a7abc419205e40cc26280c5015e02b40538f571f4a496480c8fe12047486480ed3b31ef53fb635f9037063240d27f0cd67083240bc062882f09e61af472d8487206e0c648144f71805a406402e8419205e13146b380c5015a120c86484f305420a944178d25202e486413393e11ef60dcc8134f5780ba10648179033098a04047ab4f5d85420aa41528fd126ce405a7abcd67083240bc062882f09e6120c76bd13f2059384e950902a9be73a346c8c65f2059359e6b380af1b22365e95090289b231064224902e9acf10647dd4d479a8e1de26adc419205e02bc23f84832a6a40b222bc44d08ae110c8149035063240aa32fc181030a3dec0798d968833038c20c8d81193e13a4335942e88cf241c80b441981ba382c01680e11f4a031420c8d672066119c4a0865f00b2355e8f08147241a3a3232fc467205613446b3903301c6406417180dd1c1601740708fa5018a1d8c6ab8777037e3dea233cd5b2062359c81984192052038c80c80dd1c1602bc055914b0cbe44fc1e98571205a1334242846710461dd418893329acf03847d281c501ba382c26980e320320b8c20c90291c261d9c0558d631282349488c913f205a4cc415091989ac73e9465dccbb1a0d356e20c902901c6406417180dd1c1600b402e80e11f4a031422692a90ec6356c81984d3038a1dda6adc0c501c6037470580e11f4a1064814802d089a4aa469287650ede40640568d571ef606144f78075202e0a849b34d578eca1dbc3b184192052038c80c82e301ba382c016805d01c23e940628d570ea21ddc81381c11e3203e46ad8485205a161ca82817f030227bc6afc373202d356e03c8077054a06049f990169aaf02ac05680a709a21334815902d14ba161c3af914e883310c481584d101c6406417180dd1c1601740708fa5018a355c3bc876f0832349262fcc4d23c11066024802d1cb6189c20c8c5f054201e423f8db89aaf03847d28d47837e070469acf7b1a2f4ecc78c44198832372423f8d039d7e3a3265ecfa51977478463ec147189b46a474642238446496a5f2c6f911992dde4638fe096af1bfc3df4519a332451c28c4673862209043394601862209043408600969b06e414192f49447288c6c8802a964b02fc2e18d14937f1c943db8fb2849b561412649178642094c7f347558e261c9a18fc31f15c62d340858c0487970d5c1e545dd922e1774487455f8d560f6a298c6d5001a1d121fac5fd20810f8e3808a7287b738e465e838f18fd0e562cf870108d500ee01d875518990a560f688010f560ecc81190b4843b07a46f9951281530e3414a403b807642e44df88b4807702a463e803b01da42e42988cbb0a6a313201dcc4d07c6157c6ab838d1a8e143c37e859d015231f41c18d5b00760de40a8821d015231f46b38f5d2a6e345a10eccd31ace57ec6b1403b87c614c465d8395071a356c2af8d571a8e143c05481810dea1bac3a385a3065a1bf4091872d119a460c88383db0fb6214419e8577043a00ec1fa455f871a02a463e94fd0de222ca1f1c53119760c5c4aa40a996ae02a41c485311976313437e83e30e6623bc11b8f9c87c714c465d8c4d16ae02a41c783890dfa23341f1872d2396079c2af40a996ee14c465d838f189a02a459247d5871a1d1c3a285a30d521f541d586c696af2f949288c4c94db04145ab497b8df63fb22afc7db0abd231600f80c302f20a449224531989a14c43aacb77065a3dc2298c7550a6231f48328385118a02b4060829106360dec47e8b5502de345c27f8d5f1aae13bc4bd8195164a4ecc6b3847908c23d5c09f8ed692f74194462831b0a62205c63e48c58eaa14c463e9065118a02fc0b3901d0dd61adc3a248c592f61d542988c7d20ca2d4c3709355118a355c6a3850f0ab221544dfc83b1a0525ee3aa853118fa4194536845b12f6359c6ab84611a2e0a2c84b89be8eab14c41ce8c7c8a6331342988b7706663dc2298cc4d20ca1d543518701070a39e471d8d351abe355c2988b248eab358c6b38d35189a437c6ad85fb0eaa21dc85050df8a0e351a2a5c50f0a9542e637e8c4ca0fb546c11f87d70f96437a832cbe5177231327d0c1e721c53dc672e8d349ebb54640ae8d629d2f033c8d64db98c4e10526c3cfa1001527d64fa8fb28e63307c11f8bbe8b1b16e4352859b0dc61cc4370858d118e1d1c0ee83031b0e1d7c03f8f7124ee037c16a4d998d2a36621fcc3d7090a36a41fc8076923b136448e41038dda1bbc08149b1936231222edcdb90007000c2ed4e5580c24b8a67dc00f0046105a673ce971eb93396357846899c71cdc1dc85f099c305b427385f0987f47245c647ebaafa1faa5f1cc3f2bb22f8a61fc245187d1e9e3d38a6a990b0e1c62ec70121c11fae350895f2b021faa603d1eb0fd11ca638987289757181434687132a5a46740608301229642e233ac71111ba54e437f86a305fa38fc95f834e85fb0e741bf86a30e8a54e45a9822f015a0bf41e682d5035644722eed0d9045d15f6087855122da1f4c41c92708693301c1a4927917550d2672a8ce30692339c33a91a2869339546718ce50bfa41942be838d18ba1aac33c83488afb41f4642906119c24a147b68711070a07bc3518701079a)) (q (ReplayFast.packedGroup 6 0xacc7bd81291de23f3c0c382a105523a347e880f5008a282494683d30c1e526a094c2b31ef602ac05680af0d76382c20c902f014e1b5c80c80010dde1bac6c180191e3218ec09f81c70bc23a3435e90370e82409c170812905420aa41528fd1202e0a748aa4129883240bc35e903700021bac05586ef1b06006478c802d025242ec815902d2aaa193c72d42b3815602b405786bb1c1610648178487014e1b5c80c8d67029a22747e7876d0566200c2f0914f0d6209662b8825885674ecc31d414d80021bbc37586f1015a360c15082a5029909664b2902c829b434c80b407f9ace341c70580db193d0006000807f1c15027e3b588351f563b5a000c09f206202ac1598259014e02bc00080ad029a3e9436b90191ace3d747e7430b9f9e0a8415482a51fa2405c02489d10c4e0c2a3abc4c120590ace31d814b1899096623f8258829b00b404f90310002359c20c902f0b9e4aa40a687650ed21dac3b787b3106a2cec7bd87572052218c23f84830565218e6b38419205e03140558ebf00ee13cc74684c11b211d5e04f9031005a359c954876b106a1d943b78419205e173c00080ab090e3c447d58ebf1be5197e32f8e8c8e7735f47bd45ada0c2103204fc07f1c16027c81580011ace02bc05680a7025e3e9436b90190b5a0c2c692873b0cb640a239dc237014e02bc0568fa50dae406420c902f061619ac0168d6707aa1cec3b8881110123874467840d0d7a1c2c321939b1dcd1cee05380af015a1b5c80c85e1005a031444e807705420a940c09017041e3fbc9f0465b8c4e002a2d6c47f00fe382c12cc419205e121c814800102c3120caa9902c825f382c0168419205e130c29b8d67018a079c32680e5025e1dc43ce87b1103e20cc1828d070ec60964814816109e62cec23f8483085b3dec159d5c72059058602e8419205e130c0628d810b8e453c2b882b3090640b42c38f7b030a06fc0fa81610eee0e4488b42b3818a02ac75f80771c8a37ca12ccd070eca201c3b1880d005a121c70e8ebf11f2279a03fc09f0002036c06c9019025e05d481480431a4a09fc81a8db900fe09620bac0db20321064817902b0986031405780ad265a18d435e86b7206d04be6ab8fa4813f000420c902f015e360c04f9035025e382c06d86bf203104be6c180af0002027c81a92bf20521064817848702ea406406f8fa505661ae481b812f0e76363a097d029083240bc243806d206a00046b380c50156360c32d9635205a12d426084f30b8e453c47b85710b0a1a247bd8d0b147a2d8c0978f1885673e9441988310ece1dbc62f8d0282eb000420c902f1b0602bc0ba809f9e924b1a000c419205e02bc6c19033000217347d280df2032027c815830b220a10d415991488617106481781758d7e40d204fc419205e40cc27780ab015a02bc20c902f0b9a3e9435d8e0b01be406404f82a105520a947e89017120e1cf204fc0ab015a02bc20c902f0b9a3e9435d8e0b005a037c80c84c51ace031444e87711022396c692830b11ae16b470e842d205218d431386908003106481790331ace027c81580011c161d5c7d280df203200b40ba902d1ee20c1c864417581be40640ba8419205e13146b380c510c613cc4188d250ede227415082a508cd218e20c902f015e11fc243886290c3482c78c475782ea106481784c51ace0314326883309e611fc2418487205a40a41ef92ae8c9b079c6b380ab143905d620c902f098a359c06290370c9a406406f8fa50eae40b41ec848309e605d44198831114e20746724757a06e193480c80df10c21d5a50ec76719752186326901901be3e940e28419205e13146b380c5015e1ab48929029114e20cc43084f30b6211fc2b88e34914f359c05588110ece3cfc6838c7d1e311d5e7d2805d083240bc6b380ab02021d8c6b1464d88321af48174001813e40ac8198419205e036c80c80010c9a1cf635e90368c9b40cc81680d91f4a071406d9019083240bc05780ad0c9a405c16e87570c6a1ada326c0db015a349415e9366800303647d281c501b6406420c902f098a359c06280af1b06000427986bf0d7a11fc81a90370c9a405c92f88a710221cf2326ca1d255e375c3268fde914f02bc1ea8863aa6a40a239ecd67083240bc06d90190d7a40dc26280c509e611fc06c8fa5038a02bc0558427114e14bc31a8f191bae405c76e88630b6215c4aed8474800303647d28419205e13146b380c5105e000406d9019015e360c17082e3204e40dc5a88477143a1cf47ef4b5181b6406416e901705c63f8481b409fa066365c5a8902d013e382c06d8f5720313f8603f89071a49027e8198d9716a240b404f8d67018a3d5c80c80df1f4a3f84746814703124b046834fe196a240b404f8419205e13146b380c518be1d8c3b5885d106a13cc23f91230ae216c262fcd6701563fb46834b51883240bc2628d6701563f8441988310ece202440e876f16a2406406d80df1c163e942418ebf18be341a7f6d1a923c12d4617182dd060a327c81b8d67083240bc3358319205200cc24083d71c66103413c8b509fc3359c20c902f018a13cc24184811c1640a406d901905c63fb26cbc419205e40cc6cb8e0b01b6036480c8fe10d7a1afc7ab9037206a40b418c8fab20513f867d28419205e13146b380c5105e00060009219203a4782000c833105e1d9c080800100b1) (q (ReplayFast.packedGroup 6 0x4b9c81380fd05424c6c3ba876f106a23442e38fcb078a03fc91b81bd03aa1de478c82e7027e0aec7468df70e7103fe0228fa5078a0a8498d876d204e026c6c181fd113203fc17382ef057640dc39c93050fee13840cd8e8d206640b47188f7a81ff409c066805d01fd03f60228fa525ce409c04d80cd00ba000407e81811e221db419182db01ff1ddc0e681c91a6903f60228fa525ce409c04d8487019a017400080fd106220bc40e832305b60bc417b877704ce405c81b81cd039240cc96c8f191ef6541481640fd91a2171c78a4069a04e019c034806b2c4a3dec80b84b506be26b201bce0b203200dc40490191c1603f401bc4870ee2227401b86bd05420a947e88467206d03f680c84870072204472d827f1a4a03f407f902b0d7a441481b40ff87aa130c21489e71c3a103438595b3110a1af432140fd808a3e946c1813f1e3203fc81581f90366009c07e9149086503fe1ea840d0c1e386c0d940f583663c6204dc4c7098a40dc3fb903280ff121c7a2407981e2346c814802d1282112489f902f22324ecc81688d91ef606041fc404583ce051c74691df23c100060558045197a01e470580db2032026c81980451f4a106481780c500fe405c00082bd1a4901fe0e285cd098a3b743d98d9c800301e470580db2032026c81980451f4a071420c902f0b9a131400086ef0dd61bc406280ad1b0608c414b90d306de3dec813805f075646aa03cc09b206601147d28419205e17342628d67018a03d427988310ede01e4016807680f301e474680451f4a01fc0558181030a1cea07ac419205e121c6ad902880f31064817809b206601147d285cd098a359c0628035031205848148d5b0c2601da022c09b2066000405780ab015a1aec06f8e0b2032011474680f50f3a01e415082a5029a405c7bd81cb04620a5c0c380eb251d01e607a8771015602b405786bb1c1600b403f8419205e031498d92ed00f240a4816847f1c6903d60228e8d015602b405786bb1c1600046b387671a0e04fc0fc8f18808b02ac05680af0d76382c01680df00021bac3788d67083240bc0538d8301ea011407f822714120f4c64f825704a2183c31382a12052121c98d880b081903fe06f8d24808b037c022407f8ae201fc07f8f7b0266382c0c281871f4a3a3406f8175008b01146924175800215c403f80ff1ef604cc70581871d1a03d494c4133800215c407f8f7b00fe060406c8fa503063a3407a926881ff01fc0c08419205e026c81984c5000202ac07f8f7d02ee409c1ba81d1202e04cc70580db01b240647d28edd0b9a0eac3d98cbd0e3904ce000807f03023df481380ff015605dc1ba9017013640cc0e88419205e131406281332032037c7d2864d2c9104ce000807f030203fc055817706ea405c7be902705ce026c81981d1060a0a9420c902f013640cc26280010dde1bac37880c51b0600b485d88d71a4a40b42438229205101fe20c902f013640cc2628001018a01fc705805d02663e9406f9019005a05d40fc8f19053a57347bd814d04b201d48138bd90ed90a76016805d0f3e1dcc052830700e9096606f90190002359c7be814d032a230409f8e8c83f303ec0d94175813640cc0e581cf1a69058624386131e2104ce04d9033038a106481785cd03ce000406280ab026607dc14e91e08267026c81981c5083240bc2e684c50f5a04be42e85b080ff1064817809b2066131400080c501b6036480c8fa500fe04cc81383ab05c207e481187ac82531ed40fb407f883240bc04d903301b23e942e680db2032359c06280af1e32478477787b10f5a1d9c7848e3700fe40ac35e9029252a193c81b409b8002359c20c902f018a04a47d282a9013640a40b08e3700661d8c3b287690f321dbc3d982591ef605d478891cf03ee382c2e380db229e40642b883ab02be409c077812e82eb0acc70581291f4a09647bd81831d1a000407a817524d1096604d90291ace106409481611c6e1d8c4018175000240bc05580ff02f23bb412c42b3813640a46b384190252058471b8763100605d47d28001205e02ac0c282b31ef640b407f81790ae225920bac1751ef6060404d9029000204a47d282a91ace106481780c502c238dc0198ef10ec61da48e78e0b0f321ecc06d81f72032171c1d5914f204e15c4099815f01de3c620bac181013640a400081291f4a0aa437786eb0de2359c20c902f018a02b46c181611c6e3bc43b38e0b01b605d403d807d2032434c52e9017205a130492f42a983860704813812f82663c6204dc1291f4a106481780af05523c6404d9031025e384a159c1890cbd04be2969646813704a47d282a91e3207040b08001083240bc06292bf2056130c09780db00864064185876724be405c11882b300c6017c8168f7b01fe026a159c00102523e9495f902b025e036c80c82a91e32070420c902f098603140b0804306161d9c92f90170566385c813430b8002349403f822727710ace0948fa5257e40ac09780db2032106481784c302c2359c3a887631a4a196c03f42a9800202ac14ec0fb0269058609480010dde1bac0558d8300324782094c0010dde1bac0558d8302520064b1c863a825304a481480a7015e02b436b901901561aec7058419205e0a7423f8160853b359c1854129814e02bc05686d7203202ac35d8e0b00021bac3788d67083240bc0628d83090e) (ReplayFast.packedGroup 6 0x3dec0c380c7000a00048148ef116c240bc81884d5039717ac27f4077805a3a340c3800103960724819902709be1bdc3608076839b43dcb15817e837b3c2468b41b3800a171c2ef81f7038a40ca0b0c4d502c105260168e8d0306052481841a99d7e382a0d3c00113c613540168e8d0f3a49d40d390190dbe0bd48ee41a7805a3a3407581bf0f3a057c2b8800113c6069481b81a722a640aa0d3c1bf00be134411641a5800a0bdc181901901aa409a0a4c02d1d1a06fc0a4902f019e3a4c5b0903320524afc88d902b0ae2110c7664141837e00b474680eb1e32033c0a08b610f3a40a40af819f8ae2446a0ced6432055035606a924a833703a429785b311a906160168e8d01d6133c00285290b5e15c488d9029189e2ef494d414d8a5e345a034c06907ba466c6e0914a829700b4746800503c607640ef8f191f4a3dec0c18eee813f0014b04803f0ed640b441a88d108fe4f0a034d0290b8e40bc0028068807f582490b8faa806700cc954403989be5524721847f1c160334279402d823e027c2e38005030200b470581a5033a3e947bd81bf007240a401f902f01ae07dc078c7b10ece582201fc039205200b470581a51f4a06747bd81bf035e027c0c085c7000a00046c18033019e07dc3d8876700b211344a0903109ae13f42568d84807300b470581a51f4a06747bd81bf035e00fc0c0809f007210c481585c7000a360c06781f70f621ecc3b380f11fa2575413c8443203240c475e8d8481e339fc2548d83240e0af47649019202e47d476e4039805a382c0d28fa5033a3dec0df809f0b8e00140c0902f01ae07dc3da88350f621d9c0d7859d000200e4aea8fd1243e41c4077832925f2327a077c47f093e1d5c2794039805a382c0d280f1013d00b604f81810b8e00e481480ef1f4a00b481780f10163031c0028d0701621da481987b3121900b60168f7b033e03bc7d280392052027c6c1814b2062361425384150c4618a45b2414b80ce031c0c085c7000a0004218902b0886341c3b287690ede1ecc0fb8e93038640cc81384d913360bb403bd01713de4062016c0ef1f4a00b406380392052027c0c085c7000a2cec3d7876f00ee11fca3940f193324afc7dd40ef807240a40c0809f032a07fc1038f7b10c200140e380ef0bc617ac819903125021e343cd95cd0ae215cc88d902c81df031c02e902f01de01e426184c11dae40aa077d02f018e00143b6876327a6341c816913f1f7501e60e387990eee4f2416d839706ba0e9c8134039818e027c077903100f23c6401c83f10302171c00280011de240bc2f58fa51dde1ec43d787670ede341c03b894108fe4f8a03cc0ef2062027c0c085c7000a03c409d90331de240bc2f58fa5038a07dc3d8876700f2341a077c0ef1e32052c7bd809f0b8e00142268d070ed21ecc59d920b1f49052e68b80ef8a6e00e40c0809f0b8e00140a5852d0a5640ac81980ef032a3e9477787af0ede01dc23f848514ba40b2077c03907e201b40c0809f0b8e00147bd81c701de053423f80770eda1dcc3cc87b302be3bbc2b88fa50bc6454c25a414d9ef6027c3fd80390302171c0028d81029a01dc3b687730f321ecc9e48eef1e0e2b520a6c487090a40bc81685e30526448a0a5c09f0a6e1fec01c8181029a204c3b9814b1e2201dc815902f02eb11fc26b8161800213f20a6c181013e171c00287910f662aec7778f7b032a3e920a5c3d5087600e42e380052a2a313c21584272a2240bc81986350142134481685e3206e3e9479882a11ba240641528dd7202d04c668380c725e1049627380c281fb20343c58427001204c2058c0d7000a00b468387650ed21dbc3d9807727a62cec23f842c813f15a43db903080d3027cb044045ac22158a00ec4430a5a49246834005808a3e9403480451f4a0004002902f0bd60074956820c803b01147d28005205e17ac00e8e0b005a031c00081811982140427c80c1097e135c26a84db08fe167c815902d206e01dc1ec87710eda2044401821108d240d44929265072a35b204dc4312055013e0698d83009e3ce498390271e5e405c64f8d250c4e380a027c0430002487c25893ad1a4900de3569036800b001400ec0451f4a00749338e8c803b01147d2813f0265001670580451f4a00140e98f7b02963c6409f8e8d01de075c81380fd0162026c066811f030207f4797801d202d00160a5863b006e40a407e814b1e32382c06680451f4a00046c1813f1d1a011c9739027024a082c912804f0302069c0d485e11ef61ce481980ef098a0014797902d202e0f7c17882bb0e320a6a092c0451f4a00dc81480fd02963c6409f8e8d25ce011c0a6864b0249053607e80451f4a052c78c8d83000200dc814813f1d1a4b9c81381cd1c1603341068181032a4c147bd80ef029a40cc2628f2f202e0bc415d9264829b033402e8001257e40ac2618f2f202e0bc4006877f206e40b417791bf27a5052e02292091f4903f60228fa501fa04ce9048f1881fb03f40c08037205204fc7468c9f0266406418c873c8267382c81580ff1b921a441ef86351b5640b207ec0372052406427486bd0d7e40dc81a83191f7603f478c813f1d1a244407fc6271a4903f6745831f1d1901a6818863b0296482c74640378892382c24383f109d201147d2803701fa02cc973806923e503f60228fa50136121c066805d1b06)))) (q (q (ReplayFast.packedGroup 6 0xb9c17090190572403c14c40e7805a3a3401c8fa5003e3dec0c181bf01d6017c04b809f00fe126481784a108fe0114814806b000a00046c08eeb036a0e0c06682db0186079481382ef05ce440481b40cd8872130c1ea80d7007a1ddc3bd91af0f0620144088115081a233c11e903a803f01fc25184a11b06007c0d08738803f027c000806b012e077c06185871dda463c00880870746007a04bc07f093240bc02290290872130c01c8fa501ae11fc0168e8d000a40cc04b81c50b9a07dc279818310663dec408814d1c39027e03f8499205e01148148439098600e47d280d708fe00b4746800509be11bc8198097038a17340fb84f30302060c4178f7b1e1243dc78c407f80723e940229029005a3a34002800102c240bc06b807f017e12fc26f9033012e07142e681f70302060c0448f7b002258240bc87630ae204ba03fc0b102c240bc261804520520f5403f809f0b4600e47d280d7005a3a3401e845b000a3604b04932d0ec620343cc8e1d0e1603342e386b11ef6017c07581bf030623240af92750e9a4394287832f0bfe45ca066c00502c240bc02290292c121da43d984c3013e00e47d280d700d600b474680010296030c16d80cd1ef6161c23c40cd80be06fc0c18e96813f00e47d28161205e035c0229029005a3a340029033098a07142e6809703ee060c7bd84492c121d8c04f81bd2055027e8178045013e40a204bc005008a03c4814407f808a40a421c80b0807300e4000807f1c16025c26a84990395025e81780b10266130c01c8097000a011481496090ec61e2c3b380d30002235481985e10d621dfc7bd82db00be071c3bd4097805a3a3407380e901e901fe022807f227e250203fc02d008a3a3403f8f7b030e40a401e8005026211fc0e8407f80ba00e40168e8d000a4c9478c80e9045640cc0e7807f10920b6c89f902b23ea14bc06391b680ff00e49928f19045640cc0168e8d01d201148148005205e02c421c84c300ef23542978793102a4b52022c039005a3a34002938b1c1644fc81581f9205e00240668189030e3e947bd8fbb12d21d8c9928f191e1208ac819403980fe40cc04b8f7b00ee382c818845b000200e481784d5093244fc8158443008a0604b068184808b14a40168e8d000a310471c90290a3a0114627407f805a3a3404b8f7b01d601dc70590310002360c03f8499093e1284251902f2052046404280d30f0a060c7d281d904c1046601680771c1601fc24f902900023a3404b8f7b01d611fc24c902f0232021c0c0800520624a6c3c487692c1104660168e8d2062147401e8447000a01047e896090eca201c8d2840f048a046203fc07f002a27a203fd5532052137c0168e8d012e3dec07580771c1640c400280010112060494d87830f3201fc7d284790c0e15c40af81c701e901fe0168e8d2062025c7bd80eb000a4a6c3c381bf1b5a40bc03f81e30281025e0a49033012e06040ea4097812e40bc81880771c16052481984df0b0e390c814802d1d1a00140ce8f1901d24a6c3c1880d2a2a58b4815419d829240cc0cdc0f90275052622d8097205e00e60698038812f01dc705800109aa126404b81812951025e00080771c16126426a94a900ee382c0a490330932135481881971f4a11dc2e5802d1d1a00141e983df07ca40a4815851d087614a404b41498b0e1e0203bd031005a3a34000806d006a01dc7d280c903120674004903302923dec2c381df2236278c814851d03363c6409e85c70d61066e2c39505039a05fc1c1932f1919052603b8fa5033a40cc0168e8d0312002481880eb037e05040f1807f0f0e3ba40a490290f5e446c3cd8f0280ff1ec40d34077a06201ac0168e8d000a031c89f902b0886341c03f8f7b030e2d8403b8009033e40a203fc45b00fe40cc2c3913508b601fc8198587227e40ac26f902f00120604a8291331e3200b474680050b8e066c81981d58b0e3bb4013913c8337130c0e7819a833b116c03fc0c7007340b48188039205e17242298005005a3a3401780590ed2213c89f902b1c7214a42b24069889a147457140398002087c818802d1d1a00bc0029029089a01643b1880d189e0672004c02d1d1a01fc004902f005a3a3401a8005007240c403483df03aa04c4460847f25a60a8403680011a4a4f9415341d5887e02c689f902a80d300e4002802d1d1a00d48179031205a120c229813080730024817802d1d1a00d40028039205a120c0988fbb08aa4afc81a831900d2525c2b340398a6e002481780cd005a3a3401a806d000a44fc8158fbb1dfe04c43b187650f161e648d2811701623e942778039206623540994039805a0014066806d227e40ac77f876b106a130c1ef806b0bc200e435881fe816340bc0168e8d00120fc40ea80b12066171c35894d118963dea004d02f00da00148148009087240ac89f84b500d22bda004d02f20523c443b88787000a00b47468035042240c4004851b044e0454114902b045b01a42b442299e221dc440488110eda121c02e83d51c3a233c206874d0e1608f433683312361089e0168e8d00ff03a40758d3480133c443b88787019a00d403f8009022d084678887710f0e033428e929b001201fa0ffc57100ee3dea0d9c5eb03663e920fcc49302c107560168e8d031217340584077805a3a340c380eb0ec61d943cc876f00ee057a0e8c02d1d1a) (q (ReplayFast.packedGroup 6 0xd60168e8d01d200cc8148007006240bc2e680d7038a001435f830d206a07ec18c87b120561e3c46a40338062001c81785cd003e40b4002803e806300c4814801f205a00b474680331c16121475f876f007100ce01880332056250401a4033806e01a40194035806a00b47468031205200f400381c5003e40b400280cf24de1d9c02c4069803e00046c1911907ce005401384d7008a4f8c2558d8d034205f44f98086808b12b426e938c807300d400f902d000e132c0e28063019e1de201bc037003e40b4018902907ae001c0168e8d1ef615cc62587a1104636a41fd8ecc806f00b47468031205200f4003801f205a001401c8f7b01d6060c2b98037022d00e60678039008a3c6401985e50b8e00d40168e8d006240a401e801f205a001c26581c50b46018c0028e970ef606043b390f700b2162c4a085152231011601980390bca171c01a802d1d1a00c4814803d003e40b400384cb038a018c00280011b0603a409e806b236e0604705852f20564464013801507ce05f40448347010d00e601a801f205a00c481483d7005a3a3401e800709960714031800109f2140423f84d7019e1dec4048941081500ce81880312052007c816800700c6132c0e28035006500de7418c4a806b00c48148d83006a113c4a0903509ae10d43278653206e36d417782e9204e385c80b4035806200d404a802d1d1a40a401e800500b21da43d985690366060418f4035a05200b4746800500d240c2018c007038a00b47468005006a00c478c80391d421e3c3d8804505b6025401b4045800e00c478c8039005a3a34074801f205a132c0e28063000a033c8db40398a5e026a018c035003e40b400384cb038a018c0028d8300723dec0ed80310ae243dc0bf80451d2e171c3df84f8808b019c00082db0186136c81b82ef05d2357c8134031886240ac01c8f7b03ce00c400f902d019e00d400384cb038a018c0028e970ef2171c40e8e4508fe13e2018c0f903b6019c016800105b6030c26d903705c60bbc1749019204e405c97e837327e60e1c01890148073033c0168e8d006a007c81680070996071403180050ae6312c3cf8799014a1eb416d803783ea0ea418492fd203100d60168e8d030206246208e0a800f007c8169033000e13248158035257e40a201ad033006e007c8168007099240ac260902f099a40dc01a9031005a3a3401792a90ed21ecc3b288070ec61ef405084bf000214741eb840b08fe121422f845d1c163b340328f7b03be0034061816d202e069480c8181276e517c7e84035a0624afc814844b0071001e01a9037006e40c422b80068073441481a4007806a40dc0039027038600dc8189033003e40b4031802d1d1a000401780cf255202c43b2876905c20b9c3b787b32032003401c814b03be382c2e78f7b057240bc0c18b611cfe40a201cc1c3005a3a34002818900123bec06a81f5054240641d48dd0806b001c81381c3006e40c400f902d00c600b474682ef008a382c01a80c9016201fc8148037206240cc2218038808b01fc8148037206600046c18097008a027a058d1a12551025e03f9029000e409c1778037206240cc0008d83012e027e81784d91cfe3104254838909ba447c27d40978386007c8168063000a000406b85cf2bc646b441a818101de4cf203fc007204e0bbc0e180372062007c8168063006501ae2428d6e8067113406791a10065001e01b90312066007c816802d1d1a00040f2806b09b21b5480b8007205200f428e83d7089a033c01987650ece201c20584851c1601941b190371caa06fc0e08f7b03363c62003c06b006e40c400384430135001e067802d1d1a00bc81981e5000201ac26c86d5202e00dc81892a90eca1dbc0038e0b031201d44f782a120320bd498840078eca46943b187bd0ece033c0168e8d005e079400084d90daa405c1c6801f205a00140328e7f18820d8c48e82ed0542060481b892505b640641468e55051e4edc00381bf253d01ae01b90312066007c816802d1d1a0014000902f0012035c2e78e0b00ca0d8c81b802f007e114c95490290ec61dac35e80430f7a20d480c80ef01164fd419482a1202e3f4410d828c808b40c4223843f205200e695f902a806f40cc01c80371f7640cc0008162806f40cc0168e8d000a0004022802f019e01643b2876f006e13642ef84fb08fe12a40d44037800a00b47469033005e033c02c87630f32007c81680392056132403180091c1601ac78c81c10eee00dc0ef81e51ef6409c1cb927480d740cc0048e0b007240ac002802d1d1a00bc06780590ec6078c01b81bf203900de032801f205a13241ec880d0852018c000877705b6030c2738036801300b4746818900110116000804509b201fc2804045803e40b401c902b09920f64814807f008a01ac2148063205e035c6a3863505b61ab49b0903680ff40a400f902d000a171c2ef803f205d01ae00f902d007240ac1ec84c9101e204441980450b8e177c81780d7090213ca022c807005a3a3401e801f205a0004022902f09b213ec23f85ac808b201c24085ac8073000411684e32539007e89f801f1c1600e47d2802d1d1a06240048045205200f4002816108fe2504098401f816200e47d2807f093240bc23f802d1d1a011481480051b02007c7bd805f01d606fc0c180cd01ce025c04f806b00020b6c06181e5204e) (ReplayFast.packedGroup 6 0x32141c3859f0e5e1a94384802b0f7e1ba437686f104b6094c0198037243a48bca0c8a37003640945138da52b4a0d5c01680e3138d006e3748a3705e6006a01bc033070e251c01986a5190a00ac38482530dd20e1c2cf820303fa50c42b582711f6600dc3a28bf3294100de44791790f2d00ce015872f0e121efc28b83870b3e50c4019908f22f200dc8d980130072012c1e6803f00fa223a025c20303fa22e201fc38702423f1a01cc037006645e484783870b3e00ac352872f0e121efca1886e9243a28dc00dc01b1aea0fac01684bc806f00cc8bc908f070e167c01586a50e5e1c243df9431190a094c374825b0a2a1bc43769025183a289c0258035243a28dc0b6802d07d500d648789bf1a4900ce1c3859f00561a9439787090f7e50c464282530dd2096c28b86f10dda06045a58ccf164a409409a8a27010600cc8b1935f1b4a06e44ca89c7124228dc08287452c6a243c35487251f6627d401b8039006a34fc8f38c30806b19ac2a083111c0e381459681711bf900ce37485850b121d0c5238d14805b28cc2c484b480573214352872f005602b40178253005900be13687151b8d00b6015916300fa167c5fe8c85005e038c25a84710b0e00b4a4b8f6d077623dc47f8e64805b321401683bb0d2a2d92016cdb1005900be015838704061c2464283d1121e26fc34a402b8e5e00ac2cf91d51cee2ff438486a5190a0e1c44780c3288a00bc8bd87110d520c0411789c7043245a400e8035000e00fc3358032807f001c3928fb2806714dc4fa8037006600e64a282410a8100de68f8b0f0aa234f201acf272c42363a019c0330ce200d42a08f251142390201acbdf0ce63572019c59f1be2140c43c845b114216440cb9241096900be2cf8bfd1cee475444780c3288a321434795d721b648cc1ab81391e7900b63a4822f21b500ae45987be803f0e4c9b886a5192e3bac734911305e239dc4f1401d990a0e1c2cf8253010a1a9464b91131e2e41e42378e771342226411282d4800f243c8d3800704fe09e48094007a10e09f47fb40058e6a29448dc4001800a00d48178033005640a40038fa5000211349109030800b00d4817801d0066452c00a802d1d1a001c7d280050002360c00f904f1a0e03447059019008a3ca446d8e2e803f007c8168037005640a41eb802d1d1a00bc3b288070b5900de01a902f02ea007201ac01f205a00ac81483d7000a034c224848120c2526a019c02b2052007400f902d000a135c271902f20661124b04803f06921d8c2d28f80805700741ee914b2a56466c00e84e3136d00760038fa52412002678c902b003e40b40168e8d000a00bc00e800900565442004c01d005a3a3401780091e3203a400f902d20560f6426480071f4a018c0028fbb088640c41e09037006640cc0e788d525561e343c98217103a2054234842f124a1abc8db80d1018e406470582b92a8900ce003912b1f49007601980091e3240ac0038fa50a5e14b48199031003a44ac7dd401d800e3e942f081d9005a3a34017801f205a40ac1ec84c9000a007481780d300b21d8c40688032b5e391401a8468803b40ac0038fa5003e40b40029135003a15c42548e451c16207c3b38d06806700b4746802f00123c64074801f205a40ac1ec84c9000e3e940029029128201dc01990330a5a40c42f08037205e44d42b88e45103e20242d64037800e3e940ec801f205a1324002960901a61d8c99688031c66259401ac6ab0ae2547c81b401d800e3e942f080011cbd00260168e8d1e3203a400f902d205613240038fa5000a000423f8009205e0074814894100ee00c48194033807a4b54015c813102a1e443b580932229007678c8009205e11fc815802b003a382a018c5e31cbd007600f902d000a00c400e90308063001c9868fa480573c64004902f08fe007c816902b0992001c7d2802d1d1a00146c18c41032e3dec0e3802b203200bc0688031261a40c2018c4430a5a016407e8762805731040218ebd1e51002623f801f205a001c7d2800109061204705902900862fb4a078b9d030206b47bd80d3038e00b474680e92056001c7d2801f205a00243c6878f0f3649bc0af82db0ae640cc0ec86bb09ce40dc17182e920320ae480b400989d200b474680e9003e40b481584c9000e3e94031800511aa40cc0ec8fbb005e016402780790ec5001e0038031205e173406b801f205a132c0e28063005a3a34002803502021dec3bc91ad0f5a1e3c8e38181030607ec7bd806b006200247058033205200049598043010e40bc00f80070b4636041ee802b1e3200dc81b92a10d7a02fc80c91172632126c16380a88057000401880091c1600cc8148043010e0a8403280f921ee4c8c015897706ba0dcc10b91fb202d00d60199029006a3c64034806b185640dc1718039203101ae0188fbb0ece00c481780d7005a3a34002904e80d300c40048e0b006640a40218065000e40bc2e680d7038a168c00f802d1d1a001400087b103ee07ec0c08183061a021c9598f7b20320ae416180f921ee323c812858a806b0b6c0188007205e173406b81c5000a000401a9019007240dc01b878f0f62484201bc02d1d1a03a40199029000e001401b403985b600c40048e0b006640a402180011b060bbc1749027202e4fd415c84b1095e0edc1924035806240bc35e8035206d00de46a8c2b2055))) (q (ReplayFast.packedGroup 6 0x195423b40378b720284a4b803681d316e446386e92a9e02844a580e9018502f6050894b017a436436040bd81be16e42ca87470e921ba417b858b09c202f2052c0a10b72165405280df01fa07bc1c093df0e920bdc6698ad9017903f69779020814b02842dc8595014a163c2c581d30dd236bc00e88c702de2b6435b40a5814216e4052874903ae231c374954f292e0d5471c803b276655542ca80fd0bd62124859865d05fe0e8c6698aa515be2b4459386370cc904f60cb8bc881fb16e405294970b2a2752074c0c115b205bc57240a589c2029435b40bd929616e452182652986553a052c0a10b2a02b405e80a519a6082a052c4e1015a0074374954f0b7252241808303017a375c354845b014a11dca9a8027002a03a407e896681d305440508e390076079c1aa8d251c7208dc07485fd0d32224444b889322d6200409e8c0123ae315a09ed1f9272e2f2a07ed19905d502960508cf30332082a050c94b0b72165405280a110e63db44ea80a50b72028410385950a8608040aa894b10e61d2410480c30e8e1ba4aa79529004e11dc37082f70f863db42f584971df211b4a7340a1814a04f42dc85430b2a49dc050814922621d241d08995145a03f20a4c0a124ee02942a185b90b2a05240558a2d01fa053a0a4c149014a04f42dc894b0fea26544908f6d079a1ba4aa7814b017a0c0428f8693228e243a0a5c5b9014a252c3fa86b6829349dc09e82f72621028693b85b902922d543a3874905ee038c0504149a4ee04f405289950526252c1cf83870b720e840ad80e30aae29542b6812123de1c9400981419f6a243a052c13d0b72150c2ca80c1015e02fc0a0927709aa13d426d80a502a905068bc80bf015e030409e85b90a861654103815509aa13844b585ed0e921ba47db83bd077e009487d91471a4904f62dc8543129616541c281ef028204f40a4814d0b16052c05f84d509c205dc93b8749004a00445ce83bf21fa386c167414b827a252c0a6814a827b05042dc894b12c205a40af88990aae04f4388835682c33f2421e8fc4827b16e40b0894b12c205040b4813d073e0e142a1815f02b622642ab8a33040e0d5c2ca86ff1d350586169894b0b7225840a08169027a0e7c1c2854302be056c44c85571466081c52a85950dc61ba41728c390ada048486582cf0e4a004c331415f8b2a11cc6b9414d8a8616542c6846a829716542dc8543028205242c5838508ee009c0bb9529015616ec3fa8ae882931ba428b90530e8d05061c285b90b2a553c2c791310a2a43d4957413d96aa425c44c4117987a30d408b8c1e82674adc5dd4115848a2c8a04ac4e31b3d020e89683bd1ed9016604a8ab700b22abc19b8aaa80b3020c02c8abd022a0ed2041cab901062af44d988bf02633d9c45a408382620c1455c80830266321453b86a10e023d9c4748711271e0c44547846b23e20e142cd8ab3156a04f45538fdd02ae05044f8941316960e847b98aab04c613c47c1413195723d9c9c7808302622ae433c8133029247648f88a8e8293020c0998c8514ee04c409e8aa71566055c3888fdd157219e438091d9151e11ac2cd8ab516962aac1318f8909e23de45808f8282832ae433c8b4b04c63e143928f86827b2ae433c871101061c0446e82fd23b22a3a098cabd15721c143384083810604c455e408381062aa4555814115722abc7b3813d02960524553414b862e46220a4c1331562166c38886ff068e14345474141812a016455b413d8d162aaa099c133012a2ada099caad027a04cc55c413d8262016455e4133955e2aac4218ab082632abc4ec8ab0825f1a343aa41198b360d1a08bd5e70ce104563438aaa820348248e883cc81cf1814a6280e7198d03f6712931881f30c7c40d8425150503d6a21949307f60d22078c4451d8103be84e8b2681d338e433883db239a31fa073d1590c59035e383834881ab1cdc1bb837b067257a2069cafd2b4e2a32068c39b125d00fe8e2803e819f0824100908f1b82030a066c1d90419031e8ef951702c902c637e9508815341cc66e4045836e369406e8044814b1d0c3ac80a18dd235a204fc70128f5026e1bf829107320dea04bc263000102565578671155619fc48d8ab08107020c55440938c0a18ac950834e80b31c4425b868d0c0a1aa455880590d421044111952c80b32aac3458aaf155a016494b84ed0d4620f4547875b0d91020e55a8f67155e2134435923b01262ab40418aaa81272aac5578ab51ece213445e80931142025455a85691c9651c4547866b2a95025655a8f67166a42a2041c4eb010629da049cf4721da2af2041c3fb295630cca7b94d10a0a116c2d18c21156500ae917802a80ff14240c640798b3e0e240428b4d072501de62289b080d7166c83840698d46016671f9575069e0124909404f8d165662025c0591a56012c5e286a3009e34bc61286fd109a22d4442916b23da521c69682372ae9016691e8c24809f38e4698404b9772309201cc6ab062e4bea01bc037142600e201fca9f047e2ada01cc9df00720c841ad869520dd00e63448037864241d41298be306a63f9a019ccb71ac22f8463c8f51188500b600e8614803f38e483a401d8b72231c18187468037006c2cf9203003a007c8868bfd219e0e1c8388c85005a2cdc34a8d7f04f2364a016c59f24060e1c83c919500570c8c44789cc8037) (q (ReplayFast.packedGroup 6 0x674389872706921a3402b8b0e843f05341a441459b9e0f1c0a2421b83a609bc135826d032a49b40098b6a810f0374020945f010e12ac9b14217973e0c7a105c6250d2106fe6e7819f151237942268d94833b0d240df8263169606748cd820a833b067410b81bf04c62d2c1a4821b023e110c747421b823e3a5210bc217033a2a0a10bc057069105160a28fb2836713c45d8419da8e20d24335819d042e1a9435080570365085e1c3859f20e106ce02c8a9b161e374c589419d833a06fc346912d0692015c02c8af512022c3c12281b311de0c140cb8a7d102d06fe1a480571621067637f863506920674a38869107c61a8c6588057049a09ac0df42119ae2466c735419d8692067402b8210837f13e4131819f0c6a06fa108c28115350836aac890a833b51c431a8b4b04c618d402c83870d220d2462e8c1709da067431181fb04175774762419d870e34640ce84f9208d080e43d91ed0ce1080670d91ee83ff14ec8c941fb9e6a1134221903883f310cc21a80291fc907de3cb8e21079107d6086805883c704ac72341e18d82280a0edc3bd041507562df8ff52821074e73a90d483a3193c95e9496839f23dc18c92bf292d073617b8cbe83971b4c96e41c9880221b20e3d28903061fa20e1c54510d1070627786fb272e445c3ad87d4832f3d9c0cf8ac3116a20ec423887b032e2b0494b8ac4832f065c06c801d158e14240a48711158a14ec82b915d15960fc43508e3f159a46442d187430d5210da0ded23d00b1065e5628ac3037a29e429c8507032d06fe762919b19cd06f656781bd037e2b320decac5029206f456581c10d4638fc56183f12b41070654881c10eb64e5c56141c18386067a0dec149037a1be40e08ac11c962a448a18582838713c40de83110d9507060de8c19158506fe56285a7033d06f6345819e83730c5c770414995a21d7456240218c0a1a3484780690c5e052401091b2807319e401c41b38cfe0ff444f41ada38a067c33f81ad0c36100454c41ad835a2a848e2819f0cfe22043ed91d71522200437f801d036645ec3548aa30a06299c54b8a930846149a0d9c38d073a476c54941ada38a067ca1c88771106191454d41a980d255d20cfc19f15dd069e37e895511de1cb418282370fe63f8c168419f833e069c54a419f80b2002c37e819f03522bb45a491ec835301a40c241a7977201620d2c6050291067e57880d78d12035a0cec55b0aaa012a0cdc9c307fa10043088b5b021630520ccc59d19a5065e632805882c33efc0b041959bf636f20c6c3892161061e00e898e81f703ec09b403181c200c20c2c60524d505f60ee837082ef19e42904175840e2b4a0b8c55d211905a60558cc482cb0444284815721ba1d4c99541638d1a27f2034c68d17561044034919882bf324418a8bb682b70e0c1bb41558bfa3f4a0a7cc0b029b015c02c407f9072214c03f414ba43a04e20a4c7130d1a32cc31740719696025a037c46102ae4f6c99587e903861f5c3e887d9112621448e587a921e215e49b581910db214442898287051201c4037869909a646ba09ec6fd0a69032e3e48249062a0ad437e9141068606247d3403d849217ec197828523ae417411d87d70fa200f43e58893239620a4156869b0d3e4ae40658187090a0bbc26681c9238103f676f84491d9503a686c92e881b32fac19680d8806f03a463980fd006e31e2074cbeb1c7231e405080e881fb0c4c5f540e998ea03a456440bd87fa1a141229144806f02f401b40e984c61c341968c6d02560d343ef946700950366636804b19562b2205ec0a118e6315406c86a922f60e3405e40d9814231cc62a8c7705f2299a05ed18b17d502863468c94806f31d479b8bea805b1f4c614401d805a00742b685b6805b007405085b91c32252c6e086b5006e030c05e80d90e2a00b46d889f914761bfc6da83510dfe23dc39486512402002c28a882729a6349206cc94b003a370470c86b5006e030c05e85b70dfe1c5405092770ebe335400c80d90e4a193c346800b082a03a408f8e6700b23d2c757831714f503a600e8e19006e252c38a86b524ee1d7c6e085b9029e028452a816f19d5036647b80a106a102f606f80e324ed00de00e85b91b6202842ca8bfb216e00742db80ab133a32242dc85951b6207742c7821f2b52125c37f837d2b62116caa785172c862fec70c86a9014200dc8f7835111ee194469240379c7e002c0ee81e1133a04b472b80370cd61c947338a8715022e14545403797fe467c1b480bc803b036400e85b924ee00dc68a40d9803a15b414940bb99722db201bc5b90b2a135426d80ba803b252c2dc8595006e036410281952a9e163c374801d12d600b206cc11f006d03165528b8d021e2f2a05ec2cf071502966658c59174e40246014037814a02842dc8595006e3db43a387490dd2162caa793b303a602f43e180c52bae1a3c79e40c59eda0d4a05ec0370b721d1c37487490b2a162c27080ad0d6d00de05e80a10b7216540eb8037015a02bc062820501c2036495a941f026a345405085b90b2a171c2b883550d6e231c374858b2a9e55549d88e39015241cc02e8eb51d3a3a8c71e8eb91d623aec26382dd039e23ca01bc1d70142252c2dc803704ca0c0c27083a71c56082a01bc1d7014a02f405085b90b2a231c374858b2a9e4ec407480c1041604f401b88fd059e) (ReplayFast.packedGroup 6 0x32c47618a65008a03cc8f78121220627d2001c01b000604e49049593015602fc27e85f28007006c0ce80030e2604bc39384150cd600ac028831f033615244e94051833a006c001812f0e261c9c335802b023e002c028819c8057105408f8059033e00ac035853b1d8e37bc57c406b95e602f4581402b80b2270c1228c37017a2bca001c01b033a000c89f843503f2466c21995dd015e0054044802b00d6067c1318ec480d7047c02b889a805700ac02b80468007047c00d819d0006206c015804700a315240f14047981e52b466b402b903601640cf8afb160a0cb41fd853b2991000e896811f0036067400184e9005601440cf8047084a19ec1f8958508b209ac131923115023a3c7078db911d606241e38fa880a344b4001811f0dfe373c1e383c3224201441058dfb01450146896811f0006373c104801b028a4c5413640478036067c13181fb168609b2015d12d023e006c67b80dd18820224009826b028a067c13181fa800744b408f801b033a000c01588bb033e0c7c6e783c7078649cc10d85608057047cac2933d04d6036c4fa8db90145000e896811f00360674001915b2b0a09ac023819f042210946738db911d62a241e38ec30d8a00ac2f94047a25a006c6e78145078e36e4728400380a2000c08f819d1bf6011a001d12d023e01440ce88bb028a0c7cab18e21032a000c5be94ad1751011e0238f0080a322ec0cf40479036098c0958f211e3a3c6c6e5836b1e3d00ae0ef95e88037011c896801b0b3602e402880591b9e0f0c6798047225a014402c819d0036166c05c8dcf078e01ac043802b0105011e023811e810704ac02b821f1e19011e00d859b017201ac043805100b20e1c103882d19e600ae02b8a6f16f9006e89680832b26014402c806b0dfe006c6e783bd078600ac83886a104a6051402383c3077a083453e8b4a808f3ccc13694710ca245ea015c7330b3e165c8a7911c803740040ce912d00a201640a78545010601ac37f801b229e1c44393804704a602543df890b00563ecc5a58dc300ae3e8a04ac2532b26033404a401b8036011e642811e80371bfc08f87bf00a244b40a7819d0106564c388890b00d6094c02c85450dfe433c00d8d21008e03dc24e859114464c748cb8e72818f29d412089c28107014402c8083190a015c00540958a8a20b433381eb0e35020e028808280d70144395859f00d6020e97f811f00b2020c6e7406b8e56167c08f805523e21a941c2805100b21bfcac9914f223a373a02ac6a5070a01aa028c6ff00aa166c23580550b36014404185ee80a301540bd810100a20254043819d0b3602e42d1912b023e052c6e789c1033e270c196868b018d05ee0808051012a0154043819d0b3602e42f685a3023e052c10b89c082970914333803f1dfa309a080c05100aa166c89f81010bda17d427192bd04124a842474101a25a0674028809500aa021c2cd80b90dfe577488c871311b20fa4393832b0cd6490c0a2819f007e0cf43ec883f018e270c0ff8b02818f0cf43eb887d033e06b4ac7895b160d014602a859b012a081c2108641070e1bfc02887131dee2604658804503be4a2c3af409580aa166c04a80b9a412564c2f74095a25a015404386a10b360674097923f0dfe4bdc5a589f4810f1bfc12991470d4232c4896927d026e0254313859b0d4239f4097923f1bf61bfc6798ef9078656542fa8dcf010e067c0df81fa812b44b4350859b025e48fc6fd86ff045232c497b80a280ab025402a850b033a1edc05c80c70202052c742881b063e1094131900b03f23f620a5c23f14ea09e47554101825e0404333803f0f2a2f72080ce851fe603ee1888a74818f142c02a8095017244b43db83c7018e19ac07d868d243a04e46e7803f1d0a185c4e140fb8a1602548968055017238840a58145033e48bc7b084350455031e89683c70e4e1c4c063814b1b9d031e0cf8f61042102e689686ff2332094c8a3812f0d4204dc21980b9078e4bdc6e7819f018e49842528210818f3d847cf40b9a332094c09784331bf61edc8a381370172028c92b8f3a812b0254a3840a384ee382472880f8812b142c04a91f1070a015489686ff0e42031c097824f0c4e187c6fd8101078e0eec16182b7014605ec0cf8dcf2a2e03ec379417b8c4e3e7c0fd92ad06fa04e41f7817b037d04060808ea90f6e3cec05c40c7812a47c437f912d0e42125435283850caa534c12b8041044e002c45d92ad2b5629641dd82fb05a902e605c819e812b0e143528bc323e20154285912d0dfe031cac98711229e51c488e8dcf03a602541dd917b033e44a4882822b973e09cc6734095833a0f344fa8095111d074e8578fb4818f44b4063812f27121c840ce912d1d223db47548b4b077627d2063c711225a1c9c3358f6d292e0eec6e181d3138656645b340558a1644b437f83870b3e1efc64280c7274e47c404283c700aa386c9b840c7990a067437f87bf0a1608ac11680c7046323bc0cb40c7990a0674285859f0dfe1efc1c380c7045608b4129810f009615140958f12845b08fc1228f0f007d08ae129822b0f6e3a12115c23f048a2f745bd88e7178d08a608f91ef14e6451a113d13f223212d2112c795295a012a111c3870b3a031c1038dce843f0c445be419d833a1c4c393866b0692087c111824500ae0cb419e87d710fa186c2008afe8447))))) (q (q (q (ReplayFast.packedGroup 6 0x18f47b489d6828b5504b10913c827f017c03080bd004a02dc0868c47024e3e4c3a08f9703ca55ac388805b0b8a166409f954d00fa030c17a86bd1f1504feb1a86ff0de6018402f8f972c4236cc7bb8c1d0dea555431f8f8e821b1c4412d40bd816e1ac47b6948903ba0e9a05bc0250e22017c0318061016e096c7c840b7804a02dc37f81a10346043205bc71100c60174030825b1c290096031805d00c202dc05e8145027e052c70a8de91eda5224012915682f71a8c71f4025804a0a7a0a5d56b027e02f405b86ff0296311c3888e4b1eda05f4534414b827e051405e9171292d04fe0a280bd016e017c02e8061027e077c0f28de91bbe45c48bd413f817a051405b95430e221bfc6f487e7277a28bc01286f30b8a017403180611c2a030427384e30c1604fc37a414596ae02f4ab680b700ba02f403180611c2a37a41b995ba827f38a41348e10817b0e2437f80bc816f0e2437f80bd016e04fc02f8061028a052c4da937b1319052e02f80632b8a4d1a0a2c05f00c226bc9bd8984827f02dc02f8063027e26ec5228993140e1fc442c9347143d04fe05b813f010a0934388805f00c60184ab682fb1f2102de09f80850dfe016c02f806300c202dcab68f911af20af40a281850dea0fd4505937914ad051602d86ff027e02dc02f806300c205145228e2d14c102de03d8081071216645fd8929016e0afc2e0837b0746030a0a2c6f900be018c03088cd1f6221445129347149104fe0d183890dfe04362458738819b0434066412f803a55b2086c3890289033600680cd12f2252409b8984819b03340a240f780ba01844cb40cd870603dc066810f025e269c2aa810c819b0e0c066410d821a25e44a481378df60174030957e821b03dc087934f025e00744da40f780ba018447888e311da281c3f780f58f96265a066c05f00c2255c7dc89ae801b0034066814b001a033407b80030a6e04dc07a82af00b2247c4a49363021a16549a7898c81eb03dc0018537027e0e1402a80f502f504fe02f805d1232238c09f895c81eb1bfc2458c6101ea237c9cc890281eb017c02e810f269e03d449c88410f5629aa0bdc05f00ba24b447a8a01027f410c535413780be01744c2813711f503de02f805d01ee261447d814b026f272c49840f7800614dc37f813701ee0abc658891e81ef000c29b813701ee052c46f40f7800614dc09b805d00c2043c84c80f7027d052e1c381458916346209fc0030a6e043c9a786ff01ea510c5158a35126a280435090ce826f04dc3d2916b107604fc0888f52827f01645278988826f017c02e8a6b03ea0642066c0cd128628a44d1805f00ba3d3a099ca6b134503364d1800d00be018c00e8a4d019a271450387f110b204969a38a28819b00342ce838700b6017483e848b12e241e473c86e51341003600680cd024a244c066800d024a29344d18a29021e15449a74125824a04dc47d813700c604cc50a41398ad2000a09bc13700b2018c0998988826f018c02f934710b61fcc42b882b10aa20ec0018537269e1bfc02e898b0222281c47688df0f7e4d5c47a4125824a28aa097d375140d0496481898d295a286207bc8410fb64a0a066c00d14b62904518850f000614dc02f80630af6053c42d87f3140e036438895390b462f3c484400d80be017406680f7134600344e28a070fe21ea4092894314d628a2092c9a3001a271450387ef11260494531936514e104961c38701017900361bf839d103228fc092894302de4d549b78e7706f61d1400681750c8d04964d1805f00ba28a4088937f14d503de07b86ff055e433c48f805f00ba018402c81eb031e1e8c3d491cb024a25d41b386d111a5049637f82af219e247c38895390b46261477e8988820319446ff40f789161bfc86780f71262237c08089232506461450341018e2254e42d1910b126903de02f805d01ee54040c840f78216044447d40cd80be017452d814f019a24f44e58908819b1bfc1c380bd8916516205ccea3027e3cb2051c59708d5025602c87e9032d021eaad814e81075194737406ba37a2fba028c1f115d500d60fe821880570764092401b86ae000e03587130e4e00ac32b801b000613e40978d86805700ac035812f003610543898727000613e432a8050805700ac035801b000613e40978415225a1edc01a83bb010604dc0a280868107000c035801b09f204bc20a87130e4e009c028402ba25a01ac097820123be006c00184f9082a1edc015803501060eec043c19f1c923f0c1a28ec4805701ac0978003003613e420a802b1176002a041d12d00d604bc10091df00061edc01a83c71ce501ae001801b033a44b4a3887210f6e13e40358083009602540cf8ae1010e2c7a04ac97d106e1f7402b8cf50e1e0cb49074083a25a067400d800328e219ac390806b0f6e13e4041819f15c2021c5828afb12a24a5a043c263084a411c01590d081070cb438784f90256015c0418263069a1f7c3f19467111247b466c40838366335c7ad810f23be3b6a035c7b709f2053c02c812b2ae23a447ad40518016074445d402b83f21c4c32b87268007006c001859d040e190477b802b139245ba015d12d0056067c001859d040e3bdc1c386410842006c37f92db283a29946d08cb11d861c8402283cd01e61d0440b8b768057000c2ce82071dee067405c83870c82006c37f822325b6) (ReplayFast.packedGroup 6 0x145cabc408f80b200f402d8aa51642023437e8afd01de1664303810b04e23e8202dc08d00b60f8c71d80ee810b23bc80d942f114209ec363405b80b602142cf808d08b64c848be81e7051613a401e8b2100b21bf41388d9a811b023c141808d16122c9c02c86fd017a40fc54640bd80b22c9c14180cd16460f8c05e40cd92fe4d2205ecb27050600f45908afd2c3202f401d80d3019a1a2c57840d381222b7c48a86a9211e1c541ab9563136e2884202860b0ef9033634e927f137902f62fe86ab0cf2429a047c059011e045401e8b2101222b7c046808f046e0e1458486a305ae01b405e83e315fa4d5c4159396817b2c2402c8a8d20e639747a791e5065605448a88148811f2c9c0488adf00b223bc0a4835704422d3c01d408d954a016411f80590462016401e86fd01da41cca41403d819a00f407a801d01de02f455280d320e6047c04680a9015a02bc04780db08f2004c7538e8105320a8c74f40bd801a007458e803d15fa03d45468b2700b22c2483980f7164601bc0a4950f017903de58480f5007a2bf45468b2700b2091489340f5807a024456f859d040e03d407b8e3b0c0e2a94085c05901222b7c1c38b27161221bc02f815102de1fccab0819681ef03d401e8afd019a2c9c0488adf00b22c740778b0901ee042c01d9175033e2a941fd84ed062208fc7f58ef32009042e28482070b3a0e1c4a68e4d112222542d1883b10b2108429b898681ef2c74584803d01de024456f82070b3a0e1c57e8b2707e2067c8ad952f10de37d441240f581ea0414591809115be081c2ce803d15fa2c9c584840301ee01b4ae58151003a2c7429291772b0d03de07a803d25b6292c5918afd1612100c08280cd00b203dc3039313048a380207bcafd163a03bc1f9852481eb2c9c591809115be081c2ce8387007a2bf48b781b500da0544584801d163a03bc20189f72b0d00f600680cd01222b7c593805901ea03dc552810d1646042c0ae803c821b024456f8c8501e9042e02c809115be033407a80f7154a2c9c591920502ba0d0c0cb92350fae1f4419787cb23960ab45cb836081ef081c1c3859b26e21a9487a80851cd24e9c18d8ddb1ad241ea07ac59b019a024456f805920e603dc0a4837f19e62c8c0858347023e03d2085c0f70292024456f837f19e60164546920525622c2207bd07323ca016207ac2451ad500f601e8196819b03348b58130819b549c02c40bd81222b7c1c287010d46318458e885519e603bc58485090ab102de182945a813b4e7458a4099850200ea048c091037a2c8a048c0590dfa024404c88b522d6027404a8059012202641f18a8d013a48e411b86fd0e5a1a8c3808381052a43cc590409d87c641ca04cc0590dfa2bf442688a1062e491c5784091964e016455280912012065a048caa5062a01641d486fd01321cb47ea923921f220043e787db071a0a0c8fc82b5067a06240484099847e0162048ca8d00c70cac0ad405b80b60162030c10500f1017e37d872c80bb25bc9cb937d0eb616a202dcafd16462c9c58482451835009639a84b12bde457c0dd400d9c72009400689790132253c02e907c804b026402d894900b6009404c805f00ba238c0f4810b03161ea43ff940680b7024402d8237047e090403182af132655d437a82210ce1016e02d8025061e017403082ab0f9a1ea49a887c510a2017c031814f003a26349a38984804b0264012800d1232249c09b89308133017c031809d0f4a1e8c8b58851016e02640128939131a543450c409d8132009402f805d013a24e44c68a6b1431027602f8063013a02de9a3857b0a1e285204ec0910916018442a916b013a261437e9487185208dc50f9575144a0fd437a409d90a21bec466409981320244012800d003a247c4bc814f26a207b43d489850ffe24fc05e4099801a017c02e80b701323d3c4e74099816e02642458091013a1bfc006805f00c64d440f687a50f5245ac3ff94872a1a0ecc1d78237060a0e347b689af070227cc16c85810afe3c147b74099803a02dc02f805d019a1f643d48098819b0074a86804a816f00340128927003a24f40488711126215f446f409d804a027448f86fd2546281a04ec09d00be017400e814f016e012a04ec09d0122017c03093510f46472c5038365071a261405ed3510f5621d47b685a3131214e4927409d804a003402f805d013a249a05bc7a7140d02764bc8a070fe21ea453589ce813329ac0254091812200344ed80251286026446987a926a2007452d40998dfa268a048ca4d145200944a1805f00ba04cc02f80630f4621440924025804a018c02f80990f8a214404881251499024600e80908133009404c8971001a03dc4ed4099812200740128a4d0132215c4498a71004a06042fb809126ca298c3808db68133009402f80630249024601289a3004a296c0488971004a1bf4031806114e23ec453183e326f2283a048c025001a276c02dc05d00c2546c07a87d6804b0034066802501da009437f81810122027404c805b00be018438880b72ad602f40868f6d292e096c6238f95256a435c1328f65024e11f47c985710b9a16c4025814f1462219ca568128821b02f405b956b004a1c4437f805f00c2043409f917b1f1a435c354805f00c235dc623805b028a170c46189e9035601f47b280c317e61f0c17b86f52aaa3ddc7c58f8f0756)) (q (ReplayFast.packedGroup 6 0x19c4035810d183d01ae2fe801d19e600e46008c8506fe2cf40358cfd17dd043652f815481ef1c4438a80f71c7200ec6168281179503de71c808901ee007438a8711007634a409881951a1241dc69b40f78e221c5471c803b185a3cdc69940899c720222077c01128b503860089252819b17e42fe8d648153169416f91c311f102368258bee81131c4438a803b011219e40468b8d062202a445180f70d8502a6101803a811b02243888715007619c401c813318010226388871500760224140808d17c1022605487110e2a00ec0449003011a049c2838c650252033408688cd035a17f407740cd8e221c5401d81270dd60d749aa8383024a1694066835320ea0c8408a873f20d903361ae87110e2a00ec09386eb073a0452060c5fd01770cb4457888523d902a638887150076400c38186e1009619e4196826305022f2c69b86ab0bfa00e40bb88ad005a342405190a2811b04cc09840898e2209c2015d0af1c4500461ce962506fe030400e820704120044a9c8745187600aa008c0c1040e000471c801d073a082402d95ff06fe1bac7528d7d02f20044013808908f641cc05480bb011a03340709097083a39b460f8d0b295a3422070c09f06ae498a05dce391cb202ec29f8fcc818300041ce837f018254e407095ff073a0dfc00083ca818300041ce837f018205d43a280e1819a436a060c39d2bfe0dfc1e540018e220004a9c80030bc200c6001871103ba2882000c1e511ee0764018800301c2178438886ff16960474ac981e9000228dc10581e301822d4c79c8df704ea02e2060c99d0e2202b4060946d138d07a63888b4b023a28dc69241e5800607642f081dd8e4a343a0c4c18902a507660708f6d077a23dc001948904da4f7c1dc8d25041641c42f3856881c3267484781d9292e3db435983b927be0ef40ee88f70e5203843278f6b0015078e57094f520d10776061939513290766b1c800283a7451c24a8519125503361e380cc83a31d1c273874483930e1c89d95ca806b0e8490e803482970e743f6945b0296232a0b4cdc1211e0e746df962502d242fa0dfc899063a16fc49041bda1ae11f20b9c5c302e6506a0d9cecf08aa3b520d6c70b18b500de0a791d7006d03a62a68d28809f1bf41fa402d835a329c0748ca1009e00b465140e9990606cc64984ed035a329c0278ca30e222d2c131809719861c940de80e919363aa421288eb1b7207ea0dec1ad194e013c6518c8319363aa42a941b3809e328c0d98b9905022fd20d9c3e3168a1a840d68ca70dfe013c6518c830e2206ac0258b4b003a43cc2cd8263193a0e0491f8c9b18a23f7421281571efd06b638b81ac809f06b40508ca1194a2fd40278c82805b2fd40168c82835b38e4653402d8bf219ec386802d0fbe22148bf92bb23c506ae2e38b4517ea2b5c1128c9a8347460c36e91d28107020c22a8142833b209c6c28638832b166c04f406f8e02431a017c195005e01ba0cac6a3070a1b948a686ef06b21bac378867500e212bc11982d680e3456cac2833a80df1bbc862402f830a00bc0388e1e805f1a8c37886e5211e00bc03786b3070a06145e186eb05a20c741ab89c680df0e145e186ef0dd61d1433487431c2e0e84271912e801b00340374191801a1d3a0c7c5bd0a61021637e84ef0109062e0ee81df1ed90626392882683031a0ca52829e828b051402a814900ae2c620b6c16d11c10516048871119860d443468b4b011e025c58d40918006052402a808f16322c2c0108b1b1d521a2c2128b1b1696098c00087252089023e02b814880ab183c048923d00aa0c5c02a81490cfe19c4adb8fac80ab183c02a808f01222e0c0a4867f0802186c44087db029a0524001853717060724a8d8a9c811f015430782531706052433f86ff193a2fe4190814508023fac0c084150846062202ac1490cfe183c388808f00b2308c5fc840103e6000c0a78e9100aa30bc20a860c811f183c0a4808f048a062c0a484010cfe091430d887f107e000c29b8dcd070a1c440f9886d1aa6148c58b8a85032e04142ce9071157e45ba0c5cadb0aaa07220c4cd5318a506068888b4682b7000ca48414babfe516a0a4c0930d12102205bc86b114217540f380b70d8d024e0298cf080e30d5c5a7405380a63024005807119da1a3425b86b301262ee43518bac80e300e467740538016321c0108ced190e000c0058ae700e21c946048cd1021e18d433c828104c62d2c74c8bad023e477c04f81811e4637dc02995bf1f5d01c6005872900e233b20a2c311062e2e6a09fc3831a3104de86b847482670e1408541318e2a1c4401d86790dd60d4c04b87972ac6528496e86932112157c85540998e221c5404c412985022cba093c28117a504961408bda822b1bf4469885923fe05441bc810d85022e4a085c71106ae033207bc6ab01df19c41408be681a738e401d40cd8e2a07dc3888e39012e00ea05ec7150dce431204ed01108824032048cc23011f48f4693408daab2231202dc05900b641cc01e8b0916421bf445a883b0139016e02d8b27007a03b491a819700b2024456f8387011a116c5848b210dfa234c9bd883f10b20544047859f017a2c742b980cd03ce09c42f440cd80b200f4593805b01da065c91a8b2126f6023437e845b01222b7c1c38151011e167c05e8b1d0ae6234c43882710ba502f62c8858f04e2) (q (ReplayFast.packedGroup 6 0xec172419d80764f620cdc03b0fc9065601d90ce82eb00ec630416f80760f820b5c03b1cf1057e01d8660829b00ec2934149807632c200cc03b0031051601d8422827300ec8794133807611aa098c03b249904ae01d8346825300ec6da41278076212a092c03b1a41048e01d95f4823b00ec98441198076344208ac03b13e5043601d8d8481d300ec4dc40d780764a9a052c03b2299026e01d8738813300ec37940918b2e00e2047c03b1962081c0124055807629ca029c677001500e60a28e39029200e46868d2924ba34ea01cd0a31a7600ec0298c71007229cc5ed8c3d02921c3c02a8cb5190a35546ac867f1959015618a87611ab1014e01d8039084654646aa403d89da002a01cc08f1c7200e40a2803c8073026c04c803900aa352a01cc091195e053c02994872a3608dc5ea81851a9e00e46a64053812232bc18b87d70fa61d6c3fc91db071a45ec02986a90d161b0a04cc099012202945fc81ab0222412465440a581320524278868b1db1026e0488bc1013238e465a8d51029203a47a1409981222d1c59986fd16de052442688a109e20c5c34586ca812f00ec08c4091812238e461e8b71147234a2049c06b144100ee01d87010dfe3662039c4490015017e32a914a808f0d5c733403b8dfe0d5a018ce3900b500be295834a801700ec0238031005e06a4005403b8076017a034c99d0425017e017863516960d4404b403b805e18d401886ff000619e401d8cb1063e047c5a58263012e1c9474c403b827200ba018c0730ce201cc39a8733005e002c0f786a100621aa435584b7181d00c6039803117e22df418a8c0300d200bc02f838d1eda168c04980ed0076053c59886c703da22aa049c02f0e2e007404983490a1e3f6c366910880bf01cc0188bf1075a200402f8c0480d301a4005802f0d4200c403987170e22096c5f88be916fa19c46018285062a0264097801d01260c847304073806201cc00587350e6607bc5dc8b9480e72ee43998735005e002c0f78031176a00e40508bb2806300c4034c6a3001500c6018807300162ed4140832d2a3634043e887dd033e00bc1a4806902561c3c12e81a480e719c4018c03106ba1ccc01787110016027c12d86a1014a01cc5be82850622026400e8021029241dc6074099805e13e40a790c11b120262039c02f001601cc804809b00422eca04dc5fd02ee41dc5d7801d029101ce005802f0d521aac25b8bb32012303a031c68120b1011e1a48047033d00c639a8733005e1bfc00581ef0d420004031807311ba0e74a2d917b045e149c018407397d22e3c62c8b3f00e641f2031c7350e6607bc03180ed17d22ee45c740638d4200bc0008711003a4a2c1a4802102923774865850f18b2318c2d18e4c807755c40a7402f81ae304c005810d16b200bc648806307121a8c01d8c67161a069a01dc6fd021a2d640178c91116e1d6c44980630d460e24380809b199a341408a8ff1129a00ec302811d1cf233e208ec95903720fc43359576822b04345ac80630dfa234c438809b0b3205bc08a8cf919fe09c4aad8a6d0bad04560868b590332018e017815f176e08fc0868b59005e324437e872d11de3cac87c87db18ce0e3414180630679026e0868b59005e324437e89ff0136319c39688010f9e002c1f18bb702be3cac8fc838d03ce0454082823f247104561c1859f037606d4a34806d02d6265c15a8283046e57b43f5409b821a2d6400583e30239021614183f4805f304c37e872d0fb6304c0178b592a1a336a017c00b1a0a00bc633811519f203b41f18cff0246026c7f88085129a214c01d839d0e2a36c43a285a30d5202da04dc115005e319c04d80ec824704540178c6701da225442c80850137026c2cc871e810b00bc6338cf11fe215642848cda805f045467c838718260474682800b0e020f8c3518ccd010a23bc3558237007600bc8ba87150c0a51648ad83e0823b49445db41159a0a1864633859d1826002c04f9009176d026e08e86f113fe04540b785991a72026c52984df02e6030a08ec11502de3a9208acc1316b20436086811119b50436aad8c1281ef570c22281b2819b1c948828ee48183002c1d4805711ee1a446e080c1048a0334086831701ed043647b86911b82002c37f91fd284205b40868fff1ec6073c2248ff8821b002c32a82c50582452ca69819c81ef14dc99c86552296534c7a540cda3ee245a060c14d001502ee08f8ff9033639ea02bc00b00ae2c0a04cc8d3116e21c43ad92ca811b053c95c80d8811337844f5825f14fd01ae38a87111c7201acaeb80f70112007404c808d0e2238e438a803b00d60334851870300b603040878d491a8a02ec4458d411a15030671c805b12fa2d7c41b40bb9a9235146568bd281331c4471c867100d6312438a803b0112007461e808d0cda1aac05d8d410ce62e32046ce3900d6022400e871121461c5401d90030e061b8404c8c49187a19c4600938f00ee2e8c5c680bb0b361a944f9808c8177585c2998c1e813338e401d80cd024501ae04487110e2a00ec0358099018202ec5c68d410072300205dc0890e2200748518715007617f48018703017503063888be71a8204c204cc06b01121c4407b80990ce22f9c19681991cba2de204cc7110112007485187150076400c38180c1187a41dc60f406b8112007438887150076400c04c8c3d271e) (ReplayFast.packedGroup 6 0x22473f84ad06a202d4060809508022e8456e40b59c7e345204ac8f70cd6056c7b380590a6e007401c80c11bf220f443e949d03b1017e388815b0bbe525c26d803b009252243a385eb00be13dc044806524f60d447334089836204b4033875e80bf1c440ad85df292e136c01d80090e8e017c2f285eb003a07a427e81bb0362267c1c1817f030e451c2ed405787060d02024c981124203748b7403b8e22056c2ef87470bd6002c01d91d10092015c345814280af056c00487110bbe1d1ca4b805f09b61aa41c684e90016007401c80591ece015c4998ba114f654e4490819709ee1a2c188823f239a04dc83f85732109015e0ad80090e22177c3a3949700be52240448057012902260ad85df292e1aa4274800b0fae1d6c34586c8809300240ad8a75009208dc00e8039171214dc91c91d317010126004815b003a29d438885df0e8e00ec8e8949709b617ac00585370112012468a8605034a058caba8ed307e2129c8ad816f0656035c73f800f0169035e02c94c9153102d60a18de7165225ec595408982b6002453a87110bbe1d1c01d91d10bd6002c00e8039011202d433f8142816b01640cb9081153102260ad80090e22177c3a3803b292e017ca4480578296330a024ca9f17a2015ca568b868077056c2ef949700121c94882803b0091017e26d80e3132a3742024c00b02623d2c07d8eae8077056c2ef8725292e136c004804924ae00ec20d87291a2900ee0ad87250bbe525c009803a8093525c01495b5007704c40808d2480331bf4452400f803a1c440c595e9030e37540bc400982b6003c00e8711035200642ef85eb0bca1d1c06b8049011200ec351809f022a3f7408f930b236a02841a88e6700123784544403b801e00642f585e501ae022408f801d0bbe1c44024949709b606a40058039016a017c392803b09fa038c4f280c12616399c02c81f102223aba01dc0190bbe525c00785e501ae1c4400e81a9016a136c01d40b58bca1054664819d02560cea044c38920a1017e00c800b00be270c33f811f0e22177c3a391d10bd6050c0f2405f823e003c00c85df0092002c02f8ecb087a3b5202fc7110032177c3a3800f0bca525c26d80d700be00ee095803a80bf467c08f80172b5205b47044049a92e3aa42189119220a1964abb8654803300647548dc1254205ec00780191d52370402f40198e2200642f087470092338c1c08ffa8093006400785e701ae007438881a9001607bc0444019801e00642ce838901ae414200cc00f00320b3406b804105960b0c15e859b0bb2320405787110e8e002c00781891b7204748cf8dd91a290066007801d0e2206a4005801903120124055c02101410066007801d0e2206a4005801901130624024c415009233242cd86a50971006608f800f003a1c440d4800b0c12062431380f7103619dc985814301f248c2007c01d0032003c05780e301b602242cd86a5104102260ad8019001e036c07180df063a02bc05580b5254244fc8a592d1004e4b6c044859d1ca5022600e8179192a1c9404440b582b6002c00c800f01b6038c18e80ab03121054ac2915b1a3606140cc90eb026a013407b881b0bba1aac5b3404d80161c947b182730011003e00c81cd001e000c193400f80321c44005800f0e661cdc2cd85d90bca525c02684e521b2062446e806983665614608404d8e661cdc5e181cd0e2224848fe80c2801f003c38880b5017e16f40e8816d009a17c4671838915b1003e00581cd00d2003c011914b0252105c27e8188825304cc1934069839a1c4406181bf23f900ee00e871100764c82026d489292e1c443a3809b009a030c13284dd28210136a4b87110e8e02fc9738ce080330074388910f02520b3c0ee8019009a286ca4b9489001604bc26d84e5030217c4432953900d210540c4412fa21e04a438882cf003201343a381d512420e940f5404d8b7e063a00cc15b025200740fa800b02520b3c00e80390e22006400085eb0bc208143a39497009a04bc1a888f7220a3a1c7cc8573213e11048494019815e02ac09481dd059e007438880e50bbe1d1c4cf818d00321c940fb4019823e525c01c871111ee378468a81850c9207c400c825e83ef0b3cab1890e8183030401641f589ee37b443286da83e32a2c5438a810cde29fa094c12902b5075606186d52b1104a60ea859b0e6617642f294890252002c00e87112446066c0c48043082a078c319412983aa17942ce859b003a37040c28415025103f670680fc83cb016491e89c283ab056c38881d5025604cc661872503c907ae3888351198607969138d2483ab443c0ad81e5003a1c440f481d503d617c42de812900861054ac286a3030a18cc30481e38e4a3492094c00b0e22062409481e3033d04a600581891d521c4409481f102be07ce39286571a4907c635b864f1da6243a0f5c001212907a62ef80dd243613f20f2c711033201ec725841502a6177c2f584fd29123704865415380161c440ea81531b822fcc061917b211e0e8c1a8819f104d054e00586912446054a0f1c3811875077639990bc83b3563456e41d3a47a2a7a0e7cbf7005a55ec4bd4061a3ae1fa411b8060837b007401c403b807606f209bc03b026d00ae01d802a837300ec0e941b38076337a051c03b0145060601d8180800f00ec00340e78076039a0d5c03b181906a601d8494833f)))) (q (q (ReplayFast.packedGroup 6 0x21e0438135029d050e37e884d0ff2064c086400f86fe05cc1ce8011001e0f3209fc67f001504ee80188b682731a9409c4137a22e035a09ace392c09008e71c8022822f38e408b40c59c720312028ce3900a100ce71c8032826338e461f412f9c722f8a096ce390e6104ae71c8f40825338e48dd41279c72585a092ce3918f5048671c9090823b38e483141199c7233fa08ace3920e5043671c9082821738e46f141039c72260a080ce39142103fe71c89a481fb38e44ee40fb9c72348a07cce3918dd03de71c8d4281eb38e461a40f39c72315a078ce39196d039e71c8d0881cb38e45df40e39c72307a06fce391a15035e71c8c98819b38e468940c79c722d72060ce3916e502ee71c8b2e817338e460040b59c722fba055ce391859028671c8bca813f38e45f0409d9c722e9204cce3912e5025671c8c68812738e45c9408f9c7231aa044ce391681020e71c8bd280fb38e45c640719c722cf2032ce3916d9017e71c8b6880b7043c8f240599c720574a8c802280af0d5c049404d86ae0382024c7d523b5011671c8671065a352469b8cab00b5010e0ca8038807f116c01dc58b007100ae345800a80530fec00540278b3a027c000802706ae16742ab82c90149009e0008055070e16741038e39082a26040db81591bb603d459b8695046a04d47a640259c7208d2011c05b1892422c69940218e661f540d3400f9132042c0e84009a45216ac5ba90e2800f1a942cd80a48003056c005803b00420624003800100124af4014801507ce003c3888251121e3b4c091917a801f056c00092bd002a00a4963800700121c94346865704aa3492003c021000200ec0ad800b0312001c01192bc800f073400085bf0b7a030c06d802102b6178401d800b0012062496392bd0052009c00a92db001e06c4003804904a2058a003c15b0002008401d800b03124af496d92c7000e0024392868d27d2094c06380ba804300240038025281e02b40104025804a001c0ad947322b600042f0800f036100860ad8007082a56140128cfb000251cc2ec85e10b7a16fc01d8009003a1c44061802106420394021811d014209443888b530c1205f45eb873503c61142010c007082a0094a39871122de00846ee8043036500960ad8001000e456c09d8415257e178401d8009003a0094056803f008a466401540458f72322a01fc0ad0f72105496980e5064200ae38880210336013402288f6804b001c67d80010b7a16fc061815b00021784003803b0012456c00e92bf0bb21c4409d9585039a009439a802b211e0e7c73e83cf0c121c9409292d3121d00ae39a841500161c441a7802b007e36e40264025800e056c000915b082a176400e87111876026c310807102dd001e0ad80010bc216f401d8009120a001c05681cd004a015c95f836d00be44dc39a86a113f6002c1a8805880bf015c000801d0ff9015e012800702b600ec00085d90bc216f4005801d00be015c259405f815a002c388873518763f7402b811f001648ac00a914b0311009600380ad02b600ec48280010bb2009402f86a102a5017e012815b0076002c7eb8057a27e0622012c71102b600042ec85e1011e009409c813f00ae010c0d781a100be049420d405f800e00ec482800100124afc0e6801d0e224c2c1a7802b00be0d440dc8d2480bf040c4af405782b600042f085d9004a00ec00e8214800f056c01d8905000217642f085bd0b7e0074061800700fa015c012821480af01f425a89910979001e01d8905000216fc2de80c3000e015c0ad8725000216f401d800b0012094c02c92c7254244fc25a80db03e50166129811f1ec6031c7724057800e047c000803b001600241298049257e03dc4e180c70d0a0272024c253023e03f44e180c70d0a40442249006807f047c07b8083103629d402c8f670cee563453d40078d42001c01f88f70826002400e871101ce066c02281a904a101164878b5307760c8201fc15b00024afc01d801d0e221a34313930b03360132003c6a102b6000401d800b1c7e4b1c0c4400182b64c2ca4b87110e8e00ec0058009008a000468e8dbb082a166c2f89301000e330c1a88deb220a03347b1803f018e02e40a289de800f00ec0228001082a166c2f889050e221d1c06783bd13c100060ad80452616525c35487110e8e00ec00e80ab233600ac024953919c60494679800125a6456c2f8804d25d623dc1dd80068093007438880ab005601140048cc306a20c8407f404582b6525c01d800b008a1c948828826808b056ca4b87110076002c6619539031213940cf403b8092007401d815b25b644e408f85df292e136ca4487110e8e17942f58009074a0e0c09f8f75008a1d7c0be80991a2a18143534049803a00ec0ad92db227244642ef949709b61c4402486ef00ae049c310834f1a29015e08f84db0bbe1d1c2f285eb00ae03cc1f6805f0e6a011202fc5e5021a05240d792b5097613f202bc11f0e8e00740c393132bde0fb40e484bb1671012608c80990242004c19d403b80ae00ec0ad85df292e136ca4487110e8e17ac0058009009213dc04480651cfe12b493d813f016a067c02f81d300b1017e733872502860584227814701e1015e02f80498e22056c2ef949709b600ec02485e50bd607a402b81ba80bf056c02f8f670e22177ca4b84db007601243548747291217ac274800b0012) (q (ReplayFast.packedGroup 6 0x5439b873300be00b407388cd01964e1c45b9183111a04c411b824b1056041c0228f9d0bf61184a1d87c105060fdc08482d6809353cc11b801520061cb43ed8fe9116e1d6c466888d0e66011402480e708c2253406994c5007a14f2024c8b710560444063803d00524e0a01bc0c10b46153c2e840218112044404740158b3a400c3968801116e1d6c035807b002a00b4024804a802b03fc0109003119a214401b801480f7167407f9003119a214401b8021002a01ea046c145029d01ee277804a8043167480188b70eb61ccc03d859f0e6e038c04a80d7019a01ac0468119004102362cf80e30e6601ec04a812d11dd013e014804e806f168c0358747071a400c2ce80ff0e6601ec39b8037011a169407880d9034e053a046c73300f61cdc07a80f9034e073a01bc72d0fb623348e580af0b4a03c40468037013e0a8c88b40af81ea073c041831512a902b68848044814f03940719009012902966d2859d040e572c9c689608147004402c4081802203b203dc011070605ac0764011808a003c008806793da008a027cf5529a100662a580de80231a8c00c80a501fe01ac008953880330d4c033838301ba004400c86a3001e011403d80af017e436416882d905060204051804f01a5028e1f1871522ea2fcc90994fa80f7019c1c186a300f6029c16c407b8d460374008806701460f8c0938383003205ac03d84ff0186059c08c8163213d029e1c186a300ce037400883e3024e05ac0078045060a5004053838d017a1d1a053c6fd026e255423089a901e1028e1c1816b015a54c41d182d101460bdc375874a80cf003c11b94f280331a8c03380a701664634a0d832680230e0c351801107e2168c0b5800f0dfa01141f1801901ce0474a68401988c24f144ac804a80230f8c1c18019073a03bc008806b2c4607440458899045e03448ba4019808a006423083e307061a8c0b5812300da0464246882b0275048e00c83e300820e0c351816b06a6048a00cc3830d4605ac1f1800f0dfa011400c80d70d56034c3029577023219f2091c9eb1b4e058206ec38301fe07ba00cc02b07c603342d1800f0032035c0778171060a051c45440d18736077c0688ce906f5002e0358053037a009c06380e70016059404a404781a60014029922d0089001e023800701a6008c00287c72bae008c069812f00fa4e7c18887ba808f008c02380d3000a1f1c029404781a6011c06dc6ab0089011e002802301a6575c097939f10f222848f3807d008e1b22045c06b0e89014e013900302a5006e08f856d08da3ada00aca170089004e0149414801701ac0b4945b073a0c6c5a94005800a000408a4005820a006c01382070b3a0e1c8b785f101ba10840a48005095a022c5c8801300161c94779814080171674103801b020a45bc1c381b50b3a081c2f880dd004e0524256808b002a004c5c88e7f2b623bcc27e911916aa136c9d786a7001618bc4db8692808f00f4071401b80020e1c103810522de006c06d894680370414103859d070e06d40b6801b2766011c018404189be049a005c0530015006e1c3820722de1674002859d0036081c4c08363004e45bc1dd87250e460524020890f0f2e048c17f815f0dda06ac84d404184a60104350808a82db081c1c38027079a0c8c0b6814882df02ac11f80a080171a9c022861d1dc6002c82d416d80d64a2a00dc01b0ff500161e8809b01b60b24002405380a62cdc30280d2827f04fc90a4163a14a15cc7cd416189b23d620aec0ab177202820adc15300fa3cac1c6806b0e8d054e0a588b51076056a09ac1bd029e168c09a414b801e02d403888cd10a2052c0998091015601ac0ab93dd0b461d1c1c692a48297052c038884d0ff2053c0c980b88297003c05a8071037a001c0ab80b902961cb2005c43d00150536220800a828f13c400541398ae21682093c57108f1045e2b887e68073164c01c41038b8600e207fc599007102de2ca803881470e040e54035804e00d203fc1690299007649d820c801f0e040078139029e007405180b9015601fc03881ed29c6521203fc381001e04e400e80ab1dea041407a955711f1007601c80ab20060e040078139029e03d4aab85a5015201c403f886b0ba2368c27481e705164e9c22d810521dd003e00780f5003a053c05b802301c602ac0938d7a801f038c00e814f09de02dc914804501fe116c23080392aae003c05c848900e234e471585050b4603d40e1803080ef07b44b1401d816e008c0718045003a00e408180d300ee1aac6e280aa8207038c022801d0072118405b80230ade011405b80e3003a00e491489b701ea168c92a40b782a6034c05b86a901c6040c41c815882071c54713810311420356923800a816f02dc4468146816f054c06986a301c601141c080b7029e007404d81691b8200e423c80b90206400c23090ff06a6461c1419067071a47f406a40b782a6034c38a80e301fe13bc0ae8011073a54e4a2d81d10b46226405b817310a6045a0aec0e309de040c36388a11072056e071815981ea02ac94b800a82a7038c02286ab0bfa1a8c1c0907702ee00e40ba814e82971fcc5e6405d816a011402e86a90d56034c38a8745071a0ccc8b291cb028f400c466405d854204ac02280b5200602ac188860100ba008c07186a121f247648f482370cd65314069414589de038a09ad5571355) (ReplayFast.packedGroup 6 0x4afc763400d8e8e398c0eb81da8017003c00491e50016171c0048011002600542779003109a21ac00e85a30baa079c00c805f119a472c45b875b001a060c944838d01161aa43638305079a0e140ae401d803a004c00c805f001600242e38011002a0cbc80188b50fc201ac3a3838d0e1e4a948f28183005e258a00ec0130032017c00580090b8e004400a9003119a472c45a916b00d6281487185a30e8e0e340e34019801600242e3801100260054277832f2006213443588b5107601ac29c85071e16319401180370e861d1c354838d008a0074a0580ba802b039c0b880af11f1004e801884d10d622d43f088b70eb600341c380110062004c00a80e2802700c4004801300b605bc4774013808a002c008800d0b8e004c071808d01563d1c99b80430d46008c9d28fc08027002c00890030012171c4668851116a20ec8b5901b108a30a412191e511de008c11c8cd301fe042c2d2857721ce579c075846502e2006400981911c9e17f4a06880f119d0046801800b001203ec07a80df09de0044022401d801613bc351800d0012400c80d88a1070a01ac1ae942f0d8e19ac182916705f624dc16840158016151400685c70012023474489ab03ce168c1999181071a254a009c0e702e2523406f400f80ee038a006c00b0b8e400c4698871001a038c00780ab0026005402780290a0a04d401f8958801b01140068023004a04fa006c0092006002c2e38119008a00340088271065e460c082802d200622dc3ad882b21c612240f3805f002a007405083890d4622c40dd81a702a201b41d5937b0d2e4d5a00ed003116a45ac8eb82a102dd004646691cb116a20ec45b882b009e3d5401490e3140a4f346e6895909225234a0a81c50192168c089845b08be16d4282885f00721dbc0a8956100e9003680180d700563ef2005c045003a00440108033008e003408080cf001500360358027000a06f4004803b001a017a01dc1bd001205940138065006b52b40184033802200740198009008a033401a80d301ee1aac2fe804b0d46008419786fd0a0e1c2c0d688870fa222440aa80432846030201ac01d0066004438a80cd0d460e14025800906ba13e408c80290ace09c403490c28067002400e80110042011403180228023007400880450066008c9148035013606f201ac00900c6038a019c009033200cc07180af23c900ce0cc81bd0012011401980d32006054c30286a3116e24dc415863107e200f49c14033837a118400486ab129a224c20f88b700e21b3c3014011829e03c420f875b0022033200ec00906ba00740198009007600d406291e4806b00ec0de804500120a1437e841f20364dec7af872d0f96224c3fc838d0fb600d487f869d01ae118c1c8899723f2091ca5f403b817206f402280e308c200241ae812b00fa400c9be8f2b071a00d200ec045001200740a79009013d00d635486ab01121d1200ec009008a06f401d82850082038c00e807102ae3ff200ec04500120a140de835d0b3a081c01a83110092225c3e782b100da0072024c1bd008a0104071846100120a141ae896d21fe034c35487151b8253fc12d812720aa0eec826404180120a1400281bd06ba1fa460387d7071a224c4b680d329fe1aa487f80a6807700140de800900fa039402087e908c21f5c3e8800d1126214405d8699070e167410386d90aea15ec2d1815101490086029814e801f01bc07140098012003c01080e317720392010c04d00420c841a98d8b116e1d6c06a4021860a03bc00f400f8012003a00ed5cb1bb6045a007c093177202d2004c009012a02d437e800f01e622dc3ad8011862e0352007c00911ca0e1400780470e2a370406781bf128d003e0228009012a003c06c84ef070a03e4008808f0046049460c401181f203640f780ff02424cda007c0b5011e008409081a28013011400786fd001203bc18d803b0022034c6ee86eb010a4332008c00f00220384077831d073a007438a80ad1c4e107c3548bf31126077c0819245050643fc057403baab6003a004c011001e1bf40228049037a1cb43ed80b3010e002422d8fe90022003c37e814312b200a402f4009802206f4043800f0dfa1cb43ed88d310e201ac0338143021a13bc02f803729e608dc004803b016e00e2004c00f065a004402f86fd11a620fc282945500ca153c0698f0b291a00241f89174816f0e0439981c10e8e0c141b982d080cf3fa40074049808a0124008800f02720e0403381ef0045019e30780668093004400786fd008a012435180230166026e230809a816702bcaad409b8ade01ac3a1810b023501261c0809b0b360122057c0e70222031a02ec24900b902b63a186b3124101060de86a90082001406d80d3136e53fc2d1838d008a11841978c07067e0a143e8903d010501060de847f0d521bf41ae804508c21aac0698715136e53fc12d8041071a0c8400f9117209a0a1404e40898e2a034a03dc07d06ba017203bd003116a20ec0ac40138156555c009406f817201c40ad85a300ed01268018015016e012407180b902b6042c2d180ac809302dc801806b002a1ccc196807b0046012402280d7021a00b423085090112034c3028dc100de049c1a98eb2811317f480f894c80f70cb400a807b01123974063408980f6100c05b9003116e21f4415804508c2586c9c186b9141901ee19680b72006))) (q (ReplayFast.packedGroup 4 0x3e00780b5001e00260518008801f02e41c79003119a4a948e5815121d20a0c007800b16fe23f40f3905e801f02e4801838f1e5601f2002c011001e004c00381bd000a01ac07c801501f5004e0088115001e0014018800b0026025c03281cf043a020a009c011022a003c0de8005006201ac00980f9037a00560b280648027023c01690ad00bd0046002803101f6002c02a80590025003e0028031001e0044040801380b603e2008c00501ee00c4007810f0aa2004402b811f041e01442b58e708023001407c803100b6003e07d800580621bf40058005001e00d4025801107c632140509161005900460028035009600c43ca805e801f00c401194ad000a15ac236803100d6012c0078115023e04a402f91e51ce202c404783ff041d003e0058081011e47944778be5020a08dc02e91cb00f20282003c00b0b3603a403f86a1000d00162b68005001b04541ab801a800b002c0068b8b09d2166c2f785a308da00c402a8005037a042c2a3400580621bf4002810f018a00b47958ba1071a1aa4045400d88da01ac00581e70ada00341038055001e002c2cd874714361d0c1c6801701fa026435483b0801f11b40068207001601542b6806b0b7a44ac48281e11d5a007c835400d8ada002c2cd806b022a047c00d800d22563b6c0a680731da2) (q (ReplayFast.packedGroup 2 0x24005806b00f602d471380a30d5203d40388007029e555c054809101d21a840228023274a0cd2006c0050012002c09990030b3e052a004c00d001e0d74004400f801e002c00886fd119a1cb48e587db00260054030809c802b0044928800e8027003c37e84070023003c07980111772024a008c13d0015) (ReplayFast.packedGroup 1 0x3000244b4002400380060d42000c56900020012001c005000600042b44005801a0014055807d2006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37741 : (runProg 6 (evenMask 217) (s37741,get4 s37741 0) p37741).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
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
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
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
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h4 h20 h27 h28 h30 h46 h54 h56 h61 h64 h68 h76 h84 h90 h91 h100 h106 h107 h117 h120 h127 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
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
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s37741 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3619,(R Z7529 u28 28),(R u1 Z4 1)⟩,⟨Z794,(R Z4519 u107 107),Z794,Z794⟩,⟨Z1726,(R Z5350 u90 90),Z1726,Z1726⟩,⟨(R u57 Z2524 57),Z6951,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨Z290,Z3783,Z7723,Z290⟩,⟨(R (R u20 Z992 20) u28 28),(R (R Z4741 u76 76) u106 106),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1925,(R Z5587 u100 100),Z1925,Z1925⟩,⟨(R u56 (R u20 Z2679 20) 56),Z7089,(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4016 u76 76) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1174 71),(R (R Z4861 u76 76) u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2081 u100 100) u120 120),(R (R Z5698 u100 100) u117 117),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7197,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z652,(R Z4272 u90 90),Z652,Z652⟩,⟨(R u126 Z1535 126),(R (R Z5198 u90 90) u106 106),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2325,(R Z6409 u28 28),Z2325,Z2325⟩,⟨Z3390,Z7326,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3668,Z7584,(R u65 Z29 65)⟩,⟨(R u1 Z830 1),(R Z4570 u106 106),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1765,(R (R (R Z5373 u90 90) u106 106) u107 107),Z1765,Z1765⟩,⟨Z2592,(R Z6994 u28 28),Z2592,Z2592⟩⟩,⟨⟨(R u7 Z315 7),Z3827,(R Z7757 u28 28),(R u7 Z315 7)⟩,⟨Z1076,(R Z4779 u76 76),Z1076,Z1076⟩,⟨Z1959,(R Z5611 u106 106),Z1959,Z1959⟩,⟨(R u126 Z2815 126),Z7114,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z4060 u90 90),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z4887 u76 76),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2159 u46 46),(R (R (R Z5757 u106 106) u107 107) u117 117),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3106,Z7223,Z3106,Z3106⟩⟩,⟨⟨Z686,(R Z4306 u90 90),Z686,Z686⟩,⟨(R u127 Z1589 127),Z5242,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R Z2396 u106 106),Z6638,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3449,Z7407,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3715,Z7613,(R u65 Z67 65)⟩,⟨(R u20 Z877 20),Z4623,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u4 Z1825 4),(R (R Z5399 u90 90) u117 117),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2634,Z7046,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z332 71),Z3861,Z7806,(R u71 Z332 71)⟩,⟨Z1113,(R Z4815 u76 76),Z1113,Z1113⟩,⟨(R u7 Z1981 7),(R (R Z5654 u100 100) u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),Z7145,(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩⟩,⟨⟨Z550,(R Z4108 u117 117),Z550,Z550⟩,⟨(R Z1312 u28 28),Z4977,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2247,(R (R Z5798 u107 107) u117 117),Z2247,Z2247⟩,⟨(R u127 Z3257 127),Z7262,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u7 Z710 7),Z4404,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1643,(R (R Z5268 u106 106) u107 107),Z1643,Z1643⟩,⟨(R u127 Z2441 127),Z6898,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3521,Z7464,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3753,Z7671,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u27 (R u20 Z922 20) 27),(R Z4679 u117 117),(R u27 (R u20 Z922 20) 27),(R u27 (R u20 Z922 20) 27)⟩,⟨Z1879,(R Z5526 u100 100),Z1879,Z1879⟩,⟨Z2661,Z7068,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z369 71),(R Z3976 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1137 7),(R (R Z4838 u76 76) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2019 71),(R (R Z5674 u100 100) u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2949 121),Z7168,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z623,Z4223,Z623,Z623⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5014 u106 106),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2264,(R Z5848 u117 117),Z2264,Z2264⟩,⟨Z3341,Z7293,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4474 u100 100) u106 106),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1694 65),Z5296,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2487,(R Z6922 u28 28),Z2487,Z2487⟩,⟨Z3575,Z7503,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3635,Z7547,(R u1 Z16 1)⟩,⟨Z804,Z4535,Z804,Z804⟩,⟨Z1732,(R (R Z5355 u90 90) u100 100),Z1732,Z1732⟩,⟨(R u121 Z2542 121),Z6959,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z295,Z3789,(R Z7739 u28 28),Z295⟩,⟨Z1041,(R Z4746 u76 76),Z1041,Z1041⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5591 u100 100),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u56 (R u20 Z2684 20) 56),Z7095,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩⟩,⟨⟨Z450,(R Z4023 u76 76),Z450,Z450⟩,⟨(R u20 Z1187 20),(R (R Z4866 u76 76) u106 106),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u57 Z2089 57),(R Z5715 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 (R u27 Z3022 27) 57),Z7202,(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩⟩,⟨⟨Z663,(R (R Z4279 u90 90) u107 107),Z663,Z663⟩,⟨(R u126 Z1546 126),(R Z5203 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2339,Z6473,Z2339,Z2339⟩,⟨Z3417,Z7331,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3674,(R Z7589 u28 28),(R u65 Z33 65)⟩,⟨(R u65 Z847 65),(R Z4583 u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1788 u3 3),(R (R Z5377 u90 90) u106 106),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2605,Z7016,Z2605,Z2605⟩⟩,⟨⟨(R u71 Z319 71),Z3831,(R Z7764 u28 28),(R u71 Z319 71)⟩,⟨Z1088,(R (R Z4786 u76 76) u90 90),Z1088,Z1088⟩,⟨Z1963,(R Z5617 u107 107),Z1963,Z1963⟩,⟨Z2825,Z7123,Z2825,Z2825⟩⟩,⟨⟨Z500,(R Z4074 u100 100),Z500,Z500⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z4921 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2194,(R Z5766 u106 106),Z2194,Z2194⟩,⟨(R Z3119 u128 128),Z7231,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z691,(R Z4376 u100 100),Z691,Z691⟩,⟨Z1606,(R (R Z5248 u100 100) u106 106),Z1606,Z1606⟩,⟨Z2405,Z6886,Z2405,Z2405⟩,⟨Z3456,Z7416,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3722,Z7627,(R u65 Z71 65)⟩,⟨Z882,(R Z4635 u117 117),Z882,Z882⟩,⟨(R u4 Z1831 4),(R Z5406 u90 90),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2640,Z7051,Z2640,Z2640⟩⟩,⟨⟨(R u7 Z336 7),Z3866,Z7812,(R u7 Z336 7)⟩,⟨Z1118,(R Z4819 u76 76),Z1118,Z1118⟩,⟨(R u7 Z1990 7),(R Z5658 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u56 Z2903 56) u64 64),Z7149,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨Z559,(R Z4191 u90 90),Z559,Z559⟩,⟨(R (R u27 Z1363 27) u28 28),Z4989,(R (R u27 Z1363 27) u28 28),(R (R u27 Z1363 27) u28 28)⟩,⟨Z2251,(R (R Z5812 u107 107) u117 117),Z2251,Z2251⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7268,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4422 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1654 u128 128),(R (R Z5273 u106 106) u117 117),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2459,Z6903,Z2459,Z2459⟩,⟨Z3530,Z7472,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3758,(R Z7692 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z966 u84 84),(R Z4696 u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1894,Z5540,Z1894,Z1894⟩,⟨Z2665,Z7073,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z3988 u76 76) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1145 7),(R (R Z4842 u76 76) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2030,(R Z5680 u100 100),Z2030,Z2030⟩,⟨(R u121 Z2956 121),Z7176,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z629,Z4230,Z629,Z629⟩,⟨Z1475,(R Z5019 u106 106),Z1475,Z1475⟩,⟨(R (R (R (R Z2290 u76 76) u100 100) u106 106) u107 107),Z6030,(R (R (R (R Z2290 u76 76) u100 100) u106 106) u107 107),(R (R (R (R Z2290 u76 76) u100 100) u106 106) u107 107)⟩,⟨Z3355,Z7298,Z3355,Z3355⟩⟩,⟨⟨Z770,(R Z4487 u100 100),Z770,Z770⟩,⟨(R u65 Z1701 65),(R (R Z5328 u90 90) u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2495,Z6926,Z2495,Z2495⟩,⟨Z3589,Z7513,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3645,Z7559,(R u65 Z21 65)⟩,⟨Z808,Z4548,Z808,Z808⟩,⟨Z1744,(R (R (R Z5359 u90 90) u100 100) u117 117),Z1744,Z1744⟩,⟨Z2563,Z6965,Z2563,Z2563⟩⟩,⟨⟨(R u7 Z302 7),Z3805,(R Z7744 u28 28),(R u7 Z302 7)⟩,⟨Z1051,(R Z4770 u76 76),Z1051,Z1051⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5596 u100 100),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z7101,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩⟩,⟨⟨Z459,(R Z4042 u76 76),Z459,Z459⟩,⟨(R u56 (R u20 Z1195 20) 56),(R (R Z4871 u76 76) u107 107),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u57 Z2100 57),(R Z5734 u117 117),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7210,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4288 u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1555,Z5229,Z1555,Z1555⟩,⟨(R Z2346 u125 125),Z6513,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3427,Z7337,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3690,(R Z7593 u28 28),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u65 Z854 65),(R Z4595 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5383 u90 90) u107 107),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2611,Z7037,Z2611,Z2611⟩⟩,⟨⟨(R u71 Z324 71),Z3837,Z7773,(R u71 Z324 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R (R Z4790 u76 76) u90 90) u107 107),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1969,Z5627,Z1969,Z1969⟩,⟨(R Z2851 u63 63),(R Z7130 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R Z515 u3 3),(R Z4083 u106 106),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R u57 Z1244 57),(R (R Z4940 u90 90) u100 100),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2210,(R Z5772 u106 106),Z2210,Z2210⟩,⟨(R u126 Z3206 126),Z7243,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z699,(R Z4384 u106 106),Z699,Z699⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5252 u100 100),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2425 u63 63),Z6890,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3471,Z7436,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3733,Z7639,(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z911 u84 84) u90 90),Z4651,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1835,(R Z5511 u106 106),Z1835,Z1835⟩,⟨Z2646,Z7056,Z2646,Z2646⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),Z3875,Z7823,(R u7 (R u4 Z340 4) 7)⟩,⟨Z1124,(R Z4824 u76 76),Z1124,Z1124⟩,⟨(R u7 Z1996 7),(R (R Z5664 u100 100) u106 106),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2937 57),Z7154,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z599,(R Z4206 u100 100),Z599,Z599⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R Z4994 u100 100),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2255,Z5821,Z2255,Z2255⟩,⟨Z3321,Z7274,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z725 7),(R Z4434 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1658 u128 128),(R Z5279 u107 107),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6909,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3563,(R Z7491 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z265,Z3762,Z7705,Z265⟩,⟨(R u20 Z971 20),(R Z4715 u117 117),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1902,Z5564,Z1902,Z1902⟩,⟨Z2669,Z7078,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z415 65),(R Z3999 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1158 71),(R (R Z4847 u76 76) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u56 Z2047 56),(R Z5685 u100 100),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 Z2963 121),Z7185,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z637,Z4247,Z637,Z637⟩,⟨Z1485,Z5034,Z1485,Z1485⟩,⟨Z2295,Z6202,Z2295,Z2295⟩,⟨Z3375,Z7303,Z3375,Z3375⟩⟩,⟨⟨Z777,(R Z4494 u100 100),Z777,Z777⟩,⟨Z1712,(R (R Z5340 u90 90) u100 100),Z1712,Z1712⟩,⟨(R Z2504 u128 128),Z6934,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3595,Z7517,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3656,(R Z7578 u28 28),(R u65 Z25 65)⟩,⟨(R u1 Z814 1),(R Z4559 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1761 u100 100),(R Z5365 u90 90),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2585 u54 54),Z6984,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨(R u7 Z308 7),Z3823,(R Z7751 u28 28),(R u7 Z308 7)⟩,⟨(R Z1072 u117 117),(R (R Z4774 u76 76) u106 106),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1954,Z5606,Z1954,Z1954⟩,⟨(R (R Z2740 u54 54) u61 61),Z7105,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z464,Z4055,Z464,Z464⟩,⟨(R u56 Z1202 56),(R Z4877 u76 76),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5748 u117 117),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R Z3092 u64 64),(R Z7217 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z681,(R Z4296 u90 90),Z681,Z681⟩,⟨Z1581,(R Z5237 u106 106),Z1581,Z1581⟩,⟨(R u126 Z2384 126),(R Z6562 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3441,(R Z7355 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3708,Z7605,(R u1 Z42 1)⟩,⟨(R u20 Z866 20),(R Z4603 u107 107),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1819,(R Z5392 u90 90),Z1819,Z1819⟩,⟨Z2620,Z7041,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z328 71),Z3854,Z7797,(R u71 Z328 71)⟩,⟨Z1105,(R (R Z4794 u76 76) u90 90),Z1105,Z1105⟩,⟨Z1974,Z5641,Z1974,Z1974⟩,⟨(R u56 Z2884 56),(R Z7134 u28 28),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z4091,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R u121 Z1280 121),(R Z4947 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2243,(R Z5789 u107 107),Z2243,Z2243⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z7253 u28 28),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨Z703,Z4396,Z703,Z703⟩,⟨Z1635,Z5261,Z1635,Z1635⟩,⟨(R u127 Z2430 127),Z6894,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3512,(R Z7446 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),Z3739,(R Z7650 u28 28),(R u4 (R Z163 u3 3) 4)⟩,⟨(R Z915 u90 90),(R Z4660 u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1839,(R Z5521 u100 100),Z1839,Z1839⟩,⟨Z2651,Z7061,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z362 71),Z3879,Z7843,(R u71 Z362 71)⟩,⟨Z1128,(R (R Z4829 u76 76) u107 107),Z1128,Z1128⟩,⟨(R u71 Z2012 71),(R (R (R Z5668 u100 100) u106 106) u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2945 57),Z7159,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z615,(R Z4216 u106 106),Z615,Z615⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R Z5000 u100 100),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2259,(R Z5833 u117 117),Z2259,Z2259⟩,⟨Z3333,Z7279,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z740 71),Z4462,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1672 1),(R Z5288 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2481,Z6915,Z2481,Z2481⟩,⟨Z3569,Z7497,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z270,Z3776,Z7713,Z270⟩,⟨(R u20 (R u4 Z982 4) 20),(R Z4737 u76 76),(R u20 (R u4 Z982 4) 20),(R u20 (R u4 Z982 4) 20)⟩,⟨(R Z1921 u117 117),Z5570,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u56 (R u20 Z2673 20) 56),Z7084,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4010 u76 76) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1167 71),(R Z4853 u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z5691 u100 100),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7192 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z647,(R Z4263 u90 90),Z647,Z647⟩,⟨(R Z1496 u125 125),(R Z5052 u117 117),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6269,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3384,Z7321,Z3384,Z3384⟩⟩,⟨⟨Z782,(R (R Z4500 u100 100) u117 117),Z782,Z782⟩,⟨Z1720,(R Z5344 u90 90),Z1720,Z1720⟩,⟨(R u57 Z2509 57),Z6939,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3615,(R Z7523 u28 28),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,Z7532,(R u1 Z5 1)⟩,⟨Z798,(R Z4520 u107 107),Z798,Z798⟩,⟨Z1729,(R (R Z5352 u90 90) u100 100),Z1729,Z1729⟩,⟨(R u57 Z2525 57),Z6952,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨Z291,Z3784,Z7727,Z291⟩,⟨Z1023,(R (R Z4742 u76 76) u107 107),Z1023,Z1023⟩,⟨Z1928,(R (R Z5588 u100 100) u106 106),Z1928,Z1928⟩,⟨(R u20 Z2681 20),Z7090,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨Z436,(R Z4019 u76 76),Z436,Z436⟩,⟨(R u71 Z1175 71),(R (R Z4862 u76 76) u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z5700 u100 100),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨Z3018,Z7198,Z3018,Z3018⟩⟩,⟨⟨Z653,(R (R Z4274 u90 90) u106 106),Z653,Z653⟩,⟨(R u126 Z1536 126),(R Z5200 u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2332,(R Z6410 u28 28),Z2332,Z2332⟩,⟨Z3412,Z7327,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3670,Z7586,(R u65 Z30 65)⟩,⟨(R u65 Z840 65),(R Z4571 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1770,(R (R Z5374 u90 90) u106 106),Z1770,Z1770⟩,⟨Z2598,(R Z6995 u28 28),Z2598,Z2598⟩⟩,⟨⟨(R u7 Z316 7),Z3828,(R Z7759 u28 28),(R u7 Z316 7)⟩,⟨Z1077,(R (R Z4780 u76 76) u117 117),Z1077,Z1077⟩,⟨Z1960,(R Z5612 u106 106),Z1960,Z1960⟩,⟨(R u126 Z2816 126),(R Z7118 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4067,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z4892 u76 76),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2160,(R (R Z5759 u106 106) u107 107),Z2160,Z2160⟩,⟨Z3107,Z7225,Z3107,Z3107⟩⟩,⟨⟨Z687,(R Z4307 u90 90),Z687,Z687⟩,⟨(R u127 Z1594 127),(R Z5243 u117 117),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2401,Z6653,Z2401,Z2401⟩,⟨Z3451,Z7412,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3716,Z7614,(R u65 Z68 65)⟩,⟨(R u20 Z878 20),Z4624,(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R u4 Z1827 4),(R Z5401 u90 90),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2635,Z7047,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z333 71),Z3862,Z7808,(R u71 Z333 71)⟩,⟨Z1114,(R (R Z4816 u76 76) u106 106),Z1114,Z1114⟩,⟨(R u7 Z1984 7),(R Z5655 u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),Z7146,(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u4 Z551 4),Z4115,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z4979 u100 100),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2248,(R Z5800 u107 107),Z2248,Z2248⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7265,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4408 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1644,(R Z5269 u106 106),Z1644,Z1644⟩,⟨(R u127 Z2443 127),Z6899,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3524,Z7465,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3754,(R Z7689 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u27 (R u20 Z926 20) 27),Z4687,(R u27 (R u20 Z926 20) 27),(R u27 (R u20 Z926 20) 27)⟩,⟨Z1885,(R Z5527 u100 100),Z1885,Z1885⟩,⟨Z2662,Z7069,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z370 71),(R Z3983 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z4839 u76 76) u100 100) u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2021 71),(R (R Z5675 u100 100) u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2952 121),Z7169,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z625,Z4224,Z625,Z625⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5015 u106 106),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2266,Z5855,Z2266,Z2266⟩,⟨Z3351,Z7294,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4475 u100 100) u106 106),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1695 65),Z5301,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2489,Z6923,Z2489,Z2489⟩,⟨Z3577,Z7506,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3641,Z7548,(R (R u1 Z18 1) u3 3)⟩,⟨(R Z805 u76 76),(R Z4539 u117 117),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1734,(R (R Z5356 u90 90) u100 100),Z1734,Z1734⟩,⟨(R u121 Z2548 121),(R Z6961 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z296,Z3792,(R Z7741 u28 28),Z296⟩,⟨Z1044,(R (R Z4747 u76 76) u117 117),Z1044,Z1044⟩,⟨(R Z1947 u54 54),(R Z5592 u100 100),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u56 (R u20 Z2685 20) 56),Z7096,(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩⟩,⟨⟨Z452,(R Z4024 u76 76),Z452,Z452⟩,⟨(R u56 (R u20 Z1189 20) 56),(R (R Z4868 u76 76) u107 107),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R u57 Z2091 57),(R Z5723 u107 107),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3032 57),Z7203,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z4280 u90 90) u107 107),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R Z1547 u90 90),(R (R Z5204 u90 90) u117 117),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2342 u125 125),(R Z6493 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3422,Z7332,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3675,(R Z7590 u28 28),(R u65 Z34 65)⟩,⟨(R u65 Z849 65),(R Z4591 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1789 u3 3),(R (R (R Z5378 u90 90) u106 106) u117 117),(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨Z2607,Z7017,Z2607,Z2607⟩⟩,⟨⟨(R u71 Z320 71),Z3832,(R Z7768 u28 28),(R u71 Z320 71)⟩,⟨(R Z1097 u30 30),(R (R (R Z4787 u76 76) u90 90) u100 100),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1965,(R Z5618 u107 107),Z1965,Z1965⟩,⟨(R u56 Z2826 56),Z7124,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u27 Z503 27),(R Z4076 u100 100),(R u27 Z503 27),(R u27 Z503 27)⟩,⟨Z1235,(R Z4927 u106 106),Z1235,Z1235⟩,⟨Z2196,(R Z5768 u106 106),Z2196,Z2196⟩,⟨(R Z3120 u128 128),Z7234,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z692,Z4379,Z692,Z692⟩,⟨Z1614,(R (R Z5249 u100 100) u107 107),Z1614,Z1614⟩,⟨Z2406,Z6887,Z2406,Z2406⟩,⟨Z3458,Z7418,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3725,Z7632,(R Z87 u68 68)⟩,⟨Z884,(R Z4636 u117 117),Z884,Z884⟩,⟨Z1832,(R (R Z5408 u90 90) u117 117),Z1832,Z1832⟩,⟨Z2642,Z7052,Z2642,Z2642⟩⟩,⟨⟨(R u7 Z337 7),Z3868,Z7813,(R u7 Z337 7)⟩,⟨Z1119,(R Z4820 u76 76),Z1119,Z1119⟩,⟨(R u7 Z1992 7),(R (R Z5659 u100 100) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u56 (R Z2904 u54 54) 56) u64 64),Z7150,(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R u56 (R Z2904 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4192 u90 90),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R u27 Z1364 27) u28 28),(R Z4991 u100 100),(R (R u27 Z1364 27) u28 28),(R (R u27 Z1364 27) u28 28)⟩,⟨Z2252,Z5817,Z2252,Z2252⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7269,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u7 Z720 7),Z4427,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1655 u128 128),(R Z5275 u106 106),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2461,Z6904,Z2461,Z2461⟩,⟨Z3531,Z7479,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3759,(R Z7693 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z967 u84 84) u91 91),Z4703,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1897,(R Z5549 u106 106),Z1897,Z1897⟩,⟨Z2666,Z7074,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z392 1),(R Z3994 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1146 7),(R (R Z4843 u76 76) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2041,(R Z5681 u100 100),Z2041,Z2041⟩,⟨(R u121 Z2957 121),Z7180,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z631,Z4231,Z631,Z631⟩,⟨Z1476,(R Z5022 u107 107),Z1476,Z1476⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z6114,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3359,Z7299,Z3359,Z3359⟩⟩,⟨⟨Z771,(R Z4490 u100 100),Z771,Z771⟩,⟨(R u65 Z1703 65),(R Z5333 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2498,Z6928,Z2498,Z2498⟩,⟨Z3591,Z7514,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3647,Z7566,(R u65 Z22 65)⟩,⟨(R Z809 u76 76),(R (R Z4554 u106 106) u107 107),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1757,(R (R Z5361 u90 90) u100 100),Z1757,Z1757⟩,⟨Z2570,(R Z6972 u28 28),Z2570,Z2570⟩⟩,⟨⟨(R u7 Z304 7),Z3806,(R Z7748 u28 28),(R u7 Z304 7)⟩,⟨Z1054,(R Z4771 u76 76),Z1054,Z1054⟩,⟨Z1951,(R Z5598 u106 106),Z1951,Z1951⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z7102,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩⟩,⟨⟨Z460,(R Z4043 u76 76),Z460,Z460⟩,⟨Z1196,(R (R (R Z4872 u76 76) u107 107) u117 117),Z1196,Z1196⟩,⟨(R u57 Z2102 57),Z5736,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3046 121),Z7211,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4291 u90 90),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u27 Z1558 27),Z5233,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2347 u125 125),Z6526,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3430,Z7338,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3691,(R Z7594 u28 28),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u65 Z856 65),(R Z4596 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R (R Z5386 u90 90) u107 107) u117 117),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2612,Z7038,Z2612,Z2612⟩⟩,⟨⟨(R u71 Z325 71),Z3839,Z7777,(R u71 Z325 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z4791 u76 76) u90 90),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1971,(R Z5628 u117 117),Z1971,Z1971⟩,⟨(R u127 Z2868 127),(R Z7131 u28 28),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4084 u106 106),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z4944 u90 90),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2212,(R Z5777 u106 106),Z2212,Z2212⟩,⟨(R u126 Z3207 126),Z7244,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z700,(R Z4388 u107 107),Z700,Z700⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5253 u100 100),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2426 u63 63),(R Z6891 u28 28),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3472,Z7437,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z155 4) 20),Z3735,(R Z7645 u28 28),(R u20 (R u4 Z155 4) 20)⟩,⟨(R (R Z912 u84 84) u90 90),Z4654,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u4 Z1836 4),Z5513,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2647,(R Z7058 u28 28),Z2647,Z2647⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),Z3876,Z7825,(R u7 (R u4 Z341 4) 7)⟩,⟨Z1125,(R (R Z4826 u76 76) u100 100),Z1125,Z1125⟩,⟨(R u7 Z1997 7),(R (R Z5665 u100 100) u106 106),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2939 57),Z7155,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z602,Z4211,Z602,Z602⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z4995 u100 100),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2256,(R Z5824 u117 117),Z2256,Z2256⟩,⟨Z3323,Z7275,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z733 71),Z4447,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1659,(R Z5283 u107 107),Z1659,Z1659⟩,⟨(R (R Z2477 u46 46) u64 64),Z6910,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3564,Z7492,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z267,Z3763,Z7707,Z267⟩,⟨(R u20 (R u4 Z973 4) 20),(R Z4716 u117 117),(R u20 (R u4 Z973 4) 20),(R u20 (R u4 Z973 4) 20)⟩,⟨Z1908,Z5566,Z1908,Z1908⟩,⟨(R u20 Z2670 20),Z7080,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4002 u76 76) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1161 71),(R (R Z4849 u76 76) u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2052,(R Z5687 u100 100),Z2052,Z2052⟩,⟨(R (R u121 Z2964 121) u125 125),Z7188,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z641,Z4248,Z641,Z641⟩,⟨Z1487,Z5040,Z1487,Z1487⟩,⟨Z2310,Z6206,Z2310,Z2310⟩,⟨Z3376,Z7308,Z3376,Z3376⟩⟩,⟨⟨Z778,(R Z4495 u100 100),Z778,Z778⟩,⟨Z1713,(R Z5341 u90 90),Z1713,Z1713⟩,⟨(R Z2505 u128 128),(R Z6936 u28 28),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3596,Z7518,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3661,Z7581,(R u65 Z26 65)⟩,⟨(R u1 Z817 1),(R Z4560 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5366 u90 90),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R Z2586 u54 54),Z6985,(R Z2586 u54 54),(R Z2586 u54 54)⟩⟩,⟨⟨(R u7 Z309 7),Z3824,(R Z7752 u28 28),(R u7 Z309 7)⟩,⟨(R Z1073 u117 117),(R (R Z4775 u76 76) u107 107),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1955,(R (R Z5608 u106 106) u107 107),Z1955,Z1955⟩,⟨(R (R Z2741 u54 54) u61 61),Z7107,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4056,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1210,(R Z4878 u76 76),Z1210,Z1210⟩,⟨Z2145,(R (R Z5753 u106 106) u107 107),Z2145,Z2145⟩,⟨(R (R Z3093 u28 28) u64 64),Z7219,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z682,(R (R Z4298 u90 90) u117 117),Z682,Z682⟩,⟨Z1582,Z5239,Z1582,Z1582⟩,⟨(R u126 Z2388 126),Z6602,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3443,(R Z7357 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3710,Z7607,(R u1 Z43 1)⟩,⟨Z869,(R (R Z4607 u107 107) u117 117),Z869,Z869⟩,⟨Z1820,(R (R Z5393 u90 90) u117 117),Z1820,Z1820⟩,⟨Z2623,Z7042,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z329 71),Z3858,Z7798,(R u71 Z329 71)⟩,⟨Z1106,(R (R (R Z4795 u76 76) u90 90) u117 117),Z1106,Z1106⟩,⟨Z1975,Z5645,Z1975,Z1975⟩,⟨(R u56 Z2885 56),(R Z7136 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z4094,(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z4948 u90 90) u117 117),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2244,(R Z5794 u107 107),Z2244,Z2244⟩,⟨(R u127 Z3254 127),(R Z7254 u28 28),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z704,Z4399,Z704,Z704⟩,⟨Z1637,Z5263,Z1637,Z1637⟩,⟨Z2431,Z6895,Z2431,Z2431⟩,⟨Z3515,(R Z7451 u28 28),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z194,Z3741,Z7665,Z194⟩,⟨(R (R Z916 u84 84) u90 90),Z4667,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1871,(R (R Z5522 u100 100) u106 106),Z1871,Z1871⟩,⟨Z2656,Z7063,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z363 71),Z3881,Z7844,(R u71 Z363 71)⟩,⟨Z1129,(R Z4830 u76 76),Z1129,Z1129⟩,⟨(R u71 Z2013 71),(R (R Z5670 u100 100) u106 106),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2946 57),Z7163,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z618,(R Z4218 u107 107),Z618,Z618⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5002 u106 106),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2260,Z5841,Z2260,Z2260⟩,⟨Z3335,Z7283,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z742 71),Z4463,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1678 1),Z5290,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2482,Z6918,Z2482,Z2482⟩,⟨Z3570,Z7499,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z287,Z3778,Z7714,Z287⟩,⟨(R u20 Z983 20),(R Z4738 u76 76),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R Z1922 u117 117),Z5575,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u20 Z2676 20),(R Z7085 u28 28),(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4011 u76 76) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1169 71),(R Z4854 u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2078 u100 100),(R Z5693 u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7193,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z649,(R (R Z4266 u90 90) u100 100),Z649,Z649⟩,⟨(R Z1497 u125 125),(R Z5194 u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6278,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3385,(R Z7322 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z783,(R Z4506 u100 100),Z783,Z783⟩,⟨Z1723,(R Z5345 u90 90),Z1723,Z1723⟩,⟨(R u57 Z2512 57),Z6942,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3616,(R Z7524 u28 28),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3632,Z7541,(R u1 Z7 1)⟩,⟨Z799,Z4528,Z799,Z799⟩,⟨Z1730,(R (R (R Z5353 u90 90) u100 100) u106 106),Z1730,Z1730⟩,⟨(R u121 Z2535 121),Z6953,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z293,Z3786,Z7730,Z293⟩,⟨Z1032,(R Z4743 u76 76),Z1032,Z1032⟩,⟨Z1931,(R (R Z5589 u100 100) u107 107),Z1931,Z1931⟩,⟨(R u20 Z2682 20),Z7091,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨Z440,(R Z4020 u76 76),Z440,Z440⟩,⟨Z1182,(R (R Z4863 u76 76) u106 106),Z1182,Z1182⟩,⟨Z2083,(R (R Z5703 u100 100) u117 117),Z2083,Z2083⟩,⟨(R u57 Z3020 57),Z7199,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z654,(R (R Z4275 u90 90) u106 106),Z654,Z654⟩,⟨(R u126 Z1541 126),(R Z5201 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2334,Z6422,Z2334,Z2334⟩,⟨Z3413,Z7328,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3671,Z7587,(R u65 Z31 65)⟩,⟨(R u65 Z843 65),(R (R Z4575 u106 106) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1773,(R (R Z5375 u90 90) u106 106),Z1773,Z1773⟩,⟨Z2599,(R Z6996 u28 28),Z2599,Z2599⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z3829,(R Z7760 u28 28),(R u7 (R Z317 u3 3) 7)⟩,⟨Z1079,(R Z4782 u76 76),Z1079,Z1079⟩,⟨Z1961,(R (R Z5613 u106 106) u117 117),Z1961,Z1961⟩,⟨(R u126 Z2818 126),Z7121,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),Z4068,(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R Z1232 u120 120),(R Z4896 u76 76),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2161 u46 46),(R Z5761 u106 106),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3117,Z7227,Z3117,Z3117⟩⟩,⟨⟨Z689,(R Z4308 u90 90),Z689,Z689⟩,⟨(R u127 Z1595 127),Z5245,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2402,Z6884,Z2402,Z2402⟩,⟨Z3454,(R Z7413 u28 28),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3718,Z7616,(R u65 Z69 65)⟩,⟨(R u20 Z879 20),Z4627,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u4 Z1828 4),(R Z5403 u90 90),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2637,Z7048,Z2637,Z2637⟩⟩,⟨⟨Z334,Z3863,Z7809,Z334⟩,⟨Z1115,(R (R Z4817 u76 76) u107 107),Z1115,Z1115⟩,⟨(R u7 Z1986 7),(R Z5656 u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u56 (R Z2901 u54 54) 56),Z7147,(R u56 (R Z2901 u54 54) 56),(R u56 (R Z2901 u54 54) 56)⟩⟩,⟨⟨(R u4 Z555 4),Z4116,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u27 Z1358 27),(R Z4981 u106 106),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2249,(R Z5805 u107 107),Z2249,Z2249⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7266,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z714 7),Z4415,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1646,(R Z5270 u106 106),Z1646,Z1646⟩,⟨(R Z2449 u107 107),Z6900,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3527,Z7466,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3756,(R Z7690 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z956,Z4688,Z956,Z956⟩,⟨Z1888,(R (R Z5528 u100 100) u117 117),Z1888,Z1888⟩,⟨Z2663,Z7070,Z2663,Z2663⟩⟩,⟨⟨(R Z386 u68 68),(R Z3984 u76 76),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u7 Z1141 7),(R (R (R Z4840 u76 76) u100 100) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2022 71),(R (R (R Z5676 u100 100) u107 107) u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2953 121),Z7170,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z626,Z4226,Z626,Z626⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5016 u106 106),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2267,(R Z5858 u117 117),Z2267,Z2267⟩,⟨Z3352,Z7295,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4478 u100 100) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1698 65),Z5305,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2491,Z6924,Z2491,Z2491⟩,⟨Z3578,Z7508,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3642,Z7550,(R u65 Z19 65)⟩,⟨(R Z806 u76 76),(R Z4540 u117 117),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1735,(R (R Z5357 u90 90) u100 100),Z1735,Z1735⟩,⟨(R Z2556 u117 117),Z6962,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨Z297,Z3801,(R Z7742 u28 28),Z297⟩,⟨Z1046,(R Z4749 u76 76),Z1046,Z1046⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5593 u100 100),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2694,(R Z7097 u28 28),Z2694,Z2694⟩⟩,⟨⟨Z453,(R Z4030 u76 76),Z453,Z453⟩,⟨(R u56 Z1191 56),(R (R Z4869 u76 76) u107 107),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u57 Z2093 57),Z5730,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 (R u27 Z3033 27) 57),Z7204,(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4283 u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1553,(R Z5206 u90 90),Z1553,Z1553⟩,⟨(R Z2344 u125 125),Z6502,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3424,Z7334,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3677,(R Z7591 u28 28),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u65 Z851 65),(R Z4592 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1790 u3 3),(R (R Z5380 u90 90) u106 106),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2608,Z7018,Z2608,Z2608⟩⟩,⟨⟨(R u71 Z321 71),Z3833,Z7769,(R u71 Z321 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4788 u76 76) u90 90),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1966,(R Z5623 u107 107),Z1966,Z1966⟩,⟨(R u56 Z2832 56),Z7126,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨Z506,Z4079,Z506,Z506⟩,⟨(R u57 (R u27 Z1239 27) 57),Z4931,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2198,(R Z5769 u106 106),Z2198,Z2198⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z7238 u28 28),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z693,Z4380,Z693,Z693⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5250 u100 100),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2408,Z6888,Z2408,Z2408⟩,⟨Z3469,Z7419,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3727,Z7637,(R u71 (R u65 Z125 65) 71)⟩,⟨Z897,Z4643,Z897,Z897⟩,⟨(R u4 Z1833 4),(R Z5410 u90 90),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2644,Z7054,Z2644,Z2644⟩⟩,⟨⟨(R u7 Z338 7),Z3873,Z7817,(R u7 Z338 7)⟩,⟨Z1121,(R Z4821 u76 76),Z1121,Z1121⟩,⟨(R u7 Z1993 7),(R Z5661 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2935 57),Z7152,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4200,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R u27 Z1365 27) u28 28),(R (R Z4992 u100 100) u106 106),(R (R u27 Z1365 27) u28 28),(R (R u27 Z1365 27) u28 28)⟩,⟨Z2253,Z5818,Z2253,Z2253⟩,⟨Z3317,Z7270,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z722 7),(R Z4430 u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1656 u128 128),(R Z5277 u107 107),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2463,Z6905,Z2463,Z2463⟩,⟨Z3533,Z7489,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z247,Z3760,(R Z7694 u28 28),Z247⟩,⟨(R (R Z968 u84 84) u91 91),Z4704,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1898,(R Z5552 u107 107),Z1898,Z1898⟩,⟨(R u56 Z2667 56),Z7075,(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R u1 Z395 1),(R Z3995 u76 76),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u7 Z1148 7),(R (R Z4844 u76 76) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u56 Z2042 56),(R Z5682 u100 100),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 Z2961 121),Z7181,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z632,Z4235,Z632,Z632⟩,⟨Z1481,(R Z5027 u107 107),Z1481,Z1481⟩,⟨(R (R (R (R Z2292 u76 76) u100 100) u106 106) u107 107),Z6138,(R (R (R (R Z2292 u76 76) u100 100) u106 106) u107 107),(R (R (R (R Z2292 u76 76) u100 100) u106 106) u107 107)⟩,⟨Z3372,Z7300,Z3372,Z3372⟩⟩,⟨⟨Z774,(R Z4491 u100 100),Z774,Z774⟩,⟨(R u65 Z1704 65),(R (R Z5336 u90 90) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2501 u128 128),Z6932,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3593,Z7515,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3651,Z7567,(R u65 Z23 65)⟩,⟨(R Z810 u76 76),(R (R Z4555 u106 106) u107 107),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R Z5363 u90 90) u106 106),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R Z2581 u54 54),Z6976,(R Z2581 u54 54),(R Z2581 u54 54)⟩⟩,⟨⟨(R u7 Z305 7),Z3808,(R Z7749 u28 28),(R u7 Z305 7)⟩,⟨Z1060,(R (R Z4772 u76 76) u100 100),Z1060,Z1060⟩,⟨Z1952,Z5603,Z1952,Z1952⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),Z7103,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩⟩,⟨⟨Z461,(R Z4044 u76 76),Z461,Z461⟩,⟨(R u56 Z1197 56),(R (R Z4874 u76 76) u107 107),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u121 Z2126 121),Z5741,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7213,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z679,(R Z4292 u90 90),Z679,Z679⟩,⟨(R u27 Z1559 27),(R Z5235 u100 100),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u126 Z2377 126),(R Z6538 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3433,Z7340,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3696,(R Z7595 u28 28),(R u1 Z40 1)⟩,⟨Z859,(R Z4599 u107 107),Z859,Z859⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R Z5388 u90 90) u107 107),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2613,Z7039,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z326 71),Z3840,Z7780,(R u71 Z326 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z4792 u76 76) u90 90),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1972,Z5630,Z1972,Z1972⟩,⟨(R u127 Z2869 127),(R Z7132 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4087 u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u57 (R u27 Z1250 27) 57),(R Z4945 u90 90),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨Z2213,(R Z5781 u106 106),Z2213,Z2213⟩,⟨(R u126 Z3208 126),(R Z7249 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z701,Z4391,Z701,Z701⟩,⟨Z1633,(R (R Z5254 u100 100) u117 117),Z1633,Z1633⟩,⟨(R Z2427 u63 63),Z6892,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3475,Z7440,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z160 4) 20),Z3737,(R Z7646 u28 28),(R u20 (R u4 Z160 4) 20)⟩,⟨(R Z913 u84 84),Z4655,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u4 Z1837 4),Z5514,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2648,Z7059,Z2648,Z2648⟩⟩,⟨⟨(R u7 Z342 7),Z3877,Z7828,(R u7 Z342 7)⟩,⟨Z1126,(R Z4827 u76 76),Z1126,Z1126⟩,⟨(R u71 Z2007 71),(R (R Z5666 u100 100) u106 106),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2940 57),Z7156,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z605,(R Z4214 u106 106),Z605,Z605⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R Z4996 u100 100),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨Z2257,Z5826,Z2257,Z2257⟩,⟨Z3327,Z7276,Z3327,Z3327⟩⟩,⟨⟨(R u71 Z736 71),Z4451,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1663 1),Z5285,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6911,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3566,Z7494,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z268,Z3764,Z7708,Z268⟩,⟨(R u20 (R u4 Z976 4) 20),(R Z4734 u76 76),(R u20 (R u4 Z976 4) 20),(R u20 (R u4 Z976 4) 20)⟩,⟨Z1919,Z5567,Z1919,Z1919⟩,⟨(R u56 Z2671 56),Z7082,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4007 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1163 71),(R (R Z4850 u76 76) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2058,(R Z5688 u100 100),Z2058,Z2058⟩,⟨Z2965,Z7189,Z2965,Z2965⟩⟩,⟨⟨Z644,(R Z4259 u90 90),Z644,Z644⟩,⟨Z1490,Z5045,Z1490,Z1490⟩,⟨(R (R Z2316 u46 46) u61 61),Z6217,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3380,Z7309,Z3380,Z3380⟩⟩,⟨⟨Z779,(R (R Z4498 u100 100) u117 117),Z779,Z779⟩,⟨Z1717,(R (R Z5342 u90 90) u106 106),Z1717,Z1717⟩,⟨(R Z2506 u128 128),Z6937,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3613,Z7520,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3663,Z7582,(R u65 Z27 65)⟩,⟨(R u1 Z821 1),(R Z4564 u106 106),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1763 u106 106),(R (R Z5369 u90 90) u117 117),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2587,Z6988,Z2587,Z2587⟩⟩,⟨⟨(R u7 Z310 7),Z3825,(R Z7753 u28 28),(R u7 Z310 7)⟩,⟨(R Z1074 u117 117),(R Z4776 u76 76),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1956,(R Z5609 u106 106),Z1956,Z1956⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7108 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4058 u90 90),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1222,(R Z4881 u76 76),Z1222,Z1222⟩,⟨Z2151,(R (R Z5754 u106 106) u107 107),Z2151,Z2151⟩,⟨(R (R Z3094 u28 28) u64 64),Z7220,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z683,(R (R Z4299 u90 90) u117 117),Z683,Z683⟩,⟨(R u127 Z1583 127),Z5240,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u126 Z2390 126),Z6610,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3445,Z7378,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3712,Z7608,(R u1 Z44 1)⟩,⟨Z873,(R (R Z4608 u107 107) u117 117),Z873,Z873⟩,⟨(R u4 Z1822 4),(R Z5395 u90 90),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2629,(R Z7043 u28 28),Z2629,Z2629⟩⟩,⟨⟨(R u71 Z330 71),Z3859,Z7799,(R u71 Z330 71)⟩,⟨Z1108,(R (R Z4797 u76 76) u90 90),Z1108,Z1108⟩,⟨Z1976,(R Z5648 u117 117),Z1976,Z1976⟩,⟨(R u56 Z2888 56),Z7138,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z547,Z4095,Z547,Z547⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z4950 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2245,(R Z5796 u107 107),Z2245,Z2245⟩,⟨(R u127 Z3255 127),(R Z7255 u28 28),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z705,Z4400,Z705,Z705⟩,⟨Z1638,(R Z5264 u117 117),Z1638,Z1638⟩,⟨(R u127 Z2435 127),Z6896,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3517,Z7454,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3750,Z7668,(R u7 (R u1 Z195 1) 7)⟩,⟨Z917,Z4668,Z917,Z917⟩,⟨Z1873,(R (R Z5523 u100 100) u107 107),Z1873,Z1873⟩,⟨Z2658,Z7064,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z364 71),(R Z3974 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1132 7),(R Z4832 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2016 71),(R (R Z5672 u100 100) u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2947 57),Z7164,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z620,(R Z4219 u107 107),Z620,Z620⟩,⟨Z1447,Z5010,Z1447,Z1447⟩,⟨Z2261,(R Z5843 u117 117),Z2261,Z2261⟩,⟨Z3337,Z7285,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z745 71),Z4464,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1689 65),Z5292,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2484,Z6919,Z2484,Z2484⟩,⟨Z3572,Z7500,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z288,Z3780,Z7716,Z288⟩,⟨(R u20 (R u4 Z986 4) 20),(R (R Z4739 u76 76) u100 100),(R u20 (R u4 Z986 4) 20),(R u20 (R u4 Z986 4) 20)⟩,⟨(R Z1923 u117 117),Z5579,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u56 Z2677 56),Z7086,(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4012 u76 76) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1171 71),(R Z4857 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2079 u100 100) u120 120),(R (R Z5694 u100 100) u117 117),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7194,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z650,(R (R Z4267 u90 90) u100 100),Z650,Z650⟩,⟨(R Z1498 u125 125),(R (R Z5196 u90 90) u100 100),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2322,Z6374,Z2322,Z2322⟩,⟨Z3386,Z7323,Z3386,Z3386⟩⟩,⟨⟨Z787,(R Z4507 u100 100),Z787,Z787⟩,⟨Z1724,(R Z5347 u90 90),Z1724,Z1724⟩,⟨(R u57 Z2518 57),Z6948,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3617,(R Z7525 u28 28),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3633,Z7544,(R u1 Z15 1)⟩,⟨Z800,Z4531,Z800,Z800⟩,⟨Z1731,(R (R (R Z5354 u90 90) u100 100) u107 107),Z1731,Z1731⟩,⟨(R u121 Z2541 121),Z6955,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z294,Z3787,Z7732,Z294⟩,⟨Z1038,(R Z4745 u76 76),Z1038,Z1038⟩,⟨Z1937,(R Z5590 u100 100),Z1937,Z1937⟩,⟨(R u56 Z2683 56),Z7092,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨Z446,(R Z4022 u76 76),Z446,Z446⟩,⟨(R u20 Z1183 20),(R (R (R Z4864 u76 76) u106 106) u117 117),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u57 Z2086 57),(R Z5710 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3021 57),Z7200,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z657,(R (R Z4276 u90 90) u106 106),Z657,Z657⟩,⟨(R u126 Z1542 126),(R Z5202 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2336,Z6445,Z2336,Z2336⟩,⟨Z3415,Z7330,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3672,(R Z7588 u28 28),(R u65 Z32 65)⟩,⟨(R u65 Z845 65),(R (R Z4576 u106 106) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1787 u3 3),(R (R Z5376 u90 90) u106 106),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2602,Z7009,Z2602,Z2602⟩⟩,⟨⟨(R u71 Z318 71),Z3830,(R Z7761 u28 28),(R u71 Z318 71)⟩,⟨Z1082,(R (R Z4785 u76 76) u90 90),Z1082,Z1082⟩,⟨Z1962,(R Z5615 u106 106),Z1962,Z1962⟩,⟨(R (R Z2821 u117 117) u120 120),Z7122,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨Z493,Z4071,Z493,Z493⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z4899 u76 76) u117 117),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2162 u46 46),(R Z5762 u106 106),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R Z3118 u128 128),(R Z7228 u28 28),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z690,(R Z4375 u100 100),Z690,Z690⟩,⟨(R Z1600 u91 91),(R Z5247 u100 100),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2403,Z6885,Z2403,Z2403⟩,⟨Z3455,Z7415,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3719,Z7623,(R u65 Z70 65)⟩,⟨Z881,Z4631,Z881,Z881⟩,⟨Z1829,(R (R Z5404 u90 90) u117 117),Z1829,Z1829⟩,⟨Z2638,Z7049,Z2638,Z2638⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),Z3864,Z7810,(R u7 (R u4 Z335 4) 7)⟩,⟨Z1116,(R Z4818 u76 76),Z1116,Z1116⟩,⟨(R u7 Z1987 7),(R Z5657 u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),Z7148,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4190 u90 90),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R u27 Z1362 27) u28 28),Z4983,(R (R u27 Z1362 27) u28 28),(R (R u27 Z1362 27) u28 28)⟩,⟨Z2250,(R Z5809 u107 107),Z2250,Z2250⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7267,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z716 7),Z4416,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1649,(R Z5271 u106 106),Z1649,Z1649⟩,⟨Z2454,Z6901,Z2454,Z2454⟩,⟨Z3528,Z7469,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3757,(R Z7691 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z4695 u117 117),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1893,(R Z5530 u100 100),Z1893,Z1893⟩,⟨Z2664,(R Z7072 u28 28),Z2664,Z2664⟩⟩,⟨⟨Z387,(R (R Z3986 u76 76) u90 90),Z387,Z387⟩,⟨(R u7 Z1143 7),(R (R Z4841 u76 76) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2023 71),(R (R Z5678 u100 100) u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2955 121),Z7173,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z628,Z4227,Z628,Z628⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5017 u106 106) u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u107 107),(R Z5864 u117 117),(R (R (R Z2289 u100 100) u106 106) u107 107),(R (R (R Z2289 u100 100) u106 106) u107 107)⟩,⟨Z3353,(R Z7297 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z758,(R Z4486 u100 100),Z758,Z758⟩,⟨(R u65 Z1700 65),(R Z5308 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2493,Z6925,Z2493,Z2493⟩,⟨Z3579,(R Z7512 u28 28),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3644,Z7557,(R u65 Z20 65)⟩,⟨(R Z807 u76 76),Z4547,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1738,(R (R Z5358 u90 90) u100 100),Z1738,Z1738⟩,⟨Z2560,Z6964,Z2560,Z2560⟩⟩,⟨⟨Z298,Z3803,(R Z7743 u28 28),Z298⟩,⟨Z1047,(R (R Z4768 u76 76) u90 90),Z1047,Z1047⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5594 u100 100) u117 117),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7100,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z456,(R (R Z4036 u76 76) u117 117),Z456,Z456⟩,⟨(R u20 Z1193 20),(R (R Z4870 u76 76) u107 107),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u57 Z2095 57),Z5733,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 (R u27 Z3034 27) 57),Z7207,(R u57 (R u27 Z3034 27) 57),(R u57 (R u27 Z3034 27) 57)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4284 u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u27 Z1554 27),(R Z5223 u100 100),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2345 u125 125),Z6509,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3425,Z7336,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3689,(R Z7592 u28 28),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u65 Z853 65),(R Z4594 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1791 u3 3),(R (R Z5382 u90 90) u107 107),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2610,Z7026,Z2610,Z2610⟩⟩,⟨⟨(R u71 Z322 71),Z3835,Z7772,(R u71 Z322 71)⟩,⟨(R Z1099 u54 54),(R (R (R Z4789 u76 76) u90 90) u106 106),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1968,Z5625,Z1968,Z1968⟩,⟨Z2838,(R Z7129 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u27 Z509 27),(R Z4082 u106 106),(R u27 Z509 27),(R u27 Z509 27)⟩,⟨(R u57 Z1242 57),Z4935,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2207,(R (R Z5770 u106 106) u117 117),Z2207,Z2207⟩,⟨(R u126 Z3204 126),Z7240,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z695,(R Z4383 u106 106),Z695,Z695⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5251 u100 100),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2423,Z6889,Z2423,Z2423⟩,⟨Z3470,Z7421,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3729,Z7638,(R u71 (R u65 Z126 65) 71)⟩,⟨Z909,Z4644,Z909,Z909⟩,⟨(R u4 Z1834 4),(R (R Z5413 u90 90) u117 117),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2645,Z7055,Z2645,Z2645⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),Z3874,Z7821,(R u7 (R u4 Z339 4) 7)⟩,⟨Z1123,(R (R Z4822 u76 76) u117 117),Z1123,Z1123⟩,⟨(R u7 Z1995 7),(R (R (R Z5663 u100 100) u106 106) u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2936 57),Z7153,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R Z569 u28 28),Z4203,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R u27 Z1366 27) u28 28),(R (R Z4993 u100 100) u107 107),(R (R u27 Z1366 27) u28 28),(R (R u27 Z1366 27) u28 28)⟩,⟨Z2254,(R Z5819 u117 117),Z2254,Z2254⟩,⟨Z3319,Z7273,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z723 7),(R Z4431 u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1657 u128 128),(R Z5278 u107 107),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2472,Z6906,Z2472,Z2472⟩,⟨Z3534,Z7490,Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z262,Z3761,(R Z7695 u28 28),Z262⟩,⟨(R Z969 u91 91),(R Z4714 u117 117),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1899,(R Z5557 u107 107),Z1899,Z1899⟩,⟨Z2668,Z7077,Z2668,Z2668⟩⟩,⟨⟨(R u1 Z398 1),(R Z3996 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1149 7),(R (R (R Z4845 u76 76) u100 100) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u56 Z2044 56),(R (R Z5683 u100 100) u117 117),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z2962 121),Z7183,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z635,(R Z4239 u117 117),Z635,Z635⟩,⟨Z1484,Z5029,Z1484,Z1484⟩,⟨(R (R (R Z2294 u76 76) u100 100) u106 106),Z6142,(R (R (R Z2294 u76 76) u100 100) u106 106),(R (R (R Z2294 u76 76) u100 100) u106 106)⟩,⟨Z3373,Z7301,Z3373,Z3373⟩⟩,⟨⟨Z775,(R Z4492 u100 100),Z775,Z775⟩,⟨Z1706,(R Z5338 u90 90),Z1706,Z1706⟩,⟨(R Z2503 u128 128),Z6933,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3594,Z7516,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3653,(R Z7568 u28 28),(R u65 Z24 65)⟩,⟨Z811,(R (R Z4556 u106 106) u107 107),Z811,Z811⟩,⟨(R (R Z1760 u100 100) u106 106),(R (R Z5364 u90 90) u107 107),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R Z2582 u54 54),Z6978,(R Z2582 u54 54),(R Z2582 u54 54)⟩⟩,⟨⟨(R u7 Z306 7),Z3809,(R Z7750 u28 28),(R u7 Z306 7)⟩,⟨Z1070,(R Z4773 u76 76),Z1070,Z1070⟩,⟨Z1953,(R Z5604 u117 117),Z1953,Z1953⟩,⟨Z2735,Z7104,Z2735,Z2735⟩⟩,⟨⟨Z462,Z4054,Z462,Z462⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z4876 u76 76),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u121 Z2128 121),Z5745,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3071,Z7216,Z3071,Z3071⟩⟩,⟨⟨Z680,(R Z4295 u90 90),Z680,Z680⟩,⟨(R u27 Z1564 27),Z5236,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u126 Z2382 126),(R Z6542 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3437,Z7342,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3707,(R Z7596 u28 28),(R u1 Z41 1)⟩,⟨Z864,(R Z4602 u107 107),Z864,Z864⟩,⟨(R Z1817 u107 107),(R Z5390 u90 90),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2619,Z7040,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z327 71),Z3841,Z7787,(R u71 Z327 71)⟩,⟨Z1103,(R (R Z4793 u76 76) u90 90),Z1103,Z1103⟩,⟨Z1973,Z5636,Z1973,Z1973⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z7133 u28 28),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z4088 u107 107),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R u121 Z1279 121),(R Z4946 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2242,(R (R Z5784 u106 106) u117 117),Z2242,Z2242⟩,⟨(R u126 Z3209 126),(R Z7250 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z702,Z4392,Z702,Z702⟩,⟨Z1634,(R Z5256 u100 100),Z1634,Z1634⟩,⟨Z2429,Z6893,Z2429,Z2429⟩,⟨Z3509,Z7442,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z161 4) 20),Z3738,(R Z7647 u28 28),(R u20 (R u4 Z161 4) 20)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4659 u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u4 Z1838 4),Z5519,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2649,Z7060,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z343 7),Z3878,Z7832,(R u7 Z343 7)⟩,⟨Z1127,(R (R Z4828 u76 76) u106 106),Z1127,Z1127⟩,⟨(R u71 Z2010 71),(R (R Z5667 u100 100) u106 106),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2941 57),Z7158,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z609,(R Z4215 u106 106),Z609,Z609⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R Z4998 u100 100) u117 117),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2258,Z5830,Z2258,Z2258⟩,⟨Z3328,Z7278,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z739 71),(R Z4455 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1666 1),Z5287,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6912,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3568,Z7495,Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z269,Z3775,Z7709,Z269⟩,⟨(R u20 (R u4 Z980 4) 20),(R (R Z4735 u76 76) u90 90),(R u20 (R u4 Z980 4) 20),(R u20 (R u4 Z980 4) 20)⟩,⟨(R Z1920 u117 117),(R Z5568 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u56 Z2672 56),Z7083,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4008 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1165 71),(R Z4852 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2071,(R (R Z5689 u100 100) u117 117),Z2071,Z2071⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7191,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z646,(R Z4260 u90 90),Z646,Z646⟩,⟨(R Z1495 u125 125),Z5049,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6245,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3382,Z7320,Z3382,Z3382⟩⟩,⟨⟨Z780,(R (R Z4499 u100 100) u117 117),Z780,Z780⟩,⟨Z1718,(R (R Z5343 u90 90) u107 107),Z1718,Z1718⟩,⟨Z2507,Z6938,Z2507,Z2507⟩,⟨Z3614,Z7521,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3665,Z7583,(R u65 Z28 65)⟩,⟨(R u1 Z823 1),(R Z4567 u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1764 u100 100) u106 106),(R Z5371 u90 90),(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,⟨Z2590,(R Z6993 u28 28),Z2590,Z2590⟩⟩,⟨⟨(R u7 Z314 7),Z3826,(R Z7754 u28 28),(R u7 Z314 7)⟩,⟨(R Z1075 u117 117),(R Z4778 u76 76),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1957,(R Z5610 u106 106),Z1957,Z1957⟩,⟨(R (R Z2744 u54 54) u61 61),Z7112,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R Z4059 u90 90),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R Z1229 u84 84),(R Z4884 u76 76),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2157 u46 46),(R (R Z5755 u106 106) u107 107),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7222,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z684,(R (R Z4300 u90 90) u117 117),Z684,Z684⟩,⟨(R u127 Z1588 127),Z5241,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u126 Z2394 126),Z6614,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3446,Z7404,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3713,Z7609,(R u65 Z66 65)⟩,⟨(R u20 Z875 20),(R Z4615 u107 107),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1823,(R Z5397 u90 90),Z1823,Z1823⟩,⟨Z2632,Z7045,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z331 71),Z3860,Z7801,(R u71 Z331 71)⟩,⟨Z1112,(R (R Z4814 u76 76) u100 100),Z1112,Z1112⟩,⟨Z1977,(R (R Z5653 u100 100) u106 106),Z1977,Z1977⟩,⟨(R u56 Z2897 56),Z7143,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u4 Z548 4),Z4103,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z4967 u100 100),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2246,(R Z5797 u107 107),Z2246,Z2246⟩,⟨(R u127 Z3256 127),(R Z7256 u28 28),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u7 Z707 7),Z4403,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1640,Z5266,Z1640,Z1640⟩,⟨(R u127 Z2437 127),Z6897,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3519,Z7461,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3752,Z7669,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u27 (R u20 Z919 20) 27),Z4675,(R u27 (R u20 Z919 20) 27),(R u27 (R u20 Z919 20) 27)⟩,⟨Z1874,(R Z5524 u100 100),Z1874,Z1874⟩,⟨Z2660,Z7066,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z368 71),(R Z3975 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1135 7),(R Z4836 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2018 71),(R (R Z5673 u100 100) u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7165,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z621,(R Z4220 u107 107),Z621,Z621⟩,⟨Z1461,(R (R Z5012 u106 106) u107 107),Z1461,Z1461⟩,⟨Z2262,Z5845,Z2262,Z2262⟩,⟨Z3339,Z7289,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z746 71),(R Z4470 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1692 65),(R Z5294 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2485,Z6920,Z2485,Z2485⟩,⟨Z3574,(R Z7502 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z289,Z3782,Z7721,Z289⟩,⟨(R u20 (R u4 Z989 4) 20),(R Z4740 u76 76),(R u20 (R u4 Z989 4) 20),(R u20 (R u4 Z989 4) 20)⟩,⟨Z1924,(R Z5582 u117 117),Z1924,Z1924⟩,⟨(R u56 Z2678 56),Z7088,(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4014 u76 76) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1172 71),(R (R (R Z4859 u76 76) u106 106) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2080 u120 120),(R Z5696 u100 100),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7195,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z651,(R Z4271 u90 90),Z651,Z651⟩,⟨(R u126 Z1530 126),(R Z5197 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2323,Z6394,Z2323,Z2323⟩,⟨Z3388,Z7325,Z3388,Z3388⟩⟩,⟨⟨Z788,(R Z4508 u100 100),Z788,Z788⟩,⟨Z1725,(R (R Z5348 u90 90) u117 117),Z1725,Z1725⟩,⟨(R u57 Z2522 57),(R Z6949 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3618,(R Z7526 u28 28),Z3618,Z3618⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37741 ok37741)
