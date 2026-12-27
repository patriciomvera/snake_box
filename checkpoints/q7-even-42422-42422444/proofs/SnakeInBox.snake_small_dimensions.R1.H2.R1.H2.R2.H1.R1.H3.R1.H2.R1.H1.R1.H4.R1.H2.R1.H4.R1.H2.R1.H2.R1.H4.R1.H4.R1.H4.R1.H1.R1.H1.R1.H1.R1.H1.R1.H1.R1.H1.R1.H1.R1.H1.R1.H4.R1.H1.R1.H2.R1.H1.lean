import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s38073 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3457357) (lf 666609712007053320) (lf 155653)) (node (lf 125905692565637) (lf 1117019160754192486) (lf 828753601907441700) (lf 125905692565637)) (node (lf 57729796874249) (lf 94564040212524) (lf 57729796874249) (lf 57729796874249)) (node (lf 57731273498665) (lf 1008918475173527628) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 42334217805837) (lf 3506553) (lf 855777391849848840) (lf 42334217805837)) (node (lf 130303739125925) (lf 954868679756480536) (lf 8191237171017337569328) (lf 130303739125925)) (node (lf 12396644407632502292496) (lf 126455380754476) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2023669) (lf 15301640282) (lf 2023669) (lf 2023669))) (node (node (lf 10403094675) (lf 85770362912779) (lf 7969741114352389636108) (lf 10403094675)) (node (lf 4228177943) (lf 1026906483658653724) (lf 4228177943) (lf 4228177943)) (node (lf 53332287234073) (lf 1032244) (lf 53332287234073) (lf 53332287234073)) (node (lf 2105589) (lf 138004279394312) (lf 2105589) (lf 2105589))) (node (node (lf 51129237069845) (lf 112155286896651) (lf 8191291198819703324692) (lf 51129237069845)) (node (lf 1597507) (lf 105557411659816) (lf 1597507) (lf 1597507)) (node (lf 17248821471) (lf 1026926276613275712) (lf 17248821471) (lf 17248821471)) (node (lf 3293467) (lf 1130514568150859812) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1204359) (lf 3490135) (lf 792714901499052040) (lf 1204359)) (node (lf 126455045701766) (lf 85766739034136) (lf 972878685588357156) (lf 126455045701766)) (node (lf 113263322349706) (lf 9150449846254446313516) (lf 113263322349706) (lf 113263322349706)) (node (lf 61030211084363) (lf 1008922871206723668) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 139275) (lf 3539327) (lf 118759604551688) (lf 139275)) (node (lf 3154468903) (lf 112155958018072) (lf 1044946176573243466) (lf 3154468903)) (node (lf 14295916739) (lf 123151745351732) (lf 14295916739) (lf 14295916739)) (node (lf 958565) (lf 123153758896224) (lf 958565) (lf 958565))) (node (node (lf 46732801122309) (lf 837764092583575563) (lf 1044936278015803404) (lf 46732801122309)) (node (lf 32439015923739) (lf 1035913683047710748) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232909905947) (lf 918836587021303866) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195139) (lf 1130534357749841932) (lf 3195139) (lf 3195139))) (node (node (lf 6375858207) (lf 112159515033676) (lf 7969732112650693017622) (lf 6375858207)) (node (lf 46734412128323) (lf 1026926274868150312) (lf 46734412128323) (lf 46734412128323)) (node (lf 15369789603) (lf 14227767368) (lf 15369789603) (lf 15369789603)) (node (lf 3260715) (lf 138001058709546) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2483134469) (lf 3375461) (lf 936831191234035720) (lf 2483134469)) (node (lf 58827831877675) (lf 7113867288) (lf 855785095410728998) (lf 58827831877675)) (node (lf 130305886871693) (lf 112161729380396) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315693613) (lf 14228111444) (lf 7315693613) (lf 7315693613))) (node (node (lf 1433739) (lf 116553869885451) (lf 1044949469739221000) (lf 1433739)) (node (lf 1450033) (lf 6040502296) (lf 8191327254005001420868) (lf 1450033)) (node (lf 119311307530389) (lf 1026937269984591924) (lf 119311307530389) (lf 119311307530389)) (node (lf 974935) (lf 136347898544234) (lf 974935) (lf 974935))) (node (node (lf 10256777031044749778962) (lf 9328721972) (lf 6125012668180596998164) (lf 10256777031044749778962)) (node (lf 8523358271) (lf 112160655638556) (lf 8523358271) (lf 8523358271)) (node (lf 6241820701) (lf 125356808634426) (lf 6241820701) (lf 6241820701)) (node (lf 3227913) (lf 1130493676490096662) (lf 3227913) (lf 3227913))) (node (node (lf 15101075613) (lf 126452897726550) (lf 972878684648833046) (lf 15101075613)) (node (lf 1026937276964839618) (lf 6040502312) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 130307497435301) (lf 1117015860944044104) (lf 130307497435301) (lf 130307497435301)) (node (lf 3408183) (lf 138001461477438) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9740061028098951421956) (lf 3244399) (lf 882795691481792520) (lf 9740061028098951421956)) (node (lf 26941055131685) (lf 5771788312) (lf 8781587019075087368230) (lf 26941055131685)) (node (lf 6375989323) (lf 94566456410156) (lf 6375989323) (lf 6375989323)) (node (lf 16040706222) (lf 125352782102614) (lf 16040706222) (lf 16040706222))) (node (node (lf 1187981) (lf 85771235524636) (lf 7674512144379207122956) (lf 1187981)) (node (lf 1466419) (lf 125351439925272) (lf 1466419) (lf 1466419)) (node (lf 48934106603593) (lf 136347495645236) (lf 48934106603593) (lf 48934106603593)) (node (lf 9445854497302812360888) (lf 134700240912392) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 50031738724379) (lf 102263641817146) (lf 7674638249566820237332) (lf 50031738724379)) (node (lf 175926223028272) (lf 125354795368476) (lf 175926223028272) (lf 175926223028272)) (node (lf 15034212510) (lf 9150503900445091135552) (lf 15034212510) (lf 15034212510)) (node (lf 3178773) (lf 1130496975293464602) (lf 3178773) (lf 3178773))) (node (node (lf 12013838499) (lf 9060728922) (lf 828753601236353050) (lf 12013838499)) (node (lf 7047028805) (lf 15301640232) (lf 7047028805) (lf 7047028805)) (node (lf 7986798631) (lf 116561923440716) (lf 7986798631) (lf 7986798631)) (node (lf 3547567) (lf 1130522266879852612) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286731) (lf 3244369) (lf 765688905285599240) (lf 286731)) (node (lf 125355399856260) (lf 868363) (lf 8781397866791225835556) (lf 125355399856260)) (node (lf 58829979623499) (lf 1116987273641361452) (lf 58829979623499) (lf 58829979623499)) (node (lf 66527500738633) (lf 13691076684) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 81000834017453136398098442) (lf 3375485) (lf 101166881308680) (lf 81000834017453136398098442)) (node (lf 130304007577741) (lf 1116998268757737496) (lf 8191327243009885143088) (lf 130304007577741)) (node (lf 123159329751244) (lf 136350985551916) (lf 123159329751244) (lf 123159329751244)) (node (lf 2056439) (lf 126452293746778) (lf 2056439) (lf 2056439))) (node (node (lf 14161207443) (lf 9328721960) (lf 7453250294686092181516) (lf 14161207443)) (node (lf 1396180759832051734) (lf 774704903586414620) (lf 1396180759832051734) (lf 1396180759832051734)) (node (lf 103972048137830297584173080) (lf 864793389076840506) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 69826975227967) (lf 666609718919331852) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 10478164980977407000588) (lf 123154362794056) (lf 8560289130689348747284) (lf 10478164980977407000588)) (node (lf 614467) (lf 5771788328) (lf 614467) (lf 614467)) (node (lf 17248821457) (lf 105561572851776) (lf 17248821457) (lf 17248821457)) (node (lf 3440925) (lf 1130496976098770982) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1335435) (lf 3359067) (lf 936830091722391560) (lf 1335435)) (node (lf 22542605918217) (lf 85767946993688) (lf 7969849213937586257956) (lf 22542605918217)) (node (lf 44535388921869) (lf 94564040376364) (lf 44535388921869) (lf 44535388921869)) (node (lf 61030076801067) (lf 1117009263874228308) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 385035) (lf 85763786211339) (lf 936853181466918920) (lf 385035)) (node (lf 7449468967) (lf 112157300195352) (lf 999917876880851032) (lf 7449468967)) (node (lf 51132995625029) (lf 136347495497780) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007269) (lf 126459138850916) (lf 2007269) (lf 2007269))) (node (node (lf 117108525670533) (lf 954857684640038923) (lf 8191264172823892541452) (lf 117108525670533)) (node (lf 11585104749883086422042) (lf 8412553052910864777244) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 104576584825608357357961242) (lf 102260621885498) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3260675) (lf 1130496974890811412) (lf 3260675) (lf 3260675))) (node (node (lf 1826975) (lf 116554004594699) (lf 828753600967917590) (lf 1826975)) (node (lf 55531042054213) (lf 5771952168) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876069) (lf 123151745466440) (lf 1876069) (lf 1876069)) (node (lf 3178801) (lf 1130517867088445482) (lf 3178801) (lf 3178801)))) (node (node (node (lf 10000375941) (lf 3506533) (lf 747682203089190920) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 94562832187416) (lf 972878685722574886) (lf 90068884478223274941366282)) (node (lf 130305886822541) (lf 8412670155297269645356) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906480301) (lf 126450683035734) (lf 15906480301) (lf 15906480301))) (node (node (lf 1695879) (lf 9328836632) (lf 1044957166320730120) (lf 1695879)) (node (lf 11215841098488869093392) (lf 704536) (lf 8560226109981379395658) (lf 11215841098488869093392)) (node (lf 1098997070630109332) (lf 1117009263874179124) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 13872496543863466164312) (lf 137999045009434) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10604437638) (lf 5771788299) (lf 6493992585651732906004) (lf 10604437638)) (node (lf 8523341883) (lf 8486457122796149047324) (lf 8523341883) (lf 8523341883)) (node (lf 69825498701915) (lf 1035930177333149754) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178765) (lf 138001058545686) (lf 3178765) (lf 3178765))) (node (node (lf 123158188507292) (lf 9329000534) (lf 8191210135125922136086) (lf 123158188507292)) (node (lf 1026937276964839556) (lf 8456421416) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 9003074083391570215076) (lf 15435874376) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391803) (lf 138002669437008) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1138699) (lf 3482023) (lf 1044925280483049480) (lf 1138699)) (node (lf 59926403964965) (lf 126450682724376) (lf 7969786166841337839658) (lf 59926403964965)) (node (lf 7449862223) (lf 94565114265644) (lf 7449862223) (lf 7449862223)) (node (lf 958547) (lf 868438) (lf 958547) (lf 958547))) (node (node (lf 1712273) (lf 918820090991050763) (lf 8781316788803793485836) (lf 1712273)) (node (lf 483379) (lf 868376) (lf 483379) (lf 483379)) (node (lf 66526963769431) (lf 15033172020) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056315) (lf 134701314785288) (lf 2056315) (lf 2056315))) (node (node (lf 85232590831888008332066826) (lf 1035930177937129530) (lf 882806691967041556) (lf 85232590831888008332066826)) (node (lf 21475369008) (lf 136349911810076) (lf 21475369008) (lf 21475369008)) (node (lf 1843297) (lf 116561118134336) (lf 1843297) (lf 1843297)) (node (lf 3211543) (lf 1130511268944838682) (lf 3211543) (lf 3211543))) (node (node (lf 15235080355) (lf 15033491552) (lf 7231889373497756303386) (lf 15235080355)) (node (lf 5436416009) (lf 126452293746728) (lf 5436416009) (lf 5436416009)) (node (lf 135805726957799) (lf 13690912844) (lf 135805726957799) (lf 135805726957799)) (node (lf 3342661) (lf 1130522267282505802) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 548899) (lf 3391829) (lf 882782497342062600) (lf 548899)) (node (lf 2751782947) (lf 16644104312) (lf 8560054952304818077732) (lf 2751782947)) (node (lf 99740291179273090748661770) (lf 837764094462738476) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13282128667113555558440) (lf 13691240524) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 95118293049477) (lf 3473789) (lf 936845484885409800) (lf 95118293049477)) (node (lf 1062946280693907596) (lf 5771952152) (lf 972881985465417790) (lf 1062946280693907596)) (node (lf 123159329751184) (lf 12482723892) (lf 123159329751184) (lf 123159329751184)) (node (lf 2056419) (lf 16643981402) (lf 2056419) (lf 2056419))) (node (node (lf 1220629) (lf 123154362794024) (lf 828759097855049740) (lf 1220629)) (node (lf 16644571321) (lf 864776894657495068) (lf 16644571321) (lf 16644571321)) (node (lf 15034163412) (lf 9150449853951027707962) (lf 15034163412) (lf 15034163412)) (node (lf 14093884496544902529086) (lf 1130493675819008012) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10537312397) (lf 126452897726536) (lf 828747003898052630) (lf 10537312397)) (node (lf 13624713411) (lf 426024) (lf 13624713411) (lf 13624713411)) (node (lf 7181475939) (lf 112155958018120) (lf 7181475939) (lf 7181475939)) (node (lf 3211559) (lf 1130507971215212582) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597603) (lf 3490139) (lf 693636807732150280) (lf 1597603)) (node (lf 57727112241161) (lf 1116978477548142616) (lf 8560226089090658467876) (lf 57727112241161)) (node (lf 100344237589254090412032012) (lf 1116987273641525292) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 109412288176133265261609002) (lf 9150593983432754987092) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 647215) (lf 94567060045848) (lf 936856480001851400) (lf 647215)) (node (lf 12819243183) (lf 116554273030168) (lf 7969930293024530235454) (lf 12819243183)) (node (lf 48933972254741) (lf 1008918473160097844) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147495) (lf 136354743648356) (lf 8121147495) (lf 8121147495))) (node (node (lf 116558232961156) (lf 94567328858156) (lf 5682272796012252938260) (lf 116558232961156)) (node (lf 1126004372998078634) (lf 954848888547246108) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6510321755) (lf 102263037804602) (lf 6510321755) (lf 6510321755)) (node (lf 3350935) (lf 1130507970007253012) (lf 3350935) (lf 3350935))) (node (node (lf 12819095703) (lf 14228185172) (lf 828755799991205910) (lf 12819095703)) (node (lf 97926681115943860034904068) (lf 112156226453544) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 107598678076773038304280612) (lf 136347495612488) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326257) (lf 138001058758704) (lf 3326257) (lf 3326257)))) (node (node (node (lf 13221666949) (lf 3309929) (lf 882790193923571720) (lf 13221666949)) (node (lf 102815948431523) (lf 1026915279751708696) (lf 8560145025396877279270) (lf 102815948431523)) (node (lf 1062962225558880396) (lf 9150539918246993887276) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 61030076833839) (lf 8456454230) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 7600842271574581133446) (lf 125353386082328) (lf 6051198665889813790732) (lf 7600842271574581133446)) (node (lf 106114751783085) (lf 7114276888) (lf 8560289163674697580624) (lf 106114751783085)) (node (lf 52232775720983) (lf 125351037157428) (lf 52232775720983) (lf 52232775720983)) (node (lf 141303956300009) (lf 138001460928574) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 48929945329673) (lf 126452897726516) (lf 6494001592850987663380) (lf 48929945329673)) (node (lf 106115691405471) (lf 85767947468828) (lf 106115691405471) (lf 106115691405471)) (node (lf 69825498701855) (lf 12483280954) (lf 69825498701855) (lf 69825498701855)) (node (lf 3293453) (lf 1130514567211335702) (lf 3293453) (lf 3293453))) (node (node (lf 1335331) (lf 8456421387) (lf 8191291199919214952470) (lf 1335331)) (node (lf 6912925763) (lf 7114276904) (lf 6912925763) (lf 6912925763)) (node (lf 61029942616103) (lf 8456585288) (lf 61029942616103) (lf 61029942616103)) (node (lf 3522875) (lf 1130511271360757822) (lf 3522875) (lf 3522875)))) (node (node (node (lf 614411) (lf 3473779) (lf 101166210138120) (lf 614411)) (node (lf 59926403915789) (lf 8456142872) (lf 1044936280029069354) (lf 59926403915789)) (node (lf 14966972619) (lf 8412724198492798189612) (lf 14966972619) (lf 14966972619)) (node (lf 974899) (lf 1032278) (lf 974899) (lf 974899))) (node (node (lf 1812111379) (lf 85771235803164) (lf 828747003226963980) (lf 1812111379)) (node (lf 29140480991253) (lf 1032216) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526426882073) (lf 15301640244) (lf 66526426882073) (lf 66526426882073)) (node (lf 1007675) (lf 16443179016) (lf 1007675) (lf 1007675))) (node (node (lf 102814874558611) (lf 12483387450) (lf 1071957876316946452) (lf 102814874558611)) (node (lf 12953575601) (lf 94562832187432) (lf 12953575601) (lf 12953575601)) (node (lf 1585320401457348696) (lf 1026926274868363328) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3408153) (lf 1130525562596212762) (lf 3408153) (lf 3408153))) (node (node (lf 1351717) (lf 123154363039840) (lf 882806692369694746) (lf 1351717)) (node (lf 48933703852101) (lf 1032232) (lf 48933703852101) (lf 48933703852101)) (node (lf 9076870068535266394278) (lf 1035940071327088716) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260743) (lf 1103500669920936016) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204357) (lf 3539285) (lf 675621309442588680) (lf 1204357)) (node (lf 10847144907794660253730) (lf 1032203) (lf 855785095276511268) (lf 10847144907794660253730)) (node (lf 927853687049044106) (lf 102266124582956) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 15638249700) (lf 116555346788436) (lf 15638249700) (lf 15638249700))) (node (node (lf 7526974222789667537028) (lf 3383707) (lf 104465953177608) (lf 7526974222789667537028)) (node (lf 3288719403) (lf 7114129432) (lf 999906881764573252) (lf 3288719403)) (node (lf 6107603027) (lf 112155286896692) (lf 6107603027) (lf 6107603027)) (node (lf 1859763) (lf 126458870415456) (lf 1859763) (lf 1859763))) (node (node (lf 29139004497941) (lf 327691) (lf 8560081960708442816524) (lf 29139004497941)) (node (lf 1531963) (lf 85767678754844) (lf 1531963) (lf 1531963)) (node (lf 52233044189267) (lf 102263037689914) (lf 52233044189267) (lf 52233044189267)) (node (lf 17248821441) (lf 1130507969470382092) (lf 17248821441) (lf 17248821441))) (node (node (lf 4228112411) (lf 136347495497739) (lf 6125057705276382412822) (lf 4228112411)) (node (lf 15235375299) (lf 1035930175722176552) (lf 15235375299) (lf 15235375299)) (node (lf 7181459523) (lf 112158642372680) (lf 7181459523) (lf 7181459523)) (node (lf 3457321) (lf 1130522264866586662) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1409359877) (lf 3408225) (lf 792716001010696200) (lf 1409359877)) (node (lf 57727649128457) (lf 105557411561496) (lf 828759099599880230) (lf 57727649128457)) (node (lf 130306155323595) (lf 918828888023990316) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315742821) (lf 14227947604) (lf 7315742821) (lf 7315742821))) (node (node (lf 1302673) (lf 102263909990424) (lf 936859778536783880) (lf 1302673)) (node (lf 16040452267) (lf 116555346771992) (lf 7969930296323065118788) (lf 16040452267)) (node (lf 102762974708232082422267924) (lf 112158642372660) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8523800663) (lf 136354877866086) (lf 8523800663) (lf 8523800663))) (node (node (lf 1677910035) (lf 11543863340) (lf 828744804740546580) (lf 1677910035)) (node (lf 9224227823600260169882) (lf 10469572636) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510321749) (lf 12482986042) (lf 6510321749) (lf 6510321749)) (node (lf 3547567) (lf 936830094608564244) (lf 3547567) (lf 3547567))) (node (node (lf 15100797085) (lf 6040502283) (lf 7969786155846221561878) (lf 15100797085)) (node (lf 125908377247941) (lf 1117004865827602472) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108474425541) (lf 737352) (lf 128108474425541) (lf 128108474425541)) (node (lf 3473717) (lf 1130517867491098672) (lf 3473717) (lf 3473717)))) (node (node (node (lf 40133852209157) (lf 3457387) (lf 747687700647411720) (lf 40133852209157)) (node (lf 837765199746654346) (lf 102258474123288) (lf 8191264187117543702566) (lf 837765199746654346)) (node (lf 663631) (lf 1026915279752052780) (lf 663631) (lf 663631)) (node (lf 13503584176538181550126) (lf 15033172054) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 5435957261) (lf 196619) (lf 828743704692031500) (lf 5435957261)) (node (lf 97318457409680) (lf 1035951066443415576) (lf 97318457409680) (lf 97318457409680)) (node (lf 6376054807) (lf 8456421428) (lf 6376054807) (lf 6376054807)) (node (lf 141303956185305) (lf 138004682154094) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1261056275853262856) (lf 102263910105146) (lf 8560036929110215540756) (lf 1261056275853262856)) (node (lf 864796144299262110) (lf 1008892084881145884) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 105785658228184424664121374) (lf 105561572573248) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244303) (lf 1130534358420930582) (lf 3244303) (lf 3244303))) (node (node (lf 3422904355) (lf 9329000538) (lf 6272631660065350516762) (lf 3422904355)) (node (lf 1468229559387799624) (lf 123152416636968) (lf 1468229559387799624) (lf 1468229559387799624)) (node (lf 6913024039) (lf 954875277229064268) (lf 6913024039) (lf 6913024039)) (node (lf 3408193) (lf 1130531062570352702) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1663115) (lf 3408249) (lf 972868784883023880) (lf 1663115)) (node (lf 97318390292645) (lf 1026922976333217816) (lf 972878686393663536) (lf 97318390292645)) (node (lf 1712209) (lf 1026915280154820652) (lf 1712209) (lf 1712209)) (node (lf 811091) (lf 123152416637018) (lf 811091) (lf 811091))) (node (node (lf 5570224147) (lf 1026906483658555403) (lf 7969732107153134878732) (lf 5570224147)) (node (lf 1387172460461588500) (lf 918820090991149084) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 66526426865737) (lf 868404) (lf 66526426865737) (lf 66526426865737)) (node (lf 893021) (lf 138002265882632) (lf 893021) (lf 893021))) (node (node (lf 837755303000948874) (lf 105562176667712) (lf 8191237155624174780436) (lf 837755303000948874)) (node (lf 141300197695665) (lf 94565113888808) (lf 141300197695665) (lf 141300197695665)) (node (lf 123710025179345) (lf 105561572720704) (lf 123710025179345) (lf 123710025179345)) (node (lf 3162395) (lf 1130496975964553252) (lf 3162395) (lf 3162395))) (node (node (lf 55528357437477) (lf 126453166194790) (lf 8560172040397571784730) (lf 55528357437477)) (node (lf 48933166948361) (lf 94562832252972) (lf 48933166948361) (lf 48933166948361)) (node (lf 1108016365720846502) (lf 112158642487372) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3162443) (lf 1130534362313244752) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 286725) (lf 3490125) (lf 675616911396012040) (lf 286725)) (node (lf 94569074278532) (lf 126452897923174) (lf 7674593222366639472676) (lf 94569074278532)) (node (lf 99135754527527676485861384) (lf 1008900880973856812) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66527500755017) (lf 1026932872340865100) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 80999653353768227677749252) (lf 3539321) (lf 882798990016725000) (lf 80999653353768227677749252)) (node (lf 130303739125901) (lf 1026926274868150296) (lf 8191264192615101841456) (lf 130303739125901)) (node (lf 12396644407632502259728) (lf 11543593004) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2056437) (lf 125352782102618) (lf 2056437) (lf 2056437))) (node (node (lf 12013707411) (lf 9328558120) (lf 8191102043237306908684) (lf 12013707411)) (node (lf 7986470935) (lf 10469310492) (lf 7986470935) (lf 7986470935)) (node (lf 66526963769369) (lf 136347898544180) (lf 66526963769369) (lf 66526963769369)) (node (lf 2105581) (lf 138004682096648) (lf 2105581) (lf 2105581))) (node (node (lf 51129237069837) (lf 116553870278667) (lf 8560226080294565445652) (lf 51129237069837)) (node (lf 565315) (lf 4832264232) (lf 565315) (lf 565315)) (node (lf 141302345441489) (lf 126456722931776) (lf 141302345441489) (lf 141302345441489)) (node (lf 3326235) (lf 1130517866685792292) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1335431) (lf 3178841) (lf 101165002031112) (lf 1335431)) (node (lf 126455515504774) (lf 918820090991050776) (lf 999900283352629284) (lf 126455515504774)) (node (lf 1679437) (lf 864785694911365164) (lf 1679437) (lf 1679437)) (node (lf 61030211084331) (lf 1035944469373599828) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 253969) (lf 9060024331) (lf 122058139484168) (lf 253969)) (node (lf 4228243499) (lf 112156226453528) (lf 972891881070067792) (lf 4228243499)) (node (lf 14295916691) (lf 126450682888244) (lf 14295916691) (lf 14295916691)) (node (lf 958549) (lf 136354475212896) (lf 958549) (lf 958549))) (node (node (lf 83418980732527781374738436) (lf 837764098019508268) (lf 7453340366678639755276) (lf 83418980732527781374738436)) (node (lf 11585104751532957909034) (lf 10469408796) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 52232909840411) (lf 954865381355978810) (lf 52232909840411) (lf 52232909840411)) (node (lf 3219847) (lf 1130485979774369812) (lf 3219847) (lf 3219847))) (node (node (lf 1302683) (lf 13691314252) (lf 8191093041535610290198) (lf 1302683)) (node (lf 46734412161093) (lf 12885426216) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007363) (lf 1117009263874179144) (lf 15504007363) (lf 15504007363)) (node (lf 3309867) (lf 1130507971483648042) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630618117) (lf 3391845) (lf 972859988789870600) (lf 4630618117)) (node (lf 58827831894059) (lf 327704) (lf 882806693175001126) (lf 58827831894059)) (node (lf 130306155323589) (lf 9150503889449974857772) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315497005) (lf 1117009264277127252) (lf 7315497005) (lf 7315497005))) (node (node (lf 1695883) (lf 116557561364504) (lf 1071971067906097160) (lf 1695883)) (node (lf 35737416605737) (lf 123151745466392) (lf 8560262135479863541828) (lf 35737416605737)) (node (lf 117112149942421) (lf 1035944469373550644) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130791) (lf 16644030584) (lf 16712130791) (lf 16712130791))) (node (node (lf 86871553228934) (lf 116553870114827) (lf 8559982885914686996500) (lf 86871553228934)) (node (lf 69823350956063) (lf 954848888681562140) (lf 69823350956063) (lf 69823350956063)) (node (lf 6241755165) (lf 1026922978078392378) (lf 6241755165) (lf 6241755165)) (node (lf 3260681) (lf 1130494776001740822) (lf 3260681) (lf 3260681))) (node (node (lf 15101075601) (lf 126450683002891) (lf 999900282413105174) (lf 15101075601)) (node (lf 954875284410613892) (lf 123151745466408) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9003074085041039229124) (lf 123153758814280) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3424567) (lf 134703329247300) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9740205143287027277828) (lf 3285391) (lf 909817289648668680) (lf 9740205143287027277828)) (node (lf 26941055131661) (lf 6040223768) (lf 8191327237512327004198) (lf 26941055131661)) (node (lf 7449731147) (lf 1008900880974168108) (lf 7449731147) (lf 7449731147)) (node (lf 131407076245678) (lf 126450951569494) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 11879456909) (lf 837755296490422283) (lf 7969660049559096819724) (lf 11879456909)) (node (lf 434227) (lf 15301640216) (lf 434227) (lf 434227)) (node (lf 66526426882133) (lf 8456454196) (lf 66526426882133) (lf 66526426882133)) (node (lf 9445854497302812229816) (lf 137998775795720) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 50031738740763) (lf 102260621656075) (lf 7969786154746709934100) (lf 50031738740763)) (node (lf 175926223028272) (lf 1026906485403975708) (lf 175926223028272) (lf 175926223028272)) (node (lf 123160269275294) (lf 918839885556187200) (lf 123160269275294) (lf 123160269275294)) (node (lf 3195157) (lf 1130500273828397082) (lf 3195157) (lf 3195157))) (node (node (lf 15235063971) (lf 8456454155) (lf 7969741122048971030554) (lf 15235063971)) (node (lf 4899512329) (lf 1117018059967332392) (lf 4899512329) (lf 4899512329)) (node (lf 108203214782563847118798886) (lf 9150539935839179931724) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178821) (lf 1130525565414785092) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 548875) (lf 3342673) (lf 792710503452475400) (lf 548875)) (node (lf 1026915284114751620) (lf 1138794) (lf 828755800930730020) (lf 1026915284114751620)) (node (lf 58829979639883) (lf 94566456131628) (lf 58829979639883) (lf 58829979639883)) (node (lf 66527500738601) (lf 1117004865827848268) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 95118293082253) (lf 3391869) (lf 855780690384781320) (lf 95118293082253)) (node (lf 130303739076749) (lf 105561572507672) (lf 8781623053369664536624) (lf 130303739076749)) (node (lf 1008921229322190992) (lf 11543756844) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023651) (lf 868442) (lf 2023651) (lf 2023651))) (node (node (lf 12013756563) (lf 112159246352424) (lf 7674611223571009454092) (lf 12013756563)) (node (lf 1396180759026647062) (lf 8264916049926136627228) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 103972048106303450790821912) (lf 8265006138411358617658) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 69826975096895) (lf 1130484879725854732) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 10537361557) (lf 123151745351691) (lf 6051225692985136201750) (lf 10537361557)) (node (lf 680003) (lf 6040223784) (lf 680003) (lf 680003)) (node (lf 1153045214564909264) (lf 136352327729216) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3490077) (lf 1130500274633703462) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597579) (lf 3391835) (lf 972858889278226440) (lf 1597579)) (node (lf 57727112241189) (lf 1026906483658555416) (lf 7969876235535350530084) (lf 57727112241189)) (node (lf 42336231399437) (lf 1008900880974020652) (lf 42336231399437) (lf 42336231399437)) (node (lf 61030076604459) (lf 116556688998484) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 647179) (lf 85771235328024) (lf 972881979022753800) (lf 647179)) (node (lf 7449600047) (lf 13690830872) (lf 1044953873154637912) (lf 7449600047)) (node (lf 51132995624981) (lf 8456306740) (lf 51132995624981) (lf 51132995624981)) (node (lf 2007253) (lf 15301689444) (lf 2007253) (lf 2007253))) (node (node (lf 85771907383428) (lf 94567060389932) (lf 8781559983183671934988) (lf 85771907383428)) (node (lf 105015911276699) (lf 7822284264148849655836) (lf 105015911276699) (lf 105015911276699)) (node (lf 104576584825608357357895706) (lf 1026922976333447226) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3293443) (lf 1130500273425743892) (lf 3293443) (lf 3293443))) (node (node (lf 10671579287) (lf 116554273030155) (lf 7674593214670058078230) (lf 10671579287)) (node (lf 55531042086981) (lf 6040387624) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731139264581) (lf 125351037157448) (lf 57731139264581) (lf 57731139264581)) (node (lf 3211569) (lf 1130525563669954602) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11074117765) (lf 3539301) (lf 765696601867108360) (lf 11074117765)) (node (lf 90068884532267570048622602) (lf 954857684640038936) (lf 999900283486847014) (lf 90068884532267570048622602)) (node (lf 1062963875027697860) (lf 8486457131592242069548) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 130307430383788) (lf 7114276950) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1433759) (lf 6039994379) (lf 1071984262045827080) (lf 1433759)) (node (lf 11215908654132681342992) (lf 8456421400) (lf 8191327257303536304202) (lf 11215908654132681342992)) (node (lf 1098995421161226388) (lf 116556688949300) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1693419988264583272) (lf 137999716098084) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 13745439023113) (lf 9328836660) (lf 828752501322055700) (lf 13745439023113)) (node (lf 69823216705567) (lf 116558702215196) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332690034719) (lf 12483117114) (lf 53332690034719) (lf 53332690034719)) (node (lf 3195149) (lf 1130507970141470742) (lf 3195149) (lf 3195149))) (node (node (lf 1008911880251736208) (lf 1106006) (lf 7674728322658879438870) (lf 1008911880251736208)) (node (lf 6912811075) (lf 123151745499176) (lf 6912811075) (lf 6912811075)) (node (lf 9003074085041038983332) (lf 126452293746760) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3440955) (lf 138003608961118) (lf 3440955) (lf 3440955)))) (node (node (node (lf 106507) (lf 3359091) (lf 1071946878649925640) (lf 106507)) (node (lf 59926403964941) (lf 7113965592) (lf 8560081977201117233194) (lf 59926403964941)) (node (lf 14027448523) (lf 11543461932) (lf 14027448523) (lf 14027448523)) (node (lf 1007735) (lf 136347495776342) (lf 1007735) (lf 1007735))) (node (node (lf 14027202705) (lf 954848888546885643) (lf 7453160222693544607756) (lf 14027202705)) (node (lf 12550824099) (lf 136347495776280) (lf 12550824099) (lf 12550824099)) (node (lf 53332287348761) (lf 1117015860944044084) (lf 53332287348761) (lf 53332287348761)) (node (lf 1040507) (lf 137999849668616) (lf 1040507) (lf 1040507))) (node (node (lf 85232590957989897477251082) (lf 102263641948218) (lf 936849887495585812) (lf 85232590957989897477251082)) (node (lf 106115691389105) (lf 10470015004) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332690051153) (lf 105559156768832) (lf 53332690051153) (lf 53332690051153)) (node (lf 3227927) (lf 1130514567479771162) (lf 3227927) (lf 3227927))) (node (node (lf 12013887651) (lf 15033171979) (lf 7453250302382673575962) (lf 12013887651)) (node (lf 7047159881) (lf 868392) (lf 7047159881) (lf 7047159881)) (node (lf 131407277777063) (lf 1117004865827684428) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162439) (lf 1130525565817438282) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 9518817198302440800260) (lf 3424597) (lf 936825693675814920) (lf 9518817198302440800260)) (node (lf 3154452519) (lf 16643981323) (lf 828759099465662500) (lf 3154452519)) (node (lf 99740291233317385855918090) (lf 837764094731173932) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13282196222757367775272) (lf 1117004866230616140) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 112710479093893) (lf 3506557) (lf 972874282441244680) (lf 112710479093893)) (node (lf 1062944631225090188) (lf 6040387608) (lf 909834889216999492) (lf 1062944631225090188)) (node (lf 123159329734800) (lf 918839882200645684) (lf 123159329734800) (lf 123159329734800)) (node (lf 2056403) (lf 1032282) (lf 2056403) (lf 2056403))) (node (node (lf 29138736029715) (lf 123154631229480) (lf 7453277316283856453644) (lf 29138736029715)) (node (lf 2031801) (lf 85766739230748) (lf 2031801) (lf 2031801)) (node (lf 16644776148) (lf 102260621770810) (lf 16644776148) (lf 16644776148)) (node (lf 14093884496544902398014) (lf 1130494775330652172) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 86321998758028) (lf 1105992) (lf 7010456384819777716246) (lf 86321998758028)) (node (lf 14161584323) (lf 136347495333928) (lf 14161584323) (lf 14161584323)) (node (lf 7181492323) (lf 112156226453576) (lf 7181492323) (lf 7181492323)) (node (lf 3227943) (lf 1130511269750145062) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7158066364012550996100) (lf 3539291) (lf 738672804676943880) (lf 7158066364012550996100)) (node (lf 26940786647049) (lf 85770362912792) (lf 8191327236412815376420) (lf 26940786647049)) (node (lf 100344827939109294114947084) (lf 94566456295468) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 109412288167125515646877738) (lf 1008922873220038740) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 9961593105864873607178) (lf 94560952975371) (lf 972885277557686280) (lf 9961593105864873607178)) (node (lf 16040468655) (lf 1008922871206674456) (lf 8781695118660283990078) (lf 16040468655)) (node (lf 51132995510293) (lf 112157300195380) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147479) (lf 15301853284) (lf 8121147479) (lf 8121147479))) (node (node (lf 954848892909928580) (lf 1008900883859898412) (lf 6051207677487115059220) (lf 954848892909928580)) (node (lf 1126004372998078618) (lf 85767678918684) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6241869909) (lf 1026922976333479994) (lf 6241869909) (lf 6241869909)) (node (lf 3416479) (lf 1103489670777962516) (lf 3416479) (lf 3416479))) (node (node (lf 14966579351) (lf 14227767307) (lf 7969759134248457289750) (lf 14966579351)) (node (lf 117111747289283) (lf 1008918473160097832) (lf 117111747289283) (lf 117111747289283)) (node (lf 107598678058756990325784612) (lf 8456421448) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3375413) (lf 1130507971886301232) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221798021) (lf 3359083) (lf 936833390257324040) (lf 13221798021)) (node (lf 102816082649251) (lf 94565113888792) (lf 8781505954281794551846) (lf 102816082649251)) (node (lf 1062963875027648652) (lf 954857687458938924) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 69826438324303) (lf 1026943867054456918) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1187857) (lf 126452897726488) (lf 6124985642184786214924) (lf 1187857)) (node (lf 106114751766673) (lf 737304) (lf 8781695128555888640080) (lf 106114751766673)) (node (lf 5973401623) (lf 7114244148) (lf 5973401623) (lf 5973401623)) (node (lf 136905775456473) (lf 138002266234954) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1261021641035644936) (lf 9329000500) (lf 828753600833699860) (lf 1261021641035644936)) (node (lf 864796144299262110) (lf 1026906483659030556) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 69825364451415) (lf 1116994970625966138) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326221) (lf 1130517865746268182) (lf 3326221) (lf 3326221))) (node (node (lf 2617548835) (lf 125351037190155) (lf 8560226081394077073430) (lf 2617548835)) (node (lf 1468220762757857346) (lf 737320) (lf 1468220762757857346) (lf 1468220762757857346)) (node (lf 7047274535) (lf 16643981384) (lf 7047274535) (lf 7047274535)) (node (lf 3277119) (lf 1130514569895690302) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1155211) (lf 3539315) (lf 882796790993436680) (lf 1155211)) (node (lf 11068262641749675245580) (lf 864793387331960856) (lf 855785096081817648) (lf 11068262641749675245580)) (node (lf 16040714443) (lf 1008900881645305900) (lf 16040714443) (lf 16040714443)) (node (lf 1007715) (lf 136347898544214) (lf 1007715) (lf 1007715))) (node (node (lf 5570207763) (lf 85767946993675) (lf 7453178237092054122508) (lf 5570207763)) (node (lf 1387172460461703204) (lf 774704900767809564) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 53332287332425) (lf 1117018059967332404) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056379) (lf 16845832200) (lf 2056379) (lf 2056379))) (node (node (lf 6862900449933387776138) (lf 1116994971498381370) (lf 7969849205141493235732) (lf 6862900449933387776138)) (node (lf 141300197744817) (lf 954857684640038952) (lf 141300197744817) (lf 141300197744817)) (node (lf 1585320401457348688) (lf 1035933474257322048) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3424537) (lf 1130531060154433562) (lf 3424537) (lf 3424537))) (node (node (lf 29140078338083) (lf 15301927012) (lf 936849887898239002) (lf 29140078338083)) (node (lf 57729796874309) (lf 136347898544168) (lf 57729796874309) (lf 57729796874309)) (node (lf 1071984270166999206) (lf 112157300310092) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3293511) (lf 972891876976427088) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335429) (lf 3359063) (lf 738671705165299720) (lf 1335429)) (node (lf 127005338427555) (lf 774704900767711256) (lf 882806693040783396) (lf 127005338427555)) (node (lf 927853687049044106) (lf 9150422824656682041388) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 136355080093924) (lf 14227783764) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 7527046280383705464964) (lf 3408255) (lf 107764488110088) (lf 7527046280383705464964)) (node (lf 3288719399) (lf 589848) (lf 1044942878038360132) (lf 3288719399)) (node (lf 6107619411) (lf 116553870278708) (lf 6107619411) (lf 6107619411)) (node (lf 1728691) (lf 1035951068054077536) (lf 1728691) (lf 1728691))) (node (node (lf 46731190542357) (lf 1138728) (lf 936849886958714892) (lf 46731190542357)) (node (lf 34638576115755) (lf 85767947190300) (lf 34638576115755) (lf 34638576115755)) (node (lf 52233044189259) (lf 8486421110491804434490) (lf 52233044189259) (lf 52233044189259)) (node (lf 141303889002688) (lf 1130514566540247052) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 6375596059) (lf 112159246434380) (lf 6493992586751244533782) (lf 6375596059)) (node (lf 1017928978064244931) (lf 102261695397928) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 7181459491) (lf 116554004594760) (lf 7181459491) (lf 7181459491)) (node (lf 3162411) (lf 1130525563401519142) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483101701) (lf 3440993) (lf 101165136265224) (lf 2483101701)) (node (lf 10920940888539839889416) (lf 4832165912) (lf 7674638259462424887334) (lf 10920940888539839889416)) (node (lf 114912724082829) (lf 8265060173910305767468) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315742797) (lf 1117009263874359380) (lf 7315742797) (lf 7315742797))) (node (node (lf 1433745) (lf 9060286488) (lf 1044946171204288520) (lf 1433745)) (node (lf 12819226791) (lf 14227767320) (lf 8191291225207982391364) (lf 12819226791)) (node (lf 102762974726246480931749908) (lf 116554004594740) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1040503) (lf 15436071014) (lf 1040503) (lf 1040503))) (node (node (lf 2080579607) (lf 94566456066059) (lf 7010438369321756573716) (lf 2080579607)) (node (lf 1564735) (lf 7822338307344378200092) (lf 1564735) (lf 1564735)) (node (lf 6510321741) (lf 102263037837370) (lf 6510321741) (lf 6510321741)) (node (lf 3383707) (lf 1130517865612050452) (lf 3383707) (lf 3383707))) (node (node (lf 15101075615) (lf 9328869462) (lf 855785094336987158) (lf 15101075615)) (node (lf 117111747289221) (lf 116554273030184) (lf 117111747289221) (lf 117111747289221)) (node (lf 130307766132933) (lf 136347495645256) (lf 130307766132933) (lf 130307766132933)) (node (lf 3506485) (lf 1130525564072607792) (lf 3506485) (lf 3506485)))) (node (node (node (lf 22541666230281) (lf 3506539) (lf 765702099425329160) (lf 22541666230281)) (node (lf 837764100167843978) (lf 4832264216) (lf 7969930279830390702118) (lf 837764100167843978)) (node (lf 6376005711) (lf 94565114232876) (lf 6376005711) (lf 6376005711)) (node (lf 16040902862) (lf 1117015860944044118) (lf 16040902862) (lf 16040902862))) (node (node (lf 3288473609) (lf 136348502523928) (lf 7010429357724455305228) (lf 3288473609)) (node (lf 864788446912544912) (lf 123152416636952) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 103367511432038939215151126) (lf 123151745499188) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303956185273) (lf 137998104625160) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1261056275853246472) (lf 918836587893719098) (lf 6494019607249497178132) (lf 1261056275853246472)) (node (lf 105565935485086) (lf 10469720092) (lf 105565935485086) (lf 105565935485086)) (node (lf 105785658223678075989245982) (lf 7822338327135587500096) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3260687) (lf 1130493676758532122) (lf 3260687) (lf 3260687))) (node (node (lf 6644129827) (lf 1106010) (lf 6493992588950267789338) (lf 6644129827)) (node (lf 1468229559387799618) (lf 15033172008) (lf 1468229559387799618) (lf 1468229559387799618)) (node (lf 7986864231) (lf 8265096220299510841420) (lf 7986864231) (lf 7986864231)) (node (lf 3440961) (lf 1130534361105285182) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1155085) (lf 3424633) (lf 1044926379994693640) (lf 1155085)) (node (lf 97318390292621) (lf 102261695397912) (lf 1044936280431722544) (lf 97318390292621)) (node (lf 53331750395977) (lf 125355869110316) (lf 53331750395977) (lf 53331750395977)) (node (lf 811059) (lf 15033172058) (lf 811059) (lf 811059))) (node (node (lf 3422773267) (lf 85771235967004) (lf 8560027917512914272268) (lf 3422773267)) (node (lf 4228276263) (lf 954848888546983964) (lf 4228276263) (lf 4228276263)) (node (lf 48933972287513) (lf 136347495776308) (lf 48933972287513) (lf 48933972287513)) (node (lf 1711434936395595868) (lf 138002668584968) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 837756402512576650) (lf 105559156588555) (lf 7674755343157132083220) (lf 837756402512576650)) (node (lf 17248559289) (lf 11543085096) (lf 17248559289) (lf 17248559289)) (node (lf 15101321433) (lf 123158187999296) (lf 15101321433) (lf 15101321433)) (node (lf 3195163) (lf 1130500274499485732) (lf 3195163) (lf 3195163))) (node (node (lf 55528894308389) (lf 15436144742) (lf 8560226083593100328986) (lf 55528894308389)) (node (lf 57729259970569) (lf 918828887084269612) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 1008918473831350348) (lf 1908841) (lf 1908841)) (node (lf 3195211) (lf 1130534362850115672) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 548869) (lf 3178833) (lf 738667307118723080) (lf 548869)) (node (lf 125355869642914) (lf 126452293746699) (lf 7969741127546529169444) (lf 125355869642914)) (node (lf 1663051) (lf 94565113954348) (lf 1663051) (lf 1663051)) (node (lf 66527500754985) (lf 125358016593996) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 81000833945388945089052676) (lf 3187075) (lf 972870983906312200) (lf 81000833945388945089052676)) (node (lf 97318390243469) (lf 105560230330392) (lf 7969930285327948841008) (lf 97318390243469)) (node (lf 123709085573325) (lf 1116987273641803820) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007251) (lf 126450951569498) (lf 2007251) (lf 2007251))) (node (node (lf 14161191059) (lf 102263909990440) (lf 828755799320117260) (lf 14161191059)) (node (lf 7986274327) (lf 774704901304713244) (lf 7986274327) (lf 7986274327)) (node (lf 66526426767385) (lf 864793387868880954) (lf 66526426767385) (lf 66526426767385)) (node (lf 140754267570412) (lf 666609718516678668) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 1279072873654468628) (lf 9060401224) (lf 8191327227616722354196) (lf 1279072873654468628)) (node (lf 5033730115) (lf 112155286732840) (lf 5033730115) (lf 5033730115)) (node (lf 15101272273) (lf 1035933475868033088) (lf 15101272273) (lf 15101272273)) (node (lf 3375389) (lf 1130525563267301412) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597575) (lf 3277145) (lf 855765297221763080) (lf 1597575)) (node (lf 1035923583015338118) (lf 954848888546885656) (lf 1044936279626416164) (lf 1035923583015338118)) (node (lf 44535388921925) (lf 918828887084433452) (lf 44535388921925) (lf 44535388921925)) (node (lf 59930564976683) (lf 116555346821204) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 385041) (lf 112159246352395) (lf 127555697704968) (lf 385041)) (node (lf 7449468971) (lf 1026932871938015256) (lf 999913478834339920) (lf 7449468971)) (node (lf 116562394103954) (lf 7114129460) (lf 116562394103954) (lf 116562394103954)) (node (lf 958517) (lf 15033417824) (lf 958517) (lf 958517))) (node (node (lf 83418980840614172431630340) (lf 94567060275244) (lf 7674755338759085572108) (lf 83418980840614172431630340)) (node (lf 11585104751532957909018) (lf 1116978477548339228) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 50033349713947) (lf 954865382698156090) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227907) (lf 1130488178797658132) (lf 3227907) (lf 3227907))) (node (node (lf 1302679) (lf 13690830859) (lf 8560027923010472411158) (lf 1302679)) (node (lf 55530505183301) (lf 1116998268757737512) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007331) (lf 116556688949320) (lf 15504007331) (lf 15504007331)) (node (lf 3440941) (lf 1130511270018580522) (lf 3440941) (lf 3440941)))) (node (node (node (lf 2483200005) (lf 3424613) (lf 999881586956746760) (lf 2483200005)) (node (lf 58827831861283) (lf 94561490010136) (lf 909828290939273254) (lf 58827831861283)) (node (lf 114912724033677) (lf 954857684774584364) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906676941) (lf 123151745499222) (lf 15906676941) (lf 15906676941))) (node (node (lf 1302663) (lf 9060401176) (lf 999917870841004040) (lf 1302663)) (node (lf 26941055115281) (lf 125351037157400) (lf 8560289157077627813956) (lf 26941055115281)) (node (lf 119311307415701) (lf 116555346772020) (lf 119311307415701) (lf 119311307415701)) (node (lf 16645021926) (lf 16845283336) (lf 16645021926) (lf 16645021926))) (node (node (lf 86871553228934) (lf 116557561364532) (lf 6125057704176870785044) (lf 86871553228934)) (node (lf 4228341807) (lf 954848888949997596) (lf 4228341807) (lf 4228341807)) (node (lf 1826911) (lf 1035930175990972474) (lf 1826911) (lf 1826911)) (node (lf 3293449) (lf 1130496975025029142) (lf 3293449) (lf 3293449))) (node (node (lf 105563720745104) (lf 126453166162006) (lf 1044936278686892054) (lf 105563720745104)) (node (lf 1026932878448541828) (lf 704552) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9003074085041039229092) (lf 15301640264) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3522871) (lf 138002266783818) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9740205152083120300036) (lf 3309935) (lf 936838887815544840) (lf 9740205152083120300036)) (node (lf 59926672416811) (lf 123151745187864) (lf 8781695105466144456742) (lf 59926672416811)) (node (lf 778319) (lf 1026915279752085548) (lf 778319) (lf 778319)) (node (lf 131407076245678) (lf 15435874390) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14026940557) (lf 837755301926486044) (lf 8191020978444014092300) (lf 14026940557)) (node (lf 3959857203) (lf 125352782102552) (lf 3959857203) (lf 3959857203)) (node (lf 48934106603545) (lf 1026943867054456884) (lf 48934106603545) (lf 48934106603545)) (node (lf 9187586568371679461560) (lf 137999044263944) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 50031738707987) (lf 102263910252602) (lf 8560081965106489327636) (lf 50031738707987)) (node (lf 21475369022) (lf 126454307012636) (lf 21475369022) (lf 21475369022)) (node (lf 123160269275294) (lf 954868680159297600) (lf 123160269275294) (lf 123160269275294)) (node (lf 3277077) (lf 138001058578458) (lf 3277077) (lf 3277077))) (node (node (lf 11476983971) (lf 9329164378) (lf 8191102050933888303130) (lf 11476983971)) (node (lf 5973352521) (lf 125352782102568) (lf 5973352521) (lf 5973352521)) (node (lf 131407277777123) (lf 112156226535500) (lf 131407277777123) (lf 131407277777123)) (node (lf 3195205) (lf 1130534361507938372) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 286739) (lf 3277139) (lf 101164465094664) (lf 286739)) (node (lf 125355869642884) (lf 136348770959466) (lf 7453250307880231714852) (lf 125355869642884)) (node (lf 58829979607107) (lf 7084387488397454164012) (lf 58829979607107) (lf 58829979607107)) (node (lf 57731139051561) (lf 112158642618444) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 112710479126669) (lf 3416479) (lf 882802288551657480) (lf 112710479126669)) (node (lf 792728653582860428) (lf 112155286896664) (lf 909831590682116158) (lf 792728653582860428)) (node (lf 114912791199888) (lf 1116987274044571692) (lf 114912791199888) (lf 114912791199888)) (node (lf 2023635) (lf 136347495776346) (lf 2023635) (lf 2023635))) (node (node (lf 14161240211) (lf 116557292929064) (lf 7969759128750899150860) (lf 14161240211)) (node (lf 1573049) (lf 8412490002516081475612) (lf 1573049) (lf 1573049)) (node (lf 136904298930389) (lf 8486367067296275890234) (lf 136904298930389) (lf 136904298930389)) (node (lf 69826438225983) (lf 1130485979237498892) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10537361549) (lf 125353386082376) (lf 6125012669280108625942) (lf 10537361549)) (node (lf 5570650179) (lf 123151745187880) (lf 5570650179) (lf 5570650179)) (node (lf 1859683) (lf 12885934144) (lf 1859683) (lf 1859683)) (node (lf 3522845) (lf 134702523793446) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335443) (lf 3440987) (lf 999880487445102600) (lf 1335443)) (node (lf 26940786663433) (lf 1035913683047514136) (lf 7969930278730879074340) (lf 26940786663433)) (node (lf 44535388872717) (lf 94565114118188) (lf 44535388872717) (lf 44535388872717)) (node (lf 58830516477995) (lf 1008922871877861460) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 385055) (lf 9060024344) (lf 1044939574134423560) (lf 385055)) (node (lf 11879702699) (lf 112158642372632) (lf 1071975470918910040) (lf 11879702699)) (node (lf 51133264076869) (lf 954875276826345524) (lf 51133264076869) (lf 51133264076869)) (node (lf 2023543) (lf 1117018059967381604) (lf 2023543) (lf 2023543))) (node (node (lf 954848892909928580) (lf 94563771711499) (lf 7969930265536739541004) (lf 954848892909928580)) (node (lf 105015911211163) (lf 105563585773596) (lf 105015911211163) (lf 105015911211163)) (node (lf 104576584816600607743361050) (lf 102261695627322) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3318163) (lf 134702523645972) (lf 3318163) (lf 3318163))) (node (node (lf 12819095707) (lf 1035944471588290644) (lf 7969741119849947774998) (lf 12819095707)) (node (lf 97926090784102505085681668) (lf 7114129448) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 55531981545509) (lf 7114244168) (lf 55531981545509) (lf 55531981545509)) (node (lf 3244337) (lf 1130531061228175402) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221601413) (lf 3408231) (lf 101165404733448) (lf 13221601413)) (node (lf 90068884532267569981440010) (lf 94563771711512) (lf 1044936279760633894) (lf 90068884532267569981440010)) (node (lf 936861435992506508) (lf 954857686116761644) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1957999) (lf 737366) (lf 1957999) (lf 1957999))) (node (node (lf 1695903) (lf 9328869400) (lf 5534689831825006821388) (lf 1695903)) (node (lf 11215908654132681310224) (lf 123151745499160) (lf 8191327260602071187536) (lf 11215908654132681310224)) (node (lf 1098997070629994644) (lf 6040502324) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 1693419988264583256) (lf 137999850315814) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 48929945346069) (lf 6040223755) (lf 7674584206371291693076) (lf 48929945346069)) (node (lf 96114251527134608856825886) (lf 9150539909450900865052) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 69825498701911) (lf 102263037968442) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244301) (lf 1103489670912180246) (lf 3244301) (lf 3244301))) (node (node (lf 123158188507280) (lf 136348502523990) (lf 7969876227838769135638) (lf 123158188507280)) (node (lf 6912860233) (lf 125351037190184) (lf 6912860233) (lf 6912860233)) (node (lf 1892455) (lf 868424) (lf 1892455) (lf 1892455)) (node (lf 3473723) (lf 134705745166440) (lf 3473723) (lf 3473723)))) (node (node (node (lf 221195) (lf 3391859) (lf 765703198936973320) (lf 221195)) (node (lf 26941055082509) (lf 426008) (lf 909828291207708714) (lf 26941055082509)) (node (lf 14966989007) (lf 1116987273641672748) (lf 14966989007) (lf 14966989007)) (node (lf 974947) (lf 8456585302) (lf 974947) (lf 974947))) (node (node (lf 1204243) (lf 954848892238331932) (lf 7674521151578461880332) (lf 1204243)) (node (lf 12550824083) (lf 8456585240) (lf 12550824083) (lf 12550824083)) (node (lf 66526426882121) (lf 123153758814260) (lf 66526426882121) (lf 66526426882121)) (node (lf 1007723) (lf 138000118136840) (lf 1007723) (lf 1007723))) (node (node (lf 85232590957989897410068490) (lf 102263910383674) (lf 972878684514615316) (lf 85232590957989897410068490)) (node (lf 12953575609) (lf 837764092583575592) (lf 12953575609) (lf 12953575609)) (node (lf 53332690018385) (lf 12885606464) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277079) (lf 1130517866014703642) (lf 3277079) (lf 3277079))) (node (node (lf 15235113123) (lf 15033524320) (lf 7674611231267590848538) (lf 15235113123)) (node (lf 5973286921) (lf 8456585256) (lf 5973286921) (lf 5973286921)) (node (lf 135805324288167) (lf 112158642454604) (lf 135805324288167) (lf 135805324288167)) (node (lf 3211591) (lf 1130534361910591562) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1106053) (lf 3473749) (lf 999876089398525960) (lf 1106053)) (node (lf 6912548903) (lf 16644137080) (lf 7969786163542802956324) (lf 6912548903)) (node (lf 99740291233317385788735498) (lf 8412553061706957799468) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136904835916005) (lf 116554273046612) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 112711552966797) (lf 3539325) (lf 999895880608120840) (lf 112711552966797)) (node (lf 1062946280693858444) (lf 123151745351704) (lf 936856486981271620) (lf 1062946280693858444)) (node (lf 1728595) (lf 105560230330420) (lf 1728595) (lf 1728595)) (node (lf 2056371) (lf 136347898544218) (lf 2056371) (lf 2056371))) (node (node (lf 29139004465171) (lf 126450682626059) (lf 7969786150348663422988) (lf 29139004465171)) (node (lf 16644571321) (lf 918820090991247388) (lf 16644571321) (lf 16644571321)) (node (lf 16644833497) (lf 1035930175722291258) (lf 16644833497) (lf 16644833497)) (node (lf 17249018081) (lf 1130496974353940492) (lf 17249018081) (lf 17249018081))) (node (node (lf 1302559) (lf 1138760) (lf 8191048005539336503318) (lf 1302559)) (node (lf 15235326147) (lf 8456142888) (lf 15235326147) (lf 15235326147)) (node (lf 6913024067) (lf 1008918473160097864) (lf 6913024067) (lf 6913024067)) (node (lf 3309863) (lf 1130514568285077542) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1089541) (lf 3277151) (lf 747680004065902600) (lf 1089541)) (node (lf 57727649128485) (lf 94560953106456) (lf 8781695104366632828964) (lf 57727649128485)) (node (lf 100344827939107644646129676) (lf 7822338316140471222316) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 109412288176132714901618730) (lf 125358553464916) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 1187979) (lf 9328558104) (lf 999906875724562440) (lf 1187979)) (node (lf 11745452199) (lf 1026937269984591896) (lf 7674755369545411149892) (lf 11745452199)) (node (lf 102762974726248130400632900) (lf 13690830900) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 991351) (lf 15435907174) (lf 991351) (lf 991351))) (node (node (lf 116558702747780) (lf 1026915279751708683) (lf 6124994653782087483412) (lf 116558702747780)) (node (lf 1126004372998013082) (lf 85767947354140) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6241869901) (lf 1035930175722438714) (lf 6241869901) (lf 6241869901)) (node (lf 3449251) (lf 1130514567077117972) (lf 3449251) (lf 3449251))) (node (node (lf 14966841503) (lf 1117009263874179083) (lf 828759098526138390) (lf 14966841503)) (node (lf 125907840311491) (lf 112157300195368) (lf 125907840311491) (lf 125907840311491)) (node (lf 107598678076771388835266596) (lf 123151745499208) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3391797) (lf 1130511270421233712) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1237127) (lf 3391851) (lf 972862187813158920) (lf 1237127)) (node (lf 6862972516324592599178) (lf 11543085080) (lf 7969876236634862157862) (lf 6862972516324592599178)) (node (lf 1695823) (lf 94564040491052) (lf 1695823) (lf 1695823)) (node (lf 13503516619794991923246) (lf 1035951066443415638) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1140957193) (lf 126453166161944) (lf 6272559594774731063308) (lf 1140957193)) (node (lf 864788446912544912) (lf 8456454168) (lf 8560289168072744091736) (lf 864788446912544912)) (node (lf 6376054867) (lf 704564) (lf 6376054867) (lf 6376054867)) (node (lf 136905775456441) (lf 138002668888144) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1261056275853262868) (lf 425995) (lf 7674593213570546450452) (lf 1261056275853262868)) (node (lf 105565935583406) (lf 10469687324) (lf 105565935583406) (lf 105565935583406)) (node (lf 69825364451407) (lf 105558888218688) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162383) (lf 1103500666028621846) (lf 3162383) (lf 3162383))) (node (node (lf 2885984291) (lf 126450683035659) (lf 8191327228716233981974) (lf 2885984291)) (node (lf 1468229558850879554) (lf 8456454184) (lf 1468229558850879554) (lf 1468229558850879554)) (node (lf 7449927779) (lf 1032264) (lf 7449927779) (lf 7449927779)) (node (lf 3350935) (lf 1130517868430622782) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1269899) (lf 3252619) (lf 909818389160312840) (lf 1269899)) (node (lf 11068532859376786292772) (lf 918836583665713176) (lf 882806693846089776) (lf 11068532859376786292772)) (node (lf 16040845519) (lf 123156845821996) (lf 16040845519) (lf 16040845519)) (node (lf 1007699) (lf 1026943867054456922) (lf 1007699) (lf 1007699))) (node (node (lf 1812127763) (lf 85771235835932) (lf 828752500785184780) (lf 1812127763)) (node (lf 1387172460461703188) (lf 85765396955164) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 66526963769429) (lf 125352782102580) (lf 66526963769429) (lf 66526963769429)) (node (lf 1007725) (lf 138001460477960) (lf 1007725) (lf 1007725))) (node (node (lf 711654513434574986) (lf 102263642112058) (lf 7674728321559367811092) (lf 711654513434574986)) (node (lf 17248559295) (lf 1008900880973791272) (lf 17248559295) (lf 17248559295)) (node (lf 1585320401457315920) (lf 105560230543424) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3490073) (lf 1130534358689366042) (lf 3490073) (lf 3490073))) (node (node (lf 55528894275619) (lf 15301640203) (lf 8191210137324945391642) (lf 55528894275619)) (node (lf 44535120437257) (lf 837764092583641132) (lf 44535120437257) (lf 44535120437257)) (node (lf 1108013067185963174) (lf 13690945612) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3342663) (lf 1130525566220091472) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1597573) (lf 3408215) (lf 747678904554258440) (lf 1597573)) (node (lf 95668720124038) (lf 85765396856856) (lf 909828290805055524) (lf 95668720124038)) (node (lf 113263389532298) (lf 837764097147093036) (lf 113263389532298) (lf 113263389532298)) (node (lf 16644907238) (lf 1117009263874195540) (lf 16644907238) (lf 16644907238))) (node (node (lf 7527046286980976582794) (lf 3441023) (lf 111063023042568) (lf 7527046286980976582794)) (node (lf 4228259887) (lf 8456306712) (lf 936859785516154954) (lf 4228259887)) (node (lf 5839151171) (lf 5771952180) (lf 5839151171) (lf 5839151171)) (node (lf 9224480056518695862450) (lf 15033253984) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 46732801155093) (lf 136348502523944) (lf 972878683977744396) (lf 46732801155093)) (node (lf 34638576115739) (lf 1008892084880834588) (lf 34638576115739) (lf 34638576115739)) (node (lf 52233044189211) (lf 918836585679126586) (lf 52233044189211) (lf 52233044189211)) (node (lf 3162371) (lf 1130517865075179532) (lf 3162371) (lf 3162371))) (node (node (lf 4228112407) (lf 112155958018059) (lf 828752501456273430) (lf 4228112407)) (node (lf 1613893) (lf 12482723880) (lf 1613893) (lf 1613893)) (node (lf 15504023779) (lf 1008922871206674504) (lf 15504023779) (lf 15504023779)) (node (lf 3195179) (lf 1130534359494672422) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630585349) (lf 3490145) (lf 855766396733407240) (lf 4630585349)) (node (lf 10920940892388331929608) (lf 116553870016536) (lf 7969786164642314584102) (lf 10920940892388331929608)) (node (lf 130305886871749) (lf 8412634126500250615852) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315742765) (lf 116556689129556) (lf 7315742765) (lf 7315742765))) (node (node (lf 1695889) (lf 4832034827) (lf 972891874627551240) (lf 1695889)) (node (lf 16040452263) (lf 1117009263874179096) (lf 8560226106682844512324) (lf 16040452263)) (node (lf 102762974726248130400518164) (lf 116554273030196) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7986798679) (lf 16643981418) (lf 7986798679) (lf 7986798679))) (node (node (lf 47830836387863) (lf 102263909990452) (lf 7674521155976508391444) (lf 47830836387863)) (node (lf 4362592315) (lf 918820091930968092) (lf 4362592315) (lf 4362592315)) (node (lf 6510321693) (lf 123157785346106) (lf 6510321693) (lf 6510321693)) (node (lf 3178761) (lf 1130534358286712852) (lf 3178761) (lf 3178761))) (node (node (lf 12953297041) (lf 123154362794070) (lf 909828289865531414) (lf 12953297041)) (node (lf 125907840311429) (lf 116555346772008) (lf 125907840311429) (lf 125907840311429)) (node (lf 130307766132901) (lf 8456454216) (lf 130307766132901) (lf 130307766132901)) (node (lf 3522869) (lf 1130531061630828592) (lf 3522869) (lf 3522869)))) (node (node (node (lf 40134926016521) (lf 3539307) (lf 792723697592205320) (lf 40134926016521)) (node (lf 837765199679471754) (lf 112155286732824) (lf 8191291208715307974694) (lf 837765199679471754)) (node (lf 7449747535) (lf 11543429164) (lf 7449747535) (lf 7449747535)) (node (lf 16040902830) (lf 125351439925334) (lf 16040902830) (lf 16040902830))) (node (node (lf 5435957257) (lf 85771235426332) (lf 7231790286609372577804) (lf 5435957257)) (node (lf 105564995960976) (lf 15033171992) (lf 105564995960976) (lf 105564995960976)) (node (lf 1777753) (lf 7114276916) (lf 1777753) (lf 1777753)) (node (lf 136904835801273) (lf 134700106678280) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1269787) (lf 954865381221548043) (lf 7969759133148945661972) (lf 1269787)) (node (lf 105015844126878) (lf 123155772080156) (lf 105015844126878) (lf 105015844126878)) (node (lf 15034212558) (lf 8486421113790339317824) (lf 15034212558) (lf 15034212558)) (node (lf 3293455) (lf 1130494776270176282) (lf 3293455) (lf 3293455))) (node (node (lf 11208532131) (lf 737291) (lf 828752501724708890) (lf 11208532131)) (node (lf 5436416069) (lf 123153758814248) (lf 5436416069) (lf 5436416069)) (node (lf 65428391780391) (lf 8486457149184428113996) (lf 65428391780391) (lf 65428391780391)) (node (lf 3473729) (lf 1130517868833275972) (lf 3473729) (lf 3473729)))) (node (node (node (lf 24740957921293) (lf 3449251) (lf 1071947978161569800) (lf 24740957921293)) (node (lf 130304007577771) (lf 12482723864) (lf 7674728336952530599984) (lf 130304007577771)) (node (lf 101553310987325458780586000) (lf 9150611975841031946284) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 679987) (lf 123153758814298) (lf 679987) (lf 679987))) (node (node (lf 5570256915) (lf 10469212171) (lf 828753600296828940) (lf 5570256915)) (node (lf 4228276247) (lf 85767947091996) (lf 4228276247) (lf 4228276247)) (node (lf 66526426865689) (lf 8456585268) (lf 66526426865689) (lf 66526426865689)) (node (lf 2105595) (lf 138003205521416) (lf 2105595) (lf 2105595))) (node (node (lf 1286173) (lf 12885426187) (lf 8560199058696801173524) (lf 1286173)) (node (lf 17248559281) (lf 1116987273641295912) (lf 17248559281) (lf 17248559281)) (node (lf 141302345490641) (lf 1008911878103760960) (lf 141302345490641) (lf 141302345490641)) (node (lf 3244315) (lf 138001058660388) (lf 3244315) (lf 3244315))) (node (node (lf 55528894341157) (lf 15435874315) (lf 8781650062872800903194) (lf 55528894341157)) (node (lf 57730333810761) (lf 954857684640104492) (lf 57730333810761) (lf 57730333810761)) (node (lf 66527500755045) (lf 123158993305676) (lf 66527500755045) (lf 66527500755045)) (node (lf 3293515) (lf 1130531064717836382) (lf 3293515) (lf 3293515)))))) (node (node (node (node (node (lf 155659) (lf 3211601) (lf 747674506507681800) (lf 155659)) (node (lf 1026915284114751620) (lf 1106026) (lf 8560036937906308562980) (lf 1026915284114751620)) (node (lf 50032947060803) (lf 11543150636) (lf 50032947060803) (lf 50032947060803)) (node (lf 57731273269289) (lf 126457528238156) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 81000834017446539126980612) (lf 3219847) (lf 1044928579017981960) (lf 81000834017446539126980612)) (node (lf 130304007577765) (lf 12885426200) (lf 8191291214212866113584) (lf 130304007577765)) (node (lf 123709085556881) (lf 94566456573996) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007219) (lf 15435874394) (lf 2007219) (lf 2007219))) (node (node (lf 10403111059) (lf 9060286504) (lf 7231889365801174908940) (lf 10403111059)) (node (lf 1396180759832051750) (lf 7822194192156302082076) (lf 1396180759832051750) (lf 1396180759832051750)) (node (lf 103971162662587912732344344) (lf 7527136375461634375738) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 69826975227999) (lf 1103463281961631756) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1279072873654468620) (lf 6040387595) (lf 8560262109091584475156) (lf 1279072873654468620)) (node (lf 5570601027) (lf 116553870114856) (lf 5570601027) (lf 5570601027)) (node (lf 17248821465) (lf 12885770304) (lf 17248821465) (lf 17248821465)) (node (lf 3391773) (lf 1130534359360454692) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1204363) (lf 3342681) (lf 882786895388639240) (lf 1204363)) (node (lf 26940786663461) (lf 85767678558232) (lf 1071957877390688292) (lf 26940786663461)) (node (lf 59928820162635) (lf 94563771940908) (lf 59928820162635) (lf 59928820162635)) (node (lf 61030076801099) (lf 14227816532) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 253963) (lf 9060401163) (lf 909831583300042760) (lf 253963)) (node (lf 4228243495) (lf 1035940071326973976) (lf 1044949475108126800) (lf 4228243495)) (node (lf 1744981) (lf 589876) (lf 1744981) (lf 1744981)) (node (lf 2040053) (lf 1117015861346893920) (lf 2040053) (lf 2040053))) (node (node (lf 117108525670547) (lf 918828887084204043) (lf 7969903243938975268876) (lf 117108525670547)) (node (lf 11585104751532957843482) (lf 85770363109404) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 104576584825608357357961290) (lf 116560715481146) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3252619) (lf 1130494775867523092) (lf 3252619) (lf 3252619))) (node (node (lf 1564831) (lf 116557292945492) (lf 6494001593950499291158) (lf 1564831)) (node (lf 42336097181701) (lf 112155286896680) (lf 42336097181701) (lf 42336097181701)) (node (lf 1035953273856082082) (lf 6040502344) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3457325) (lf 1130514568553513002) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630683653) (lf 3457381) (lf 1044917583901540360) (lf 4630683653)) (node (lf 90067113590792198824411146) (lf 864785690750451736) (lf 936849888703545382) (lf 90067113590792198824411146)) (node (lf 130306155323533) (lf 954857685043019820) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906676909) (lf 125351037190230) (lf 15906676909) (lf 15906676909))) (node (node (lf 1433735) (lf 5771558923) (lf 1044953867785797640) (lf 1433735)) (node (lf 91880723694654925561987088) (lf 7114244120) (lf 8191291228506517274698) (lf 91880723694654925561987088)) (node (lf 1098997070630109380) (lf 14227767348) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2039929) (lf 137998105485324) (lf 2039929) (lf 2039929))) (node (node (lf 10134634630) (lf 9060401204) (lf 6272631656766815633428) (lf 10134634630)) (node (lf 4228341791) (lf 8412670146501176623132) (lf 4228341791) (lf 4228341791)) (node (lf 53332690034775) (lf 126456320278586) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326217) (lf 1130500273559961622) (lf 3326217) (lf 3326217))) (node (node (lf 123155906789520) (lf 7114244107) (lf 7969849206241004863510) (lf 123155906789520)) (node (lf 1026937276495052932) (lf 136347495612456) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9003056068993060733092) (lf 1117018059967332424) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3359035) (lf 114361558327376) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9740205152083657228297) (lf 3342703) (lf 972867685371379720) (lf 9740205152083657228297)) (node (lf 24741897609229) (lf 125351036878872) (lf 828759099868315690) (lf 24741897609229)) (node (lf 909391) (lf 1035922479141044268) (lf 909391) (lf 909391)) (node (lf 958563) (lf 126452293746774) (lf 958563) (lf 958563))) (node (node (lf 1450129) (lf 85771235688476) (lf 8559955859918876213260) (lf 1450129)) (node (lf 3557187603) (lf 15435874328) (lf 3557187603) (lf 3557187603)) (node (lf 53332287348809) (lf 123152416636980) (lf 53332287348809) (lf 53332287348809)) (node (lf 9445854496202495295672) (lf 137999715434504) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 85231410240267290920763402) (lf 1008908580441292858) (lf 855785094202769428) (lf 85231410240267290920763402)) (node (lf 175926223028272) (lf 10469851164) (lf 175926223028272) (lf 175926223028272)) (node (lf 14966964382) (lf 8486457142587358347328) (lf 14966964382) (lf 14966964382)) (node (lf 3162391) (lf 1130507970409906202) (lf 3162391) (lf 3162391))) (node (node (lf 12013854883) (lf 123154631311456) (lf 828755800259641370) (lf 12013854883)) (node (lf 7047094345) (lf 15435874344) (lf 7047094345) (lf 7047094345)) (node (lf 128108608643239) (lf 1008918473160179788) (lf 128108608643239) (lf 128108608643239)) (node (lf 3227973) (lf 1130517869235929162) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548883) (lf 3375445) (lf 855760899175186440) (lf 548883)) (node (lf 1368103) (lf 9060728938) (lf 7969759141945038684196) (lf 1368103)) (node (lf 99739700883462732043010058) (lf 7527109346167288709164) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66527500509225) (lf 136353133035596) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 112711552868493) (lf 3441021) (lf 909823886718533640) (lf 112711552868493)) (node (lf 1062946280693907620) (lf 116553870278680) (lf 936853188446388286) (lf 1062946280693907620)) (node (lf 1008921229322190992) (lf 102261695397940) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023603) (lf 8456585306) (lf 2023603) (lf 2023603))) (node (node (lf 7748434236364146507923) (lf 9060401192) (lf 8560054939110678544396) (lf 7748434236364146507923)) (node (lf 16644571321) (lf 94568469331996) (lf 16644571321) (lf 16644571321)) (node (lf 136354476007636) (lf 864793390150582330) (lf 136354476007636) (lf 136354476007636)) (node (lf 14093884496544902529118) (lf 1130488178260787212) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 86322065875085) (lf 125351037042699) (lf 6272586621870053474326) (lf 86322065875085)) (node (lf 6644392003) (lf 126450682724392) (lf 6644392003) (lf 6644392003)) (node (lf 6913040483) (lf 1116998269160849472) (lf 6913040483) (lf 6913040483)) (node (lf 3162407) (lf 138001058676774) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597587) (lf 3473755) (lf 1044916484389896200) (lf 1597587)) (node (lf 57727649128487) (lf 10469212184) (lf 8191291207615796346916) (lf 57727649128487)) (node (lf 100344827939109294114947140) (lf 11543314476) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 109412288176133265261609034) (lf 123159530176596) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 647199) (lf 9328459800) (lf 909834881834975240) (lf 647199)) (node (lf 11879702695) (lf 116554004594712) (lf 1071984267011932264) (lf 11879702695)) (node (lf 51133264076821) (lf 112156226453556) (lf 51133264076821) (lf 51133264076821)) (node (lf 8523817079) (lf 125352782151780) (lf 8523817079) (lf 8523817079))) (node (node (lf 116558702747794) (lf 94564040146955) (lf 8191327223218675843084) (lf 116558702747794)) (node (lf 102816351084699) (lf 918820090991411228) (lf 102816351084699) (lf 102816351084699)) (node (lf 104576584825607806998102042) (lf 12482953274) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3326211) (lf 138001058529300) (lf 3326211) (lf 3326211))) (node (node (lf 14966579355) (lf 116557561544788) (lf 8560036930209727168534) (lf 14966579355)) (node (lf 97926681079912863791333380) (lf 589864) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678076773038304280644) (lf 704584) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309873) (lf 1130534359763107882) (lf 3309873) (lf 3309873)))) (node (node (node (lf 11074183301) (lf 3457383) (lf 855768595756695560) (lf 11074183301)) (node (lf 102816082665643) (lf 1008900880973791256) (lf 1071957877524906022) (lf 102816082665643)) (node (lf 1062963875027697804) (lf 116559775957036) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 69826438324327) (lf 136347495645270) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1695919) (lf 123154362794008) (lf 5682263784414951669772) (lf 1695919)) (node (lf 11215908654132547092496) (lf 125351037190168) (lf 8560262142076933308496) (lf 11215908654132547092496)) (node (lf 6376071255) (lf 123151745466420) (lf 6376071255) (lf 6376071255)) (node (lf 1693419988130267224) (lf 138000118751274) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 48929945346057) (lf 9328869428) (lf 7969732111551181389844) (lf 48929945346057)) (node (lf 106115691405487) (lf 954848891365916700) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332690001951) (lf 136351925076026) (lf 53332690001951) (lf 53332690001951)) (node (lf 3260685) (lf 1130511268676403222) (lf 3260685) (lf 3260685))) (node (node (lf 123158188490896) (lf 9060728918) (lf 7969930271034297679894) (lf 123158188490896)) (node (lf 6912925769) (lf 126450683035688) (lf 6912925769) (lf 6912925769)) (node (lf 7449944167) (lf 136347495776328) (lf 7449944167) (lf 7449944167)) (node (lf 3506491) (lf 138004682702958) (lf 3506491) (lf 3506491)))) (node (node (node (lf 352267) (lf 3424627) (lf 792724797103849480) (lf 352267)) (node (lf 59926672416805) (lf 136347495333912) (lf 936849888971980842) (lf 59926672416805)) (node (lf 16040730831) (lf 94566456442924) (lf 16040730831) (lf 16040730831)) (node (lf 974931) (lf 16643981398) (lf 974931) (lf 974931))) (node (node (lf 1543675923) (lf 85770967367708) (lf 6051225687487578062860) (lf 1543675923)) (node (lf 102266595197074) (lf 16643981336) (lf 102266595197074) (lf 102266595197074)) (node (lf 48934106505241) (lf 125351439925300) (lf 48934106505241) (lf 48934106505241)) (node (lf 1007707) (lf 138000520839176) (lf 1007707) (lf 1007707))) (node (node (lf 102815008792731) (lf 12482723851) (lf 999900282278887444) (lf 102815008792731)) (node (lf 141300197744825) (lf 864785690750451752) (lf 141300197744825) (lf 141300197744825)) (node (lf 12986944728738600517712) (lf 1116998268757917760) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326231) (lf 1130522264061280282) (lf 3326231) (lf 3326231))) (node (node (lf 8338730055520019054755) (lf 1117015861950873696) (lf 7969759136447480545306) (lf 8338730055520019054755)) (node (lf 7047028745) (lf 16643981352) (lf 7047028745) (lf 7047028745)) (node (lf 1108016365787996386) (lf 1008918473160212556) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3227975) (lf 972891876573773904) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1138821) (lf 3490133) (lf 1044912086343319560) (lf 1138821)) (node (lf 6912532515) (lf 1106046) (lf 8560081973902582349860) (lf 6912532515)) (node (lf 113813212455107) (lf 837764095804915756) (lf 113813212455107) (lf 113813212455107)) (node (lf 136355080093924) (lf 1008922871206690900) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 6346382602072256233604) (lf 3359103) (lf 1044931877552914440) (lf 6346382602072256233604)) (node (lf 1433647) (lf 125351037042712) (lf 972885284000301124) (lf 1433647)) (node (lf 5839167571) (lf 12885426228) (lf 5839167571) (lf 5839167571)) (node (lf 1859795) (lf 125359358771296) (lf 1859795) (lf 1859795))) (node (node (lf 46732801122323) (lf 126453166161960) (lf 8191147079233580695564) (lf 46732801122323)) (node (lf 16644571321) (lf 954848888547082268) (lf 16644571321) (lf 16644571321)) (node (lf 136354476007636) (lf 12482838586) (lf 136354476007636) (lf 136354476007636)) (node (lf 17249018049) (lf 1130500272888872972) (lf 17249018049) (lf 17249018049))) (node (node (lf 2080595991) (lf 136348502523976) (lf 8559982887014198624278) (lf 2080595991)) (node (lf 14161633475) (lf 102260621656104) (lf 14161633475) (lf 14161633475)) (node (lf 6913024035) (lf 13690830920) (lf 6913024035) (lf 6913024035)) (node (lf 3326247) (lf 1130517866820010022) (lf 3326247) (lf 3326247)))) (node (node (node (lf 872488965) (lf 3318163) (lf 765694402843820040) (lf 872488965)) (node (lf 57727112224777) (lf 3489988632) (lf 828755801064947750) (lf 57727112224777)) (node (lf 114912724082885) (lf 918828887755554860) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941613) (lf 126458065109076) (lf 1941613) (lf 1941613))) (node (node (lf 1187975) (lf 102258473893899) (lf 1044942872669356040) (lf 1187975)) (node (lf 12819226795) (lf 1035944469373550616) (lf 8560199085085080240196) (lf 12819226795)) (node (lf 102762974726248130400632852) (lf 1117004865827602484) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523800679) (lf 1117019159479009382) (lf 8523800679) (lf 8523800679))) (node (node (lf 1237015) (lf 11543085067) (lf 6272568606372032331796) (lf 1237015)) (node (lf 1126002723126591642) (lf 1008892084880998428) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6241869853) (lf 102261695660090) (lf 6241869853) (lf 6241869853)) (node (lf 3514795) (lf 936830094205911060) (lf 3514795) (lf 3514795))) (node (node (lf 12953313437) (lf 9060434006) (lf 7674638250666331865110) (lf 12953313437)) (node (lf 125908377182403) (lf 13690830888) (lf 125908377182403) (lf 125908377182403)) (node (lf 107598678076773038304034852) (lf 7114276936) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3424565) (lf 1130514568956166192) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1368199) (lf 3441003) (lf 1044919782924828680) (lf 1368199)) (node (lf 783720904639398026) (lf 1116987273641295896) (lf 8191237165519779430438) (lf 783720904639398026)) (node (lf 5436465227) (lf 1008900880974135340) (lf 5436465227) (lf 5436465227)) (node (lf 13503584176538449985582) (lf 123152416637014) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 3288473613) (lf 1105944) (lf 6493920523659648335884) (lf 3288473613)) (node (lf 105564995961004) (lf 1026943867054456856) (lf 105564995961004) (lf 105564995961004)) (node (lf 7986733143) (lf 136347495612468) (lf 7986733143) (lf 7986733143)) (node (lf 136905775325369) (lf 138003608412254) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10330573011789929414664) (lf 1138740) (lf 7969741118750436147220) (lf 10330573011789929414664)) (node (lf 105565935583390) (lf 85770363387932) (lf 105565935583390) (lf 105565935583390)) (node (lf 69825364451359) (lf 12885491776) (lf 69825364451359) (lf 69825364451359)) (node (lf 3211535) (lf 1130525562327777302) (lf 3211535) (lf 3211535))) (node (node (lf 2886000675) (lf 7114276875) (lf 8560262110191096102934) (lf 2886000675)) (node (lf 1468229559387750466) (lf 1026943867054456872) (lf 1468229559387750466) (lf 1468229559387750466)) (node (lf 61029808365607) (lf 954875276960628812) (lf 61029808365607) (lf 61029808365607)) (node (lf 3375425) (lf 1130525565012131902) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1400971) (lf 3375481) (lf 936839987327189000) (lf 1400971)) (node (lf 11068532857727317475340) (lf 102260621656088) (lf 936849889374634032) (lf 11068532857727317475340)) (node (lf 1071978771065200842) (lf 1008900882987483180) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 1007667) (lf 1035951066443415642) (lf 1007667) (lf 1007667))) (node (node (lf 3422740499) (lf 1008892087766876188) (lf 7453223273088327909388) (lf 3422740499)) (node (lf 11363716796102272647188) (lf 85766739132444) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 53332287332377) (lf 15435874356) (lf 53332287332377) (lf 53332287332377)) (node (lf 1007709) (lf 138001863180296) (lf 1007709) (lf 1007709))) (node (node (lf 837756402579759242) (lf 102263910547514) (lf 7969876226739257507860) (lf 837756402579759242)) (node (lf 12953526449) (lf 1035922479140667432) (lf 12953526449) (lf 12953526449)) (node (lf 1585320401323098192) (lf 12885639232) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3522841) (lf 1130494776941264932) (lf 3522841) (lf 3522841))) (node (node (lf 29140078370853) (lf 15301959780) (lf 7674728324857902694426) (lf 29140078370853)) (node (lf 57730333745221) (lf 864785690750517292) (lf 57730333745221) (lf 57730333745221)) (node (lf 1108016365787996326) (lf 1117004865827717196) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3457353) (lf 1130531063778312272) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1138823) (lf 3424599) (lf 765693303332175880) (lf 1138823)) (node (lf 1035923583015338118) (lf 864776894657298456) (lf 936849888569327652) (lf 1035923583015338118)) (node (lf 112163810721930) (lf 864785693569187884) (lf 112163810721930) (lf 112163810721930)) (node (lf 16644907236) (lf 116556688965716) (lf 16644907236) (lf 16644907236))) (node (node (lf 7527046286980775231620) (lf 3506559) (lf 114361557975048) (lf 7527046286980775231620)) (node (lf 7449485359) (lf 954875276826345496) (lf 972888582535184458) (lf 7449485359)) (node (lf 102157552558725185994768402) (lf 6040387636) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 991349) (lf 1117015860944126048) (lf 991349) (lf 991349))) (node (node (lf 46732801187861) (lf 94567328546860) (lf 999900281742016524) (lf 46732801187861)) (node (lf 34638576050203) (lf 1026906483658752028) (lf 34638576050203) (lf 34638576050203)) (node (lf 51133398212635) (lf 112162668904506) (lf 51133398212635) (lf 51133398212635)) (node (lf 3187075) (lf 1130525561656688652) (lf 3187075) (lf 3187075))) (node (node (lf 6375596055) (lf 112156226453515) (lf 7674584207470803320854) (lf 6375596055)) (node (lf 42336097181763) (lf 102263037575208) (lf 42336097181763) (lf 42336097181763)) (node (lf 15369789635) (lf 1035944469373550664) (lf 15369789635) (lf 15369789635)) (node (lf 3244331) (lf 1130500274902138922) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1409392645) (lf 3514795) (lf 882787994900283400) (lf 1409392645)) (node (lf 1400875) (lf 5771690008) (lf 8560081975002093977638) (lf 1400875)) (node (lf 112713566560397) (lf 918828889097732140) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315693645) (lf 136353669906516) (lf 7315693645) (lf 7315693645))) (node (node (lf 1302667) (lf 112155286503435) (lf 999913472794427400) (lf 1302667)) (node (lf 16040583343) (lf 116556688949272) (lf 8781587035567761784900) (lf 16040583343)) (node (lf 119311307530437) (lf 1008922871206674484) (lf 119311307530437) (lf 119311307530437)) (node (lf 974951) (lf 1032298) (lf 974951) (lf 974951))) (node (node (lf 5838675991) (lf 9060286516) (lf 8191029990041315360788) (lf 5838675991)) (node (lf 69823350956091) (lf 8486421093999130017820) (lf 69823350956091) (lf 69823350956091)) (node (lf 6241820749) (lf 1008908579568877626) (lf 6241820749) (lf 6241820749)) (node (lf 3211529) (lf 1130488178931875862) (lf 3211529) (lf 3211529))) (node (node (lf 15100780689) (lf 125353386082390) (lf 936849887629803542) (lf 15100780689)) (node (lf 125908377182341) (lf 14227767336) (lf 125908377182341) (lf 125908377182341)) (node (lf 128108474179749) (lf 15033172040) (lf 128108474179749) (lf 128108474179749)) (node (lf 3359031) (lf 1130534360165761072) (lf 3359031) (lf 3359031)))) (node (node (node (lf 40134926082057) (lf 3162479) (lf 101166075904008) (lf 40134926082057)) (node (lf 1417261) (lf 116553870114840) (lf 8560226090190170095654) (lf 1417261)) (node (lf 647243) (lf 1116987273641639980) (lf 647243) (lf 647243)) (node (lf 131407076245678) (lf 15301640278) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 5436219409) (lf 774704900767711243) (lf 7453151215494289850380) (lf 5436219409)) (node (lf 105564995944592) (lf 123153758814232) (lf 105564995944592) (lf 105564995944592)) (node (lf 53332287348821) (lf 737332) (lf 53332287348821) (lf 53332287348821)) (node (lf 9445854497302812360920) (lf 137998641561608) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 50029725442067) (lf 102260353220619) (lf 828759098391920660) (lf 50029725442067)) (node (lf 1581121) (lf 1026906484061798428) (lf 1581121) (lf 1581121)) (node (lf 123160269275294) (lf 112163071557696) (lf 123160269275294) (lf 123160269275294)) (node (lf 3326223) (lf 765696606900404250) (lf 3326223) (lf 3326223))) (node (node (lf 11476967587) (lf 1138778) (lf 7969732114849716273178) (lf 11476967587)) (node (lf 5973286981) (lf 125351439925288) (lf 5973286981) (lf 5973286981)) (node (lf 7449927719) (lf 954875278302806092) (lf 7449927719) (lf 7449927719)) (node (lf 3522881) (lf 1103500669115629636) (lf 3522881) (lf 3522881)))) (node (node (node (lf 42333143932933) (lf 3473785) (lf 792726996127137800) (lf 42333143932933)) (node (lf 95119232770189) (lf 102263037575192) (lf 7969876242132420296752) (lf 95119232770189)) (node (lf 12396576851988690042896) (lf 1026915281496997932) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 111830139851395718072385586) (lf 125351439925338) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10134659219) (lf 10470121500) (lf 7453232280287582666764) (lf 10134659219)) (node (lf 3422871575) (lf 1008892084880736284) (lf 3422871575) (lf 3422871575)) (node (lf 66526963769417) (lf 16643981364) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056429) (lf 138003608223752) (lf 2056429) (lf 2056429))) (node (node (lf 15944730714125) (lf 1116998270033264704) (lf 7969930269934786052116) (lf 15944730714125)) (node (lf 1153027620231119024) (lf 94566456066088) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15101321425) (lf 125357211287616) (lf 15101321425) (lf 15101321425)) (node (lf 3277083) (lf 1130507971080994852) (lf 3277083) (lf 3277083))) (node (node (lf 125905692565667) (lf 15436177510) (lf 6494001601647080685604) (lf 125905692565667)) (node (lf 48933703852041) (lf 94563771777068) (lf 48933703852041) (lf 48933703852041)) (node (lf 57731273498697) (lf 9150593979034708475980) (lf 57731273498697) (lf 57731273498697)) (node (lf 3342667) (lf 1130534363252768862) (lf 3342667) (lf 3342667)))))))
set_option maxRecDepth 524288 in
private def p38073 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x51963799464a8e721d43c9547181b6035c76d546f844e08b4773546d84da098c7bc546b836251a23a0c8750e8151a602a8148a89f08b4a2754678c563e52a32c35528c70d7c166546189b2159c7cd545f81be02caa2ec2f326d60c92a2dc8990f8d516607485850399515e06d80d727fe4ed476d5455819a0d72a29c6a505e64e0436547ab8f3a1eac164545184c23c42a27c03900c151362ef8f94a897221c3a553a1a7420b22a24cf97276a3c4aa23c5df1eb94bfe33f86fb25fe21aaa22c73b0e25510e34f873b27054ede33f93b710815106072943f8096025aa1ec8870f3950ee0b18d46a87302cc04294378eaa22143a454358de63a1c6a3816116c950b601b872d00ca086439e80110e3e1fac1ea53b588d64ed2398c7f501661cc43af472d8f1e1e5438f872d0e7a1fcca1647278e4e50ce3ac80b2a8634ffc14f86f328023d8477684671d0e351c0b1942f81661d543ac871f0e4e1cf43f7942da80e0192a15c383285302cc1ea8759284f21d43f7542584fe0962a11c795106e1fcaa10c06f053e1bcca10845d1d6a3a1c6a3824105921ea438f87550f1e02cca0e81631eb950867cb941d08ce1e5439687f307aa0e249e88fe6a83f4ea47e5541d83ae08629dac0732769506e1c484d907b55066016825ca82f0adc12e54158c560e242918414a74b01d49d2541380de098c06b940485970b2c22e8efaa823020c163874b0f57221c3d5540f80f2503623580d0a81721d43b554098ed621d43ac42cb853e4ffc059875d05961ebe39687aea80f00141ea5405853e4e8aa01c62b1ea15006036806f1ec14ffe06f80db1df54e76039819127391d9e4428766a7fb07ec60353fb80c202cc9cfd39f0e794fe615d93f780ae08729fac8630efd4fce15d93bc97331bcc1208b9f0c9e2e629f8c2bb27df1bcc0d3835ca7db17341ed53eb83f6394a9f4c6f306d60d529f3c2b706b94f9614d86f327460d7c1aa53e385760d729f0c18d27814f7e442878ea7bb4f149ec53db910e1dea9ecc6ff0de60a4414a8077056e4f529ebc29527ab077c12e53d3884610fc21d8fe51ff20e0c1ee93cd1ffe4f462388566a79f22143f553cd88b2066c05987550eb21c7c39388050fde11f42a383d2a7971dec9e4c8870ead1c8e0b4877b0e464f1e3ab80b2a78b069c9e1c6f305620dc41ac53c18de605de03a8176a77f1bcc0d3836d06b14ef6379835ca77706b497853b9910e1d8a9dbc89910d54eae379807727554ed621d841ca65701e499553b38e5a1e529d8c89b275f223442a53ad8f2a02cc396875ca74b1bcc9d253ab856e09627e7d30b1ffd08369d48fce840b081400d820ca7531bcc9d3c36d06a94e96083817aa7470b1c9d0c0b30f524e7e4428754a73b012404b539b8de60314063835ca7334e4c7c353978de602e405d835ca72b015c15d939383ba08729c8c4c502614e3e00e803104054e3635b87110e77225c39d888991121bea9c5ca4d09da2922978c6f30f8b01d40bd43578d5e4bc21aac35701960d5239cc7390f891cce19287c70f921cec39987b310ee1f0417986cb04560c1a9b5d36b0f8d07a60f381e90d394e263558704a70f14f42b846b18d62180c364538582c206129c1c6af26dd4e0643c87b5911a1ed239ac87b0e6a1f6c1b1537f8e3e201423f53718df615cc9b8888aa6fb078c019537b8e761f5a9bcc1df0096081a9bbc6bb0e254dd63eb87bf91321efa9b9c56f10224dc64468838a6df1bac38947b78f6e0d9439a87daa6db225c9b5c8990f654da617a932f8df64cbc3db46cd8d3e1b329b3c13f061121be437867e90531e24409c87d10251dd641488990f091cde39b8774a6cb017c2779042a6c7226441453618e6a1f0c184535f8cfe20b443e886ea6bb203c40dc89910354d6e3798333066a0bac12b53598f124d5e43e87b6a6ab1b042759353827e136a9a8c2b704a94d3e15a8256a69b19141dc844aa6971b249a4c56f092721ec43e883a8913122405e8492a68f1aec1a08306a68b1a8c270849709694d0e00c802f078507860f081df066d4d06199833700ee077c15b8256a67f03fc095533da67a0f9c85e46e78e2a1b9a99ec3e507d6430299dc12b005a082219bc6f3066d4ce605e80cd038d4cde3f8933590c61db2999c0c3019200ca998c6fb108a4cbe43e888e83c707840f1869ca65b01e477f932b88e21082994c6dd0a2d4c9e3248c7aa64b11d4068513fa30a134c89f53238352157a990c6c30dc9073e05b80c5039507260e780b903914c7e35386e6a63b11b4248531b8de6353298cc0e7262f0ddc16e53158566198a989c5890e0915f62be8704a6233be42918efea61f06a4986c1c5038e158638c8704883301e41c884188abb1584066855ca61706a4984c57f260f11b42b14419886e11ac20c53058d6a140c36646858d261a1438253038a6a1bbc204863b0a4e4c0637d882925ff226444452fd8d3e1b2c2d892fb90f2210e4468842a5f31a4c34292f78c921c1297ac6ef0a6a102429652f38a6214a2978c6cb0e224bbe43b92ed9132225a975c69f0d6613c4366410d821a05d2974c2bd04394b969728e2f25cf138c72c52e589d213d470d52e38d3e183c27f86cea5c31a7c35a86cca5bf12842518032a5bb18f45f552db8de20ba419e8322a5b3079415a8224a5af14c437785470936149a364c69f0d91) (ReplayFast.packedGroup 6 0x1bcc6bc83491a1153ce0d48f9b01964fbc7c881a31eba1bcc38694f31f120c7c53f813f1a6153ce0d48f9b01964fbc7c8870d055611940d18f5d00da065406680bf0de6097412c803103be097c2108f771f2a148c6bc8f8f06ee3e2c06d94f2aa0b013c0955503845200ec0305501819a032c33054ff8e821eb2a7ec0b9017e00d401b803d1e3253f47e854a5819602fc37981d103ae5292a7ec445013153ee2e68664a9f319947df54f785460a647d954f58cc23f6aa79c233274553c63308f9ca7db0aac7d74f79a97e4e4c7bc4225819a032c06280bf1fa61084018838109b24fb41125393819603149c95399819603149cc54ef819a032c06280bf084200c41c08391044a3d3c2e694ed87c60f52a75c5cd043d53a61af82dca9cf033406594e58bd61992a71c25f05a95386a658f0ca8f73ecc1808f46a7ab1bcc158947aa793004c05993c90e411e8e41b87a29ef71bcc7bd8f9f00ee4f52a6fc0ff29b9536ea6d8f74a97b077ca5e54dd80aa06cc0a254db863e3ebaa6cc36d062d535e2108fb68fcf21d43f354d583be0a42a69c2ad1f11534602a81a50289533e3ea87f4a99b0dac16e54cb80e61bcc13d8258a9930acc330533f83224cfaa1bd4370165531e025827f298b077c10153cb863e02cc9e58166a9873e7c18f8fb2a9831bcc1aa54bf80ee3d92a5ec6f300ee09e412d54bb8e821d32a5cc31f048d52de298849b0a8e14a2a5ac0571ef952ce3308fbea943032ca5054b180de091a64ac69f192952a61618368a9470ab412e4f658de63d923e4c88d0f91528605c82dc9a5b038c696547d81ce0b72a2ec7d50ea54e7e3d18751906e1d429bdc0e3050a0b5298dc2af05b93ec603980e3050a50fa7b9d3c51ec53dbe43d87da9ecb079415a825c9e5f0f8c7b44f2b8ad21572792c7a3002620dc3954e639eae1c347ac4d2d850a0b62647c2af0439283e365896b8df621e4446888a8f3321a43cc47139a5a1c4c4b58a0f1b12528c37f8c8f1e4a06ac0d192f127c23c8c0168f0b06023cbc7938377043a0ad47958f651e51323e4b587130692283c6c494a317d6398c0d581a325e24f840168c8f1ede0ddc779814b29513dbe7b78ee300be37427b7c6ff02960c0476d8eef1dd6087415a8eed1ecb0a4413194a09cc725ac3898c8f1cc63d9409f81a51e7d3d96389896b191e283c0a48e63027e3cfa760c0b3273e018a696c6f31a5a01d4080818b02f1398e1a48e6c941f0d245074d2d92d61c4c6c494a317d6051c79f8c8f1dca053c7b28f6f06ee3d8c11c8f730dba0c4a647c34915d9051e02a80ff028d25ae7608c8f1e7e34b47b881b30de625ac0a44d2d8de634dc731931a991f06ac760931b0e26323c08092f1019603340d78f570e1a34963308f58991f3b040d586830d26323c2648d25062652a2692c6f31a6e4c6c2868d2d0aba51f2647c6f31a4a06ac7608f23191e1bcc08e8a7a9efb0abc9c94ec18de629ec09f8d2c905708cc7ad471397d61c4c7608f671f820c341bb86f3191e1bfc7d9882b03464f847bf829503ee305a760c6f317d60d549bd81ad06ba0aec15893a91d823e3c7d882271ef94dee1b68f649cc7154c6964c958d5e1b2a389d37b0dd21bcc174871303e2398c1aa8ed128ba3252731c7131cc63f04760cf65034e4f149dd93e1005a00649ec82029cc70db43898beb1ece20ac1bb8fb2905701d437f86f30582068c0bd93e1005a006410182911dea097411682b51f211f1e44d8733911a20aa389cec10d760ba45f586e90e6652cc35283250f8e1f2c3e8889910fa1f843d987c311420bcc18381fb042a398ca5887129cc71ba49bb86830d221bfca5b94b51d0a154c73154b79cfe154c72e54b58c2a1712a59cec10dd252cc9bb94b5113552ce66e855319a51cce35d8beb0dd21a7c39994b30d9621e4a5ac88d0f92523aa59c6830d221bfc2fd860b0b8a33ba399c69f05d21cca760c2e917d61ba4a598ec10d3e1ad43998cfca9670ba467e86a517d61ba437983250f8e22643d994b31f823d940d6835d05760ac467e8f8f1f62089c17954b38d061a4437f869319fa2bb417982f503e207ec088811d1d5e38f42e286dd09914dee379835f06aa3afc37482e9064a1f2c43e87c30f8e22643d98ed117d64dec9a3822705e633e2a58cec11d1a154c73554af8d6a1b2c183822f06c521ee43e887aa95b1d7405954ab9ece06ac7a554a99e9206ac7b24821904220fc44f4811911a2042a53c6a505ca0bd2a52c25d1f4536261af8d8906824c6aa51c6f31b12343aa50c6f3182e0d246434d89867a0d246c4537ba91e0d8c9bd87c6a93f09343cf88750f265276a0e949b8b9a196aa4cc6b90a9a1c4aa4bc2e505e5525603a86f304b6096401680cb25e1524e0e8825aa74b068c9f041ab83564e92a48c0750de600dc01c8f191e6204040c78178a91f0ba41a48324a73b03849ce548d857e522e2378660912f226444b93828ec71d8c443873ea90f521c5bd54899ec218ac7b55487a7e24ea47c7822d1de54c469888ee48aaf058c2ab8f70a90b11d4330548388de0342a40c389002551fea3a835ca8fb154c7ab547b835a0d72a3cc2bf0cc151963529464a8ef02f43305475819a1982a36c4550cc15196172945c8f3722143cd5451a8da514478a471f853e02cc3aa871f0f5251929f2c077056e1bcc12c825f27c9)) (q (ReplayFast.packedGroup 6 0x18ac7e94137826e0874a8082ff297e069c3838fa31fb653d47a584d91fa618ac2918e4aa8273e8c1528fda826f0874415950103460bfca5f9401032a04dc0d894131f463f6c15280b30eae221c3fd94f5282a3f4aa7ac1a305fe52fca00882b032a0874a808fdb1f460a9405980cd0196031405f94f188423cbc1c88fd09cc7500437994f11a7605b407a8e62a9e3536c18f8f451f561c3426c855aa9df20aca8082ff0346033406580c5017e4e642108f2f07223da2a76c4c50a2d539e211841c9f7b0fa40a580629a87108c23e42258296050210ec1a305fe52fca00882b032a54047bc80b30eb6218c41a8d43273208747d78fbd1f4d0876a808d432732068c17f94bf280220ac0ca8f7901661d5c443879d063e0874123825f0449087617f80cb018a074410e4225844a538605c94d781960b62a59c0b30eb221d43f783e307060f54a02c5cd04454fb600d821e9a631bcc69d8d310a4613647a8539985fe52fc0d193938e2652247ba44158c5610527dec195034a06a47a28fab09b21c34291855a9ef30a8c9f64d43819a02fc21080311a853cbe3ac88750fde0e0401883e329d60f526a1c2ff0196031410e482baa02119c23281a91ffd1e562108fa68e0f06a40d38fd68d073cac241438d8e822022112c225071a069c7d9438d844a0334065838d08ce52ca209c1db03b2190c97f438f85460c7c007801102da1034126438d83460bfca5f9401044a3e7c151819501661d6443a87ef019a02fc1c68fbd07de0e3c1ea83810712535a1c7c0cd019617342e794f8871b068c1128f6305fe52fc7cf831f29ce3efc37981a503523d1c7dd830389b21c346984225819a032c330822484cb08e41f7942e844b068c17f94bf2802065437493f11e9e089413282ff297e4fc47a7838d08ce06a417f93f1297e3d3c132838d034650040ca80b30eaa22143d4838f0e1a3eac9c983031f090e3e0d182ff297e50049f88f4f032a02cc3ad88630fa60694132834d071e3d1418f8f3e871f068c17f94bf28024fc47a7819501661d6c43187d304ca0d343aa88850f521cf41c686ff071e3de49c9803b04660a3c163806128a2052c9ce8f28871f068c17f94bf2802065418f871304824e4c4159404871b068c17f94bf280206547d781a91ffe11940598755110a1ea49cc830384660984163426585fe52fc9f88f4f034650040ca80cd017e09941818f7529b606940d48f591ffe03d423280b30eae1d6444388750ef61fbc0b685231fda10841c0839109b20f4c1f18fe48607068c17f93f1297e3d3c1329401032a033405f8d89071a188c315862908ce02cc3ac88750fde0e3c18195091ed606942108f3f07020e4426c8f2f07a50e3e233870d0c9e06a406680bf1fd610841c083910f290c0e18f86f31a76068c17f94bf2802065437480b30eae1d6444388750ef61fbc1c781a5060603d40b3853705fa126c698430385fe53bc7a842fd86060bf497f438f819a02fc34186910dfe1bcc3508ed31a864e4c20e8421076a17221c6c6f3034a06a47a28fab0e1a136419e8d3084cb52fca0081950dd208960d48f671da23f6c7d18fd7034a11947a580b301ea1d5c443877b0f3a1fec112862b0a4610541c6816908263a3c008816d071e150c38382490642099497f4225832a1194059875910ea1fbc112543f88ce117c7f654139fae06cc7a553ef8eaa02ca9d6d3b51fa53d3ea7b829d1f4535d6a008f611a4b075c39547eb8fd60aa41558f908fd73e741538fda8f2b53b47f143619f463e9c38685231d110c162ef94ec85ff06940d482ff0346065406580bf0de63cfc7a18f5700da0c1423283611e8a09740ef8f41045254047ac82a90bbe1cac06d80d529c23d1a395d3ad04310d8617f80cd0196349417f8f43054206a47ab846503463cfc06583611ea2148c3158e8f0e1a4fbc7a54361860a068c79f806d032a033405f841d0842108c017801d07020e442ef8f4f007a0f8c1ea87eb0fda1fbc442888710ea1f8c3908759075a004c05984a701e203547918f0d032204b2182c0cb017e1bcc0e881d704ba3d1217fd4f1060253c41b082ff045a3f047d9837706090bfe1b094f1026e032c0d4950d05fe3f0439587952a023f6a3cac1a31ece01b4a528137032a032c1548469282651ec2ef82190f2a20dc3ae87f30166543c06a8fd31e32148ca658d750c563e8aa09c2a901b602cc3aa88850f520b32395c1a31ece01b40ca80b9019602fc37981b706ee51ec06d829b2a023f6c23493a304be09647d1941304c23c64a1f8f7e86c3032c9f742ff8346032ca8581a905fe4fbc7b342ffaa160d7ca7880cb05fe08b49f783058172032c16e8fb285ff032ca85950d06be53c406694c129ea52940368195019a032c17f8fd501ba116c059875910ea1e4c395821885ff0c1417f94a501ea53f410c8795106e1fcca878fd308c2148c1b0550f819a02fc210838109b211941ed54fd819a032c395c5cd0cca177c7ed43619da201b40ca86e90eba1cac3c080b302d2036c0be94fd06c2004c3ec838d071e21b6446886d0cfd53d615494f4aa1b4fbc7eb550b860253c23a8c7510f2954260d48f70aa0f161424854f18346033406580bf0de63d749f781a91f223e6ca7894f30a463e54210803109b209747c4831f068234c2a79c6f3067a0d0469d54f181960334a7994f09af3) (q (ReplayFast.packedGroup 6 0x20dc43286588817102c0b285231fda029437986571a6225d4a89497781b653aa4bacfa70de60c7c386897712ea54be07480d09a63059429186571f4e029437995130f3f032418f81491a611e5605e82dc8caf05942918fed08ca066c036879f01b603547db94cb1e35102e0b285231fda14742908465033601b47f380dd0816195c7d387951fa60aec158952d9f2a3edca95c22d0e3d195e232806d03363f9c06e829701661d7441b886501823fb476986e90de60adc7b282ad1fa63e547db870d045a195c6a8865927420c742ee85d70c7a4bfa205c5231fce03740b28fed08ca066c03680a50de61e7c7d3840b2a25527e3868d508f3f1bcc03b8f6504ba3e540e881df05523e04114944d0e551e56291840b9fda0c7c181c70d0de635420b2c06d02ca0c0c205807908e654442108fab07223f8c01e83e30f2a3fd49da8f1f01aa545414b82b3057a3eec7cd826303ae08b412380650e821e7a3cac06d01ba1164330829705660af415f8fbb1f363f5c1168199026d102e181816500da3fac3ca846f2a560a5c15982bd057e0ae47dd8f9b1fae3eac06d81d7045a0664a96840b293d54b6237951aaa57522c3ca552981b6117c132479586063fac0368ff501ba115c3ca80cf052e0acc15e82bf05723eec7cd8fd71f5608b40eb81992a351e563ca8660aa4f115c1c4952587d20f523cac3031fd63fd43ca8fb51fad3f2e1b58fca9f6b02949de479586060fa41c480c308ae03740368199043a3eac15180b30eb221d43f783d50aab173432e421d8de63d9412e8f9b03be0a9c10e8f8486070c0c23c879505720af41598297019e0304291819b02ca01b42aa841d276a10dc21083812a463c5c32d85cd0e4f11943938fb49e2f036c06a8f169f6b1fbc3c983d507c63e4c7da81d7045a0862a91c19b00da53d47cf8f891f4a035401b8465045a54922aac2b9057a0acc14b80cf1f4e3edc7ca80db045a1552a8ec0db08ca174c132455583ae1bcc32d85cd0e5615546a843038f2a0afc14b80cf0182148c1818fd31faa1074210842307024f32181c795057a0acc14b80cf0182148c0cd806d0606547420e842108460e041c8949b2a4554961f18137826e02caa91c19b00da4f347cb8fb91fba08b406d84652a430f8ca17551f845a1caaa8ecfe71f6e3e5406e845b03ae08b4a8dd49b0e550c0e3ca80c706051e5633087950a46029437984732a270d747e954eba78a3eda3cad48b0f294e66379807704ba008ca894795aa2a1e5415194eb0a46066c0b2806d282a3f9c07a80dd08b602cc3aa87570eb222144438875100a1dec3ce87ef02ce19847f3845b01ba030c06480bd07d252049cc82468f2b148c0cd806d0f2a0c0c03c8473004a1082a75d48b29d5544e37f86f300ee096412e80d103be544aa75c05502ca0c0c151951529d61982a8cc45b01ba0fa4241854707b153ae03685231fce03740cd845b01661d6443a87ef0eae221c3ce877b0eaa22144028055014a030c05e83e92902091c9cc816701da0512a40c1d10022075c1ea94eb1f294e660be86ff04be4e6404b809d009a112a9cccfe708b61bfc379844f1e360204690854908f90c0e0cd83028f2b3f9c22d82fe82cb058c0b2879527320afca408fd6a7330294379948106ba3f5a3cac16102c601b43ca939908f2546414b82b3057e0ae49d68fa308ca3ecc06a803704c650dc0415517804a03429ccc79500da1bfca8b807908e61074210842307020e44229807b2a320a5c15f939927595466a8a95178f2a148c05286f31fa6543615f835c8f2b148c379831f2a1a008c00f8025018e032412e8794a90301b4379831f1f5601dc7b282b92a2209747cd8feb03a2077c1538f8500765204a458ff4a903037422b80b30eae221c3909480aa2b11cc330551381ca0a52a88c6f32a1f01dc15c825d006211cc210550d863e148c0b0816300da0294232830308f203a423795091f4e53d403c841d01aa00dc0688423010a0a5ca1b430388ca148c03680a50dfe0bfc03c8473083a1084211803107020e44229830301c24f3406882b91f510bfe3798fa71fce01dc7b282b901ba0bfaa85c2970cc1542623794fd857219829e6c06d273303741f493cc86071bcc14b829d01a209740718f9e85ff09741f48f9503be0a9c7c0821d816608a401d81378eb21d0403240a5819603340d1813701aa03740528f0f1eda4ed43309398814b06a40d381a5026e037406a82ff297e1bcca8080a51e1a087418f8d371a5234eca7c862b0e1a34c41818f56a9f33ffc26c8f58843b3f5c7a58fdb1faa3c6426c93b5043a392a786cfa31e8a3eac7d784d90e1a3942052d501035206940d3813701ba035406d82ff297e53d478693ad063e0c0c6988523014a3eea181d37b060653be78f93b51fe90c0e3798302a6f73c849da8ff89a633fb47f5870d1a61029617f94bf026e035406e81a929ea069c9d6831f034a3c3407a9501014a068ca0080cb0712148c7ff8f1f0c5653bc7c28fb1036e4dea9d6cfd71faa3c6429193ac9e1b505478693b51ea553d67d58f151f52148c9da8fa6a9df00ec0ea8f2504991d7e3af80b2882714dc18f86e90de618ac2918525071e3534125824d08223b5c3848412a82b3d5c2918f50a82721d4392482b9ef2504a09bc1a305fe52fca0081952a0220ac09b8f751ec253bc15280b2843b) (ReplayFast.packedGroup 6 0x36c06a8fbb1e3e4f147eb84071f5618ac18f86f31a95104e2fc840b8bbe3512203c2ad299509be0b282fd1ffe3fac231826f1fae0c147d5862b080e4fc47cd440782ca0bf47ff806d02ba1bcc2038fbb045a2fb438f85571735101e05286f305623f2c1ac4305814a1bcc9f3426f82ca0bf47ff846300da066415580b30eae221c3bd879d0ff609bca5f8fab0c560c7c209824d001a059a137c16505fa3ffc231806d03320aac0598757110e1e747cd826f1f5618ac18f81d7049909be17e8f9b02ca3ffc231806d03320aac059851f0a4a0c147dd822d04dd0bee36092fe84df01dc1558ed70dd21bcc9d0825f04b607440ef872b1f0a17742eb82fb04de4bfa182c0770eae221c3908755110a1d2417e806d0de60ab4a65825904ba3c7c12f81d1060700dc9e98083080e057e0af801285fb059417e840b060a0c0c39380d501ba4fc49d647278816059417e8305060625d4152807908ca066c03680b30eaa1d6444288750e9220143f78f7d27e23ecc1a68fd50e4e4eb232bc2630cad3df60b2846500da066c20582fd060a0c0c4ba82a501661d6443a87ef0eaa221440280a5055e25dc1a68d4296d70fa403c8b6a9a873f549f48fc8890302cc3aa8885100a1d6443a87ef069b01e41f4848308fe151c21183d30702107a181c19b00da0c7c1a682af29d60d341578302869b0d3406a80dd26f61c343798b9f00b629fa1a6c2a3047e0d34181c30309012daea9283d90702151c6a1841e8903119415180b30eb221d43f78755110a20143a486f31f7e2dac2408d5096d701e49bd8ff90e4f098c2358657a9ce4f4a1a6c46501661d6c43187d30cae1c341a6835f00ae1bfc16e80e31efa0a4c16b4657814a25dc23280b30eb6218c3e9875910ea1fbc3aa8885100a015c7fc8481069a0d7ca0280b30eb221d43f780792a4a0e043ca8420860b102c17e816516d6195c18280db01aa03749d682b129d10c160b282fd08162dac32b897500f2033c210839107020a5c232819b00da02cc3ac88750fde0c1415887270bbe4ea2182c16512ea3e441828fd08caf01e4067842107220e0414b86890d2217e4232819b00da1bcc18f86570166035406e937b0e1a35242ef94488caf1bcca4f875910ea1fbc34486910bf211947ce8fe50cae0f8c2a983d296d70bf45b5943501b6035406e93ad278a53a2a1ac40b02ca2dac17e8079014a53d4a1a846b08420094a9754f588ca01b40cd8975054a02cc3ac88750fde1d54442880529ea177ca8c54f59f224ea69d48f8e92ef01e44bb5435814a1bcc1ae8fd496d7059417e840b033601b4379831f293e2daa9e6c3911fb7038c2294b6b96d6035406e937a96d73e740eb82a30d121a442fc807908ca02cc3aa87570eb2221444388750e7a20143ce87ef048e2dac7df8f2f04c60e44790843f083d2dae03c8465014a195c2408ff912ef11ac0759517084112061f484808caf1bcc6a48215173d120603c85530a920f4c23e83810846107a205c0a50de6102c24094bf27c63e8a240c165081625d417e807908ca066c03686570902033c14b82b7055a10847c88fb30722177c06d822d2a423f42240c65702ca102c4ba82fd014a1bcc69884810fd60a7c15483591f160dac7c7448180f21bcc12e8031083e108c210846b03be096412f86890d2217e4232819b00da02cc3aa88850e9220149e98977087e02545b58549286a12042ef8f9692eb08347ed465788163e8c7da81651f5e3e24154840b1f460bf403c80cf05621074210842307020e449e6952288170bf403c8465033601b437f840b019e0a5c20e8421084600c400e83810722195ca5f82af1f4a3e7c9e6803d07c6036ca7a80b300f61d5414888850e921f8c04383af28a216a4103465785fa01e420580cf084200c414b86f312ea0ab412d865729d7036c06e94e99e2e4ed47dc465784be059417e807908420e4420e8465033601b437980b30eaa221439e8f2f0e1a2dac9da8d5100da02cc3aa88850e9201e420e842302c2022478985df0cad2dae37f86f308a60254a758b6a9e5f3e747df8fe5045a00f41f1806492eb0bf403c840b019e10841c0841d08460a5c0b28faf279a25d406a94f488170bf403c816508ca066c0368d310816015ca5f8f79016653a420c846b1f4a3cbc21054e98a42148c2ead4bf1f5e1c3437985d51aa11d76a5f8f7929d20d322ead4bf1f520fa4232806d03363de4059875d106e21943aa8885100a3ebc3868ecf0dd20c7432c85d50bb619fc438886910b23afc23f863b0c6534c603c80a50de6034c06d80d501ba53d412e802301a211ac7dc94cb1e39102e0b2833b0fd60bf403c8465033601b437980b30eaa22143a4840b0e1a25d412c825d0062077c210841f08d634c4a75c1611aa14f4e01b80869a63108c12f80b30eaa22143a4808912ee02545b549779e3a3c4c78883e90bbe08a4a1749758e1a0594232806d03360cec3f580b30eba20dc4328f890bbe1962205c07900da02943798faf04b2097412f803103be107c7c3842327a600ec0438f2085fb148c0b28465033601b47f6840b05fa3f4c15d82b112ee54b217ec52312ea3e9c20580c702ca3fb4769851d0a42029437486f3063e1c346a686230c520bf40a4941492eb0594232806d0336102c14b8523055a3edc06d80c11eca3fb415b8fd30e1a513432bc0b30eba)))) (q (q (ReplayFast.packedGroup 6 0x57c15283e908e21154036815d0d221a2437985f91d8e18ac34180b302c6352a763c0a51f6e3e54a26822d284135360ec816508e235347e993e91f8935366a681d902ca11d44ba815f0de63b1a6a6c45500da07640b2847512ea057c152816301661a0e3aa8885100a1a0a0afc1d902be52fc9f88fa282bf059423a846d02be0fa40ec897508e2115406780c302ba1a4434486f30bf22e7c12c825f1a8a058c5f68d478de6351a6a2cd1b00da3e147db8f951a3b08b49d04d1b853e0aa47c54b9f9f3e3e2411685df2861057e0ec815f297e35120afc1d902ca11d44ba847108da1a4434485f902be346c5cf8d1d080e35169e28fa29a3b07649e28f18973f1bfc03d8429089e2e7a68dc6f31a892e7e3798d1d1a42193c68d415f83b2059422a80cf00da0294379816302c22e7c403815f080e3e8c1ac836b1f41057e0ec816508ea25d423884551e2a057c7894b9f83b2059423a897508e211547d38f9502bf0aa40af4807806e10a4042874b110e201c76b41d982ca076406a80dd1fc201cc06d8fdd1fb60c7c06980a50d221a243798ecd0ac63fa4a648d4d26f617e49da841d1f2e10fc2bd85df173e34527f4c057055e0342766c16508e23b327f0d30b1e393536a64930b1fce3fe43158d4c9fbb4c2c7dc4fdba6163f4678e84071f513b4e7d784071e413b360ec80dd01aa036c0b286f308da3cac7f38fb91e3a101c7d48ecb863e3b1e3158d4a9a9b1a4434486f308263e5a4b6c07908e210841c88381005e00940528563063e1bcca64896d0af2345c5cfc3ed07c63f824b6c06d014a3e5c7dc8fdd03ae08b401e83e300ca1cf4442871d002603d40a18f5283b3059405293d103b121561fa847c8e1301e42108391004a107437f82af12ee3f6c06841d982ca02940ec84550acd0bfe157866083b3059405281d90acd092e1f683e91fd215e47f341d985fe0a8c036819901661d5c443877b0f3a1fec42a81d91da62e7c02b875910ea1fbc3aa8885100a0c7c0b28545019e11b47f383e9290209345f683d508fe0e2c98141db817a033c16c41d9863e0a8c0cc806d0dd21bcc292851f071e18ac208824d12da092c6a684230c8600340ea81db03b2097c384816702fa020497f8ec71d96012c04f4b9f90aa193417f82a300da06640598757110e1fec3ce877b063e1a4434486f30bf22e7c6a2d44d1a8d2e7e32686890d2217e418f82a3033201b437486f30a4a147c1c7862b082209346a2824b0c86075c0ed81d90bb63b3497f485582ca21545cf8fed1f9711d47bec2bd0cc12e7e0b280a51efa3f2a42acffb05fe0a8c036819901661d6443a87930eae221c3ce831f02ca151437486f31fa23e547db81d7045a0934123941d0c7a164c31785e110aa223444d870f173d3fee0b28ffb055e3f2ca428fec9f97015c17f82a300da0664059875910ea1fbc3ab88870f3a1d544428805063e059405286f31f96549c76b85cd0846102421493ed12da092c2b3825f017a11d404d8f209ff705947e88fed1fc711d4a644fd185fe0a8c036819901661d5c443879d0eaa2214402831f02ca3f2c0528ed7081209342b381d708ea3e727e5c0a50ace3cae23684751ff13b5e1f48f2b08f90bfe0b28ed705fd3e1e22c930b1f513b5e05293d085ff059417f943f1dae0aac0cc816500da02cc3aa8885100a3e1c7c9d4bf1f263e6605285669f2711b47d4868387d21a0a7c3ced7055606640b28f1f02be01dc155806d033202cc3ac88750f2602943798f851f2a51347db822d04320744180825d1ea2031c0a44f8580da02cc052838906063e2c7b28f7d819e159a7b2c0770eae221c3908755110a1cf403686f304ba006c01681d103be3ddc01d82330026019407883ed07c63c9c7cc93911f250c0e03b80b30eb221d43f780a50de6177ca938567019e11b412e8fb903a2547a0afc0770de60ab4a5e840704b2097412f81d100da02cc3ab88870e421d544428749060600ec7888f951e260e240af4f118bbe08a439543038eae221c3908755110a1d240368f8106063c420afc15f01053c7e155806d033202cc3ac88750fde3e9c7c480a50bbe549c9848fa89daf059417f943f1f5e01dc7b28f9d06761fac0cc806d01661d54442873d12d23efc698c22d014a34c41f683e91ff63fe42368d518af2158a698c077014a1bcc03280370076159c7908f87019e50924b4cfaf00ee3d947ce80a50de60ab412e8023005a0c0438fc1431eb1175e22f84591f4e54247f34305853a0a9c7c542ff814a09ba17ecfa72a120bfa137c4750acd05960b282fd04de0c142ab941f1fad155e2eb806d03320c7c2ab45d781aa0374a7745579ffe0a942eb84670aae1c7c7dd896917db1bcc6a8864f1a9525a6059875910ea1fbc3ab88870f3a50bc1ea8265046600441c18ffd1f0a091c7f181dd0b7e014c12f82068e3f175c7ff8467054a02cc3aa88850eb221d43f7855700ae201405282af12ee3fd438f8727a80a549238fc0790702177620f842308fd155e7ff80a50d221a243798f9b0bf2177c4b4830102923d5a182c16505fa3ffc137846700f201b47d58f651f360aa42ef85dd060a3f5c0cc85568bbb0bf47d5826f01b634c41568fba8aaf01e47b28f9b0bae155ca17822d1f75175e1f183e91fc610647fa455780f20294156821d12ee0fa47fa426f82ca0bf47ff8feb04de) (q (ReplayFast.packedGroup 6 0x1c2c443877b0ff605b49cd816a85ff02942ea82ff278a3e4e2b3942085ff0bfc0c180a5055e4ef217fc5d5030652fc0af806d014a3e4c17f882b01661d5c44387fb1f423e8c4ba84150e123f4a7d0c757110e1fec0c194bf014a159c2abc15f00da3ffc7d58557082a3faa7c9c5d503060abca5f805702be01b47c9882b01661d5c44387fb1f423e8c4ba84151fa601e4a784fa18baa060c15794bf00ae057c0ae80a50de6039c068896513ca1c34a6d4f938baa0bfe17f81828bab060c15780a50de60d742ea441587121052393ce8f1cf2153472545d5830602942ea8199032e3f847a545d5830652fc7d0882b02be01b405985d50eae221c3fd87271fae25d42388fd307123f12393c183297e3e84415806d01661d6443a87ef0eae221c3bd85d5055e015c0af8d13063e05b400787269a2752fc7d58755110a20147c945d587d23e840c1815f00da0294059875910ea1fbc2ea89751fc23d2c26c8e4b07b2193c72845d580da02cc23c854508ee0fa40af86f31a261d6c4318835080a11e40c1815f12d20f4426a85d49fc3015c7f08c8e9f4311d4a108fa0a7374e6c20754218332066c7eb4fa180da508405994251f420a8c7e04fa1830652fca128fa0a84311cca105425817a060c1579316a843060c15793c38aaa1c7e3ac88750fde1d5c443877b2a4e54940b28fd28307060c0ecc0a52785060e0c1815f03b2532438f541f8a864bfa38fc9751f221a44344871e83b307640c18fd51f22057c348868908de17e49f68974830702940c184550ace507c23284671ffd507e22a94c88307060c0ec8f9902be1a44344846d08ea3cac7cb871f8bf24fb20c1c1d902be0294379871f2992060c7cd8f971f3a1c340758d3b13c22794068831f29a5060e0cc806d0e3e53243f580b30fd6057c34886890bf2060c9f6c5df1d0d060e3ab88870f3a1dec0cc815f00da1ba43798fff1db225a418f81d71a6e34ec0b5816d048e34d438580f101fa03ec12f863d0bb24bfc79e8183273a3c8238fc1d90e3e1fac0cc806d01661d6c431883502be1a4434485f927da3e6c7ce94098e1a0f4474483cf1b794fb60af86f327da50162ef8d3506923a229f6c19900da02cc3ab88870ff61e743bd815f014a1ba43798fff1db23fe44b4846b0f3e0c7c1c78d37275b34ec0b5816d081e1894316870b2737150c07e80fb25fd1c7e06780c90332076403680a508e611bc7f38ff51f2e0a9c059875910ea1fbc2aa941b02923d4a0ecc1d90e3e11547cc471f8e3e3e440ec80a50ace057c036847508e225d47e985df0712549c7e28ffb8fda3e0644387fa8e3f11640ec80a50e3e159a78fc077055a034276bc07908391fd61f487f48e3f06640ec815f00da11d423887eb01661d543ab8885110e20143fd871f1f2a3e741c48ffb1dad1c7e1f4868908ea1a442fc8471019201b40cc80b30eae221c3bd815f014a1bcc78f831f02da34d407680f50bbe1c7a78fc06d033202cc3ac88750fde25a478f85df297a50bca9382291f014dee07380d0a61302cc3aa88850e7a0194001872a9ffb039c0e34fc5882a103c7d18429080e3c622adc70d1d250f46386855a83b3057c03686910d1211641f481d929921fac2fc83d11fae3e444ba819b0bbe02cc74487550eb2221443a88050fde120c2a687f487a30764a6487eb07d211640af806d02ba02940cc80b30eae1d643ad888710ea218c3bd87ef106a1fd407383d100f21084012802f01a20ab40a28e6287a31d6443a87ef0eae221c3fd86890d2217e422c815f00da0f44a928fc5289a177c2078ffb882a10a47c484071e253f160af83e90de625a4689c31f1a250f461c483d11fd63fb47a0c70d1d111fd61e983d907020e246a6944d1fd907661f4845902be01b4348868903b23f5c7c8819b0fea25d43f585f90bbe02cc74487550eb2221443a88050fde120c2a683d88feb033c22c815f00da11cc7e983890fea1554a9347f58fda1fbc44388750ff61d6420780b308520a8410ecf19080e3e8a0ecc3e908b211e403680a5033207643f5847701661fd47e2806d033202cc3ad8863106a1d5c443877b019e030c0af815d0de6398ca7c821d297a097426c8f4103a23c447a147f58eb221d43f78757110e1dec3aa8885100a066405e80c307d211640af806d014a0f4c1c0800f083e05a4211817d08fa15a40e341d98332033c06480c308b201b405286f30fea076405982a3054e3e6c7c484d904ba3d0c7f0c02d02893f1606481488feb11cc0cc80cf01860fa422c806d0de63f1405982a3054e0bf47c48389080e09641e98f1304be1fd4214945d27a53f163ab8759110e21d43bd87ef02ca0f4a0ecc473019e11643ab8759110e21d43bd87ef02ca1554a9241658332057c036800f071205b418f82fc82bf05940ec815f01b6037476393c51fb93e16a3c89749d9b02cca04814082bf0594052815f0acd3b1e9858fd49a874c2c6a14d4d80f210822edd39b01a1109e5f5864f17e1057e0ec816508ea25d423686910d12057c7ea84271f724fc47cb85f90bbe08b45f34427814a033c37981d902ca11b40af8fd506b20dac7e4415f83b2059423a897508e211542a2806d0dd21bcc1f4815f054a35349f88fd31da2147c3158d4b1d7e058c05987550eb2221443a88050fde11fca9384270bb651126a6c16508ea11b46a681d912ea) (ReplayFast.packedGroup 6 0x1a442fc80fb02be01b43798d371a7625940b6816b1a6a0034078817d0c9e091c79e8f2f04be098c0288f2101ca025a190c1650fd6060c17e85dd00da1bcc1908f911f4625d411680770bbe1c7a190c15f030605941c586890d2217e417e806d0fd602cc3ad8863106a17741908f9d1f12155c7cc94091f35155e067846b1eca0e247ca432182be03ec0c1816507161a2434885f905fa1fac05283210aae4e6405d86890d2217e40af868302be03ec0c1838b00da02cc3ab88870ff61d54442873d1e5e10647f6838912d1155e37994051f5d0c860af818302ca0e2c34486910bf20bf403687eb01661d5c44387fb0bba1bcc06180cf08da11ac2ab832104b1155e7d785570bbe0d821c5c6890d2217e47cb93ed1ff105960c1816505fb0664763942082cb059417e80fb29ee17740af806d0de602cc3ab88870ef61e741c58f91063e25940b6816b001a05f4123825f04c6098478994411eed0e2e3ac88750f2611bc116949c85fb17740c1815f0de63e5c3168fd482cb17740af806d0e1211bca84950b1f460664059838b0eae0f8c4438fa50ef61fec20c81650cc20bf405d8969881e108c24647098bba060c3798f971f523f541538077057209640cc832184be0c822eec18301f6057c7dc85dd0e1225869f88f8b1f7e1a4434486ff0de6177c2fc8e851a6a2f3c1148961047e18ac1208fb718ce4ed414849619f3e0adc7bd47098bba0cec0c180fb1f7219342378f848bbb03ec7d9819912c2060c0af8709297e1772384cfb90e1211b47cc496181f63ecc0cc81831f7254242eec5dd1f3d060e22c81828c5b08b4316479f845a4ea238fd3a10e56097ca49432180da057c11694f32745060e0af86910d120c840c193f1041a1c2e2fc86828307060c0528f9306421c2ca5f882b02be060c1f4806d01661d543ab8885110e20143fd871f12ea3e8c20a89df08fe539c7e9471f86421c2ca5f882b00da02cc3aa8885100a057c0c183e9014a1c7c312c31f0c491c7e7d78e9309061c342b485631f551c2e190818302be01b434886890fd617e4385896901651c2e34486910bf202943ac88750fde1fd42b3868329f20154052814929f11c2634486910bf23ecc7c58fbf1f76188638685df1d110c860c1947903063df40528f9303060fa407d806d014a0c84a7b80b30eaa1d6444288750e7a1fbc2ee8625063e3e44116930900ca019c2e680050cca0f4c063813f02923d2a2eec06d01f653dc0598757110e1dec11f815f014a1bcca61896102da03b407a870a864303ec19085dd060a0a6c7c845dd8642060c1f4806d01660e2ca8882b929f61c7a1c5c06d1f1208b4a4d9308864303ec7d98f9f2a220ae4384418382be060ca5f85dd27e20c840cc942112ea3e8c2388fd30c563a2a190c15f030652fc2ee93f110560fa403686e901661d543ac888510ea20143f786210c4a0c7c19089751da23a4c745848308fe18a4311864f0a7654941ec86b907164bfa312c15f0de634e2310cfa31f5e3a4c745870d0c9e3eaca9384711f4d177606780a50de611d43cf80cf014a1bcc1ae8473019e03ec036862508e6060ca5f80cf01f601b47d18f9f053a18820c1c15f0d221a240c185f90bba25a60cc89750d073a4c745864f1d0d177606780a50de60d7407d818312d2177411f806d01660fa40af8b9f1a36344c3418f9a9a371a2434885f90de63e2ca618fbf0bbe34d25cfc23f01f625a40af8b9f1a263e4418e8f9c9a2701b40598757110e1dec3aa88850e7a057c0ae822d261201942ef800112ea536c0b64b9f9f660c747df49698fd6346c10645dd81f6033c06186f302ba11e41f48183173e096412e825f006201b40598755110a1cf440289690bba11dc6a28d311f3917761f485dc973f1a2434885f9173e3eba4b4cf8b1ef63efc0e98f108307033c05286f308ea060c3cfc35d2841060e06780a50de60d740c1470b828a3d1a316c31f172d060e23980cf01860fa407d806d0de618b40c1825d03be1c247c88fb31efe0a6c116803b026d1c2607d806d060a1882316c473019e03ec0368625a9ee18869e180b28307033c07d806d1f3e3e8c7c4829d045a155498440fb814a060c07d845908aa0abc22f82ff12ee5324a1f42ff8e123f9a07dc2ff01f606649e28d4328410c76379831f0e1a34ea07dc183055e0294379835d01f503f60598f810ead03ee17f8183055e52fc0af806d014a03ec330882b01661d5c44387fb01fa3e840368183297e0abc17f80fb0cc220ac059805702be0294379831d063e34ec4b2870d01a203ac7fc40fb85fe060ca5f806d01f6175441580b30c423f542368fd68c431d5c44387fb05fe17540c194bf02be01b4689855708da11c479584151fcd175623a846f1fe903ee17f8183055e52fc0af806d014a175441580b30eae221c3fd80fb01fb3e8c7ea897512ee10547e940fb80da02cc3ab88870ff61e743bd854505fe060c157805702be029437486f3063a0c7c69b8d3b296605b40b5870d0e163f94007800d01fa03ec76c8ff90832091c3cf863d0c5a507c207431d8eb6218c41a8757110e1fec17f8183055e52fc0af806d014a1ba437989691f523b3c38683d112ee34ec747855909ae13547d3831d0c4e18841c4840f0a764bfa2eac06d0dd21bcc239846f1fce3f5476a8fa907120a8c18f80b31a6e34ec3ab86250c5a))) (q (ReplayFast.packedGroup 6 0x33c06180a502f600b412e81ab00b61c4c240847107161c260ce8f591ea2188e3158f4487173de402d87130c46135c1c585df06023d62311c0dd08aa03ec2eac7091f2912060d586f3019e030c052817b005a09747bc802f07d2037423c845500b6059423b841f084613542408f0d00de15ae059937f0ea915669f08f2089ab3e6c1808f5689033de406e84d509ae01bc24044d79f5e177c7c444d59ef203741e8806f0ba90f467c483011e890c6e06e8455017a033c02d87130dd23b247ba82ab0e3e52fca008f61291218a4311847102ca3dc4059870d0eaa1d643ad888510ea218c40287ef0fa620d41a6875d0ab20f4418d856b09ae135497f471f80b63dd415583e901ba115438986910d1217e47ae85df0e3e52242388f710bb63d0238fc05b297a101c7ad8f0f045250b22edc05b1eea3d742ef86890d2217e415580dd08f211540b284771ee21c3450285d581661d543ac888510ea20143f78b6a881b016c05286f3056617743c9840d1ece3f5403a817b00424dec02d94ab1ece1bcc03a80a502f60404798814b2922115423984751fa63f5c1c4871e881b0acc330840d0bba016c37985db1eda17540d587311ea5176e02d847508e6103437985db1ed63fac0d58f510e63136472883491a51176e2ed94bf00b611d40b284550192030c2ee8793056602943798731035605ec01680ed0202087c2e6952701f61fc415188631f563d14794876d12d3136411247318bb652fc02d847502ca11542ee879305663d84151815e8bb7016c239873100b611d40b2845501860acc05286f30bb605ec016825d12d20a8c1538f8892d317743c982b302bd176e02d847502ca11542ee879305663d74153815e881b17743c982b300b6029437985db1ece3f5403a817b00424dec02d94ab1ece1bcc03a80a502f60404798814b29221c4c22a847308ea3f4c2068fd692cb01d40bd802126f5176e15985dd0f26176c330479380b6029406a80dd1e3a4f847b645db80b611d40b2847308aa030c2ed82a300de177415980a50de602cc3ac88750ed61e4c7b685d5035605ec7a980ed0202258626c82251e751e7e0bd802d191d1e4e02d80a50de6057c7b58feb035605ec7a880ed020213641128f348e633dac7ca81ab0e130c047a845db8bba0acc02d80a50e12176ca5f8fa91ec2116403a873101ce3fa2398c05b1ec206ac7a286f300ea02940bd81011e52052c01c871308e611d417f8fab081b103438fc3e909b2018c1e9870ba79e1cf22eec46f2991099602d80a50de63d9c7d1807504c9176ea6487090566016c061847308ea176c17f8165054e1772384c0d501ba3f422eec07108aa0acc02d80b30eb221d43f7815f1eda17542aa81ab28363d4a2edc05b014a1bcc7ae82651f110bfe02d80a50de63dac7d38265a83205ea0b2c19d03423d5c0d58f7082bf155407dc0710e62549a02dc0a502be03ec06980db01ba016c0b28f171f7201cc4b082bf08de176a0b2d3c500b7016c052815f01f6036c06a80dd04ca0bfc0b28f1912ea4ed47e9862b17a2016c1328975014a057c07d80db01aa037417f8f19276a3f4c315805d1b6d0c767c889750d221a242fc85df1d090596379815f02ca016e0af80fb01b60374132805b1fba3ecc7df85dd1f75016e0af80fb01aa03741328ed31fb6087418e94bf1f561c3456a805b17a90c7607d80d504ca0c7476945dd8e1a2f5407d815f00ba36f218ec15f04ca1a44344870a85ff1a4434486f31f723f547fc8fd1063e0c7469b8d3b1fea18ac3278fe71a6a11c417f85f884cb177423794c901f6036c05286f302be037413281651f65194e9ed87ec8bbb03ec06e80d501b6057c3798fb91faa3f440b2c31f172e03ec0af86f300b629da07dc16501f61774312c4670419177607d816508aa51e207dc16502be1bcc2ee80fb08ca1894384831f1a6e34ec3298fce8e13059407d846712e903ee0b280fb057a51b207dc16508aa029407d84650307159c7eb40fb83064c2c38486f302be177418f80fb1f3608b45cb470988ca0592316c2631825060e2ee81831faa059422a8f7d0306117c2328fe712da3fd207dc16508aa3df407d8fb30c5a177232bd4f31af118b60b2818301f6117c2328fb712da3eea2eec1650bba119431284671f9d18960b2818308ce3fe22eec1650aae11947c38faa8aaf1154a7e42659f723e7c15c939882cb057c2ee816504ca08349f8879f0d221a245ea8bd10c9e17e45e74415819e0d72132c16502d70afc7da416584ca05ac0c182fd00da177407d8165297e3d3c0598757110e1fec3aa88850e92057c2ab8fd512ea10547e98079276a11ac32b8f188aaf1894132c165297e060c7d48fa302d60bf403685dd01f63d3c059875b10c620d43ab88870ef6015c0af815d014a4c2c0a48e6282d7060c17e806d0bba03ec0b294bf1e9e02cc3ab88870f3a1dec15e855702d63f5423786650b9a17ac1328fd882d70af40c1815f00da1bcc18f896502da05ac00680f102fa091c12f826304c2522c79d8f1d1f063df402780bd012d155e15e94bf1f5211bc33285cd0bd609947d6438ba8ce3e72190c07701661d5444287a90de61cac0e894f304b6097c163416583060bf403681650fd602cc3ac88750f261d5c443879d0ef61d54442873d0bba057c1c583210aae0c7c7c88975045a177ca0e45578d12) (q (ReplayFast.packedGroup 6 0x3d9c3798075014a05ec010802d0e26060c7c894bf1f4618ac9748974830701c402d815f29563d9c3798075014a05ec0808f3102964f040be831b106a52447d9944f0e7e221c3a58183033e3f5c76393e11e3210a404241838636057c7d9805b29563d9c3798075014a05ec0808f31029620d4a27873d110a1d5414d807101661154230818282bf0c6c02d80a502be0e2c02b94bf0eba15642068079014a1bcc2ad834d02f620d401780ed0202108420f845508d611c421185db016601bc035876c8bb71d543ac888510ea20143b585db1ea625847fa45db87d211fa1a6c05b014a3d8c79f94011eea036c23380b30eaa1d644428875100a1fbc1a68d4d07020e447b483e307a613642b38f708ab7016c05281ab1ec650047ba80db08ce02cc3aa8759110a21d440287ef069a35340178144869b016c7ba84671ec6036c23584711eda3dc41a6855a8ab311cc7be438b82be016c052838b081b4f440b2438b8636057c182830300f20294379840d035605ec0178421071611ac7a983011f2d1036182830300b63dd47b18f5d288e119c06d822d1aea10346a683911ed20f8c984872d09ab002410c440d80b63dd423394471eba1a2434885f908d611c42068f6d0bb62752181c05b014a11cca888d4d005e0e449788f691ec63d747b0803d07c6036c11680650e7a22143c7949c84970c0479f422584be0b220afc15f0636016c3898303297e12040d588350e1212043798075014a05ec08081ab1ef250fc11284d51f4e3d4479a806f0072052c0598755110a1cf403183e904961f4c2b144d5814a159c7bc807101661d54442873d00b61c4c0d586f300ea02940bd8101278205f423687d309aa201c3158558844b12043798075014a05ec08080ed035650fc02d87130e3e01c4059875910ea1dac31187310c5653e41128f3c8e633ca44b48faa8c47188c7ac471f9f4e3d4479a8feb00de052c26c8ecc86973edc7cf862b1f7d0c0e0af831b00b61fac181834b02ca25941c587d286970c6c0af87eb06061bcc03a80a502f600b40d5834b0ace057c3f5831b060601d40d588350de602940bd802d01da04041a5943f0e6202cc3ac88750ed61fd40af831b0fd60c0c0d58731106a50fc38f947b292a097c68e47318d121a442fc80711fda3d447f5944d09b2270a38fc30300ea06ac41a86f3014a05ec016834b287e1e4c1e8871f1f6e01bc0eb944d2a3d0d2e37980cf0e610c0e34486910bf250fc02d8f7509023dac7ae85df0606351c1a58eba8607177c038805b1ec608b406d83031ee21c345f4440d80ee016c37980cf04ba0744395821902ca1cb41f487d282bf057c7be815f081a06ac4b2831b106a198415c87930ba9259602d80a50ace059241ac0a527c23c5a3c9c38908be01c418286f300ea02940bd810101da06ac05987550eae1d64442888710ea1cf4390876b083a1e4c3facf431e4e518411247938de601d4052817b020203b40d581d7002600e41808f22883b1bcc03a80a502f604040d58f9f1e523d1420e8f88881b057c02d8f6b1efa0c6c02d8f63014a159c02d8f5d045a198415c8f6103ae117c038829d01b60594a8d42ff88122eaa0afc31b0de6033c06180a5081a05ec016825d0eba04040d5805b08ea059423780c902be087c2e685eb05fd1d76a7b8f4f1f3d0bfe17f8ff71f523f9c7dc806f2a5113563c98f291e8a3ea401c8fbc82bf1bcc06780c3014a0c6c206817b005a097408081ab00b611d40b2846f0f26115418283d100de02cc3aa88850e7a13540af8fb71f2a3d4420e8f3489ab1e4c7cb8f531e763ee420ec14b289d057e22a831b060a016c23a816508de1e4c067815e881b016c23a816508de1e4c22a80cf1ec63dac7b6829d02bd0c6e02d8713014a1bcc206831b1ece52ac4ba807502f6524401781011e62052c20e806f054a18ac7e9842108aa11ac23887931faa3f5c1f4819f1d81107618d8265055a3e8a18dc40d014a1bfc18d84d5297e0abc3ae8835090211e403c841d08424f347f4476da7c23c5226ac31b014a159c344840d0d2217e43f5831b00b602940b284d500f21084017838107224bc47b48f751ee2511c1f184670e1a0f5450287ef10ea1d6405980d50f264ed478744d58d12103434885f90636016c38980a509aa1fd40d5875d055a0f4438f862b289a3fac7a8870d0ed91c7e0d5871e8feb1a2434885f900b602947b68f751eba3dc424080eb0e1a177c03b82ad1406034226ac40d287e016c0b287eb06361c4c05280dd12ca06ac3ae82ad07a2135403780b30eb221d43f787f50e3e1364a01496581ba50fc02d8f751eba3dac2ef80fa8ebb1bcc4b2448180b64e4a18dc31b0eba033c064840d297e120441ac05b0e2602947b68f7512ee52223aec31b0eba1f4e06780c300b61c4c05286f308da3cac2388f6d1fce05ec315802d04ba3ea23aec689081a1a442fc831b019e016c052875d12ee3fe47b68f971fea177c0d5870d1ea61db626c8e668ebb016c0b2840d0fd6033c06180a50de61d740d5817b005a1cc612e87308ebb115406780c300b61c4c3798f751eba3daca448071297a101c12e8f5b1e1e074406a8f108e63016c38983d10e3e18ac2ea471f9eb20c047ce42ff87d2037422a80cf018603ec17f8f511e6a01bc01c814b1d810c6e206831b07160324240c6f3018602943cf438b8de6) (ReplayFast.packedGroup 6 0x188632287048bb7111424645d790d21e9a2eac0db289d156e22393128aaf0dec3828645040d15560d2946889af03840398099012e071c26b81c48a4b192414744d78e324bda240c5bf078910862c281c8883b06a42bd81c6882b06a42b3441381d21242206c6dd0a29102e2bd9322880f03a42464321a48a0c048de431da78a02ba165c54d18a9092e3ea87fe835722143bc40b380d6035c1368041010502be12580af00b63be477a807103464f040c5817d27c206ac02d8eef1dc651c476d8edf053a067401f82cb01061d2c4438757063a02cc77d846126163bfa165c05b04be098ca4a8eec8497092c02b80af00ea1bcc0d1879e858b1bcca51424b815e016c77a81ab0495099602d8ef2829307ec97e40af869a0934165831f058a02bca5f805b0dfe1bcc777814904ca0c845cb8d090586304c14783d183ba0c12190c05b1f964c42132c0af060a006c132414980b63be40a48f0284cb52fc13280e100e6016c77780570dfe1bcc15e830503ba3b9c1478261012e304c0db932526210c1615e93f684cb016c7778ef90dfe1bcc1488edb07a2098c9858c171826113c13242cb815e52fc1c542c5815e039c157818305b9091e0d280d08307016c1bb8ef282cb07741044143817202f42b340af869a093402d8ef900b63bac036819902ca0c140a180af26160b140b5846303060e3c123846326164ffc059875910ea1fbc16580e100b64c2c77d8463035207341c485df07aa15ec1f28efc8597016c77d86ff0de63b6c22784291a3e0cfc70841838286060a162d30b060a0664036835f02d6118c0c1838f048f01dc02d86f31dd64ffc05982cb0eaa097c442825b0f52077ca3782cc843b149428f92fe830705ac0a4c05b0de63b2c77640af82ca050c02d80af1dd605ac1c7814900b64c4477f870d17aa531ca37414982be031c0658149049505ae02d8f02815f050c0b580ae82bf01dc37f86f327ae09620a1c15f02860ae4a3a415f8dfe05940a1807705721bcc12c825d03be0a540708023060a0664036855701a211bc23a838f0de60ae403b825d03be016c775931127fe51bc2aa83208287540402d8ef902ca08741c5838f26160594182819900da016c775818326223bfc0eb846102be221c3ab80b300aa0c7c0cc806d0de6050c076816d0efe218c3d08247058a2e5a1e8c05b0de64c443168eda871f016c777438b80b63bb21b0c75b016508760b2821c863b115ca2f42658812303a10ec305033201b402d8eeb1df63bb477780df08ae0c7c0eb80b30eae221c3bd879d048e097c13182611db63b9c039804b273a038476f809701e205f40b3416580b63b940368165019a5324a1f82651fa63e444ba94a50712177c0d28f4b01ea0c743158fa3043a52f47bf804100261c8444387ed28361c1a18ec0cd29920c7429181a91fad09960b281a902ca0334a648264815f02bc7d5416582ca0d3602d8ee482cb0594126c05b1de905ee24d930282cb1bcc0bd8077055a097401194bd080e096412f816500da0664a1f805b1df2093413280eb069711b406842658d121a442fc805b1dd63c0c98886211dfd059602d8ee500b63bd403681650bba05ec03b82ad0de6096412f8407297a08fc2eb82648637004ca09874c84cb016c77c824d80b63bac77d8ee71db60a9c020842901b20766a1b808682cb07647b38fe302c907667f1942082f7016c77a94690baa05ec0ec939328d20c7c34486910bf21bcc1268f9d0c5636247c783771a1d093637983011eb2188c205424b80b63bac1808ee282f751a40bd41d9a8d207647b3824b1eb90766a34817b0566076498c8fc083b33f8c18f824d282a07641808f94849b1bcc32b8d2906ee29dc09f8f4883b3505429183011f35060e02d8eeb1dc60c0477a417b87a23e8a0b5c05b0d221a243798eeb1dea3be4781831f0c56104a0afc7fb0f3a1dec291805b0dd21bcc7758ef51d8a075c18f838f275a0932057cfaf0d221a242fc84d706c1029615982dc80b71bcc052815f27c6057c05286f302d601e402d817b005e1054210405b82be016c05286f3015e4f9c7b040af8306016c7b18f5d045a05ac13280af014602b40af87130d221a240ec820d0bf2511c5cc8b77283a4f6439693b507d23db20ecc15f057e54520b5c15f014a1bcc0ec807502f600b4a0b86f303b201d4052817b003200b40c1815f00b61c4c0b5834b27c24f64a43820328a10c0e431876482d705ac0af41d982be029437993e702be029437981d884cb057c1818265014a4fca181c34d02bd09961328079014a1bcc181817b005e1084067831a860709940c1815f00b61a443448f5d1ec608b414d8303041a17e423385df1aea24549f2426582be029437993e302be09941a6c34d27aa20d21a6c0db02be016c7b9426582be02943798265052e0d72132c26502be1894132845528f2057a132c15f06360adc132806f00e23e9a132c05b0e26060c0af826506360adc15f834b041a02cc3aa88850e7a1074315952b1f290c6e37980a506ba057a132c18302be0cec02d8f631ed63d74132845508c63e12132c22d00b63dac038815f014a1bcc9f281d9aa1a12020c1c1d902bf016c05286f30636057c7b394ab00ea06ac0bd8835005a00bc076810103063f4c210841f019e1154239846b08e2108c132825d10563f5c037819f0bb602ca0c1c05b02be))))) (q (q (q (ReplayFast.packedGroup 6 0x14c42b84f6d8c723c727b4c811108616bc33c84b48a5f154c2974327867e0c9a7b3c7190b153d96171834106113d8e3ce880d0c653d6e1dc85c89eb31f2c9ab94a69eaf0cec1994f538f161e827a8c8390add3d3e1ce84c69e971684019452b8a9214aa7a4c81711021b327a3c06d00e23c3c24c882d1e8b204c25b4f438d5e1b321acc2b706b13d0643c86cc9e7f1aa43104f3d8252132a79dc5a10b3e00ca78bc53d1e2d3c3e2998f0e9e6b3dbc1b24f31823e0622797c4e31e313cae406879c9e531bec33586cc9e4f25ac3644f2385ca0ca2790c1df04ad3c76038806f1e213c664b586cc9e2f01b403581869e2720b443d86cc9e2316443194f0f893214b226ac7f3284e4ecc26a94329e1b01c4231882a9e0701cc07080d09e0300641014eff809a026277eced71a9a0e442294efb809e082277ccefb032e3be277dcefb2326067c8fa4efb833a06640d091949df3066c0cc91c89def512c3f64ef587120fbc779c3d50e1601921a5c1a901d20d2a777c03d01b608e41fd80649ddb0f8c1f6927e9dd7177c8954ee7820e5342772c64908a13b8e2e786549dbf1a740f180330b3e082a76dc0d9008610b40434ed99d964e740c880490512072409a86ab26253b562c387049da703ac16c4ed188ca11649634ecf828e46f22d3c5a70d393b2e9ce819100920a2409a86ab1d813b2603981929d8f01bc15193ca9d8b1614244432186424a32247c48f1d830df4382448fa6260b7416f80cf012a123a4b0c28912c13a1641a882d0a4d0b5615880e706e20b52731c5690921362607582dc836301540d880d09af315fc0e64d75805a04aa6a2c03707ea10b40318d43a976021269ac7f5090534c69ba8362848f01541234d298196071268ec371056251f268dc1a70389344e073848c86a30d440684c8f836a323a687c38307a5342623a8a02991f0afc9924c67a772048a609c2e50645303e216808497d3125c4b44bcf8b7e2eae1e28b9f806208225ccc141266a1ca25cbc6dd0c3d0a2e145870496ef516c4444b6b80620f12502c82b0ebe1cf4a678065000a0f4a501c2bf0cc527562bc8490938712c4091497783c2080a4bac3030e5125b618c835292d31cbc3d94965a62607324b0c4470135223e99885b486df0dbc44749158b7e0f1a44cc0e9038d22561b6830c91271bec3ef8364872b0e541c9869c9123012c14584490135223e36d830e911b0afc1ad488b860e221e3df87b28f570a6413081d50f560922442c7a1104e15ba43ec29b044e21c606b804104da21c243ac6dd0c39135e024819109ad21cea1183d48e4701c4391487180d650420ecc06b03b121be375944490d701c4a9448698536547207dc45f01f5219e03794b890ab037442a486588c2506a431c6eb28850d5e375835690bf17ec99e4859809e4cea429c6f32681214622c9524909f01ac9e948478de25192422c6f1291d20fe02d9310907b1bac9bb46358dda18d2319c6ed0c6518c637686308c5f1bb4317452f8dde14ba295c6ef0a55149e37785268b671a842d945b58d4216d20b3c06d02cd021e0358086849301bc124416980da05a20b6c06d02d9020e0358082882301c4208440f80e2103a042c06b01090226035808885ef1a9417b42f58d4a0bd217cc6a505f112e635184b8897b1a8c25e44bb8d4612ea25bc6a3096d0bce35282f28d971a7c365470f8dd61c3a191c6f1064514b6377852c8a531bbc29448378dde4bca194c6f106510c9e3788326864b1bc419246cf8d3e1b3a25ac6a309691c4637587108b6f1a842db45af8d4216ba2d8c6a10b6120d643e886e903f21f440f47c390fa1f0a3b9c87d0ee520c643e88448f3f22343cf4787911a1e1a392c8750e4920ae44293ee8e3b221438e47f9910a217a3f0c8850ff11f7e3f087de8fa31f843e847bd8fc21ef23c6c7e10f191dde3f08776904f20fc41e4825907e20c240bc83f102d200e41f88028f1720fc3c5480d90d22162405c869109d200643488008fef21a43fb480790d2211a397c8990e5d1ffe44c88528fab1f5443347fb8faa209a3fac7d510151fa63ea87e88fdf20dc43247e5906e214224fc863093d1f4e43188248e43221c39047a7910e1f9237dc8950df51e8644986fa8f3f222c37d479d91221bea3c9c88f0df519fe439867e8f1f21c433f472f90d619fa24fc80d093d004e39780128e531ca400947258e4a004a390c72100251c7638e80128eff015c647477b8d4a525a3bcc6ef296d1db637594988ed701dc9a7476580ee4d42373c6a70dcd1d6e32293268eb31a9c990409f80e6027a04dc0730135171635485c4883701e420d441f80f2107a110c0570441087e02b821e8447015c111425d80ee097212ac07704a9095e03b825684b301dc12c425b80ee096a199c6f306651b7e35386de89931aac264409980e6026204bc073012d0276039809c828b01540a245c38d52170a2e5c6a90b95171e35485c68b931aa42e444cd8d561332263c6ab098d132e35584ca8dc31a9c37046e58d4e1b92371c6a70dc50ce63798338866b1bcc19a43318de60cc2086c075021905d603a817482e701d40b9417980ea05e2162c07705891d5e02b92d88eab016c77f474b80b63bf2398c05b1df51c7e02d8ef88e13016c77b470780b63baa374c05b1dcd195e02d8ee28c5b016c76f462580b63b6a311c05b1e01) (ReplayFast.packedGroup 6 0x1dd40c349678de61c124acc643085d252e31f894a87930ea41e484b90cf219f42da88f705e90f2640a8819100e1ef41e449578cf60bda4a9c5910b5d253e337867125e5252e1d286090b5d25160d38fa4928314e47c2493d8e06114c2c184c6927314c42a485269267192404a829092630d041b248e78d4a239a491d07107c6490a48fc0c100524fdc0a980c300f201dc32f891b13fe282c10a8913a46e4914315924e91ff246c307899491f71b0c47ac7170dc123763c9935705e501f603e8970919b151c38048c98a82046c99048b58d7e164c97f48ab84da441203ec07d142a1c5c0a980c1017e02d41ae82d906fd1c0609f91c28ae70304194c02927ed09ae7d3857080fb2ddc0a9893900fa0ca447f89df0d3e03040398077005201d429b816105d21bc48f390f1232209ac37d87d1064a0c049fb91e0868f205c25a4329838227b203ec93900fa1a7c378832911ea22ac298930510f21e7c31e88fa865315a434f86f100e601d40c98111065214c41a386fb0f3e1ef443c9305294e22d21a3c0c3016a01e403986370c86465446443298d3e23344a78913260909c643c92e080fb2ddc0a9893904e21a7c29e86f100fa1904444936302fa0ca44ec88dd0ef22722194c64105d20904380832902c2279203ec6b50a7a1a7c378807900e601a403b8075123e1e843cf882710f24c1436684e913920ba429e82410e02479c8d8910524da0d1c1a2807d1fc2115c2308572923f01e403986370c8618f446489f7135e0ee422842719272054c29e84f5237a205c253817d0de201cc0138017123e047c09984b70cde1b3486c827110f1247e27a853d0d3e1bc49708879123e1e7a489c8790f6a529a482c2f512071ef444186cc91ef201c3dc48f185c6046417a48ed85c60bd21abc69f06920d5a473d32f0ef5239643c87b50ef523862c885b082a7054c18948dd92a623ea464c63d1341054e0a9895700f20db405781c106ee1c5c353807300ea1a9438281930c6e044446488dd124624c449986f1294e14c499748dd802e00a47af86470411232631b82e30d4a005c014825f04060bd43de89df0dde1bec03c80770a62259c48981f721de279c28f82412419230e2048526917313dc457c499096d211e088819282a7030401493f716ee230c0a988dd016a02fc47088b5117222bc466816111922394423850d038d23964578017005201d48c69031042a08a411888d52316465c30a8208908f030c05f807511ca211c8f184d10ace4792423c3010452211a472c07520920c041b6904e91c3046449e8903129e0584470813f1295238603a903100be250246ec8ab11ba2384478813f26ca239a470c8f5018602fc28688e711e2157c47b805f027e151c82248c382a6238447288b5023e230a472c11b02322512470c8ab11c204744764153818200a49fb890511ca0ba447082f50f761cdc46e88ab004e005c095836d02a6017c4734905804e005c09580c100524fdc4dd88b9127a241417182f50f761cdc1b6815300be25620a9c153204a0c0480e49bb804e005c0958b77018200a49fb932505d201dc03a933d05ea1ecc99d9131027e0c044dd8161228144c689b831f22614cf603a894f1296058409f9130a6770ba43df945b064a05844dd93278d824d9a992c2e900ea22d446682f502c21ecc898914128b60c041925321892e139425b53118a761e4a984c4090c654bce25b91db85ea47663de8818a1df01cc03b807521de476413191da9ebf01cc03b837705192dde05f8027028917962f2869c86531bc403b807506523d7c5bb49e586922792974c29125b3030405a82dc9deb117c77a528d802e00a4104495382c2276248fc91f0c7a254a93fca0b0c7a24e2380c6f10e010c2635a8308a3eb4d8444e4ff98f7a3fe2184c30923931b3439c8882a37b220497051958922113a8c9c5490a513ffe44383089e8b3d143c94f739ee612d27fcc8830d953fde026809a84e31a943da879f04e20be27fac6eb0c7a193c9c647018c7a0904444945b064507ae0f581ed0d391bf638086fd05d63fb634e81ed066d3fae037829929593f9e0ee821e9fcb074c38e4fe388c60e242ef83da9fc303d47664fdd854e0684a194fdb8d6e1c427ecc0e71faf069c0684fd581ce3f4e0d480d084ab0ab413c81df04a9225e44b88769fa34bec3654fcf8b2216d27e5c5351f8b1a7c7e0c96b25c13efe871814f21993ef63e385289f771c547dcc30d0dc53ede07480e121c13ed601b842901093ece291840e9f5b098c7d64faf809e04c27d6c083273e52c27d5c19701ea059a7d4c38d08fd3e9e41387a09387011c4e14fa580ee0adc068476387f212c4031876302453e8e02985bf04113e860298032813f17243228647013d075614c81d504c209227cfc4670b9e0f521acc1ad065a0d623b2c32d0ec93e7629c856f107220ec408887b097a12dc1f0866f0d913e6e318833b047e0cc27ccc28905bf038c04d42d785be02ec16b47dba6ae1f6a7cbc34925c24bbc9b74f9599fe3e4e5c8860b19e13e462c785b09f17125c26f84b69f0b125c7c24f898ae23e1e413889e9f0b137c3b684b7102622727c1c7170e0904be09a8019025d3dfe2638f7b8d2e170a7bcc2b706b50f2617b867b0b690f061e0801d07913dde17187bd05e53dce40b87a09ee30b8c1a08363268e089c1794f6f8a92)) (q (ReplayFast.packedGroup 6 0x24ae81692309163076409ec8b1027a24aa918d38d2461225e44b8c94a78742841f2909e879b0a6c0e9826d03b2021c1e6874d28e608629e0c05705360a6483653bd9ff223b29d6c26304da416a9d4c025002a1aac35483c6a46348c44e5539f88861232816c8d30b0a40b29cdc04304c60762816d02d12224e6c85f83dd230242d29cdc57b11a5420e22c939b210601bc150882b0e92187c06480b7004a005432286470b7a026c20d9061202242bc1338429010d4e6e063802304ae191c30f5399804200543558130a72703240128d4d06394e3606480c50acd22be29988aea05b0f8c488902d11a5240e48194a6a3cf009400a83c70c8a0f0a8c2c5852575460626291e6a2f312348bac6450c3d40b6010801527220fa42c2857b2575234e46989e893ab21e43da88ec9223032405b902d07d20fbc1f68911230e460c4ea9188922340b446991791ebe0f8c1f4917512223e948a6491180ae45541148910a2f340b41f183ed07d245e42bf857b22fd45e6799862d230a46048bc91af8b0646bc961c4430e0946be06480b7091940b681691af21de262428a902aa35f15ec2bf9197a0560f948144a07892240a2003c7f1284e4cd4a1980070281234e2b490ef140e234a485c7b90f3208ea46dc3e12161234e87789b11216032405b84910a2a42f2468c5910c7216c2358c8db0d9a1ac436786ad11a617ec30488d08bc316742e245d9a32e41ea09cc61f0c3a16742e440f9818e02dc30f864705b103de14d93c7168e1c842f085d901ee03e4397813910ee1b2446d490ba35e4b0c2fd89b107da242c3678881104e15d2485c3ed07c64b0c48589b121de032405b80570046124492d92b926fe48b4114891c90e3015c92d829b0452031405b81c7039a05f40c8835f10e244b29bfc5bf1df54b0e87783e307de0fb49bf851525854dfe1f683ef121626c487780c9016e53b424892ce921726c406480b712160fbc486c491230517de3da82f88be717dc34585f2921726c41f183ed1ebe45d4486890b21de187a485c05722aa17ec87783b90b7e4534114891d12161b3c29d9348921b0fb41f18f5f22ea015c8aa90ef122a4534114890c9e67009400a86ab0d520f1c799537787da0fbc955537587c60fbc94d513187c64a5248ac025002a24527ced1052261243648e8f9d12193e962df8fa493471aa4382864513454d9e2dd8704a6c31abc3875351845222b2503c4ff09ce27324f9c649012a114a4d8d0ef07ca0f9c1ee8a110d9e21e440889f3136214e49a289ca93e727cc87783e508f6268c1ee83e9235e281c859534f86da0732503c3b90c3d27ce8778a1107ce0f943678881104e21e4421847b13460f741f490b7269e0ee44f985710df216bc2c88a06a69f0f9c1f283e9218e43bc28753478712103a9a0c879264b1ed4179520383f61dea8eac1fd0c8216da8d7d0ef0a2922960358071114a403421f909ca26f0f9c85250ef818a44dc87751a58022000c779519980aa0f9c82351379176235a4dec3e907ba409a483c53110dd22ee4de88bb07d2264a45dc907139604fc45d86dd00aa40ea77bc13f207504e609d81392791264677b8084920f241c4de9203130b0fa41f390c8920f015489b86570e2e1a9c06380b700ae00540118907130a46bc81a8239046e469c8cc82d9041226363238704930b24fc02a80150046241c10a89910d863f844c6820903f646941189032917701544c493251176480c4c2813f23a94cf608e84bca6770c048555325931226f490183e921894c1624b84b4a5e7134c8cc528992d20bca936c2270452424a8e1c8f705e526f64de830d238544ce1168151229127ee81c814d204126f64fd8057137a26247af925a937b44cc4c4d26d131226f42808984931313ac2778988a4db233c45d84e7118944ce4fd80c9016e44cc24890bca267470c4fd8f5f00aa473c899822d06ee4a1291dcd89251148c602a90c509a641128e1c9fb24064aa402a91c3241b134c4e55203819203142b249fb819203142b289faa3cf008400a81309f0b052c8df49fb91ae031405b80551f0a1b7436b81cd1ebe47444fd9132a3cb428c8e1814b22dd330629c8cc0a37b19842fb51b1868220f41b188a18fbe22828cbc227212d464600a80230c8a4636324820aa3171ed417a5137827e26124fdc057002a008c89b82091fc2462c86090770ba627ea8c5c05700be264410a925f04720ddc91d48d19fc223428b2c0c7016e0b728a0d165204208c48a8513780ae44dc8a09203046241928a0c057045608dc83b513780ae430492f8229246144ce456813f121d44c602b9071247208cc9005105845a08a490950f1818a43be05b81cca09308b44564fe180ae3eb62ce85f49f4b005401182089f0b4a947afc0c9016e1242660c49719824d749aa4cc1823a3e2a5a3c29b0e551cb6396821894cf4dd41b24a0b8d2e1a6c0f749f787060f7c1e949ed855208624f3c4c70261279606680bd0399199605e80bb0cc9277e21f89d98722106a3c0c1e927ed003618f82630f02059c000800d13b11e063c093f50f461d3c4338003010505b6291816c93b30a647d649c986da0cc24ddc3990d3926be081801b025526861df804f0b9120be406882e932b26544d08a2b023a2d1a4d0c119023e2ad24caca67163e046c6604971a29e134c899477580ae087c01480d0830f) (q (ReplayFast.packedGroup 6 0xb646c482872461048e0008039010e018413281230c423e947ce4621a73e4ea406480c7016e48c46c441cf886e1232091c90d26ed021e1f783e9000200e406480c7016e015c02a80230e7e512c091937526ee49348e292a70b0a03bc2458423086e111495091210712021c206825f04ae49c2091c73d0ece1cfc1f4800100ae015480890831a2646fc92380ef06024a3c31081230af64184952412380020fa402a91bf01de4ea49dc944b007203140128021002a3ce41e183c510e2129c2dd911b024604f40be81ce9e7303140108423087a10fc88d808502fa05fc0e7c1cf23e60dd479c462180020fa402a91bf01de015c923873f27721cf401c8025002a4a7403883891fca103490f926f122a16fc25383c5024605f43109191089d420e1f680c9016e015484195072381420e1f680c9016e541c7af857f01ee4aa2830c19f09b20502808c3e907c60fb494b92950b0a0f8c1f48f5f25293ce64b3817290e302dc012801501320f0c0be88709e6f031405b8015038a071c04c84490ac13cce36e94d89dbb11241e249bd86ee45924d3ced521e121c625381228c4302dc00a827f012d103603781d70e4104f601f817f0245016634b84ca8003032405b813d09220164000840d21360f7484f440d80020164206858391b642dc1ee90c0881b21c409e840c89af404c1ee9010827b01640008871027a160c79989a7018a015476e89bd204e40fc0cf84d90b0a3b5446d90b109ae188485b901101b2420c02090610b7a187a4dec58507060f7476e8465134e032406380c5137a3ba40cf84d909ae404c98c90911e6e533c1ed85cd0bbe198c8614f3780d60a6c06b875e9e670164000887121360f742c2909e940f0a6c5034ee980aa40fc1ee904091b70f9c46d49bd937a40a276ec5450192031402a80250042195c6a692f109b220fc4db49a78042005435581311db9188635386dd0e2a143485b8623134e0ea41d189bf0c42266a503c2a120fd160e02c800110e2015c838907307ba0f8483b907b0b061b7402b8ee90e0e1c1406480b722f1268e1368086921b16147af48d38b3a170a02cc3e907c604f40008871205a016207bc4d91189016606480b700aa541c8e5400190e2009400a80010786131409e80c9016e015402c83e9091a40b489e405990e2005401280010786131409e80551e6500064388021002a4e449d488710c5a268c02c800101ee0fbc8d7918281ef16148144001827a21c446989a300b203dc26c839d09ba17ec36e800108061fdc43f82178d9e2732000c87111a61b7409e89a300b203dc26c819f08ca4ea426e8057042e24345038445087e455479c8f3722c245ec03883890001281e2c290e0921b4ea4232842301ee067c36e82170b0a45348b042178c5a03e207bc62d275201548d7913c80b3268c09e805500b213647af913c80b3268c316813d08ca234c9d4887109ba015c02a8a0707de243436e8f5f227a455479c8f37033e465c870843f089245ec1c4918122c201c4000c29b045a036c1f7800128660164a1380f7042e0f6a8cbc62d27523d7c36e8423229a458407cc0f9230345941bcc3790e09453606a803700ae455400a8023045a0a6c1e681d9229a097c2df8206921b032405b890c940f032405b8a069347234c43883e907ce40bc8c083b90c5a108c9948587134546061f488d307ce40bc5cb88709fdf090496d48d3a75221c406480b711a64e7c7f78490a25b1ef417c4fef84ca26262c1870491a721c446984c51257408c1f4916a91a721c4469918122d5234e00a802107d204c481148a787da0f7c84d4871827a151402b805511a644b4689919710e2229c8219079060242ac49593990b1524ae06280b7269d229e42f8545099e26242c586db139a141446248719a26151402b80550046119449583e307de0fb41f492b924b63fcc8e78fef250a4dfc0cf84d901b608b49c9922d114e01640e98871168e162c1e586db01ed44b602a92cf00b63d7c1f183ed1fbe4f0c89691cca78740b409e53bf8d964e0417a5399818e031438c835aa72711940cf84d9114e000606d822d053620ac766873d00020182967c13d00aa4b3c8169042a59f4b3c09e538d8192031c0128d4d277e02ba967c4cf13953cce816901891a7032406380b72726234c8cb8f331dba40ac1ef90271b124e7c918c56109213cce46991972726031c1f183ed1e6645dc7af8d89273e15828cbd19707da0fa48bf48d3a726032405b88d31a2648c48508ef107be426c8968490a463344c9c980c9016e124468983e307da3f7c94b912da73e4c4a689d3c307da0fa4951485f9256217c68983e52181234e09e88d306f24592816c4d91395234e9cc854511a524ae1f6892a9a27217c863492b87d20fbc96748d3a7261c1406480c7018a02dc1bb81cd0b16344c32482da827b031c469902d12560fa41f6813d225a4c64951512d87c60fb4918805b12233f7c06480c7016e4e34246413d92562444469902d02793fc647b85b6827b0f8c1f68fdf24623fc409e4fdfa7523f7a7f8c3ed07c6016c382939f0afe4b0209ec3ed07de0f8c1f4805b00ae0154012801500464b3c92d8ff12572473c942870526fe036c11685bb245a0f1401d84230c921124896826d027a0f329e2c2a128394e7e06480b7273d4e3697b82d8a47748ec966523187d20fb42c085892599) (ReplayFast.packedGroup 6 0x195c2be400180aa00fc32b805d018a02dc02b8025002a000407b8ee1206a24341e690f1038e021c820835f06ee05f48cc90391f4a40cc382887d0b763b7480140f780aa195c06480b7004a00541f183e907de03dc07c848b010e474c1e283cd26cd03e606480b709220f8c07c80f700aa195c04384490bb503e606480b709220f8c07b83ef07d2015432b80c5016e015c04391ab23a643b47d290f1038e1b7407c919f06be05f443e91b68003161400040f780aa4ea47a64001807e000402a90412332021c07b8fa5206503de02a803f0002410402e8657010e4ea48cc86dd01f240e41f38057206a137411388ad123a243c35986c911021cdc0ac4001807e021c02a805d000200e41f483ef23a61b7402a805723564ea401280151f4a161c8cf822903a626f48db80db053603dc2dd83c50c2e108c22485cd21da08643a889a281ef015432b8704810f015477483e307d2472a01fc087007e0c6c1f183e9042e15ec07b9184842f021c18d80010296085a07bc0010636052c07b431b807e021c02e836706364e3428986ab0b0a15ec20683dd216a136420189b707ba032405b8025002a266c20d90af0852148c26b90510aeb063404c440d8af603240628025004242fc85884d9136e100c4cd841b2172148c215905309ae06340ba44038b0645d476a43678a2a0c6e36e890d0b05085e1b38514807f0174043840d0dba00fc26e8001121a3e9410b80390296100c18d84930d61100e0a580570af6231426c925d26a248ba10bc05d271a1034043890d0dba17ec01f839d09ba100c3fb887f0aea15ec85f84d9042d15d69d4890d1f4a419402b90770dba031405b8025002a0f3487881c70e0a03e41af817d0b76424443e83c50892404a2abc533093212d218dc4dd01de233c28b8575094e15dc18d9060881b00fc043805d0002235c0a58557081a225c438939f0a2a15ec81690be912f161c1e64871a71a4ea43824557804a00541e385571fc21b5c289455780ae155c43885d3121a41da438c9ad023a2542206c6d70a1a43bc26c840d137e155c306890e8aaf2434860440d819202dc02b83b91fc2122c4e090c10ba641da1b3c0f721dd04ee38792ef0d9900fe1f383e900ba00fc09d93a9016e009400a938d21e20f341b383c50e0a16ec323809b202d0d9e1b6938d2752015c3828449200e0c04807413b807e0f9c1f493a9010e01749c6858702760d9c80b8f37089207044d34367a7521b741b385bb0c3d0d9e9c687048277021c2c3805d07ce0fa49d48025002a0f141b3813b202d0d9e9c680b7002a3cdc04d81c10c8e269a09dc025002a0f1402e938d27524d9a01fc087000203bc02e803f0baa04ec9d48025002a4e342c3857b06ce0f149b383e707d242ec4c2842909b2266a1b3c57b01b201ec03583e708b20fa423c80c700ae008c211844f0c92095c1b3907b2176421c4c28389054210340cf93c686cf01ac06380571f4a4c642ab906f212a423c83f8a07033e0e241b34557a7824eb4458413ba752009400a8023271a43c41e683770e0a235c43883c5084619242ab8b9701b20f9c1f4805720f6425c09d906890e303641f383e900ae16ec2e0907b2176425c83484290275176e38283cd86f643c209dc22702760f322eac025019235322c4cfa70aed10f610185c886cf10349e34123a9621e8c7f5408782460fa41f68087000201741b389bd25090d9e02b925b02964122043c36702460fb41f18fdf0002052c02d80ef0afe162420c8087273e158446284d9087916261b3857f0b120004091814b07c60fb402d805724aa4b0448893931dd910f61f783e9000200e41f680c700ae4b54931912f259648ec03583890baa1cf47f28fa524650d9e06480b70922048c1f483ed019203141b384d90abe4b321b3c0010246052c462431b8a7a319c3b44123a41a031402e8123018e015c83c830106b642aa091c05720f20db499d405d80020174091831b02960534850431b8246015481d83ed2381048e000805d00aa048c81d83e9121a3e12091c00100ba031405b814b0636048c26c90a30af6073445d85148637426c1ee890d213d048e02e800102963bc4132890d213e44dc09190f10b0e1c148f385bb0a1a187a091c05700ba00040a59071121a427c1b3905f03a644dc4388025002a10f418d83c50b76048a21ec05d000207044778119128d0c6e02e80010296108c45280ef018a02dc0e3817d0246112421e900d213a0364042838906350d9e02e80010296176c806806b10e2015c83884dd018a02dc012801508b20f9c89b80d90b7e24541e28423112e43c40e2857b0a1a05f48518979139a02140cf86cf0e92220c41587df05360a9c1b34897802a009402e8001029644dc2df83c500464634091c05700ba00040a590711de2099409187048bb7015c02e8001029641c47788265018a02dc2ed487180ae0174000814b20e23bc413280c5016e00fc0238045201a426c82f85db91221c142c381cd02470dd4180909880bb017402a903b01ee0174091909f07ce344c851857b136243bc4f780552076015c8388301112e27c2091c0c9016e124402e85850afe428485184cf1189021e06480b70bb50176043805d1159021e1f783e900ae021c0919131248e4a9ca818fa5243d048e000808707c6099406480c7016e015c0918fc32486540c2ea921b24ea)))) (q (q (ReplayFast.packedGroup 6 0x4d4624c8f729e830b8c4368f40a69f07e497e53418a6614e466d533b8a6614fc29c8deea08b0474822533181c2025a8edc11b14e112f68ed84bca51f1e4c9ab928ea65b07ec5bf4be985c62fa27a5c5cb0b8a0ef47a54b7383f62dca994c8f705f13e5e4138817092e15347cb52ef8d32214a79bcf3712a13dce3518f72a5ab164437686a305c61aec95787b90f66201c39784a912f14b3e08e8a20a59b07f48cfd19f25c14b2e0fe82e326821b32950c6cd10f2210c3da897909660be23fbd1db0fed312e3768c35189618ec95052c183fa4abe17182f293770e5c4dd512da25a1bea950c79d101a18ba947c1fd05f130f631c8c3c8c5f164c327862e97f718f431d8bfa9eef3ddc37d528588e6034293ad2750c8218fc61f527598f2190c7014c3d8c7a18ec61e44358f42200c21a527185c6486a937c8f705ed48ce424884b0f7a205c91982f6a4c70b041475045929e411291dc341202548ce33e84baa4634e04364521b83e20bca906c6a51e31479e2a6826aa39f4d0464a51cb85c6126c97f4e2b868238aa8dbc6b910dd46be19881ad02e946ae37685910c72469699885b0a33f0b8c9a05199823e251a59ec955167a27d28cbc43708d6131c2508d4ca32313b454b518d90f21ccc96b518588d612428c0c6c30bf1392e73c84e91c9545ee7d286cca2f301e496f84c709920e448bac127006545c62a98526a2df182465351618d72154c43751559a9a11ac229514d819a0d6a7a7c54d1c8d23367458ae9119a39a279ec3bb1e793cd642b883112a5285e26e8f4e932f00044cb49e986823cd24e5ca1713d215344e541398272172a4dfc6b3137d44f6016802f04ba44de0678d4ca11f032c066908ea25f00bc00e8130a243044417a511b86760c1a878c11d05e943b635387150e093c4631c8f10a1871aec1a08710a12f04440ae819291af0e646a6482f902e2122334d4a727023252333c8d70cce19a4319882f0a59235e4448db126c6235a84ac1ed03be1712847c25d00623532789c6af09ea3c4c7ce508789ea138c72b508389c613e46d7504989c63352822c6cd207f21e43da881115e540b60f8839d0b91405e9a086cea0271edc4764ec78dd63b1a801c6eb2005404696b8e70a00f18542ce8fe491a718544695003a6023e72660ce8f1c7a39b4576854719813f9636185ee9fbf4d5c17c4fd98c9e37227e7c64f1d313f0e09f93649c2b193c71b4b018a92153470a4a33823e047451944f789ee2c027d3c64f19ed366e27484ff1b353e962fb88789f3b126449c4f97896a0f742b74e558aa6395250fc11f023a287a7c5c0df0ad53e162c881498c1605227c1c01d04111c062a987008d031a043824f7589ea12f27b5c2d305293d8e3538f82916b0b8c45a4f61819607327aecf2326d61dea7aac5930c9e18d2697c33f1a5d3d360ef85c89e8f0ea49a24f3980a6114a4eac9d525c13cde40c87bd11d93cd679a92e09e570ef478ec2010b913bc68b391710e1a45ba776cb69023e38fa774d35705e93b8e34f86a319913b860d180d09dbb07c417c4ec78f3e21e464a4db18dda3d8a6a2c001127d319e15682dc981f21e43644b97a3b20be2503c6a1140d2cf63528a06963f079415a825c961b13cc27a84df1b612c0627984df1521281e3768639140d2bd667b864f1a012bce25b867d05e9281e2c88f6293e31bac3578f1893df25ac36749ed89e613d465449cd8dd61bb467e49c1892e22d24dfc4e91e31003614e800c937b1aec7cb448180a612024dbc1991d8d04960238124859b037c16649b188ce3b8a07dc0dd01f5072e07381ca827b03c409e49a38082268a46dc3ef11b522e629988b882db066c0b649ad81b2303a4d3c2b11fb114be24d852e8a5714c4295499b81b23512433c2a310cd263e0f38220842f06bc10b4985835e05d24c1c2b3263125e631c8fce92c30d0441e49518a723e2a4a3c5331e8d24760728960909f0354427405b80b64cb245dc06d00e23dac0378f61297e3d74a888f750d221a2445d41778de605e40178177019a35340d680ae922b06bc08649118a6214ec4cf490f8722132a477c5df0c41235e33c852c919f01b40378f22915b28244568954918b11d415c80d09177177c2fc89fc915b1a9445686ed0c6e24dc3ce806b00de175c13b81f7123122c69ac82f4915b1bb431b864713ea3cac78e48a58d1e0cc244bc1fd04ed21f60ee93f690e314344c783ab13051fde08e93208ed70abc1114125896204923a8c02d003208220e5c37703951cb60ee82208d631a642fa465f85e619f425a465d81b618821ebc38307ad196e23982b90cbd18868d2872c8afb14cc2be45dba5424abc31592708b07160c755863f1c11160e31d86391c0915f62a0853f1679135e5128a2109f228c2218cae315560eac55d440d81b211740ec44038a6e4e121e6c69d072a0d9e2d2803286bb0cdc1ae431b83ca1daa10bc4710ac503e607c8217160a07ec586421783ee07e458f40f995e62c040fe8af481ef196c067865c810f139427584f11c61017631f85ae807f14ec218402585c64bfa00ac5df13d9000602a803f000200541f683e9239e3d7c000803f002a0fb402a83e9239e0f8c8e6939f1eaa195c989401580aa195c02b9043206a0f941ef83eb208240fc823939f0c4240e47af8015208a133c7d29033044e243a00ac0551dc2) (q (ReplayFast.packedGroup 6 0x146e28f8e9d0a360dbc831517983ee0bca831c3b90de631d46fe91791d4636fc2048f630b822b745ed81f700be418a28fce9d0a360dbc28f8edd0d4a1bac6fe84090a6a222472c936322e1147e352864508a2243c76e851e9ef7170c97785ca8a3f1bac75188d31cb203dc7e78e990aa64dac9ac889b0f3e147c8fe818f0ac7133426586d91ef5146e76e851b073a0ee476e86a50dd637f46df84090ac545e663a8dfd0a6a511276ec63d18e918be24a84c68a373b7435786451efe1bac352887910ee4ebc3cf92ed0a3616748e7451b9f9e3a649b0851b0c5d3b7637586a51dba14d46fe4edd8df627c476386fd0f7a13742fd8697099a171c0888edc9eff1b3436584dd0bf63dfa2b1c5350f3a27c4763880107fb0ff4217436f80f20dbc23882170ac637c606581b526b5243e354864512cd0e662ce8615288d0dbe1b784052886243c1cc91971dae11cc8038c8b18d61524620938119010e6648794430baa10146f88c8d18de1ad41cc841f006200748bc84dd28061b321cccc6f080a19141dc83990b8617ec365940390f21ccc96b8c609be3243ca21836f18d6322420286a5275a512431d8c40921f510c1b786ed0d4a101431e890f232e3b5c23990071be239f44449363202137c637693ad1be214ec3ce880d0c5e3a1a6f8cde5280637c28cbc6a90de619141dc83990e0a170c36c9197098e1334229818f28494eb629893ac921f0dbca21863d0dda1a94a29890f0a6239f4a278e94a8a718f437686a5080a514c3ce86fb0f2620343de887b0c5e4eb47488e8705c6512464a859d05e6107c2fd81f10722171a9d6c6ed11124d8c3ce880d0a9214ac49c815d0cf219bc319886f047e4eb2a29c53b0a623a44a248df4a0234044749544d8a7614c46fa544398ea0dbc31e94430dda1a94487c6fb0f7a0b8ca26890ea8a34484265544d85c619141dc839924361722a21c36f289a510aa27c6b50c8a0ee41cc82e30b8617242fd81f128a54c96992889aa89b1bcc73d8ea50a6a37f43228f631d4651268e783998d2e0e62a21cc7528865112a23d0070ab217d2487c2f5083e04441cb890ea2e3126c8b854458dda1a9431e86fb0fbe3a944988d7aa88718f420294429fbf3f7c3d254438d5239ec75285351bfa19141dc89670e36234c74c936b2883154c72c50038dd61bbc747436fa0060dbc74e94411c71211e35287930f3a4d5c2eb82f704ee01ec42354418a723e943528eab19063a2c0fe86ef1eed50fe0fb92aea85b1ad490653518dde4d4280bc5fb03e2405a801c36f1d3a50b4a1f939f200550fe74e86a90de619143828e39287e1c5c75e543f9d7e10147458d870a923e74a1ac825113e2582801c6a5080a50c471c8e8b20063afaa16c36f285a3a72a18c5390a623892a16c4051c723a2c7898ebea84b1a5c34d839710a6107c32285c8a7af1bcc01982eb07994e1e2a69386a73f38243218c8286df0dbc9eb8e9d1d163e949cf54238a8e39b29cfc6a5080a14c49cf541f905a207c9aa541d827e08148d153d7a7ae0ee4a0dc391083d4f5e2028e9d27ae3e4474586a51c12320c321939fa73e126c73453d78c8a3af44698eb51b9a0f3c734496b903e20b21b7ce9d06de25aa9cfc6ef0f42209496b89391cd91bf626584c70222137437e4fa59d561904641496b9d161bbc29894110d4a25aa774c6b3241925ae7558c83119b4b84320896a87330ee426586450baa1a642d0839927aa353408080cd08d64f5c0ba436f9d3a0dbc20f8f91072e0e641c884178996131c08884dd082e18dc37ecee90cd619dc48244178b92105c2e1436f8c8a0ee41b78d4d072e0e6426584c70b92170c08884dd082f07c42fd8fa486df0ee4322846b08a6105c05e85d50d5601e41b784cb098e044402484dd273e259c04b8127031e1bf4019436f877219142358453019e3d3474e85d50d5601e434b869b0b92170c025896725be07841988ee706de2332a0ccc95282f4bf443c867b2649505633891c2a39f0b8c1dc86451eb6170c0f885fb239d3e967d286cea82707f47bb4f918a7614c46f94eb79d5a32146e78eb703fa19042ff92af11ee3e42a08c4e909fe36b2a04c64127dd4e660fe93989e9f15247a74b7583fa07ec5ba5405823248eaa01c54d26d550069608c6ca7e715249ac53ef83fa4e429f6c1fd03f62df29f3c5530a92396a9f2c05f02b54f8e671853119d94f8604983bb08a54f5e03c8f3d00660e44229818f09954f5619b8333056e095a774c69f1dd139f673e85310a7637e29e9c2e312094f4609f81fd23394f3634f8f189cfb380429a8e7ca7971a3c19953c388f615ba9e0d247045a427a793c69f1e4d4ec60ae93ad86760cd29ccc79326ae20c417b93990b6922c61718119116206229d4d2fb0d9131de02883c497bb31dc0fb8bdc9dd348343c986711dd14e7e34586ad1eb61b340f88fa497af07dc5eb5329a65225e29ccc39d0222132a80bc2e3202d2bfe2a18afe963b4e64658854316394e6629d853d16294e4e029804f09953d5e9c1815d1ead4e463528f76a71b4d5c9574f4d9e9a095a9c2c6a50f3d472e29891ca8e6b1cd436553818c764daa7e8c6391fa2254a9bbc2c106d14dd624d8e1ca6d718bc9d89358909319043cf4347868e21225b7c1fd03f62dba8c6d18d0d914d9e08e84b69e9b16847a65365913e4d6632786b70e1d) (ReplayFast.packedGroup 6 0x16849ea4f7586660cd42ea82eb25dd105e32286a90de61a7420b82ed2666353422780731efe0314063835a9cb704c4a124df185860d8a452c8a5195233ac2798cc8914b22944f684ff1935229665084f9197d129605f8df0816f01cc03c80b501864652046c18f011a129405b45d580ea007c9b8450f8a723dd2252c3bd094a143c9ea81710261143e1768130894b0ef421ec02d026102de72d808d077a0ed448786451d9210f40648375114a02da064d09525dd02de0c78ec90c8a243c963901725de02dc06485d50922113c0c68375066910f672d890f06f602342dc8ec91cb6063c1de83b5121e021c1ba8cd30c3a1294347833302e210f2252d2c7202e0084252850ea58f00b4252841699a7015c18d8b0d9efe0cc2011c02303de094c068450f8d52105c9eb933300ae031c33085f8810f143c5868df9157a021c70e450fa58e4b9c669443d831e143ca68843ca5df514c80b52c79c2e38c42768d9c9e9b01d405f80c106b64dc272dc71b121d370603a802927a9334e6e084e11cb510f68e0924906024a421ccc0b719a50dbe2a685491c990236322836f121e19144f08073012602341cc8cd3087a405a669c0c90baa1244225443d8e360bac1ba833087333d340638253202d0dbe018801d0b3e10f20c7c18f0772334c24489f106de15741cc8ce899a7063c1dc944694d733842748ccc8f3b334c535856309364d522b1ccdd0a8e334a0c7c79d06de063c67489f10aba12241ccd1970ac64b1c3618398a58f32d466f8cf9194e102496351978a3e338c2a38cd88ac7335465a8cdf19f2340467b854725dd147e2a685491999063e322890f232e158c9a684510252063c04684c709221b64064851f0b85514e0638256a8a333543b68d00a89f33a4a24c50309d229823cec79d288f0dbc67f89cd13e21a7c674939f0f3e21e466a92eb14d950966f681a70665508e5c8860f194d1e763ce881f031f191434b869b09423d6c429818f13c132ce3218cb2a73f14ec2988caea6e30ccc19a80771efd4da61718e7ca3fb01d403b8334a2ab02d405f81cca02f3dfc0198f9182e24f524c9c00113253dfe17582ed00653b2603a8ec89e532444456451f8c8a167c28f807313c139f635293688f6f1edc17a4e518dde1bb45684df989d2140c5644ded832603840e64dd18dde1bb47464d9991063ca24f0d15508a1276e1568256939f22249b192f4903f1454263479d8a2a13321b7c55d06dd1bf620493ac882f1aa437982eb0b421a721b7c41706de146e75f863d19150dbe20b851b0d4a0dbc1dc8e7d0dfa3a3c6fc8dbd0dda11ec72884e70b111bf635286fd103e1bbc1dc839d0f3a20044e785470936139c9818d98903f37442738e6c8dfb1a9437783b9073a1e743d08801104e207c37e89cf9efe0ee46f6481f87723834a1289da86df0dbc73e8e930d4a3afc73886fd8dde22249b18793103e151c96b849b08124d54556436f939e0dbc322845113c21bf429886ef269a11e4352858893c3024c039890f0c8a3a544f091fc939f3afc4e783b91cfa3a4c35286ed0f3a20041dc839d1c223dfe204842f08f637524e7cebf139e39f47c88e710dda3ba24e7c64506de114480b8ebf0dda1a943c9887b139e1acc7bf49cf939e024c03986451f22147c2e185fb1e4f1ad47935017812601cc3228f910a62278428f8f5b202e170a7c8c4e90a062b2a4edd4230add105e20b83b913b627c69cf863b0c7a31024edc4170a361a944ed89f11f224dc472684e71b714dc69b8853b0dd61e8441394450ade1534726544588f636e29b8c3b91be93e4635285310dd622249d692ed081215249ac83b91c1e381c6f486b90e1e193480349f1882e0ee428d8f911d161bac352854913e24dc4a12c47b1b9927c61dc8e0893b7105c1dc851b13b627c4a12527f89fe369a4f8c5310d4a4eb420489f109d213fc6c849db8d5e1bac3528f910f2621eca0886cc882f146c1b7841713b6473c93f94439d1618f4635527f8c6e1aa437987050ac604a493f86f90a9243bc28f85c30b921b6410184c705d607840ef849502ba063c198852908a20cec412939f113e18ec31e876d186d473e75e863d1911382e705863b0c7a310a705cc850c86382a4edd1cf082e146c4ed86eb0d4a37d47458e910a761bec4448e4d0f7a4bb42a693591d0e167430a92710b8d276e1b7864508a2024c039890f0c8a276c74891fd8a3e158c7ad818f12ed473e20b851b06de152429886eb0d4a1bec44487a10f7a4bb49b18827239e510c9d693590812383c703859d0c2a37a42e3877903e205748fe54438a621bac3528793103e510a372c6150dc9510e2a48e6909364d5457451cf8c8a4d3422884790ade1bf626e84c7099a1a5c34d818f10a63d6a20bc51b06de1bf420b91cf28074e7c31d8df4a39f18dc8e78450882f1be431b84168dfb146ca0186fd284b1a946fa853b1c9a13a44f852c788f64b1a37ec5490a621bac35286fb1112218c3de9363067614c437e93810d3645d441b540386de146c32284512806473e049807313b6147c8e754038c8a14c420bc5490d5e3dfc43c88770f6a1ccc976936f06764e0441b815d06661a6c34c8416a703125433e9450a6d715346b552ef88124daa28dc51b1d4947f642982e105e545d60ae83328a37146c73d50638d1a12fc36f451f8d2e16842cf91750995))) (q (ReplayFast.packedGroup 6 0xcd40ae871c81934eb42a4840926b225846ae40c583e6059c090818f2006511c062815d117201d41cc839d0fc60ed40b8816f0c8a1f1c064869910061712064d0030c8a511c064833106b6031c7a5880383e24e423f1c6a50a621e7c3d0889b104a1f8c720849926a213cc45a8dca8fc714c42a4919326b238548618d668733511c322839928ca170a3e3c18f0a72389a38ec6a50f4220943cf889b0cea1c7417187c71ae627046b547c78682430c3b6864f1c911c766238e231aca38ac7fa4675a75a464c2a4840912c2356a0f9c16703e604822f8c6a50df61ef42a485f10e061b7c26e826a8be3214c2e282e12435105e04686c31fc216743229447077a17142e180b702de0ed480b942503ba22342f841f3831e50c480186a503e627c438e41f3831e511c062815d03e650c4a2e851b288615248c987c70fc5031632280c483e750c480187a1104a38e474591931d7d059e046841713e219d4376861502421a940c7817d0632045c37d87bd03e60b84401806d02ce322c8bc8bf082cf1bb435289f10f3e226c45286a50dda1bec3de8e7d12b2310463586bb0932059a4acc2f30d4a25dc0fb84990a924c0c5db48038dda1a944f887a1104a25644018e4092b31a9437687a1104a1bec3de879f113618544528959232625de8bc8bd2914b38548618d6883e707cc0ae86d18666069c2a541f38dda27c43d0882503e61b44401ce1128ce3a4a368c8a518a507ce37687a1104a1b440f989588da322946258c350812311a2a5c3371ef20cca20bc08d121e1b6c36c8645016e19d430a8121031e511c20b815d0a961a6417582030b920ed47bf89cb21dd105ea23808d121e1b4432280b7031e46544bb85c9076a3dd4401869b1efe3d7c20b480390064f522a5c54b11731be4a2e851b288618f48c98549190220949b2454b8dda1a9445c85390f4220942a58c8b12b314e48c98c6a8a971a9416b81f31b1a2fc42a58dd483e71bb429c88890ffe1e8441281f323263a1a45cc6a5102a313c452ce410dda22243ff81f31c6d20562988e268ceb19d44f881210d4a063c80181170e3b1e7c38e4803805a396a38ecebf11361c743f147f79d7e1f8e4b08d868ceb04840c7808d121e1b6c71c86d90ce91c762a48e8a8ceb0b5c6418d8717d637342a5c2c309e649e21fec11d0fed0486352808d031e048438b890f1bf60ff47198e011d4214fc37686fb0f7a0b8c5ee82f287fb1bac352808d02421c5c4878dfb0a961bec3de8c7505c60ff22a5c08d02421c5c487854a82433a940908e9d031e38bc3528e7b1bfa1264a2093028a97063c2a541219d4a191409094470cea03167bd83bd076a0314063835b1ee919d6a23808d02421a9433a8e9d0dda191476e879f1136465430a89771f9e17241da8f7506763f6c74c43bd8c8a3dec1de80b728bd048633a81211d3a1a9473c8edd0f4220940ae8e7b1d4a1264a2085288ceb4b9c0904667998a32ec37689be8b3702f42b24433a5ca10ca2c4c4710835158e1d19344886710cc71c454b9c5e14fc6fe442f823a22e21fec2f303ee2f6a1d3c4fd20890e8638e87e3075d0e7e3598f2e83e73fd432785931f35059e35286ef0f264d5c957804505c61e8441280250b361bbc981883525ea066c2cc80f128e904860c78e2e822f4cec6ec408d811a045c5fd818f114a059c9cf81f3196e32a46648ce119f61264204812084e312641d1847b0242155c20488110ac63d420f9c117011a063c0b3939f17f622944e68ee31f81059e4528cb1194233ac65f83a719b5045e0468116827b13cc090c3a308f612d421788011029045e18c817d027a0e7c99d86a504e2382c6e881171b7637dc279847b0b11045e70586a50df61ef43d08825102e063c0be8e0f010e12643528319096e4d4408b812107460e844cc8c311b9e4c0c97a854b02ce1df439281f3255d09c699d86a509ea0ff4a01867504e110ce376942c87fb13d437783fd0c6e1ad481643fd8dde13d4a1643a787461ad47a4439f9d4639e499d86a51bf61bec3de87a1104a51cc27c90871b2a36d4615898b08120b8c35a84991e1e39f4179930325fe03c409081f303361664a3a413d831e0ff4a388dd928a61a943d088031b3638a46d18e3b18a226d46f182e308f610244ac8433074e0e7c6ed85010d4a1bec3de8e7d05e607cc133866701e225d409e4ddb9bb21a94a2985889b3751c46ec94531b3650b21fed4711bb2514c3528ddb1c6236747108e2d0d6a102478c87a10f3e200c43c83fd0d9551b6279946ca05b126435282e30d9a21e43da881110da0bcc2ab858d20593d267a48556a8eb059c9fa8728a8e74ceca165349a6921b32a38d4710c8618ec62654719bbe18f461a43fd87ee0ff2659d301106d2fee5fd8cb3180951b61d19350906f126441b409b8326038404d546789324bd2a30c01b00620f0a33ac8110f3e1bbc33a86ed28c212d273cc6ef0dda39e26ecd4670a7614c46ec54679bb614d47104853a32a214c2e24f1388123c4a801c6ed200519de6cc87bd05e619dc3388f18a32712648c94dfb9bf618ec31e8c3a9bf737ec3218c72a8cb16842cf9016a8c337cc1d18db6a8bf465432285c30b8a0ed40f09016a8bb38e431e8c4ea8a71bbc3768e24a88f191400e8093077a2782a12d4c504064f5e1758330a5cf14cc73d52c785c61ad418351958d32) (q (ReplayFast.packedGroup 6 0x1c442a68aad0f6e14c4a0e8ad28f6f1bac35087170d4e259c31b879326ae318462387b72582316a3dbc5490d421bac44493630f3e226c40e849b0ef24b5c4e5815d043a08fc33d87b726aa294a630c6eb0d421a9c38b89670c6e1e4c9ab859118c24eb410e92c118b9318637586a10d4e1c5c4b3863718a71e4c9ab92c118d5312e31b8966988f4b04634484783fa0b8c4234b01877a0b2c38b86a712ce18dc58090030d421e7c623881d1d1e39b40b38aec988f16443508793188e312c24d8c3c989730fc6304c4798de30fe0fe938c987b0b8c36088348f3b151c73843bd811a0ef43ce8c318a62337a3cec6eb0d421b443cf8889103a4d8c618879d19b930c637586a10b22337c66a849b043a24e21dec6a1139a336467e863919c64f8c24d879f103a0ef25eecf8926dd2ab677394d1005a0bb49ea4a95a65a302a10ec53111124d8c3cf889b0d721db43bc821d06760574170833293971de49d8876c8597023436882ca920f052c8dc46d19f4a18f431c8c7a85971b440ae9003011a0b2c4838f4f1afe3a0472f94350ef1241e7308e830ef214c441287a10d4a33d2279c39d0b690b2e368815d120e272c1658c5d18d613cc52a49cb920e1a84368815d13962a54298836f19be07f439d4a95a0061e7c44d836f12c128de275826a939730c46b68d77150e13ce24d84f2920f1b44350815d1602400c44493631d261de473847b783fa211a165c54905951cee4b0936d255d1b4604686d1146e02343689155155a044439d8a948da302344e591550da21cee19d935b01763d82368c73b17ba1a843689155155a044417087b7120d30d62a4854d1581241e6188d6d1aee1ae44834c318a924daa39dcbdd0e760d0464b473b8d421cea5fdc7031f711cee8018cdf0e7651425eec6d122aa2ab408882e117ba3402556caad1bd92f768018e7d160314c47494aad8196069c9ad4a9599e21a9454a8aad1e9e14c45804bd58b2218c25e4c5311d012c068db8e5e955b404c6b84a95a026360239dc5310e7509de0fe8fdf04ed26d60fd89b494e31bcc7f693d4946f3e9431e8c7a939718e47d248158a7220524e0c1f9146d26ee79e83b31efd26d695788f711c1266637786ed18d1262e171897783fa25668e188e0927f1ed43b848b9a6021de245ac2150bc522969aa8a44911b3534226485388e626ec6a64839897620bc4a9480f83fa2372401c1f717bd1f8e9608c3e8e2307f463546fd985a504c65246b787524d421e4c11d03fa0f222f8c2e309360bea28dcc3d24e913cea0f8778896f1a848d5443d905e16da1deccd914e2465c9aa4399857a1e020f9c1f31b52139454a4271821253420c7c96b25ad03162388ed6811b0314046413d88d63b5a090d3b90fd90316062818f027a09c430a80c5031e048448786d919d2331c6808cf905ae03dc7d38ca709e64a2c6038c9705862e42138c0c519d203140c78cc70242191405b8399073a400c0628cdf0a72126413884f3096a203c9b1843d0a92464c877815d077910f628d935084e314e435180c5127e2fe46558ca5077a18f42a4815d1965048609080c504e232c220bd3630a5109c60c78121018a32b409080c5195e1a8c0c78117024209c480180c517f632e4649854911124bb44b04121818a063c09041f389c213ec561412199d2108c5fd81172006105c2118117198e108c5fd81f30242329220bcce3197a327c35184f30f423e5c6664271818a063c09ec717121e33a465a8bfb022e04f46538cc703e713cc138413d822e338c65e8c9f074611ec2798ccd0a3e4dcc9a2412188121a8c24c93ad027a32aa064c01b087903160c7808d018a1c5c48781170dfa048406489f120061a94444881b082e07cc7124417a0061a943c988131112206c38b8e8b082e1b7c3568cc105c612da064d0030192063c04680c50e2e243c08b81210d4a18ec44486fb25da4d8c3de888d0be2102496b8f9d18c250fc5e445f18be21adc35c854d0e1e4d6432690071d0d17c662a943f178103260c7808d018a1c5c48781170dfa048438b890f200603247068ddf1be61aec17189f1096f152424c86a525fe21bc444858d06764d8c8c9815d279617c2064c717121e27c480186a511124bb43f190030d4a1c5c48789f10f26204c37d87bd1112206c9b1859d0d861b7c06484dd0e22126425b8803023a05742f88aac9007126425b9193023a2ab237ec08d018a04840c78717121e045c30a89f10d4a400c3cf889b1006214c352888d107236e437e8dd4907313cc41c488d9c821bf4713483988f61a9437d87bd0f3e20e42b7888d07464d447b98c6b17a619f48bc488d96023902429ce391b9a51b474548039c121f8e7088df527e6381a3e3ce1b09ce368238ec47b1b411c466eb8167153d026e04d8675809a064a20bc4dd03e6126425b811d15d107ce70c8ab902cf126c2a39354819330e495781f717610316801816702421a94046818f03e603142ce86c3082e27c408b86fb0f7a032433a86b798de4abc0fb8bd48ceb167436180c90d4a400c4f887a1104a384420490108193400c4f880c90d4a1e7c3ec89311aed032635289f10f4220943cf889b0cea05742f840c583e6400c090818f018a045c0648e411d2627c424c8ebb0d4a22d2064c6a5200627c40c7811711121ffc3cf889b01923a1c35b864f0b261c44318833b047e) (ReplayFast.packedGroup 6 0x322473789690b221c3a401c6a10e1e50022d1c64b21d9121e202848689e712649ba4487873e0634226439f890e1214068421d8aa63292046c39f19620e7c10e808d09e63ab42d184e91cb9168e046821d073e13cc7568c7919de200c8cf44f3811a1b4427986ed073e2f242d18e5e903f0b8c40f942c8b471a7c4df44f3811a0e7c63044af9376132a1cfc21d095e0b84279839f19ce3a7c63981fd05e61ef444186b517b21b2a1cfc4f3095e0b8434d839f0b4625e426e84c9098e04441ce8999114a293c2828c2a933325e42d184f314ca1414650497992f2168c1cf85910c7213cc257869b0d42285c6318ae118ad25e625784f30b460b8435a8cdb0b221bb435086cd10f221b424d8cce8b47087475184f3843a168c279941115d614046e744f38b4625e427989990a6227b69668c68933312bc4bc84f305c2023436886a11b321ef417981fd133250b2279c9790b46087464284af08660e7c34d8dd11d1a14c427949798b463014320821d19f61a844e68cdd0a623f02452c1fd24de25e240fc4dd1aba13222d1c39f0b46164431c86ed095e0b8434d881f152a14c44528c6f19d522963509398903f168c4528c31103d22966008bff09d2229240fc5a3043a27bca2489ec901f1bb4350880e8b47087465985910c721bb435085a318be1b048e58c6c8b4732cc257869b073e087417081fd05e61ee44038979073a207a257c4af0b463a724e7c6ed0a6a273a6aec1111cf9338ea0a85b095c3126c376866709e2293a2d1c5910dda12bc57043678b460d9a652c49b0f424584412833b22ea14a25ecc60b17b131563c9935710623292410c5530e6518be1ce862e8cef1ad466045f18d7204fc4b0882109b512be2f884af0cee13a46718c550a621bbca048c5a98df140c2748a4c8be312bc33b850309d2338c62a85310dde0e7c526863909ba1a840fe879326ae20c417c8979022217c233bcc6f19c63154257808d0a621bbc33b8c5b0da23ba233bc6a10c8219da6adc63919d71bbca16473390f221dc39992ed1eae14a2660c5910c723302671c4af2892315425786a118de301432085310dde3f02637cc5513da12ba452cbff0a8e126c9708877103622924f6c6390a621bbc4f64a6b83fa19043508c6f092a285a4f7ca6b13dd285e0fe86b505c60bcc3dc87bd100e220c2da8a170d99315666f839f095e510c54aca950dee31ac35a81fd18aa33ac2c88ce3092a19f4265839d19fb470c4bc4ceb8d6a392c9654ce38d4231ba62ac6b5022233ac8bd4a958d6a2a544cc8c5509d2483254ac9ef1c961bb49f744f38d4207f43c9883126ae0be417981110cf613cc265484783fa0b8c54a45f1873a1332257cce3043a32cc257815d108d12be29886ef08661a8425785f119f912be21986790b2212bc7354cfd8a621bbc67e4847843a338c65985310dde10cc3508337047e211c2c88d5b0be307f42f88c5e908f10cc4238c849ab732cc29886ef043a33f621986a11eed324e31c8c9299d713a493f4ce3843a3a42660c60b269d32fe96a939099730b8c35d88349967087467f44338c8218e4642439f88660e7c658c08d1d2d0e7e6588433011a38d429c8cb318f21bb434f839f18b132ce658808d086638d427a853919650e7e368839e99673aac34f86ed0c7a3f02658c433011a318610e8eb097ab037c23f49ef8c821a844f7867783fa19da4f7c9cd1f8125a69608cfe91733cd45ea41238532048a3dbc0df053e4e82333c6b51e8112be6e886a112d2164445c8e8c886710cc71786670f6e31843768639095e27ba630cc731cae07f4271919e895f1bdc35a86a10b2212b40fe8c5709c6125c7a044ada54212b4257932893df1a843c9839f26ae4b0462b47b7886638bc667866709c6339c2c886390dda300c35087b71f81199e10e8ea2804b125c2c886390dda1a8417186c118c20092219c08d0da210cc29c86a10cce13d44f7867703fa26641cf8c5c93df10cc33384f50a721a8410e808d139a3e544f749ed8d423f02333c4330a721a8410e8dd10cce1e4c9ab883113da137c7358c5f03fa32964bc84b105f127b63508539043a3744333879326ae50044f693510b5a4aba4f6c6a10a7237443c99357280212649578c3d03fa317a333cdd10a721a8466b8ce113da151c1354433843a38fc04686d1102a1a84219866699271b2497d88e09917476425d4417882e1eca580c1bd01a12b865708c74843b08740468e97043a2c0474e4c6f85c64a22630c5910dda1a8424b872f10821ecc4bc84b305ed312e35c849b0aa63ef49b74c47881245c2580c21d16012fa60168f9096032c0463a4bcd9cf614cc7174b018b221bb4570c6a11cf633a472c81fd05c6126c54ac6c1251128de397884111c1272e5d98535179525a661e87928f6f1a849a0853303fa391495786c117d11c3e36082e312d1189e9608c4c877b0b8c87842cb83fa2a5210ec2cb0e2e1a9c04683bd20061edc7a78cf10d4a087473f8e5d0a62126c625879f103a4d54570421d811a0b2c1de87b719e23d3c2ae90030e2e1a9c6258aad043a14c47238c65159e04fc1028bcd03ee468a10ec6a50d763d3c10e8e47146e2b3a10ed3ad0f3e226c3878627043a397a3dbd0031cc23a0c7578c7f19ea126c2a385310c7a1a943cf881d26aa2b921dec08d05960ef4580855d0f6e14c472687b70a62)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x138454c4433886629342708a48886713ec2728c26879313ec2728dac82f73fc417940239006008a012c6c10936102429a855305f625ac293402382f61b4421983c902f60094011843325c221e43da851d05c244842574433804605ec9708879139a0b8467c86b50d4216444368cdf093633521e4d0030d4210cc30486cf10f221ec42187b50c2e0f242438792886710cc2c085351ab612b461646178d421bb42c888e1129607f461c8c370936199a2c0d2cd185110ce9668c24873716444a54023873605ec2c0802502f6008c1cd90030da220742c886a10d9e21e44218953073a10cc2634581a59a176a1cdc02302f61b1c8b783110c3e4aaa011c0250d56023437980230735121e29a87e284a707f4a0c402382f620740bd802304a61644376817b004a160436886a125c221e44218953073a132c219c4950ccd094e2c886ed0c12176c6d786f71b71008e67c817b004a1604368916f0d6a1b2443c884312a60e7426584a111ae05bc011809308660cc4a2c835b226e1132011c8d702de1a5c046916f0d6a1b2443c884312a60e7447081f10b224ebc6a28dc125be008c198823f04a6121c31940238e020d6c15d80cf0045176e3048c2e8b0307b4046451d80024b3449242db847e1ab20f6c1b90316152a0bdc02505b61b440f685db1d7a3744350851d0d360b8426484c702f604441ce8e91265239f429a86268a3b1bcc04680250d560b6c36881ed0bb6192c3828ebd0d423a440dc85810622152c954815d0316132424a851d139e154c6f545db8c2e0c442ed46178d36131c79e83b3132e3d347bf45db811a2ab48e081b90a96062c8b690a102962bba0f6c2db011a1c5451b808d004a1c5437990ed05b6192c46b884702de159c067847506b60cc40c5831b04ae132426681ed20c6460430c451d9d2a273c709417b99ae3384681855319ae33840bd8cb685b7009404686ab0de60b6c1cdc64b1da90b6e1cd8025011a143416d8997095d0b6e04680250a3a0cc4199816f0866143416d8ebc8867006c00e83bb0126095c067945911190b6e04680250a1a14741998cff06222844198831b02de0e6c76481bf28b215ec0c6843309960ecc97781df04a60b6c30f93ed12f110ce2c88cff06220c6c11f8dd10d561a8437984950d1a1a5c25f92df089a077c129840510a60b6c78885f91d86203430b86bb1de21e3c178897887370234012850d0252176c175820b155a0c444f685910a3a10cc0c5808d0a1a265c1708111066a08fc03b8cff05ea1ee4406839b0d5b101431945db937e1476012808d0a1a176c34d832b132e1c0428e84af0d5a064a380c0bb01720d6a28ec5db05d60094094820b022202342868311155a0cac1708dd108661c3c67f8e911cfa1c040fe91dd0a3a488a380cc5f191a1c0452b470f894a1b162b380cf06b5176e04685870bb51ab67fb84ca8bb70094379808d0d561c14325870f1e7a370419d850d0866265c2ed868b0d5a1b1446b816f06b602ec06782bf05763af4748818b09960ecc80b85f3004617ec0f888e11082212c40d87df06ca2a246b782fb1b1d235e04681b90a95176e012808d0a1a0c4455689970de61aac382864b0e1e3cf45f48dc114e21a7476f816f065a27b41ad80cf057e235c50b861f0bb64fb47ca470f811a009428684950d1a1a5c2508a9502de0cb46e8831106b6033c15f82bb1a9a17e44dd86170e1e176a54ac08d27aa0cdc12981b906b5211e0c58846946f1a3c7dc439b8d321a6c09484c507363dfa313c6271885285e90592270c5648724f6cc8519f639ac9e88aea895f1a6c76484ae8e1f1c3c7ca49bf83160cca4ddceb719f525e682f9201244a487c2009105175d25a629a8892919b18243058bae908f1334221858a903b33e49668c829007070404642fb8aa60bea256c6a111990f264f68cdc804b1b4401286a10d6a400c1e48847095a200c40e8e8a908f301c635881d8a664832256d0030d42200c0fe84ad2419200e8018cdf0a663c621e4c6b5189e4b2c66342fb89364d4a012c3c9004a0b8421986a11ba20bec40e8803190a3a342999412900710cc17d881d1ba2164440184f30e1d200e7278497100520766e88e1d18a238ec714849b12d10bee6e886a119c2332467d8cd709e614cc2c882fa901f017c83344db83fa2dca012c025011a1bcc87686371c723a2c37785330932136a012c02510391ade0fe86ed197e36f2012c08d0de643b431b82e1004a1adc60384990a66164437686a126a21e4c1d48c3d184d1ade299880f093214cc2c886ed0d421adc17d8c9c804b31ac66f81fd004a393240ecc4f1c4e16443768cc70dfb386c37bc49b108d189e0fc8bb88a3307f435086bb27224b0439d82e30f7a146433f44db8d423dcc1d486fc894b05bc252421d8a6608721e4c6d112f21bdc4dd83c90a66386455c86b90aa6126c09f84db103a1ed43138cc4879336dc5688c691c4a0f2466e49bb9d1e14cc71e46f78dee1a842c889bf137614cc70d8abb0d72154c24d813f09b6207443682e3198d26ee37b8e2718d639346dc86b9092e27bc4dd8cde93df18345e949bf9d2614cc72049bb8b221a840fe82e3146d26660fe8d0092f31b444bc899913761a8435b86ef043a36ba4ddc6b71ba9266637786a11c82087470d49798da2400c3508c5319bd25a62c888478d42211a387c6a11d7a) (ReplayFast.packedGroup 6 0x3142705c6411c1516be9db85ae80c31cf40304b73888a3bfa5a6c0dd16e52c965a6811d164938663058e5e8d6f2984513811f155d1ab635b86ad15bd38560fd84ae916b1afc45a4e0d867a4b6c1b1823f24c5382e0fe8cb2981f3da46074e0187da41925b5c01b16d537ee15d87809bef07ec6594df38c8e17126f6c3b9098d2b8623a8ae08bb3376c2ec90689bb7376c1168229242d376e9038233247d37660ee8efa84a71abc32082529baf15249b04c158d66151c9a54bf5982a2fd40fd8b6c9b9f0144263432386920ba419148c38936230a6c2c6450b952bae03b82b915d534366c283491a1923be23388ee9b970ddc0524dc181aa0192498c2b904b9228645089309b6f03a42c54dad8d4615043cf4d2f8e2a143436f4b939ada34bc738460188ce21ca2fec5fd0c022fba5becbe3172607f45be4cf383ee07e467945fd9b5a2f842fe8be69b5b18143058ea88c033ac43008eb89b4b18347584329865203426d1c03b00c5366e01583c49b3300dc0414d8181ea05026b9c0f502d135c61f491829adf01440954d6b8b7e082a163d4ff058d359e1e2802f025535960bb834c8a0f134c2834d5d806e018a6adc0b9019a123269dc0191a75354e60394a7183106ce0d994689a8b014c01983b7041534ee01783c49a070c048694581806200bc2c04cfb80de0a6413093a299df1fa43a94ceb8b3a18542e24ce783ca0ad49fb4ce3801600443954ce185661e5498a4cdd8c7a195266bc3910b11334e15e8222998b04748c54cbf89fa15049e64cb3996619b46714cb3a82e1b2a333c6a50ccd32c626e919e8417014c1054cab82221322652c5370f3d328602989248f8712943e147f78d761fda32ec29b0cb932165f58c6f8c762eda636c6bb23ea20f2634c1a300ea03a4a0640898712117c03881970ebe4f1c125943d2896103ca5881610111318632482d683d307a411049f788ca27da62ac45909a627da629c077056a0342628c45f07120f4a61ec10713091d8e01c876298730dd4382441b81ca11ac21d8099003a106a618cc310fb12546a5391d912a130de35c91f50ed930d623381d310e530c63e483249857047c476432585ca0c92602c3e32579300632380590b910b3614f82cc97d302547724bd98c923caa4a9c63912a52f263228f5a9347035c4d14a578c8e295a4ddc6eb13752276379889c97731a7ca57448f81ca123a5c2c229226521ce2ef887300292dce1fa803d00c5212635088488adf15bc7c3936e95eb14d43c945638a7e158a1e1c05107852bae0749482920b04644824ae185663f5256acebd0c76383a568c29505260b4412e4aad8a9220f254ec08b1ed52a6605d9476952b01cc03c845095131a34347810e8bab02fc060835b0ba929fe2cf83b70b85003606b800c94e3126425d47c589461f12535c41f015d295e2d081ff0b89292684a825c946f068c3e244778aba11da429c8531b1d285e920822921312846019817126e127b62a6888484eb090413a4979871e25e431249bf970e2e0c1d18b8493771bbc3788d3a935b0edc25084ca8ce319c49b748aba4ce22ac905492580f224924cbc99724d244541339214932f265c130826d2219265e87c8263241d262e19f832492f34eaca438263071525ae02189ac929700b47804925872200ca472c41f0b3e0e442e448e181de050246bc2b704b922e63158248913b00c401687c527760334446cd4d015d221e8509279045a4922290c7c910da14841924853867a354a423c33f06c9210684883e324f9207694892a90e1a4ab23fbd2af110e3d9237bc6f722e51f8e1a087f68c2f185c82f91052401185e3f1861682771abc09d45778a7615da3fbc3491a2115de23d85768fc708cc11390708f8f42943e1d27b045a49323c7d2df0066049c264470f812a113a37bc6f7238d1bf619e8a7e8def052c85546b7986a2b342a98ac289ef13dc3e346ad95aa189e2a38aca8c2f48e488290888b030bbc1ca452780a204c228ec7c31139041608181050d39146618686e0894b129491c8231211112be4728c94895b14d48b044a5845e08e48384351996a11ec653434f869e0d42243c4a5090e13ec2708aca894b387c55f84ef1b49121e6d984e5153907b640181ec886733542768ca6879305245df41ed804607b4368821d079210cc6138505149910ce27684f114910f261e484331b5a1414563443388661824282898b14c110ce2c886ed193a1ad453543c989da13c454d421da106386c2788aba83db1b440f68c891d7a374467f8e911d86164428c8d8a83db008c26e808d043a0f24346868f03da13221e4c08d09ba3eea10ec21d004610cc627421d811a1c5437990ed0da2008c26e821d0792121c04686f321da1c5446b88470a8a07b426484cd073a418c2fd8cf923aa210497687f68793137404686f321da1c541e484878d360bac1768f3d098e0ecc22193330b1612942b343c989ba023437990ed0e2a370446b816f108e159c0f680cf08ea1324266835b0d1a1a5c250839d0776418c1988cd30bf608fc2fc88b913162bd210ec6d10046121c1e48487011a1c5426e821d05c21a3c36f85fb12ee12bc653421d890e1bb4350821d03fa12b42998c54895b1adc27084fb1581087625684af1956087464e44af89c213ec53044ad993e13846664487a8a638e47138cc70b221bf21e4c3c9158e)) (q (ReplayFast.packedGroup 6 0x342e1ee942a91730a9445c49838b9a260c66ec76b21a5260e2ef90e913064362611c06f04c24e82003c00707a530763fa847c981b03748004b27a80e018a234c3dd1a1d079e2348b2703ce340a5fed31921b11f5613c8ed288d3069c86d433981b640020f3c1e721d211a480041e781964fdc0ee81e521aa079c3ea80b90346069c867833921b6436418f8dcb21aa434486b828d04c22db2593c1a521991f5680080b901964fdc0ee90d10466435c16e900121b208cc1bb90d687af0f5c86e4469834a069c86690db1a06436405c80cb08d2036c5fe4469834e436c15581a921ca1c3423481a3219e01b40ca80cb0ebe1f54593865897fb4c5c86b4bd799ce01bc86a4ba184f20b625c0c0dd026d2dde07390d6964f17341114b2190c208dc3f7d4b521a115962e68b2121c20ad486a82af21ae0af487482971fd61fbc2b286588ad715ac2464565819e032c38690e50afe1592590c2b521aa01bc15790d7057a43a414b80cf0196037c22e875f0faa19643868b078ace4392582c2bb0c22434a55fc30121b52a2e146826104662dc2164c29904c20b22519cd0921d1286e26c8480941b4f3c3ab85cd0bd60f641f790e694034e5486849b187d20fb4870857921c50e561ca8fa08f63067c0cd87b09137435c11980df053e1d5c164826121a90d0e1a1848290df3edc8008849046600ec430486386ee4362430c0dd00c921261f490008ff306740cc87b08a9f184486981dd01be1fe44028861284e119c1f4848306861734110434387d2119c428952707b20d0c86f854f070243923ffc87d21a11f960378d248f6328348664613845a4002308d0010b13037c154822d07d223ba2b5c43721b9154618090cc8703065406f845907020f54a13880917aa120c21185690b12085c01790cf032e12060a290cc87030e049954435940243321a1c38321ba002c1c082cd21ce0a7c06f84590ebe52b42b587f50faa1e8c2118483068619542e685df21a6120486881d50eae43521a1c53b07120e0c7828f090c7610d2166c7b10686154416643438686154611c900086871ec42e783e7053e037c22c8f051e120b2443183d50fe6509c3f287ef1012184430989b10cb233745ea84830a762124444889b0ffe3db4a1983430aa24e0a431c29f01be1ec416485cf07ce1164005886f07b21fcca1387e50fde2024a1986130cb233745ea84830686154429d886290df002c14f80df0f620b242e783e708b23c1450d880910c250cc5ea84830cb2337429d854f0d720d0c4374a1b800a037c1f3874100ca40023d8c5cf07ce0a7c06f84590f5a1ea43d894270ff21fd47cf83d90cb22f5424183810712153421190df0b124392506cee7219d28060ca94688bd3177c1c1846707b517962f485e48fb737c43ed917893ff27fc85983e9257127fe1ee83e3217927e6686833d1a91273e1a08d0c90a7214c60683491845214e1a0833d18391bf637e8a8a8fc71f8c42949c58692342a4bfd01f029a40da4b9c8d5157d258600d80990519247e48f8961160e047458249618232046c5fe491f9496286c08f8a4487ff03741ff8bd692373b34003800f07a5245e48b9225249a08a48524917922e08c4115905e922f480411b907091ff0cdc0d683308f8f28b45a4811d1641129625287c691ab28cc8ed8b26914308ac118906a84874504121902f045a4562121c243045e40722ecc5d911aa01a445085d911aa01a482e48f597022dbc5d048d58bb208d411b822b20dd228611790588f870fa41ee90b684170f1c018820a8d63006c01883c68cc315042a18ddc8ae718ec4e743618c8a0ee454a401f91fe007a1aec8a112c1091603980770e060a4a121c23104724542060c26704c64522044c68f0d3217ba03fc14b22cd00a6360813f1ffd007e0148a15003e01fc186401f803e02fc06180b501820ca403f85fb018202d416e87c3123501fe2fd807f02a623ec48f407f817e03042fd807700ea47f41ae868f00fd01a61188239046e47fa014c5fb11aa00a403b80750bf601a448f91fd066e0dac48b868f11ea2802034d2d9005300a403480c1017e01dc03a85fb06b60d7448b868f140201fe1b688f4805301a406080290bf64fdc06080bf00ee01d4358835c80fb38c403e900504c2402a03ec26304ce4172034c57300f201cc034807700ea01f43308a0d12fe47f45bb8973067a413c840900f214e422c81e82430482091406b845f0712065c07a808906c24f2420493f500fe05a2330c5730cc2245c4ff4661818603043309006922f174c4fc407d80e601dc8fe807d0c8e0a4246ac0b5003e02fc06180c1065219842f946b18d1e1ac22b9c573017e009c00b802913f2174c46a8145122e08244e2813f045640ca4fcc0c10186198c0608029043e01e483a80771c6641f42e789f8938b174c4e24e33a0da18ac83e4865898a0f1a2b9ca150bf61b0c06180c10ae646f2329c8650ca605b2718d00920b609b483f4e2d8c8a3d2a715c90b05ed38a632285c280b30ee402c8bc89c4b1bb431d85430f3d26d631c89b49c474ea44a94df78c1637da69ac647077e3c72672c29301c60262173c5a103fe2f2208ac2e7022a0bd2638c53d0f3d300e35a8ff9255d2f5e0318d350e8d2e365c68ce503f2300a5cfc053173e0f1a5bacb7517ae31c25e1d3eb1785388633d82f290474f3c4114e1d8e16) (q (ReplayFast.packedGroup 6 0x440f380791fd2434c43182dd0562436c18084808aa3079c8b28f1e89ab43641b58abe87af033c5fe43719e163c1c1bc90d884630fa4430416d86e2436a063c0c70b9a33742e980c7a1b205b411880c7299908c602b90d300aa154486d416da00205b411882370fde434a0b6c3d721d2007c0f3816d21a6135458380d082db007c800801103ce3fa4a5a90d10bd205140b645e9a0020fbc01d84550022079c77a806521be1cf423893cf21ca286c1ec44d58552400422a84d50acb0fbc31044d5a0021c940b643d7803e079c15980d103ce007c01090e1200211cc86f9527299e1d1ca13807108ea439422a8401181a0acc1eb90d31642400401d87ee87af079c7ee90db06e20d6a1acc2ad17410d2ea6e90e484af434c14d8c0d08aa00440f3861121d211cc23a90df21ca01c41c488490f6250cca138a1b07a50956874847521ca303422a81dd03ca434486a82990f62308a123c01103ce134c24041d580760a7c19c88ef00ca434c39e80570f36079c14f81d511de435462990d28003095486b90e708de079c0749001000208b486982bd0bd61dd2000c25d21c60ce4237800104ae435439e824721a60af4a72425d81d211bca834257a00200440f384dd07da019c0a28fbe848f00449ef93c50b9a534486683011406436a000d00101d211bc0f3807705722bac1238001219a24348718fbf09a6019c3858c5121be196c2e6841907ad09562378f0b1e0e03ac159848d042343640758d8906f2192416c416d82da433460690e103ce0fbc06982111af2439426c8a9084230ce443190d682db0ce486b8c0d21c2079c7df886328b1043e2c2848a804f0fbc7cf402181d63432008c02f0022115422f8dca8023008401381e7021e4394108825521d211d40688fb702da434c424802700420954874810f21ca2b8486b825d200219742e68725219a095c00882110ebe1354502819d1a12436a12ec25521d205b4869810f21ca00840138ae1200208b486b42558422095486b8725219a05b44b690d284ab05b4869810f21ca08440108027069640042c490e0842300440b690d30e4a433410890e90bbe0c0486d82b1056e435c86a8613160a4f148708797299e3f8c2f490df08324372108c16d0ca5004608790e50e4a43340f384d321c60044606875f21c2033c6a840118e4a433426990e302da434c08790e50042009c008819d21b615ec205900121d208441a590e10b12435c7ea837113c908462bd80cf264500460b690d30aca436c00882b1056e0afc86b90d521d201bc0eb85df0c262d1a008c25d02da434c86c856521b6043c8728011219e095c0f393c7287a28cc12a82110c26435c1b5835906a6435418c94b104be0b5a12ac16d21a600448678257005a1f9439590d503a60cb43b2835921a2095412f835f2746435a519c5cd0bbe28ca2b2c725219a05b4681425d821e439401780712656437a0b6c25d02da0abc86b83390e4a433415d90db033a1592205c4750815349623893228ebf008401381e701a63034068846d21c1043e016810f21a64fe43af90da99c71c344e8475f821e434c6a490d706721c94866819f005a08842b293f6821f1c94866830121b6043c86b875f160f1c9486682b1157d25b618090db0ebf43641b5947c89ab00bc26a410f821e4002332c5df0c260052087c3390e4a43340cf84d904ae00bc11680150bbe174c87490e7021e135603890df08e63532087c725219a095c0cf90d909b203b47668fbf06023ccc86d401589aa338c1ed40118e4a433412b806d032e043c869801521ae199419c85cd12da439426c84650ebe533c1ed80110c261caa4b6c027002a435c4b6802103ce0ce4583814301a11df669290d2802b00548748021004e079c159877d26f62c1e00a90e90e4a43340cb806d04ae1154239847508de1d7c86f90e521c2533c6ee4665802a43a439290cd032e01b412b90d706722c1c3af94cf0cca11cc23a846f21be43948708ddd8712136442483d28ccb079c00a90e912da009c01086649b97353486f4b0792da00548748021004e079c22a86658cca0342544cd0921c925b600a90e9021e194e8698725219a0afc55f4015821e434c39290cd032e095c2ef8467002a40041808dcb21b5005608790d30bbe1c9486680ed0042009c0f3801501a6303419c80d121c2435c180846d08d6436c86c90e521be0dac4b68652802b119c08790d30bbe1c94866819700da095ca56875f2766533c54490d70c260054800801100060f6c09f93fa95131c94866810f21a6436418090db08ce065c12b806d0ebe533c2ef802f06d6400416e8d89017a43846a6952721bd043e087816d805a0882087c02d27f2436c08790e70bd643a42338725219a065c036825701da00bc01681e71a92435c19c93f719ce4f1c06790d527b60c7c6a690df02da2c1a087c72502ba17ec08782bd04b9043e54480890bde1a5c0874dcb85620adc86b90d5067208b43f24d49855e0972692c7250aa11df6010802703ce034c60680d108de4382392c1e728d1095e14b802d27ee095a12ec02d27ed095e010802721a60a9c14d90db21ae269c86982a921d211cc86f838908ea439415090d50536435c15390db01520a5c076802d04ae097413c8319065a434486781d302da1df4392803b20011fe63fc90da8fab0ab43ea4d0d8566520a4b2c28712c9) (ReplayFast.packedGroup 6 0x15ae05d8d288acb1f1c2b2811b023e29a22b2cab70232330a2a8c0e10139153e38c896689ab0cf41a48d58891703c43b1448188c23eca21ac04f0096064a201cf530805103e0808174881704040d1817487b3038404cc0490131055608c8155127e23b21ebd4451be90e562ff860717c10ce60fd833905f10e0679d85c686e3210c3da89570b6108de11b9265246a08a48654237914241f411b9208869719cc97e43438cde19ac2a08f44867323dc2d943298c920a5216ec02f003a04aa166c2cd0236047459142cd9696046466342c985922d1408c8cbc8593046c08e8b1a80af01e402b82bd25090ad603c84711fa5015602a911921f60984887429996d2046467f42578e060dfa12ad1bf22d6052c84f424b9c92153473b42479cf60dbc74942259d32152475d421f8c92123201ac0570069086e17189048423191c2e44207893620820f3d32f287d07561208322839f0b8c662887925d506c622584510343039404b416d8de64e2209bc6490e1d03ee22d81a11055031e15f8fd6816310fca0d40a58dfa0d041a48a7280cb116c06c84290a4605a43c193f504961d3c20780050109015602a926b04ce485a02ac26d04c64842000c0550002039c86b829921aa0a7c874829b21a602c439290cd2002019439e8a0d048e1364871840b21c9019600080e721ae015414e90db0536434c4378a0080ab000402a84591f6d015602a889521b101560008b770e4a433486d8d030e4a433486d819d0002034c032882b0e7a02ec43e805521a1019639290cd21b62f5c68140618af6349202ac86f000100d60ee8394802317341ec400388d6073a000c05521c2000400881e7028a43340cf930b21c9000600881e7028a015487080a5006a434c14d9001045a0ce400185cd00c243a4000856510d6119486f90e500aa43842bf8d2480c34004052803521a6433402a90e1053608b419c88ef08ce19941f684d921c643942bc931c80074334052803521a60a6c800822d0672019487485df08ce19944fe872b1056000c09f806080cb015487080a5006a434c14d9001045a000423785d313fa21ac43490df21ca15fc32d90d5278a4f7c39e8eef21ba10dc2454055814a00d4869829b200208b419c81e70b12095c1f4845921d218842e6806521aa01dc15c80d100aa433406388a31056281439e813f00cd031e0ce80fb21b5019601a90d320020294116829b08b20ce41f486210b9a162487482570022019486d82bf018e03ec86681b100ea433c0cd834a81f7067c54440c7806a434c037845920020fa4052829b045a0ce400881e71056281439e8067027e1202032c77d006b029419c9001006a0a5c15e82b5057643a486a90db00de031c870845d07d20b3403290e721a207742a780fb0b9a196432a870d0c56439486f8fa30702342c86e40fba002029419c8035056a435406390e107d2019439690d080cb00ec11980650e8a1ebc16440c7806a0ad486a82bd21d2029419c9001018e439c11c80fb21a21eac164862b0f5a437c3a084191dde437207dc0a5018e439c800823900ae00440ee80fb194243741fd8bae81f702948008239006a0ad486a82bd21d2437c31583ef1759031e06380fb0832437a07dc035056a435415e90e90c56031c06780a5200205b409b90d101f607520b6d0010466434409bc1dd1f45031e80090dd07c6031c01a82b521aa0294160872d15164342063c035057a43a423382b521aa01bc15d90db052e033c05283392002173410d813721be073c86e803d07060f8c0638ef2826f43a486a806f058240043158389018e2eb41f190dd1f464344146826116f1031e2e684670672400400881e7046643447d190dd07c60f54a13814528660674866403580ae029480081e7006a4384a0790df040e00d4870805703ce031c872846d01a211b4800849113622422063c03521c20294800801103ce031c1f783ed0002438c874816d053e0ce478687a903ce0a7ca319458818f117c038803521c2015c05283392002031c00090e9053e1ec4a1781370b9a00ec7f390d082db067c24040c7814a40040f3801f01a211bc87485cf053e1ec44354035806a40048738401014a08e45d74035814a400406385cd0bd643a414f816d006a081e11987fe806b0ce48008231006a001401e803b10a2437486887f30b7e07743d78225040d05b622c900107d20ce439e8747279e1fd41a140c7814a0b0480081e71fce434401d823304621d143d7889b043e09543ba40a5a1ae260c0638f0b1e0e0f5c052800121d205b424682dd0422108c2339001055a43541b884390886437c86e862b07c610447fd83d485bb0e241c1856b21bd05b630880a507ae400416e90df039e43741f180c707ae029416e90df039e43741c1800121d205b4052900103ce3c2c783822905ae259486842dd818e029400090e908ce0f5c4c1838901f60f543f6943d05ba0b5c156825f21aa075c45c416d88ce21cc61a81d721a21f5486a40fba0020fb4248858521c502961eb898303ce43842f490df014a435403b8f1f1fd2434c2a88055219a400419480fb054e05b2194c19d02d902964c1900121c217a486f80a50652434c15084d5086a03ea194c3d703ce015c1578328814b17a486f90e1014a184698d90d2814b260c80095270fda50f40eb82a101f6029487487f911720ac4a7145e987ae)))) (q (q (ReplayFast.packedGroup 6 0x4ea59aca691a092cbe6948b2f166934164ab88790f6a371465382e305e607ec5d749038f5a15242a98da889fb13f44814c37827e30da636c13f0aa631b2654cca9012a33725d4c11f277d255e35a86ca8ecb1d946e244d592ae13546824957867a255a51dca3b027e2ea212dc1eb04b5225669d899282eb04340ba840f112914b629a8d94830f061c296415589d605526a2c4f11b5d350662984c89a5314dc2a18d929a4b18dc9c44b2f8a6a2cba68cd203175d2cde59b85430a7a365259bcb370a762cba686c5552389342e05e80cd0389337626484a3146d2e0e8da919d046640ea51bca3703252dc65b88b829953132426684a3094228dc66e4c9d9952296c2788c9c9a13371c54b84f11b552e9e95781f1174d340e1ce8667a702199a677cdbb152613c46d345818b020f125b8c1fd16e1337633a83c4982b14c460a4ba7a6ee0ca217fc2ff174d334e1368b7081c72eb4967409d81c60272506c13f2399264e4c98a0c918b264c4624a9193262a423d5c9930f550d9e4c983668703264c1c042b593260ad2650c993194100864c98020818f264c0634b0193262c02665c9931e7533264c98d4495d7264c5754b0d93262c32634c99318d12b864c98ae09423264c5084925932624921a7c993069d1e3e4c9878e873f264c1cf4cc393263dfa65cc99326e1323e4c98e2c879b264c1e64945932625124d3c993134d31c64c98f0298cf264c64740d193260342019c9930065314e4c992de975b047c08d8a5a85ff0bfc5d64c4b87562a3261ac6391b991d963208c2e8cdf1c2c0f6436386c608fc1608932868f19247b1405d8a7e0eac3b2866d0cde0d1c02e4c31823a2a6a271c4e31b5d309e32480950525308e96292b70a4647e24d0c3bf1342132a607c6ef1b7130360d1818b0389302e1d984c6980b039c6334bfd81d63fa25eec38307592f5e0f8919e97ab49242ef92ac920704744814ba18d760d245ee4b8d8d52191c2b04b79a2a240841149148920f241c8b14b77a06a089c8194b738452469a5a7cd2f0a1a1a342644b478c8e4e22596c6a90c8e4c4a595c2e307f92c9695985d324a52bd63778af496430b8c45c4329812a0ca2583c64721d92c1605180628ecb18fc3b24aff898a149a2cac6c30dc50e862ca83a08f8708cc83c467580a219d21ccc7c3180a4302044c6990d1e1a5434d85f50732022255fd2130dba485255ec5a103ba1712559cb7517192a4603a8ee0951729a47e64a89984e30942a9886a94d329a4539c8cd1b8a29be3078be094d3374c6d28bee9237098487a400789a6246c0058006946701ac03890f2946305846254a1b85863222507c06f00d601c48844a0da5be132a502c38308ce50a2501cb670c762d024b6cd89019e25b2500c1a90b1527fe29d8afe93ef14142768ac885433a5c72f854d1d6509260eb82a1049101fe03f909893631a942a0811f2259225e44b8b410a7a37f2462c0771189264626887a8931b02e40668490931715242a38db285970b2c5ca81f903f6302a4c1c543153d25e61668a2f023e29b24bbc45d1f150306060800092e74cdc3d4416580a605924b6c0eb092119ce3398ec2909321247fd8c5092cb37b434b8bc8921b057448649598a024f924abc3411a31005e00b8d9a927f38e431d8de0921b30c41b24909965a325c08c8a86920b40940a7913a91ef18ec65a48d591aa25cc5a78119199523be31c870c9187347c31f8d4091731ad49df441782c2105ca5348a383f605ea164c2c91562047c53148a19b6e071244dc89b164a046c08c8cc891372af4518811f14dd19c619f867113150a6614c8aee912f14ec2a18b5c83b3035c0ec48959a76132a151c2a7054648da439c3490ed921be1a4883c8f870f9c3e142758c7a09d2435c535118521a63058e1480d301a46ed486588ba2f520f6c5a903d9008e2d480228f8f1bac3e348638a823cc2006c1990019212622f934688d31164234483984fe4de2410c1a528b11ffe9ec89788ff303546ae47f3806e37022eac4cf13ed00ae01585d487b306441ec440b8316102a3f7c0e516e5148637885208fdb18e44ac47e58c7220e23dbc45d0f6d0bee35c82fa8fab18f44bb47c78d4a32e23d8c641112d09de32082768bab005c2ea47ad9b4e36f42a68db481c3038477f457581c215d23d5c04f26f91ea60cb8d808f37098c6cc4797809a0e4421f83c486e70dcc38242b985723c823c1c9ff07da0f941ef90b08efb143438a858a86cf04a409383668eeb0aec11147658a760eac27a8c0e8adf15342b74763867a1d3a2cbc70b01190e862c7859707411d7e09f875e87a31b0c8038fad07a217823afc34905d230da3a7c2e9264d1cae28684c8821303fc08484c88e4b19249c4470f8b3a2f22386c69f1d8d1c2e32489668dfb1aa44c646e79b6e12342c545b1908620442d886f9264119ce75c864f1d7919960fb81f919e113de3218c7083e713dc0f98d9d156613bc70b4589898a162232ec05110c9073607381cc82ab04fc0aa413180a213149a18130835b0aec0d6835a8cb716ec30c46598a1a1b9a32ac6b50ca71a7c507462180860eb467780848c2719040fe88430f6a38842d84611823a31222ffd20124320c048ce45eb8a764f0a2f4c119023a2caa0bdc2e502f516ce2f58cd28b13014489783c68af3036401b89912a4d01ee03d82631155) (q (ReplayFast.packedGroup 6 0x73e01281ce82270ca46028c26804b044c01286c7062a074c00f86b50d9221dc40d87bf10f21ed443d869f095234041a08ca700be426466a946b1ded12a617192af11da07c408880590d9a18ec57a8e4d0f363a4a089c01f0d6a1b2434f8b9112322ebc5e283cf02250b6e95781f10c8e0b6c1b44025804a074a16dc2c10c2e339c1474025803e1ad436488790f6a325c47692af022207c402c802483a7074c16d801f15c61ad436488790f6a2d844788cf083a70b6c00f86b50d9221e43da88430dda18e446884a903a6282c50e8dad14bd074e254801f05b61ad436488790f6a210c4688a0b0c721bb466381d3164512a600f86b50d9221e442189530f6a1bb425485ad14d912a600f86b50d9221e4421895311a218e416d87b50dda242435a86c910f21ed42d686671646282429b8fc485b70b6c571801f05b61b1c18a8e5f027e187c68642db8952007c35a86c910f2210c46881f90c7237dc35a86c910f2210c9d78c0705b632d41cd81ac8953007c3a78bbf09522e423a7c74f1721287e040911c8bd3287c2f48a80947b04a40938cca947701645e48129024e0d846654a33845a49ca511c9f3124a04da505c1fb095228f44788afa94131ad436488830fbe0da435a86c911021cdc09f815904662e2a47acb6f11ea07e45fb497994a60ef462642cd92f20b3455d4909992e242447649e993d23902254c63925c221dc37686b505c612a490649ff87c6429216dc63905b5038e5d680e316250b6e64985911c4607c41ce82da8cbf150432f41cf839e35a24fcccd116a623c456249cf98a60944505479b86824c9a089c8790f6a21dc957811311d9199e66a85ada33e0e742d6866689eb1a94712405d89ea0172335c0d50f350d2e335834a92ef13a460a4945991e239e2cf8da4903f01b451942c58dfe0a54162829288071bc420145198e2a14623eac29f12ed0f4630a83d086971bd41a5421b8d6a086a03dc2c100f515e62148578891705442454065833601923d5c6f111cd008e00f86cf10ee1efc7058023183d1d8e5228fef14b1044e02282e30dda044a16dcc2705b62fa2011ca530046316c3b18c168f230b8c3ea474f8d9e21e43da88430dda164468189528e4314dc6574087810e4aaa343c9310be516661d483a5153d12a634f85911fa212a4397449d8296475a1a1c5370ca90a9e1a4874e8433007c32a41d38d3e0d0c65f411382261efc09f93270616074c15382190f221c842cc849d0e5d073e0e78c9685bf28247b689f4839f073c6b64285850a0b7a330ce191789042608494d08cbf14fc511460396ce23c4574431b8636198459f45e18a862d822becbdb09d22f12296c52d169614f4717452d8a7215045ae44b385c6026a255c57d1bc2150c5a54321939e27e2044c6870111092e12585491ca90c6e3308b488613358c19e8d2085ff27fc5d9853d15f1007e00f8602811705c45088193066e022c2c3837513ca2512115cc0f2859026e2a0811f0979007e04d84b309561b1c00f85fb04562cd42ce864714ae172c6f98a7f03e21e3c6589422845712cc25585fb04561784597809b04560bfc25985fb0b3a37cc0f884ab14ae007c69a8c530bc2303ca118d5705c64abc40f87b30f7a1ed43d587bf11061f641a08bb9175d0bfe25585fb013608ac32385e109660c2459b84ab0966026c11585fb0b3a37cc0f885e1181e1a7c17f942286131aac36385610626099217fd2af0f7a366c37d422b896606b63638b34813714b425986c7166a16742fd830901361a3434d85f506360cc40d68336813730a45448a3f0612508c29686c7095612cc59a83110bf6178400f89d5233e08ac088833b135a132c04d83bf1dce2c34539841f063607dc17f8320861312ac25985fb0d8e2cd42f0852d147e29bc26a8c2904570b8c35a919f0cbe0c241158a3a8a5b14b40e08a888a5b28fc25585fb09661b1c59a85e1289a14b46da4c29896630966a28a9a951312cc2fd84ab0d8e2cd42f08b2f147f1a7c2598da9181e22249b184ab0bf61b1c59a85e1151230a451f8c32951312cc65384b3181e1a7c6d486fb0f7a50fc5d74a73984a14d46144a6f993214d464f4a3f951230b2259c60f147e29bc2fd84b30b3a37cc5eb942294df183c51f860f095617ec25985e113e2400c5db8fcb17a51b366f48e1105f637d2012cd871abe36345438d6d004a35da32fd1c9258d17862ce8d9889c733e46038c9103aa3402259c60914dd12ae2558da10956183c5df44ab895612cc27144ab8956508a259d42309f212ae53985fb0cbe1ad436688791022467c9e981f1096612ac2f086451b01197e8228e510d6a1b3443c88110f6a16749e686370b8617841ce81f10cbd36a66e6863d185d369e37886ed182d36961da8e289b3b23dc67c4d9b9b9a18ec6cb4d99877238a26c9cae90c7a29526c0c557096a14fc6fa4605a5ba2dea301c603175e18146e446038c1e180c5f347ab9d7e18ec70845cb80320efc2e585fb14fe1aa400f85c30d2e1a4434587aa9af30fbc1f390289a93352405745cb803e17ec2e585c5077e332a6aec33f22c12cfe29f8b3e9ab314ec9e6459b8172166a6a8c08d146d352618e87fe947f13b42828a3e9a53373c2644d058d5e14c42a493488f571eac2654cbba092297c2788cba8687046c1a14417893614dc20b4a318a6e28c209dc54d09d2) (ReplayFast.packedGroup 6 0x4c00f86a90d8e1374364831310f21ed453b8a9704ae51ac544943f15192a5e1328560951b290c4788b0295132e445368cd5027e2e0a542d221214208cc93c4a81975e2e4458189f78a0a086a26ac9f7184910365c984d5079e0c82154c2a9081929fe0fb8c0294ef301c58788f114a9286e2759386942f285c90c4a0980be4032420c84117dd27e65048bea939727e485648419436362a2d3c1e30b4d0a160258284843321044e5411793e2045c10c4a6f94de2f8210cc9bb043129be31f8bb68c872dec3218bb6908314c429d8bb08f3721041f4879a947f3af431c8eb0905320a446444038a6e100a4ffc9ff253527161d18aa4911f1a8444749938aae3782373ce970c7e37f2118c9931535050e373814308da29ba01dc03b0461228606091468dcf1b9c06688a08cdb19b451f45e38b1e178a173c2e70a8214cc5ad4815902a2f3219ec33d0682271253acd71205d1a1e58f868691ff0cc447f835a94e72a3c6258a9694df28040e24a6386920d046834a61a30a114252fc0cf2299288652f8eb0867b34fc19e8d7c8497092c5104a5f8c7e383a52ecce5051d296e1f6903494b32aac31f8ae294834ac41f490aa947f1a848d24a3983221142125c24b1d12151c7334a2184963a6a28bcaa300be2ec2043c61f14d2021a03fc07f2375021e28b808688db11b4246449da30e12748634a1d8a4642ea505d01b044e4072504c63917c127e6823830120f5264e4c98adc9233246483849e980a60f124e7c4c706c2314a4d6c3470c3d1b363668dcc932711ec55545958e2e1652453d249029e46a2317c8a70c5d262e1ef907292f3174c2e7924e92eb174c2e7907c92330fa492347c38f8649b4833822d24291f0e91e87c32409242683383e924590f1e02883c6920f242411689069213455c0a591ac91334c4c44c420b8b7e082a481c3ed07ca41da46dc8db20f123ee83c83e924b5236e1f19254916b02ec06581c68f5b535c0e342bf857e51fa3cec9030f5a262c6e1479b87ba42321ccc8db07311d8e39883dd0e1119de33b9131213d1d3e1dc848886df19149c4424786de091a317c62f252d1ca602f81568e43185447d46cd9fb23752123ce591d4a154c123436f86de1e74123467787d20f7484d464f819e5152317c3e3214110f61d4843d1e8d180e99c841285cf389c29b8b4a81cb01641b083b90c8a26b44f0804b13260b9c04b80bd01ca35349a644ed8a0a13b456241d383a6150c39045af8b5e2c6c2998b168b5f150429b8cbc89af0ca449989f3026e077c03b805307223284508913c892713fc2bb849325c507be52b81ff04a217b40f7407380ee01cc974449f8cf212ea1d6c5930c9e22d21c3c2e317510d0e1a184ff09da379a1a1cd9109d236520fac6c70c39074e58a853516350456591853719bd03ce317872e804b1bb42c885ae8027004c0e98ae880471ad437686528027004c10e80228027009401181d300261ad400f86cb10f613749c5863d0e9e300c0f889650d3e03cc2768aa115ea2b02079ca8d15ea2a4a009c02303a6004c00f86b509ba1b1c1a184ed144203cc6844013822a074c012802303ea004c8c88ac480271ad400f86cb10f21f2400981ed0ec507d600f86b50d9621ec34f851b03ea2a9457a8ace83eb1ad4365887b0d3e004c52e8af514c504560e98025148e2a0c33b8a3881e71bb436386390ca614dc67784ed158100960128023003e180c3668cbb0d6a1b2c43c87b501e630ac55d40f38d8e135a009c6b50d9621e43da88ed1806011417193af0dda1a7c31c85911eda3f440fa80f31b5a1954436811509ea14dc1c387290026127c3f484ed07591b36366874f94b613b453046cd8d6a007c36588791086137417193bf022213341ce89530d9a0ee43a784f5154213b4546474f944e13b451046cd8f6a1b1c4fc84ed1a11180e011850509e2009435a801f0d8e1b2c43c87b5193a23c459943438d6a1b2c43c87b50dda27e431c8fd1073a133408888ed16320d0c6664025804600940e98603043903ce02286cb10f24ebc376869f0b223db47e881f510da03cc1c389751385180e35a801f0d96220c3ef88770f7e21e43e487b5108621ec26e869f14da0b8c95788ed174e07c40888ec9099213341ce895315c6191c1df8e0d05b629d453b83158c762bd216dcc530d36273c128820f22360cc20e9c0230a0a3512012ca87004614142788d54804700940118a85148233e400f86b50d9221dc3df88790f6a074c1a08aec8047008c012801f0d6a1b2443c87b50c0633e2011c2db003e1ad436488790f6a009467c83bd004625e4a1f8bbc8047007c35a86c910f21ed40128cf9255e07c401188ed0222016416d887b0d3e27c43a7943f1905008e16d801f0d6a1b2443c87b5004a33e40118bdf287e31e216dc02519f21b1c00f86b50d921b3443c87b511061f7c3cd831505b600945f5479b803e1ad436488790f6a1b3444187df174e21ec012869f0b061e6c3338e0315ea39fa3cdc6cd003e1ad436488790f6a220c3ef8ba7004a160c43d869f0e9f2ed457a8bd08d9b00946c3466783f64aba2d6c13f19a912a62df89f2804b009400f8a8714861ad436488770f7e21e43da8af1068229b40e9c6b5255e1cd411392c6839f0b0c62e4025839e009400f86b50d9221dc40d88790f6a074c6808cd505f6337a0e9c3bd13d1))) (q (ReplayFast.packedGroup 6 0x305c62d887303010086a8080212a2a04da129c6890d01021e36382530b520c4c043414980ba07c4601805d03e2052435a92fd0b2233e21a5c0311f050d0e1a18d010a3e0efa1a1c34319d9094e0e081148493177c9284115822a004a0e9c7a30491045646681151a02300c0fd8bf08303382c64341158a06094c0e98649022a0604355854f09ee23ba0c0cc950a0621e431c86eb0d420604296879e8303045412981d30c920d2c2a7411588ee1abc2818fd1073a094c64a81d30c7221e43e487b50dd61c346d6818109ee1c6497c84c70996137408889d5022906066938cc7108a0604a5344778a0618e423b8b228a0733e464a88790f6a199c5f5425384a6325443c87b514ed094e357825319f233045c844e3992a21e43e4825309c513de27b85310a6e2d7227bce7b0a7a2d6a1a5c6c7062604bc1668f2c83a716a41a5860b03a62eda1a5c34b09eb12ac0f88c02869732d40e9c4ab03e2074c31f84f51965074e7c9863f095607c40e9834a89770eac25d44f58c1206b2255c05d0025124e32f898314490f262cc8a72877f33549a98a6c876f13246948d67098d0e6e1dc89ce870f1284605437ba61602bc18e87ff274a20fa1b8c6ef1d09061e29b818685931ae42b7422b82fa0b220f7c6ef0dda2f420a4c63f1969045e7058b7a80bb007c08b805d06f605246fb8bf0829318fc708411780ba008c759405d80ba0dec0118117077e05240f7839b176d05261bd805d022e0e1c69e886917b5045e0118e05022e14ec02e8387192a21dc011822b0e19045e1c380231d2d01761c38c9510f2210c1bd80230b0601741db84930d5e1bac1b885910292045a1b8cc9510f2210c3578e9d17d614ec0fd81490b6e0dc433c839d0222132c123869b0e663a2a1dbce05192a22044138e9715c60a8429d85030ae101760118583070e325443c884306f613d42558c9510f21abc37583b700ba16441e444f58046381471a8eab1d2e3c4c74044ab976e07ec4688371155204746ef4493976e07ec4688e08870f07041c343b78a7e0eda1dfc63f073629ba1c3c37b0046160c1c383bf1bee2eda23bc6af16063e145b343bf9bee1c342a18b02870f38142f08386876f18fc9c2439b90d2347a1c3c6af0dd6160c329437b86f6340202ece9d1c12017471c437b80461b1c7ca837b192a21e44218cb519f20e6c653422ba5da1b9c461822b1d010dee0118cf086970d2c3368652869f176c63d4343999e299417d8cda862b07dc90942ff9ab62802122c697147a132a10cc6a90b8a1a4438241ef8a761c32011c023068607ba045ccc30f1e00cc262808a83df1ad400f9003022f0864642865280470d0c011801f0d6a1b2c43d8df90629008e1a180230026045c1c382e30d6a007c36386c910ee1efc17f864711ca13d45a3824505b607bc1bd42db842228f460041ef968e09143238a9d0d520edc1df848919860b6c24985b90c3a1a742f281ef08ee0d3c5084493848a330c6f98a5719961e3c093808a862b1a7c74e8e7b062a37f217fc6b50d9221ec17f808d1b4e27c434f8c752622310208bc1170046004c0e092e4822f004c08b86470d520e1c472801f0d6a1b2443b87bf09ea1584801801f0d6a1b2443c82e30d3e124c1ce82110b1a167427b886c8927007c35a86c910f2204424984aa89ef007c35a86c910fe202c28284991c8213dc6f045059d263a2c1d68e868957264c6fa4493803e1ad43648879102212ac27b85571cf6124c6dc44f79c5e389c38e8d0489eb02bc19d92c704ca51bc9f4838e89573a4c2ab8e4086f70df41478b1f06fa0dec30b41178686045c011880300250e1e1a1944f196a1ad41a18cf911ee33e43768d5919d10d0e01182b78382004a115c3491559027608f894f207e1b22011c09d0956007c1158e39127e008a115c6b5003e08ac36588790f6a280c6158d9c84571ad404e801f045632d465d8ca70d9221e4408856319a908ae04e84ab0456007c15b422b84562d9a15bc6b5070d08ae00f8022840f047c6458c2a813b081c04e8343003e1ad43658879040e141404e8df909e9081e11582b7013a14141038897285a1bb47044207803e1b3c43c86f90f92191c3638139077e297403b823f076e38441918d1f198637a41038df48457141427b85510bd614ec249822a8bd70274282801f0d9e21e427acb5d09ea3a722a8c01f0d9e2204413809d0c763a746e682470bd514165918cb50d6a007c36588790d3e389467c44f789ee2ebc27f801f0d6a1b2c27b8bb71102209c2bb8bae89ef02745ed42ff8d6a48c4a1f42b7856e027400f84f713e20bfc2828a7f0aa213fc6078b370ca915465858c3b0a8619543778c628a0b122436788790f6a50fc44b8c75185e3104793847b1fe50bfea2782fe89ef027424482b7003e137436788790f6a13dc4f8943f0a0a225c6178c4108f613743638f2706263f1a282c09d18e913de26e82ff8d3e007c367887905fe2c744e68f2685ff1bd46748b23180e13dc65a42b7803e027432182ff0e1a2fc204ec0130e32027432386fd0d261a4447289a1042202bc52e9397056e3bfc18e815e813b007c3638505013a1ad42a883131ff229dca1f8b23196a329c5368081141115465c88b030aa2046452145518d6a4ef45c845059512154436383130a0a1354542450594862ebc5db8b0316f6141450f4a898d6a) (q (ReplayFast.packedGroup 6 0x1c241a6842308ce4ed40cc939b0c49039636186e4805300a46e9801f1baa00a46e981ad194e00a46e98c9510f21ed49388ca70052374c357802301ca345c334811100b2368427e8a9a81cb00a46e980230c8a039459c84230d5207546ab8c9510ee4bb443c93af1022153c6df821d0b1a16743668dcd011a375c09d8c27109208fc31a421d8d5200a46e980230c8a153c6df8ca7179217246d0839d1862143a0eac0291ba6325443c88830fbe21dc3df87b5175e3dc465340e5994e00a46e980e5095607c40148dd301e713548cf40e583aa00a46e9801f02fa03cc6e280291ba603940888b2083ab368408f80291ba608744ea40f382fa00a408a8dd2805300a41b28d56805315c46ea80291b7e03cc0ea8dc50d4e1c5c2018b390cde345c28e851b0f65100e65387170ae22a6c0ea8dc50d421a9c08c85930e1636e468b8c350805164e54d8119005236fc29e81d51b8a1a846078c2f0eca4a3a28ecca703aa34646e243659baa00a46df80f30a3a0d92014c0291672329c17180f3153623c43d987bf264e36ba174ca67264d00a635381d51b8a1c542b8866f1a2e36bc1748ca701e607546e28baf153600a4333457183aa37146cb863f01e61a846ea8daf095a36e2079c1d51b8a375435383410692355c68b87170de615c4079808d0cde168a079cdcd03aa37146ea8ca70ae230bc0fe82e30d76303c59c85931b7e19fc6d0850d01e6046454d40f38b2207f435082f7114a03cc3d9467f8b221a84607811f05ee1ecc39784971b5d164e0ea8dc5194e15c461781fd0eca0b8c3508c0f0a7a23721b8c49b0aa60dc22b8c571167237541a08d57175e07546e28ca70cce1ef40fd83491a2e1bcc38b86a1181e30d44d886fb1b421c9459745719baa0d046ab8baf03aa3714653866726ae1c5c1a48d170d421a9c3378d970c7e2bd46dc456f8d8615c228ec7d70a374bb43b68dae860f1aec183851d10790c2e1a48c3683ab36bc54d813f03aa37246ea86bb194e0b8c28d830b042a2eba28dc1d51b92375435d8ca705c61a9460787391b9a164c33f849b1b71075665386c30c2a167428186f71b5e3eb41078a9b185e37346ea86bb05c604fc18587c10f6a1f2466288f103aa368459c8d171a5e0232281c59d0c2a1b0c2fa887d057a401a11bc6cd046d0bd63da881105ea19f49b344078ade35fa178c90907ca380201ac0350392143428140358e3a128c0be8035099a1434a6886dd13ca178499186770f3a428c88f92a523ca266c94c4035806a101c34d84bf05e2184c16b8c05134e0cc465442f1897e00d420384a105e2314c1e287330946140c28d473383be24cc102451b82263542281c68d1f750bc601a871d097e014c1dd839d0d1a0bc45fd829485e317ec1788502866f0cdc57142f18a3635fc1788d6d17462a1c277880e8a3717ec28d873315c633c463d8be10ade07dc02f905c8e671a8424a85b7109620c43ef83690c862bd462082c3176d190e63582c317a5140e28d8dc50a0616dc42587df1aae190c5d7471d8d1a1a5c2fa85ef057a1a3469789e50392064c54c8a90806b101c251868d0c2a34bc01a84bf0392234c3238d50806b1a3434b86150bea128c34d86930d561b7c2668703006a33aa203c0c30d261aac20a91550e2a14342c584cd2586101a389ccd70832162a388c20103fe00ca386c06f054a28122e8c07108be50ca117c5d1045e2f9a37bc6151be51bd6046825886cf0d9c26545038a062dc2373d09d2146148c82644e989d24632364c093041119e638c8f3e8ceb19d433c8a468cdb19b436486e7044e134c81a46e789a640ca364c233045a4bca340c151170a053c89a46798586295233ac2c3150d19b6269919b16e640e232fc271099119561f290a88ca74574842814b2365073e5e281cf1ad9190ea548c2e8bd70b5c6c480eb0bd5184e06787948c131bdc4828151029a40f22fbd4a103991276121849d0bee05340a89039045e40d22fbc90720f208bc849449d893a05340a890468bd7033c10f45e599ce1dac14643958bca0e543068ea88bcb0e545f345e193ca104a2edcc4108f631d22e2c3b91b09168602c80228b07119492545718c2a1b822b7cbe1058631ea2abd4610aad158e52b8033040225122abc6470b4207fc2e442db87720b6a2a8d35d115d14b62dc82448a0b3ff41bf450383f607e45fc44f78aba1d52271c2c3180d125624a93fd16f512560fc81fd172109b6530848881830004060826d22b50cde19b8a3503f6291223bc1290cea132a1dfc6f10dda29ea1c3c3870f1e0eec09484cc86871bac4f641a18096068219bc1fd13810bc62d488f48303021c009409381263ce20a4c171066d02de3888cde810f233408a81c10292021c0c0864912ae21e41a1839d07660eec05b884312a61f2408a8149010e1aac0c08649012a33e4178819302ba1c4c7608933065208fc0ef8f23006605c46a542f18222049c1788032868704540a4818117d211dc4f942f18f6a33e42fb81fb294e07c461382511735060608a814903da04540e082f1073a255c43c884312a621dc976818085e304540e0895710ee206c9768879010e138c26584cd092a13744dd86b510861a841df81810b22234443682f10685138e08a81110382255c43b92ed077e21e223bc46b08250efe3da8843030223446a984e31331060667c861318e6) (ReplayFast.packedGroup 6 0x1962aa8065114e41c2032c043248602042aa91a921fa03640b18f8d1f1e41c40a5915300a2347492080b3038a0734606817d0af6161c8f08705249603d422d8065136e491491b8391055a09f465c82588167010c9218555235241c40a59153098a014405981c1026902ce040837d0aaa46a47c6816320e2052c8a98d1d2482067487e80d91f1e071c0be818b0e0a478407a80b32496116c4db9237055a09f437a40b381b201ac0b18459136e48dc15688c5056a493c92282ab286e3ed2040d07100f20204041c55523510206040817d21fa010c9219071006e48e406c814b22a60144091924d094a1004430873f289602cc3358083240248dc12f94c4824741c487e84791232048c32e8619072217342bc9244824748e487e85bf0b76480430b829519a50206021924320e2020492488a702a2454c07f8d6e810341c404080fb80be00a2040c163083a492c22d9071247243f423c8919006e03644308af70e8a1d1c3d787f508fe020424140ed880200a2040c569010207241af82ce80f349244538151028e454a021c04300ef0fd48384043a1fa10b41ce8479008601e468e807680f3075c838842d1a3a01e412f8edb0ea61fd442a85690bee0df412f8edb0e9249040eb8f8d1f1e03b4151827d0e0903b692080d900d603b203ccd1d2482075c06c806b02c601e40be896b0e920b6414b80ed905606740cc80e280f3347492081d720e210b406c806b02c601e440282d9052e20ac07d819d0332492c8d48c3d23c101e642a85690f5901de920807500ee01e48fe91e1246e113418f895a808741c487e923901da1f9c838923921fa010c076c42d0e9a202442789a310ca097c13192010246493a021d23920e210b4021806b284e1d043f98eef0c2e08cc0ec9153009e03b48a9838308b20f545ee8469075e1af4253858f025a051c2d8818b235221348f081970faa178a076d15301da03fc08091a923c2065c3ea838308b20f545ee8469075e1af41d085e30b6221320ecc14b23520e0c1d785a90ea253420adc77102b5075e22e845b249e2b8492541d3885a18820b1c163005105ae0a391a8807741c430b803b2401058e074891882470ae491b40e3a3c23b9c8d440df957a0c12068c45901ba11f440494270e822c9a061c6c30a2502c636186de80b7038c5478b310232326a020c6910c8e010447385c300b6111404fc7310c46023e1f3802880b71a4434486231a9210dc6a6873108e60f9c2f786cd02d50106379801d0846191c12f809f163e01040ff82790b7e09fc46b893108a61fac23c87091aca0e3c312816b08ce010c17e81d880831bcc04f8b1f003a05dc45d86950d221a2434984230c8e097c28783b51aca1ba4383808f052a189418e8041086e543c02d873102d6066c154408f8de62c7c38380770846097c058808f088a09ec057871f0e620e3c22b80df044e0a6c061816b18ce1d541c48481033603f2061c7b717a6058c5ce409f8d222f6400e864701860a4c04f852501620c72061c6910d12007432385bf152a030c09182911dca114c2ee846b01d605ac0688bfd1aca0e2c15887070bf209342ef831f1a8d048e2df801d0846097c09193b5261602bc3848d6507161c7c3aa948d27e20e14240820d0e0e1ff431581d28247023c00e8fb10c8e16fc54a825f089608641628d6507160e3c39893ff0e0e05ac22c81d708e6031c126831f0332048a10cc5bf003a3ec410c93f10e1235941c5838f049a1d8c9ff831f033208ba10cc5bf003a3ec4211864d0d121a442fc817711761bcc6b2838f0e0e086434185df28750b162ac816a845f2fb438642198ec61f5439840c3819a030c01781a71119030e32385bf152a04ec388401d812a191c35480c3043200c4017801d076a288c5f493130b0a0e5c37989e7146d086606180950c8e1aa410c848526264f744464219812a191c22780c30432033c0dc80210c260d6c26b42198c8e3bf2061c02113ca08bc06188e7043108be09b80e90a35086601089e51a99030e01084130952044a010c021018616fc5f489f308d60704209415f8de6423c97840c38186025419482db0c8e1aa476086930d121a4434a82c5113a143c01685270325008606180950c8e295c473856300420064568821906ea2842061c079016a030c0e0851a80431aa4323815f12660b44760837d06ee008434486910c4605ac37085ef045d057e0de809511ce07041008a570c8e09e40af80cf1a9a146e248813682bf1aa40af8a49187228421b1c51b0222529c3d987b528b61f641b18c128a3702544868192864b0cfc04a88470fb21ed43e494a7212e0c9217bc2f724661eec2da849f902e127a135c5470a6209aa287c6a90b921bfc34e44fd8b7e0f02201ca4107da19521b2c66d0f850afe30f8a8a81830304450401b803635d215ec90311f508be00f8672835b06b45be421d8252314a0d6c1ad19e64fb460441d58f0600a20d6cbe319e631f209dc26500520074379802f006204ec15f80af124a1c243b183df04ba1d2a09dc13b005200743488689005e00c40ea831d124a17e438483e10359075609d80290de60e3c0ea93a7015d07560b587070d221a2400e802f006224942fc8709045e06b61ef862310ea1d2a09dc029003a00bc01894bf0efe4fe49fb838b071e1d7412680af0196033c15e9457124a4bc476b816b0ec6))))) (q (q (q (ReplayFast.packedGroup 6 0xc92280370ed2502c9ed85d102d20a5c291924b035231c423a924f053e0a9491c827b246d00de0cb8479000a454c0778003248a117c038801120c2492c0d49071123200e403180b300ee1cf200cc3f70051000e0018163006e43f400c846b0876043a00cd247010611640018067002200649219071169a1cf43b3874101ba058c830924b0af6085c15a91e1052e01b40cb9432806f006449180050032454c01b91e102fe41c4921804700220194211803c806f01ac001800522a6004477391a901de0184925819f006e31a414b858309b23b3406a9070806f000c77391a900c2492c002915301de00649218011248e0f7422c8027a0c213643b794cf1a1d006601b80808007012c925808523c2010c87e9249080a41c400180a301b6491c91c843b050a0fb4013817d0031009e267800522a600443f784ab248612c401385d48097031402190fd0096025422081631f1a3e3c987404b800a010c87e80c5087e1334921816322a602148f080f1084610ec923804b012e05f4008924913860c0c3a18b4d20e1012e0029153249212c402383f10022012c8389201169a1cfc3d393b90762136c0924085815a492c04c817d0109026604c92472492010c87e80ad249611c44ef9243000a454c00880d1235203bc4e18761279e3152068c0ad2496041ca6e40ad880a026492380a3a0e203740014099808643f40c6841a80871014021924b26160202042c985005e4caa021d07101aa000e9249245000a454c83880390022000c0219246800741c40b18003249200148a980390022490c1fc80630e7a4f3c2ea4081923200a203cc47b0051019e002915301de03c40714037886e00da01ec00522a647840bf907101aa00440b192431336122c923924908d6043a01bc46b00f10066002915301e2004420c92430baa04844e14005800a492400c924307be00da00cc005249241c41f68005007a491c83880670fde43f4028924900221fe439e87430ece1f4c00c84a7026603fc08091a923c2134c3d44019800a492400c85690022141c0b5403d800a49241f28037807a36ba002c01920e215a40088f8f0102491c48c845901ba00dc92184c5010a108c068847d0b9a20243a080050ff2368c87e9201089216fc876861a810b00dc92180dd00ce00642b4801102c63bfc1e190fd07221fe4922874708523072040c585003100de03380190ad2004401b8b4d071a2152033c067032243f2033c067248605f400c818b037207048f0816b0022065c040857f0b0a492c92489910ed24f6c6b9852308324912040d07101aa01ac923808108b201da040d07100221cf448c87f880ef065c0d5882b1f560a5c1a2831906a64902033c01900ce49240be801120e2266c2c2924680cf05ac269801900ee1fc4033407982c6123203bc011266a1ea40c591e080cf31542ea92470afe492a032c7f901aa350a007d3cf0ece0f4c0078140800b49348388011284e1d043fc806300ce43f400284a5122e21444bc82b31a5900de0b18423085a026487e4019806e00640f99248806f144400cc03724920064923804987ca00a2021c45b0ada0ffa01ec4cf09a6492ca6f91a8806f00f42118036807b006492384c5248601dc253801120e200f45a6873f0f4e2f7201bc019248e004411840279046142a00cc489004e00647c7803708864e2201dc3ed09a638743fc4037a4920044921930b0816051c92591e1235213444b985d4804f108c25380111f1e13148389243007a248c5ee87e90e8e1fe403190fd01b63b6491c401980220064262843724924914985924b081647842918acd1526139c56040198e06104c2358a3926710046838807902c600449238585003200864c681c6803300449238585003243f4838803701aa058c7c7817d0bc2124424480cf08aa11ac2378423248a493c04283890e9a1d24a1387e1004e104492689130dea00844d64019a0e20044923803b087649142238019031a47840c8915301e205f47c68f8f029605448d49249104203d40d98c391d82492c920923908c2148c14e80db0e4500ee01d80110912491a01dc0190322454c00892470b0a49240a8907080330044923816320e200640e385852492229c0a8804922a500668388011248e1fbc9218f8f032a068c0d481a7034a47849259241235201b40a591531db20f6491c84230876036c14e9245070a118407e848080230194021812320e200640b180650022048c0e28081014602b438c835f1f1e3e34021825f261a0a2c14492390c2e0b1c01d4123834a46a40d4924b09b211e448c8dae810300440328043037641c40408019a73a4cc48a98019029605148d440819f1e3e340b1804300ca00440dd907101ba1c641af845905164c34900828305120202008c16300ca071c0d291a90352492c26c81a323c201b40d39241032a4ce40e488b508b2010c23c8f8f20e2246406e814b22a60f64765842324721f5414e924f2866198ca13801080cb010c0c8806522a503d60cd81b3249502ce1af907101ba01b47c68f8f016630e47609241247226dc14e92371702129430b85bf107102ce0268163112211249008ff71f320a0c040d2390c2e33ec91b404980924cfa032d0710296020a021d0fd00ca068c8f085552352010c9219071114e052c8a984c501ea069c9208081017e075c06c812f02fa06dc4db8c05246d) (ReplayFast.packedGroup 6 0x8365368a4d158a1e445634207838236bc0ff8e650c2a081c5368aa101e22b12103c4891b5e017c72c8501217a11ec6f441ff8e2e1a9c2e68daf03fe084430c801d0c8e081c9c485610aae088410642118e2e1a9c36f868925ee217c0e0848883ff07040ff86930e2e173434686df0c323cfc6d78cd51592017c244821118ae176c28090bc8423181c0fb8215121650fa0ffcdaf00a23354564805f0c0e085c10c81ff042108662648daf0c0e17343538c45042a13ec08e874b230e455c36a81e8842f36bc66a8ac900be181c0888c5d042307dc17c87b90f32085411d420d8912085415e8028841747f40a941ff822204740ff420780a207e61b680fe80a307e402841ef88861222095c8db07da262a028c59500a23a64095862f0e2e16540f7812b040e3aec371868b0d1e1a346d7820d06760d241058d14841b25042638d9e84170cc41bf82ad01ce0b641ac8210840f010c103820b03f607bc17c87b9100e1c5c98f85fb040e07ec46885951d69082e2ca8ea8825701442ca8e990e2e4c7c2ca86190b7e04ac1038e6519022f9c01484e703ee4882095c7170dc61a2437e8717263e165430c40518e2e1b8c344868d0382082c0288725171a0eda028c7170dc61a3410584c7263e1cac0e08051025600b46b581090d12165435382210086185c16a8ec10b76320433285fe8417165471b81c1040e16547328b650a822cac57342078b2a33da0f7c59503f233dc0f781f90b2a2b9c08e8e3683ff132470d411b823629b20fcc7170b2a010c10a80030eea1dac1bf41ef8e2e1b8c3468caa83cf410c26c90c483b307ec57141d7827622320e6c1f718b106ce5ab85411c3d06b60d98681035a05345bb41c5a372052c84941b396f2282c119822d228906b634089fa8357176402141a980be2f2a0d3c2e30e760d048d88227060d0676273834283370b8c44588ec833307ec17c8339093e1eea09ac5030269065e4ca83a507520f2459d81191959063e30b8042830b17e43258b1f02d74fdc43e896082d3014416e812b18ee16e408241218a1a1c5434984c70e561c4c1ec8d48822f19043d5405d848e13da021c101022e1aac0b58121030a01742cb871717de021c0218be080bb2f140c2811700ba2fbc521810117b613ac0b586f30e2e34945c886a517e21bac1358bd280bb06145c8816917ae01720c2cbc517a62e8c0808bdb0a8e0d745f8404382022f4c08b8bdb00862f12090cb9102022f6c0908a4282d72e745e2810117b62e441728a4306162fc20b4c1010af90096350802481bf16cc06f41638e5a17920a8c53f097505063558560826b167437b41338de63d8a092c53314e1012e0258cfe804b18e401241238a82081a087c053041504065f8810f174604045214117977e04945c8410f8382290c5c88b0317a614dc08b810f022207bc0919368824b290c092853317a504b61d18028824b0b8c1fe8bc4824727e431b86a90ac22fac302804118dd048658181551789045e5408bee821f2c0c5c88bc505c623c408c87b30f761efc3c58817264e232419d8bbf0e561a6c5e98537030a05740b08333173904060808bc4820f30dc33e85f082030d045e98c6d05c62e4207fc13b14d503f635a8341003e1cd206bc63b2611011e0fe85910c7a0b94120877b1eba33f43dc87b3008e175c406945b0f6209d431886331826035c0bf842b0556118c0cc943881eb19d452140f3a2d61b748bf40f1874a18fc30681fb1fe2199a071cec3067e362a070cb97097103761cc802881b719dc01440d58bd22c42068c18f02cd02ce2c8888e81632f2401140ad83e204442d040a3937a29e204ec1f101e5026630a80b0812f016c2b283cf0d6d021629f9321267a0e8c6d740838b3e1722040ca33213101de60d8c8d067e3082033c2cb17ca31fc0fb8cf480cb150404e40638e5e16ac25a40619b320ee41b08244809b137c37586a323cd012e2198cdf1a023d0c5368cd510ee206c17d40438d66007c4bb84e908f210149a6403d8c1a26d201dc161108900e635281e6806f2e240fc8bfe804f08140138c7b19e20c5c01c4027807600dc24a80271806301a013c037007600f424a820505ae010c64b84e3004d010e01b803b1c1500f608b8b90807700dc102834f1f2a0c3c01c860b259a290c278866080730b5c203831517c100de16b8841040a06b4013c3172425004692f85df25a5003e2e99260800715540014005865a235a001d1a9000649140029153002241c401c8027001e00ec628400f804e00148a990710072003c8d480ef000649141c4845f00e2004448c83ed24920974927930b2496067c8308b990ed21dbc0e88f81299e10441ed89130ca23b3406d80d5247243f413d89da804f41c400791a909b2492c013930b1231009e00291530072000c922845f00224c2c92380dd1f52018a007c00522a646a40778003248a117c0088163084600dc923800f2486248c013846d249500ee3f894cf266a1d1c58288e0801f46a401b92470846003c87e9071000649140088ec500764922007d1a9006e491c2118003248a117c002915300223e347c787ef031a47840cb803d247241c401c80db001e3b14924400f87da134c031800f0e7900f63f7804d123a123a01bc423000649140b18429084a43f4921804d01c23fdc2ba817d23c200dc06e9070806f065c002915301de)) (q (ReplayFast.packedGroup 6 0xc60848099165a12340678223006103060e0805100b60084084800d00861c5c1b6837701fe3d8c06080990dfa03c4018c365129654140188b4e81e3088c06784148183016c006805106da03fc7b1806703821c5c1db868d0d2e1b7c32581c306ee186413785670bf2033c673816a80cf003438b82fe80b707042aa800d0086008438b80670d86026436f83c10bf60304078805b032e13bc50640f18042010c00680670e2e026436186df0bf603040978029008603e401040c1878204bc536802914b2030407884e122ee16644e240f1953e03c455a40c1892629b44ca81fb087a03c454f4067825e0034021802100ce159418d80c101f2328c5958d9e81f3017c277902a81830c6c2b28a6d00522a9c55b82e30746138425e40678042011e1e78028801b003453680210aaa0434021400d80421554006803d068d0036023800d01f200842aa804300ce12140608337021b3f0c01440c185e200a2033c10d008e003407c871700a200842aa80430d4e043c01e817b0ac20ddc2ad844306ca083c03384cd098e0444090868d05f21b7c3dc85fb0f3208ec01483ed02f1019e1b28ce7025e058c1668971018207ec033855318c9058e097816282f74c2c087c00d082a3d9a086c1c10019011e2aa800d008e008207cc021040a252ca6880478cf200f63a584d30cad00360868047001a00f402180210e2e07cc087817b01f205fc8a78565079e016a0bfc1f7123e458c119902a81f302640bf80f9066e05545ba417f859a453a0bdc37700a1043e02881f30d4e0814322874b06f21c5c10280990e5a07cc3a5894b29a2010c353817f021e05ea0bfc243093a025a0bdc0290f06263444c4163859a44fa08bc04300a20ddc3e1410d808e003401e804300420d1c2ae8041021a18b437481fb132904363a894d100c71d543a584d10cad011e006803d00a21c5c3538597021a011c04a8377146e1d441944047807a043401086a70e2e165c00688150d4a010c0b1817b02fe0efc53e82e50ef61ecc3dd945b102e233c0238497022e293c5288a5309be1b0403187ec822f29f408b8ae2808f2ad45258047157105fe021803d021a1c5c010800d0d4e165c2aa816302f6081408e8e2f09d604fc8d0417b83ee07ec308833682f3419c178844307c648aa0b1c20502c607cc8a7416383ee07ec5ba8bf512a23122006c03d025e0434353871701d200840a3804303e61d2c1a3800d0243048419b410d83e60432074cfaf12961d4402092f6807b03a401e801b02c60e6c027896482c703a401e801b028e216402e412183ee3f0c617405d808600840288377116a4fdc1b2403d8086132426686930d3609c41dc8347040a00f402e813300520cdc0f782f0807b03a426484a302f213341dc8693068e1c5c83185fb073a008413880431ec61b442248205005200f47e18a7d066e05ec8a791df21f205fc51540e98e2e1a9c2cb80e90992133466e84490d0903a6010871701d2010c0908029007b13bc2738ad7007a2b6a090c1110e2e00842aa80e900860484102802902c63f0c19b41638da2468483382f9027e1ee44038ae30c1a0f8c2db412b83ee07ec63d400d80a205f4021836d06ee06440c592290f86485487c91df19ce003490741218e961c92086c7170e963cfa074cf3f0d2637b2010c02100850176028804519ce2722010c0210e2e1b0c36f85fb19aa01744da8e6880bb008438b86c30dbe185472f404586ee017201bc757131e1dd419840318b7a1862010c04514da008447687b9101639946d7860715960eb456340219cca011410a8037144e29b4088811f155e04ac01084cd0fde00c4880817f23c6068c08640318eae1cb43b58163132e2932010c051006e36bc0228a27022229b408f8aaf1cca085436380e9025604841b6855526163be40188a5b11c21dbc3fd85090ad20082018c05106da1a9c11082230062033c45a888d099a2d3c32d8560825736bc15e8757131e1dd4565833108060d2453e41219b5e289c0888a6d023e2abc3638ee7021a032c06681950446296c470876f0ff6398c28440e98176088c07482bc821b043426440459b5e399401b805f024208540888daf00a20db40958757131e088439682230ed60cc4016803103a202ec06580cf02e6534444686091ec6066c82181c50ca6419c82a83cb01de01bc13080451e4a219a0cdc1111b5e05344bf89fb07ca40c4819826120820c7c10f8c10825741e40a68555206904866d7805f1cca181c01b80510242066c00d8221042a006c0978daf0d4e04ac83d90790e0e1b549bf850102d2416467489651785066e02f8215203a050645a8222824333546d7805f1cca181c01b819b042a0b8c71581f103f607dc5a98b090c8e07fc0978965024205020ffd02b0c5a13ec0a08b42833736bc02f8e65006e01440ff812f205613ec35f821506da066c80e8757131e121c19883491a4507fe0288daf00be3994303821505c623c41b68e2b0f7207c40fd8799047a0b040ff82070d261bfc34880ff015e131c14a8bc90f2d081e38b86fd1cbd07fe1718daf0c0e017c10a8e2b03ee31720e6c5c1040906b629f81fb0c7e0eac17b405d835a1f0a01bc1ff0e2e00dc36f86c31cc900de6d785fb040e070402e86490c8a0814106805f0422140483381cd006e33420e6c1fb039908466748e57136a394a02ec05d1ec5) (q (ReplayFast.packedGroup 6 0x16447e88631365000601f897d000e000449b40078086001c0fb8954800f0b0c035806f04e6175c3ee94a88003001c000890113c601b4038806b0109001e01789eb14261c5400a807100de026442e885b0fa220940538007014214dc59e40a194261a9c01f806d00e201bc4bd89d3064e281c4b185430e16267a003c64714261c5404c885d0fa2001a04cca130e2a01b4038806f0142029c7aa82df13fa02644ee850d1e1e26ca053c06d00e2275c29789c681430b7c41987d10c8e284c38a80078d4e00fc4b38006805f0054036807100d600bc4f18085830e126c4e8402f80da01c478b878526c614ac4ee4015800223f2003c06d00de25bc193897c8003284c01f8001000d002e1718c6c80130f74014400780da01c44f5897d1432277429585492869001626584a1083d0006036807100de021407890ed00020a0c002818d23d5001607890ed05061a9c38a92f7160e01b4037941b1dae107c066802f031a05148c7806f00da47a4036806f276a47b41ee904b117a26040a7887123dd0006353871501e24bdc5838001141e1c54035806f018a506c09e91072216162c1ee887113010006078871500021434068400181f2207c038806b01e243b414090f704fa444c38a9127000244a42c581b915d644ac267800721fe07940028ce32245001e038806b014202ac05380a9044e3bac00a400180d601c407c80f121da0a0487b827d2226207c0358071224e002487f8b1f02e2207c05080ab014e02a4038806b031615fca6e8001224a43ac1f2814d000d0026113881f035e002c004807100d606fc2bf88c5224a44ac1f2860081f303c4353871525ee031409e877d01a103c6038806b00de1bcc45d80f91e2a03c478d40f9a74a22ea042c06b00de021445d9495274a3c52042c95521da22b404287150d4e03e40808f3f134a14d44ee410193ea01ac03787b1187e1e9207cc101126a19bc07c41019e7e03e64938535125d0216042806d00e224b449088cf0f9e2094497852f127502164b7806d00de3d740fb8100807f00fc0e0808481e344f40af40d18d4e43b497b88ad136614fc4d24085807e284c0788955021a034400684dd01f20d1c042810881f301b403588df116603e4496410d82ee22ea042c08511524664465408580da01ac08e8947010a23cc40c878d10c50426036806b11d222fc4ce80f99052218a078c03f1426003428680d100da01ac4a188c1125223ac08c80f912ba1bcc45885370a860d1c4cf40d1801a14344d98955001a137406880f1038222a2078c00d09ba0344035806f023a09dc078800d09ba047407c80850382238c47c88e90de619e2068c54101a21e249ab88130212047c579410994da23244a440d18a8201b403588630236062201fc9eb142601b401f8531115a255406888c70ef220cc3e888cf026622da068c10912aa14c4456807100da034496b852b13a1034641987d1119e1c5c06889a902da257a068c07101a104260848a6d00e203444a4410980e201b4787882d102610bc46c403f807e26e207ccf59119d00fe465894d0e2e01b403780f91356261c0848963119e3d743e587cd03e24d5c400880d294e044401f805913ae3db44e9403f80e201ac4cf891108f600fc456839d27121a4c2654109929a232c07c89ab0e2e1a9c379815511e64e242cb8f2881f314e459540f190321ef41de40d9a2be46d40a590888183344c0144067812a09b44f9405d842a3a6202dd4d5052901469c98208808b125463d4031a8ba0e9c6c94021947e2b5400e91ce802f1aec3608e72801b005c38b8021013200c4006848907820752010c021008600a401e85551f8500f601483cf15cd005e018805b0042155438b8067002e16ec01e9388802f014438b800d0182339c02e8045002e2dac9fc80ff2712192c146809103223502028c05100ba00842aa804306ee0d92033c00d006200a4244885e80bb1c5c02e8067098e17042df82530dbd019e02e87170d1a1a4c36f85bd2711017602287170d4e08141a5928d00ba131c2668693043a37649c4828b03be0a1c006841f141e097c018848901b215743c1806708be3b4206cc03100421554021879d1f861ab2033c045099a01442aa84a70086019c07880d9217e4974116928681b305f406c8edb06da062c0e987491df20e14415928305364962078d103202a08b488b4067a16a495c116928080bb0d2c00689e8808b0114006805d00a62f3c022805d0e2e1b7c8318689099221642e08f6280bb00c402dc00d00b90116022805b0999017624481d480b7006c0a3803100b9011602d8717001a019c06080f10cbe0112078c00d00a2019c1b580ff00b61c5c060803100861a9c16e8c7706f216ec0f780f710be08da022c031008600840288045022e00a427383cf15b1016e38b8051001a019c060836b00b600c402186a70d861b7c244810901fe05a402286ad046248bc85f822924b903063b5877f01322daa033c031001a1c5c03380c101322dac45a93f6818300c40a04067808600842aa836480c7139c014405b8aba00c602d81c100c600c40338915081e1322018c1c100a2016c0318177001a010c01087170d4e3d9c6db856106ee06ec018817480c70704028805b0042042400680430e2e1a9c0608f6700c636dc2b0836d06ee00c41db868d0d2e1a6c36f83330c321234067846f0309) (ReplayFast.packedGroup 6 0x1154054416b84ca05ac1b680af005205b49da87970ec505b61bb80af0dfe1bcc02d8291227a3bec51b416b803a07e20b4cd31264d059e016889482b31a94444409380b60a5404987511445022e1dd808a82ab130c1e341518bce17b400f4147a5324a4c29191f0828731ec60388a3183104ee8288523215d04e60a8858081d30544074411f82a2169a08cc15104b5045e0a8866e821f05442cb410d82a20dca084c1510a9d04160a88dfa8203054497b40fd82a207a207cc151020902de0a88988816305441e640ab82a20de2051c1510ac102760a88966810f05443c0407182a207aa032c1510515017e0a88ec0807705440f1403182a24c4a011c1510e09007e0a8869c8027004c26a8100802700ec0118013003e02c42e283610a59007e01d80230026007400f8029056e205404680ab13761b1c79380310095004e01d802300261c3c0fa85c4802700ec011802900be13e4363864502720e7400f86cf10f220440098815260a00a427c86c7009601945aa40138046007c27c86cf10f21ed400986c70082010c025943f0219017e02184d50076007c36380230d6a1b2c440882710f21ed4009804b1c8250fc62780411c5e3dbc00a403b8076004a027c553002900ee043802909da00ec084805f010e0704038403b82a2042400a80870076017c7a1887910ee1ed43e4881b255e027431b854f009e0bec2a980a2809f31640278d2a813b021c7a1887910ee206c00a869f021e02745a982fb145502760e0810880e32d8c10d8ae4807704240e0805f010e007c01d8b6305c61ad49df811915c900ee00f871900be01c404e8115002a3254590887902321f2401d8a7c80e3007c0438b5f05c6325443c887725da13d43e486af0e321a7c08a8b29002a0d5c4378349064618a4290405f810e33c200ac01500e1006e014805f061a40ea00acad30036155405b842300523a4c2ae801519d2333428f813f08f603f200ac015003639ea00ace4d016e00540068e93005211ec29d80f906761a9400d851108461c5c07f93890c6e067207ec48923a102de05b801b8382006a05bc0b7022e005205bc151002a1c5c00d8555016e165c6f78aa31bca122409f83d701fa410205bcdf5002a006c08f800d005202dc1a38e9304ca04ec36e89ef0c4502de749813b016e050c9578cde827704ec73a4143805227bc74987b90f66201c97688d11a6e1c9c437413b9a662b3c3af8e46823f1c5c79f864507721a4c265813b0322278207ec517005101c66bb807119bd02b637586a5028901ee280802880e33a4c1a08ad305c60ba4726406f8fb6010a00ac06f00e23a446bb8043002a01ec07e8e92802b3a4400d801d0046337c0f88015180501be0378e9080e33a440438e8100e231ac7488cdf0052010c0fb860f180501c60a8864700363a4400e802303e2337c749801f095e34e437985611cf6325444088271bea00a427f8576809f09a41914035875200a200dcad30052006c7488b5b13ee337a00dcb5b015a055438a8071023e006c3958b4f099a050c027856b1a1600d463887ef1401050e2df8158809f006c08f81550c322d3a00dc0ad023e051c0b3807119be006c42c804300be419c68581fb082a079c723401b8036055438a807102b2050c027839a82cf13bc726415982aa1c5403889650285047e021812f19be0464056805f205613ec71340ad80e20554286812f19be02b40ac86dd0842047a0acc4211255055674980711aee337c0218247034d04560a8870a815b046408e8b4480e305540388e91022a3a02038c15500e23a4204ec09d095501c666f8b5b003e0b8c05680711c4d055600684dd005205542868159163629b465e8ccd0456232409f881917161ddc39441599c9a2b4c0ac800d02aa14341738b2a82b300340aa850d005213745a28ab1045604fc47887bb02ce2eea0aac15902aa3a4a0b3c7370e5105660148ccd1c8a2d4456088f102321eec39b895917810556014800d09ba059c0aa8b1b14da286c09f883b0ee6056402f8b8a82ab059c0aa8ad302322d6a0aac155145214f437588ed26d21ecc31b92ed10e604cc53e41558052003426e8155027e23b43dd873702ae017c57e41678052003426e8ce916b22b3408c88f1027e1eec39b81a902ad05460a886a90d4e0afa0b1c3f5005104ae025812b0085057e1f4802882a31a9c189414d867e224a0a2c3411125050637990ec827b0c3432c412186a233a2056cc03015a2c8208fcd7914e9045e288800c820307c408040ab89f202aa035c8ab00d6246c8884011840a06aa007c00f00210436627810d161d043e3778ca4821b13e4032410989aa007c04386cf10ee206c74b8ae31d02059c72f41018d8e467c025402f92ea00ba078c0f11649003e2e7800e81f3139c16440f18b9e0922068c6150d861462066c3ed005101060208b8c815713fc717400180023b32054c0012745029e1dd8c5281430eac0fd863f035a19ec33e85b5105e054204ccf3f0c310216286800c80f7190c6bb4071823e22e2037c1811d0101b608e82f480d722ac03d8267242501661ef8028807f0e54014402fa0f6177c865400786da0722000c001000e0d7c00940078002001c02186b50d9600563078028800f25f40038001010e27d2003c8790f6a1e1c4aa8007126e50fc0214007800201b403592af11da07c40888023003a)))) (q (q (ReplayFast.packedGroup 6 0x5c051802a802f07a40258017033a0d04171806e80eb14d40e940678d4a012a032c02b00160704013405b8e06002c0bb4031a71e020a015c00b011900960db8b00802f05d4005c1c304ee004c31c800b0676005402d81c10d4207b40ce8171095a074a005c0150062016c0e08025001600540ae802b04ee004c032833127ae1a6c170801700ea070c37786a10b2220d4416806680eb025408a808b1279019602d81c1001600540b7815d005609dc009823f0386164403280d710b62094033d2f503a50196128824f0c92025408a839f0116114a012c025066208fc12782770026016c0e0800b002a07e410681c302de057401586a10ae60194299817a80cb16443508db1080a074c1cf8136804b005410682770096002c19782e1002a05740098025038620b435086390b224bd40e98c2703e21bbc17987930f6614cc39786bb0311009613b804b00160cbc170801502ba004c350935703861644179857303e2309c3e3819a8017016c379827700261a8400a800b066a0ccc11f825105c20bb40e18591004a035c42b86ef002e20d4018c49b03d9009632480950062064c2298a2327c2149a005c05b0382002c0da86c48017016c0e0802b04ee004c03a802508ee019c0e1800b03aa074a005c05b00ea00940e0802b08ee09dc03380c7044e0cec00a80130c7201941888a5f00163b5c204814f15fe051a032c6f300b601d401281c1005611dc033804b044e043419d8015032613242c3809d00ca0a241ad83110576002c30b85350159031e093816680cf1bcc324809500ce00c40c981e1024e288a012c01500b61bcc13b8013004a192404a80310326114c2278111073a149c2028149047e070c78888571026031a012c33b002a1bbc02d81c104ee004c350821b004a04940f389691ad1049602d82770436005437781c100261a841d5853302f9031e092817a804b016c0e081bf021a005401582770026152c52f835b05c21a3c34c80c70576070c00b820d0bf217f401240d781ae074a086c1b900b501d602d81b90d36016c0e0854a80b700540e1807503a2016c0ce81ad03a6102413b80130b221a84120867d05c224e419988250676227c556407580b6043c38d81f504f1016e0d6819d04ee004c350804b0386164413d810f0e3609dc00986a1033a012c0e1859104f6025432486f300ea09449eb810d00b501d613b80130d4206740ae804b0386164413d8075046e1524375817b0d760b8c24c935f106d09ee0e1853105c609060e98409048207b213cc095021e19240c981bd06fa0dd426b805b066609b4176808b0a4d09de00a804b0d4a070c376801d0042074c20485350f4220940ce917103d909d607d804284cf099c94e4273830a038c0f1c1e906c6012a0b8c01d0026010c02581710fb21ed43334171822a1c6c37981e9012a0074324811300620da40b886c883b745f48c48523228504ae189812a8017078c0cd800b03b504261088637021207140c2841703d909c601490228423070410882cc84df057c95f426b81f6417a095c12b0c3e08145349224842307041084269a192287482b4211810a0842133d2a50a4647ca131c08f0e6109862fd80df8d863eb4803859d0112037c37f870320c6007a12fc24d008504f609e825f0bf600fc3618261019e11bc7f285f30d22021a130c13d0bf600fc3618d2f082501f612d807c84bf00fc09e86c30bf6097634b85ef0bea11bc7be413d84ba17ec189813c84bb1d3c534413d8b0a07fa083c4eb0a9a0d04083403f827a1d3c01f413d8bf60974042813c84bb087c12cc257008507fe0ff825904b6428212cc25903ff065c8528585019a4aaa0cbd2a702be4292061c51301861b820a7d29f213a053c767419583fe06542a3819683a314c429a81d080530f8c014425b87de00a212cc3eb0051095e3038028849b1834014424987e600a2123c3e10051090e1fd802884831ae41b841558726055211ec79b0051013629c804c847714a441988250fa2227c33842378a2a0e1a117c1c50a6e0052116c02907720c4c4ff41d5874a00a208fc34b0ea2047c01d82ee837700ec028414985da05220bec89303a902b60be80ad037508ae2a48ba08027004c758422780262bba00bc013002d038e00980e280ef004c03b421f80263ae210ec0131dd9086e0098a208433004c42042178026226a108c0130531083e00987e2841b004c279420980263742103c013239d07fe00993e683f3004c51f41f5802628520f6c0131cdd07ae0098d1083d3004c6c541e78026378a0f2c0131885078e0098cb683b7004c6f541d5802635820e9c0131c1d07460098dfe838b004c5b441c380263af20ddc01317e506be0098c20835b004c75141a98026363a0cec0131d85066e0098e12832f004c739419580263a9a0c4c0131c85061e0098c1a830b004c6a741838026317a0c0c013178d05fe0098c0882fb004c5d2417b802638fa020c01302f2010451f417980262b520bbc01303da243c7584021802600820bac0131911020e32283b5010503ae64082c31b0502de1b3801e80cf0ca4324809d0de6309c1288387011627cc05b80eb00cd022e1d9808a82e30b0402d416d94c60c220b5c1db0c9e095a062c053175502a60b586ff03060a3ca5f829501220ca412f838f04ca1c1c14d946f06be0db42ba80af069a3b5c06294572842) (q (ReplayFast.packedGroup 6 0x21438b86dd000209940188099091100c6005800d0dba00ae01280da801300ac85a8009217d00ae0af802925750096005800d004a3d8c038800b004a3d8c311813d04c50096005802b0072037c005804b001a00c436b802b0dfe18dc25f839d010a1c5c0dd8025021e040422481190086010403e824d0eb5010602a8142804b002c0068d3b097e1bfc01886d7037600e4025802b0c96010401280cf010e06aa012c00b001a12fc37f80310dae06ec01c804b00561314764808901620244146824f004901065b5813901221a1c1464039801602140f7800b001a00c436b84bf0dfe00ac07e804b008200e402785c10099013e00580410072003401886d7097e1bfc01580fd009606ec026c0690085012e1bb803080830db401840398016003401886d7097e1bfc0158555006703f44e5808f20ee42a418090408063002c015808503de035a015c00b0002196a013c02700562054019803101f601ec12c8e37023a01b40ad4033801617ec3ac802b0a2100c666a8c97020e3402015c00b004e17ec12c802b0d861b84381824d00620a846bf8cf1034e3aca018c00b04c2234a015cebb1b06041c732402799d235ec7528e5905c60d0409f8169046a1fda009c0130c4e2b7a009c5530025007e50b801d055e1dfc6c486b101b5007684c9219046649ca00cc15f23a5005e252896d01ad004e2a48ac28017004c02580190016005c00e808a802f012c35280170029004e0158015040e004a00bc1ed033a074c24d80168027004c03a804b002607b400f85530339007e377815926c6070c43581d2802f154c98181c28027004c00b800b003e0ee432280190062009c2fd85cb11ce06c46858d4c8063007c00583b90c8a0064387821900620b5c11e81a108a211ac6a64027801618740204013833a004c0c281ed00ce3572009c0190016007c11785350026060c0f2818700ee05fc35c855314764dbc17281f12649004e0c28535045e002c00f804b007207c451d81d280170064013819d030a002c0e9800b0436004c350802b006614d400a400b8016012c095804d009e0c940ce404f80ca00641398065003207ac17281a91ada004c0d781fd044e0bcc3d987bf054d0136032818480731dec3d992ed05ca0cfc3ed81810d72013c9b7400b8256002c01c819d038a005451881ec8073002c00c80e2801700640058184805707a400cc0150056012c01c81ed003206742a98108807308bc377801904224da2015c1c1003307b40ce8019002a06b42988063045500660c2804d0072012c03780150412070c00f86a5005608bc00c870f002607e42c88793033a07b424d87c68033065410481c3005608bc0f8809d00e6004c0fc80ad096e00640d68249110901ce00f82010a2a0e6a037c1790412070c02586a5005608bc4449363033a07b400a8c4703a500e6015822f033a010c02581750dd6081c01c405b8aba4a92028d0a100524a5a026c21f008e07b2020c22d003d0086272855105f5007e010817b003e06743758041038206b402681ec8083012c00f80b28043012c010822f003e08740e186ed26d1009e005802680671bac0a6401780b6005a010c01f00961a94010801700b6070c376817b03d206740e9853f028900860bd820f00960b8c01081e900de05d2010c1e9041e0614025801f0d4a078c0e9853f0de2224a00fc01f03da00840bd81ad0096085c79b401f838618f40f68175004201040e2800b030a00540f4817b092e1be40b0819d0aa608ea000c085000200cc0068489068e1c5c36e84890c06104c00f93888003003436e800101b5007e087816a8003000430a8033001a1b740428717098a007c0e39339083a068c0d2801500e6099c053872513b1007e00684c50c2a021436e80330e2e4e2400f81931dce18dc1ce85fb00a20d1c0878205014e02bc0af905e815f010c3328142814f081412a8337243d014600684c50c2a021436e84bf003e064c7738b6b00a2029c12a8136814f3b9c30a812102be40ec82f80a709b2157485140a7978601e46f4401f8f2e063400a855d0221000600686dd0002131406d4001801a1b740428717000202f405c80bb016a00942824001801a1b7406d80af001a1b742aa80850d86166c06986150066137425f810500060004053832b003e169402880e7031d000607992a5237e0954232819f09b203bc0218213000102be30a8033001a1b7436180db097e02bc84f8043020a000c9e0822924ee487c1698204815f00cc042800d0dba185406d84bf017202bc3a881bd014e042c7fe8151031d02be05e80db017202ec05a80a7004a05ca053c015017a02e42af8073821a0e446a6403380660034038c6dd04c900ce13286930dba131c36e874b00921cc420c94c1015d00b61d983bb068e192430a86c3004643b403986db0db2029c264802d0066040c3a88151031e25b4060402d805a01c401d80b1184e26ba053c64900461b6436d834721da029c08981c8814f192403980a70c2a05540a480bb019e04920a4c1df0c2a1a6c47f8ca9039104de0218a6d03b2487a092c49101810446133810d82be1b9a06bc19704b6023c84f40c784e245a2059c22f042e4da2005c04b0016022a056c1c3041202ca051d1fb25a2148c964409d805a0bac0f081df235d023685c8523217d022e0f4819d038a501411340838b8e10d410140178de6) (ReplayFast.packedGroup 6 0x243ba881c80b30164066909a803f01e404340018002007a00bc001002d00b600080d4801700b40054089800203aa043c00102d9006e000801a810b000420640838282002a03ec00b0002034203dc0011a3501de00081ce80eb000407a40738002101a038c0010bc101be00085f680db00042f5406981ca002a033c00112d901962b7800a80c7000419e406180022e4a02fc0010bd1016e55f800a80af0004190405580020292027c00110a501360008ce080970004630404180021c0201ec759001500ee38a800a80731b0c0054035800235a2019c00106a900c60008a82805f1854005402b80020b5a014c6e30015009e36c800a8033143400540158b7e2e7a009c0011ad9004600892a3019a427a008c0150026006400840158a22004e005850d002a0064009805a804b2bfc2c4800b0da616e407c401984ea427a008c00b00021c547e4801924ee0b5c08080108033000402180f51f92427c11c8233254e487c00c84fd01b5006600587150201004600587150e621bf41e08010801f000407d802721490036000830c8013011c738400583920006014800b0032003401286dd000a1c5c37e800b0002002400684dd001e0b8c04d812d006a3812007c00b004a006400686dd000a0d1a000c00b0002003c01282cd0032010c00686dd000a00240158b6101420d1c5a0402b8016010c012800f145e03ec00082cd003204bc00686dd205e095c09a8b648033002c00780430012003426e8001059a0064014802b161e07dc070849716a900ae0058009001a137425940298016000400782cd0086003400484dd16962aec47880fb0f761cdc0ab813f1c350066014800b001a00040078025059a04bc36e8018804b003c00082cd0086003c000812f004a00c40178497001e0004097802b001209c40238123145900c60008abb0002003c0978024805f002c0218001001e04bc00685110422408c07d8ac88057002c0218721001e000409782cd00560094571402b801600ac000800f059a04bc0218721001207ec01a914b173e45a2015c001001e0b340978043004a2aea010c0350331004621892948013002c0048001001a29b42888211001e04bc008934329a2010c07d85ad203100460058001001a14441088a6d00222e245c38b9500420052008c00b001a0004007812f0a22084453680fb204e002c53680fb001a004436e8001001e04bc28882110033091c817401180160004007812f001a14441088a6d002245a400c802581f6408a00cc009000226fa008c00b0002003c097800d0a22084453680090782408c39080fb171e011c5c4400f8016000400681c10a210026005800d0012002c536801100321c5c79f8cf1001e301a00cc00b0e2e02a4080401180220064678800b0c8a0f4200cccd5008e33da008c25f001600040068511042233542d78cc7092e00d43f28cf8801f010c005800d01f60934332820520d21b7482f400980e20012003c15f2045001600a8623013e091c384841906f5000600580090032003400086dd0dae12fc0028085000e4ce445a81d7010e46f2004c00b0032003400086dd010a002409e862303de3d8a004c00b0012003400c80010dba1b5c25f8717013e1c9407e86fd018a06ac005800d0002002438b86dd0032027c39286fd1a76534436b84bf06d600cc02180fb0049002600494e10016003400c84bf00021b5c00480bf0dba032c111800f013e00aa007c00b010a2632004c0090016000400280850396002c00c8133039a00dc0058001001a1b740d540098016000400680190dba1b5c25f8153001e002404f80fd002200ae0d5894b00763322008c00b0002001404281ca801f002c000800d00321b7436b84bf07720814008813d0886188c055800e8023002c0008019000a0ee410280850396002c000800d0dae006425f86dd013e003e00780428003002c008800b001a006406b80010da6099425f80430cb603f430c85bf00be185a012c03d159100660058019001a1b7406d800b001a006436e82650002021438b861906de122200cc0dd0016004600280850c0500260058085091100160db800b005600c41b6820b037a003436b8025010a00542ae80050112004404f80b70d2e17d47f28ce700ae0cc43e280088023022412e84cb016e064437f826c801300240088019005e090c0469052805f4ad429191f6803303b4124813a8023004407682492169004685f8243257500261348c2302c6028a002c00b010a00540128717000a002426586932712122408784470f8a064a007c0fd0bb100260058191037a00ac1bb8031004a0214244841304da01840678649040a088c0d54005801600c401280850aba00241128005006e03dc007815f005d0016005871700560db4018800d007203fc04280250aba0024112801304160ddc36b8005024e04a4260818b01fa00445a3811f01ee1764007802f084e058c1374011802209141c0803b0105001601284cb0f8a0094018855504b2001400c403980160214006802500561574004822500260ddc1b686d70062155438b8061021e135c102803909961a143e2819304b2110400cc26903b6052c00c40398982064422986ff04b203dc07e811900aa03c42ec8b7f06922db2015c02b001600c401287170dc21a342658253010a12244c68439260e00540c5814700521b9a018c00b001a))) (q (ReplayFast.packedGroup 4 0x5600a80c68027002400c8001025e001c01291390076030c2fd8065003604fc00983410086398466c8e1f03660082012c009003200041664007801200640008025000e025c00dc00900320004097801b00fd00960048019000204bc00391670037010403d400780120064000801b025e001c2c28010803723541a0805f005a046c01a40018012006401d826500860004041801b004a00a406180d7006e01b425240298106002400c803b09ba00542dd83c1022a045c025807300b6036419b401b81b6161400440018012161401980430012006400880db01ae0054014807d0002018402a813f003500a6019815f010a4262012c0090032032401d81310b12009407480650442245a005c66500890026004802b001600a401c80470112010a01cc00900ed00a601f92788013002c0048265007600f40ff8008801700e4014803b009a00e4014803b001500fe0669088807b1bf430c400b801600260608009091207cc02c83b9007e186406690a480170994004803900d200f40148703009200444c68489260e01640058445052a03348519089099e01da005c34b00a60f14005820480130024034804d00a2019c021400b80162e7a033c88702ca2a12026c06701810026004855d2551002612582592556002402185b3009a221a004c54517aa) (q (ReplayFast.packedGroup 3 0x242888013001619246738019184e0774364400b8056081400a800b04d500660008070801f0024013800e8007000400d84890022006400187750ed61cb401b8043003a007c031401b8086001400080090036043c01b8016803700140008265001200cc00d87570ed6088c39689330176033c00e8491009e036c035844901ae009c011401b84ca002400d8101002f009c00b401b800600cc0158081042a015a00cc01900860854703401980f201740214015840a0cdc03a9212802716740178d98800f12241188010800b0014000c00900760064000812f000e01940618025002629b40218015229607ec018923b15c9) (ReplayFast.packedGroup 2 0x1a15540218001000e000c0028065001e2b72002c00100de00640088001000e00140058009046203ec81d813f1cb1002e1028015156609aa004c649012a024a003c043000200242448007002203ec03c8ef71bd1002600480010006010c2888013001619241329389002e000c0218001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38073 : (runProg 6 (evenMask 217) (s38073,get4 s38073 0) p38073).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h27 h28 h30 h35 h56 h64 h68 h76 h80 h84 h90 h91 h94 h99 h100 h107 h109 h110 h117 h120 h127
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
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
  have u16 := (R u80 Z758 80)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u35 (R u7 (R u1 Z101 1) 7) 35)
  have good : Claims4 f s38073 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3675,(R Z6713 u68 68),(R u1 Z5 1)⟩,⟨Z909,Z4704,(R Z7491 u28 28),Z909⟩,⟨Z1837,(R (R Z5200 u90 90) u109 109),Z1837,Z1837⟩,⟨Z2670,(R Z5737 u127 127),Z2670,Z2670⟩⟩,⟨⟨Z267,Z3863,(R Z6820 u68 68),Z267⟩,⟨Z1109,(R Z4828 u76 76),Z7709,Z1109⟩,⟨(R Z2054 u56 56),(R (R Z5304 u56 56) u120 120),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2949 121),(R (R (R Z5825 u56 56) u109 109) u120 120),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4119 u127 127),Z6967,(R u65 Z418 65)⟩,⟨(R u27 Z1358 27),(R Z4915 u84 84),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2260,(R (R (R (R Z5416 u56 56) u90 90) u120 120) u127 127),Z2260,Z2260⟩,⟨(R u126 Z3200 126),(R Z6024 u68 68),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z659,(R Z4471 u100 100),Z7164,Z659⟩,⟨Z1659,(R (R Z5075 u84 84) u90 90),Z1659,Z1659⟩,⟨(R u80 Z2490 80),(R Z5642 u127 127),(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3447,Z6380,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3722,(R Z6737 u68 68),(R u65 Z25 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z4739 u76 76) u100 100),(R Z7527 u28 28),(R (R Z967 u84 84) u91 91)⟩,⟨(R (R Z1923 u109 109) u117 117),Z5245,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2722,(R Z5761 u109 109),Z2722,Z2722⟩⟩,⟨⟨(R u7 Z302 7),Z3886,(R (R Z6844 u28 28) u68 68),(R u7 Z302 7)⟩,⟨(R u7 Z1141 7),(R (R Z4850 u76 76) u107 107),(R Z7757 u28 28),(R u7 Z1141 7)⟩,⟨(R u121 Z2117 121),(R (R Z5356 u90 90) u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z5849 u117 117) u127 127),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z460,Z4199,(R Z6999 u28 28),Z460⟩,⟨Z1464,(R Z4947 u90 90),Z1464,Z1464⟩,⟨Z2308,(R Z5541 u127 127),Z2308,Z2308⟩,⟨Z3319,Z6100,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z725 7),(R Z4540 u117 117),Z7211,(R u7 Z725 7)⟩,⟨Z1717,(R Z5121 u84 84),Z1717,Z1717⟩,⟨(R u121 Z2542 121),(R (R (R Z5669 u56 56) u100 100) u120 120),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3522,(R Z6456 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3775,(R Z6759 u68 68),(R u1 Z41 1)⟩,⟨Z1032,(R (R (R Z4764 u76 76) u84 84) u117 117),(R Z7588 u28 28),Z1032⟩,⟨Z1960,(R (R Z5265 u56 56) u120 120),Z1960,Z1960⟩,⟨(R u62 Z2790 62),(R (R (R Z5787 u56 56) u120 120) u127 127),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4011 u76 76),(R Z6876 u68 68),(R u71 Z325 71)⟩,⟨Z1182,(R (R (R Z4868 u76 76) u107 107) u109 109),Z7812,Z1182⟩,⟨Z2166,(R Z5376 u90 90),Z2166,Z2166⟩,⟨(R u57 (R u27 Z3034 27) 57),(R (R Z5871 u117 117) u127 127),(R u57 (R u27 Z3034 27) 57),(R u57 (R u27 Z3034 27) 57)⟩⟩,⟨⟨(R Z515 u3 3),(R (R Z4268 u90 90) u100 100),Z7055,(R Z515 u3 3)⟩,⟨(R u27 Z1560 27),(R (R Z5009 u56 56) u120 120),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u62 Z2367 62),(R (R Z5574 u56 56) u120 120),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3353,Z6180,Z3353,Z3353⟩⟩,⟨⟨(R u80 Z800 80),(R Z4602 u107 107),(R Z7253 u28 28),(R u80 Z800 80)⟩,⟨(R Z1759 u100 100),(R (R (R Z5157 u84 84) u107 107) u109 109),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2605,(R Z5691 u100 100),Z2605,Z2605⟩,⟨Z3574,(R Z6536 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3821,(R Z6798 u68 68),(R Z162 u3 3)⟩,⟨Z1077,(R (R (R Z4790 u76 76) u90 90) u107 107),Z7626,Z1077⟩,⟨(R u7 Z1992 7),(R (R Z5284 u107 107) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z5806 u107 107) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4060 u90 90),Z6896,(R u80 (R u71 Z362 71) 80)⟩,⟨Z1235,(R (R Z4890 u76 76) u117 117),Z1235,Z1235⟩,⟨Z2244,(R (R Z5395 u90 90) u109 109),Z2244,Z2244⟩,⟨Z3119,(R Z5962 u68 68),Z3119,Z3119⟩⟩,⟨⟨Z609,(R Z4390 u109 109),Z7123,Z609⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R Z5044 u56 56) u120 120),(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),Z5606,(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3412,Z6248,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4646 u109 109) u127 127),(R Z7322 u28 28),(R u65 Z845 65)⟩,⟨(R u35 Z1821 35),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R u35 Z2633 35),(R (R Z5714 u56 56) u120 120),(R u35 Z2633 35),(R u35 Z2633 35)⟩,⟨Z3620,Z6616,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3691,(R Z6719 u68 68),(R u1 Z13 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z4711 u56 56) u117 117) u120 120),Z7500,(R (R Z914 u84 84) u90 90)⟩,⟨Z1879,(R Z5206 u90 90),Z1879,Z1879⟩,⟨Z2680,(R (R (R Z5747 u56 56) u117 117) u120 120),Z2680,Z2680⟩⟩,⟨⟨Z271,Z3873,(R (R Z6829 u28 28) u68 68),Z271⟩,⟨Z1118,(R Z4836 u76 76),Z7727,Z1118⟩,⟨(R (R Z2077 u100 100) u120 120),(R (R Z5310 u56 56) u120 120),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R u121 Z2954 121),(R (R Z5831 u109 109) u127 127),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4144 u84 84) u100 100),Z6976,(R u65 Z428 65)⟩,⟨(R (R u27 Z1364 27) u28 28),(R Z4928 u107 107),(R (R u27 Z1364 27) u28 28),(R (R u27 Z1364 27) u28 28)⟩,⟨Z2265,(R Z5513 u109 109),Z2265,Z2265⟩,⟨Z3229,Z6031,Z3229,Z3229⟩⟩,⟨⟨(R Z677 u30 30),(R Z4486 u100 100),Z7170,(R Z677 u30 30)⟩,⟨(R u35 (R u1 Z1672 1) 35),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u35 (R u1 Z1672 1) 35),(R u35 (R u1 Z1672 1) 35)⟩,⟨(R u80 Z2500 80),(R (R Z5649 u117 117) u127 127),(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3454,Z6404,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3733,(R Z6743 u68 68),(R u65 Z29 65)⟩,⟨Z973,(R (R Z4743 u76 76) u109 109),Z7535,Z973⟩,⟨Z1928,(R (R Z5250 u100 100) u109 109),Z1928,Z1928⟩,⟨Z2732,(R Z5766 u109 109),Z2732,Z2732⟩⟩,⟨⟨(R u7 Z309 7),(R Z3975 u76 76),(R Z6851 u68 68),(R u7 Z309 7)⟩,⟨(R u7 Z1148 7),(R (R Z4855 u76 76) u117 117),(R Z7763 u28 28),(R u7 Z1148 7)⟩,⟨Z2141,(R (R Z5361 u90 90) u100 100),Z2141,Z2141⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z5854 u56 56) u120 120),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z484,Z4215,Z7024,Z484⟩,⟨(R Z1472 u30 30),Z4973,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2318,(R (R Z5551 u107 107) u109 109),Z2318,Z2318⟩,⟨Z3323,Z6124,Z3323,Z3323⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4555 u107 107),(R Z7217 u28 28),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1726,(R (R (R Z5129 u84 84) u100 100) u107 107),Z1726,Z1726⟩,⟨Z2560,(R (R Z5673 u100 100) u107 107),Z2560,Z2560⟩,⟨Z3545,Z6476,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3782,(R Z6766 u68 68),(R u65 Z66 65)⟩,⟨Z1046,(R (R Z4772 u76 76) u100 100),(R Z7593 u28 28),Z1046⟩,⟨Z1969,Z5271,Z1969,Z1969⟩,⟨(R u126 Z2818 126),(R (R Z5791 u107 107) u109 109),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4016 u76 76) u107 107),(R Z6881 u68 68),(R u71 Z329 71)⟩,⟨(R Z1205 u56 56),(R (R (R (R Z4873 u56 56) u76 76) u107 107) u120 120),Z7835,(R Z1205 u56 56)⟩,⟨(R Z2185 u110 110),(R Z5380 u90 90),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R Z3092 u64 64),Z5890,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R Z4279 u90 90) u107 107),Z7084,(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R u27 Z1566 27),Z5016,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2404,(R Z5580 u127 127),Z2404,Z2404⟩,⟨Z3372,(R Z6196 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R (R Z4608 u107 107) u117 117),Z7262,(R u80 (R Z807 u76 76) 80)⟩,⟨(R Z1764 u100 100),(R (R (R Z5164 u84 84) u107 107) u127 127),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2611,(R (R (R Z5699 u56 56) u100 100) u120 120),Z2611,Z2611⟩,⟨Z3591,(R Z6552 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z194,Z3830,(R Z6804 u68 68),Z194⟩,⟨Z1083,(R (R Z4794 u76 76) u90 90),Z7639,Z1083⟩,⟨(R u7 Z1997 7),(R (R Z5288 u109 109) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2936 57),(R (R (R (R Z5811 u56 56) u107 107) u117 117) u120 120),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4079,Z6900,(R u80 (R u71 Z369 71) 80)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R (R (R Z4898 u56 56) u76 76) u117 117) u120 120),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2248,(R (R (R Z5400 u56 56) u90 90) u120 120),Z2248,Z2248⟩,⟨Z3124,(R Z5978 u68 68),Z3124,Z3124⟩⟩,⟨⟨Z621,Z4402,(R Z7129 u28 28),Z621⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5054 u56 56) u120 120),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2454,(R (R Z5614 u56 56) u120 120),Z2454,Z2454⟩,⟨Z3424,Z6264,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4662 u56 56) u120 120),Z7335,(R u65 Z853 65)⟩,⟨(R u35 Z1825 35),(R (R Z5186 u84 84) u127 127),(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨Z2644,(R (R (R Z5722 u56 56) u107 107) u120 120),Z2644,Z2644⟩,⟨Z3641,Z6660,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3708,(R Z6723 u68 68),(R u1 Z17 1)⟩,⟨(R u27 Z919 27),(R (R Z4722 u56 56) u120 120),Z7510,(R u27 Z919 27)⟩,⟨Z1894,(R Z5226 u107 107),Z1894,Z1894⟩,⟨(R Z2689 u56 56),(R (R (R Z5751 u56 56) u120 120) u127 127),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨Z290,Z3877,(R Z6834 u68 68),Z290⟩,⟨(R Z1126 u94 94),(R (R (R Z4840 u76 76) u100 100) u107 107),(R Z7737 u28 28),(R Z1126 u94 94)⟩,⟨(R (R Z2081 u100 100) u120 120),(R (R (R Z5337 u56 56) u90 90) u120 120),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u121 Z2958 121),(R (R (R Z5835 u56 56) u109 109) u120 120),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z440,(R Z4162 u84 84),(R Z6982 u28 28),Z440⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R Z4939 u90 90),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z5519,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨(R Z3233 u64 64),Z6048,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u80 Z689 80),(R Z4494 u100 100),(R Z7178 u28 28),(R u80 Z689 80)⟩,⟨(R u65 Z1692 65),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2512 57),(R (R Z5654 u100 100) u107 107),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3500,Z6416,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3739,(R Z6748 u68 68),(R u65 Z33 65)⟩,⟨Z980,(R Z4749 u76 76),Z7559,Z980⟩,⟨Z1946,(R Z5256 u100 100),Z1946,Z1946⟩,⟨Z2741,Z5772,Z2741,Z2741⟩⟩,⟨⟨(R u7 Z316 7),(R Z3982 u76 76),(R Z6858 u68 68),(R u7 Z316 7)⟩,⟨(R u71 Z1163 71),(R (R Z4860 u76 76) u109 109),Z7787,(R u71 Z1163 71)⟩,⟨Z2151,(R Z5366 u90 90),Z2151,Z2151⟩,⟨(R u57 Z3020 57),(R (R Z5860 u56 56) u120 120),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4224 u109 109),Z7037,(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1495 u94 94),(R Z4992 u100 100),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u62 Z2351 62),(R (R Z5558 u107 107) u127 127),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3328,Z6136,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4578 u56 56) u120 120),(R Z7228 u28 28),(R u71 Z748 71)⟩,⟨Z1738,(R (R Z5140 u84 84) u109 109),Z1738,Z1738⟩,⟨Z2582,(R (R Z5678 u100 100) u107 107),Z2582,Z2582⟩,⟨Z3551,(R Z6496 u28 28),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3799,(R Z6771 u68 68),(R u65 Z70 65)⟩,⟨Z1054,(R Z4778 u76 76),Z7603,Z1054⟩,⟨(R Z1975 u110 110),Z5275,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2838,(R (R (R Z5795 u107 107) u109 109) u127 127),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z333 71),(R Z4026 u76 76),Z6887,(R u71 Z333 71)⟩,⟨Z1210,(R (R (R Z4879 u76 76) u109 109) u117 117),Z7846,Z1210⟩,⟨Z2196,(R (R Z5384 u90 90) u107 107),Z2196,Z2196⟩,⟨Z3102,Z5918,Z3102,Z3102⟩⟩,⟨⟨Z561,(R Z4294 u90 90),Z7096,Z561⟩,⟨Z1582,(R (R Z5021 u107 107) u109 109),Z1582,Z1582⟩,⟨Z2411,(R (R (R Z5585 u56 56) u120 120) u127 127),Z2411,Z2411⟩,⟨Z3378,Z6212,Z3378,Z3378⟩⟩,⟨⟨Z811,(R (R Z4619 u107 107) u127 127),Z7284,Z811⟩,⟨(R u35 Z1779 35),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u35 Z1779 35),(R u35 Z1779 35)⟩,⟨Z2620,(R (R (R Z5704 u100 100) u117 117) u127 127),Z2620,Z2620⟩,⟨Z3596,Z6572,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3839,(R (R Z6808 u28 28) u68 68),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1095,(R (R (R Z4798 u76 76) u90 90) u127 127),(R Z7650 u28 28),Z1095⟩,⟨(R u71 Z2018 71),Z5292,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2941 57),(R (R (R (R Z5815 u56 56) u107 107) u120 120) u127 127),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4088 u107 107),(R Z6922 u28 28),(R u1 Z392 1)⟩,⟨Z1296,(R (R (R (R Z4902 u56 56) u76 76) u120 120) u127 127),Z1296,Z1296⟩,⟨Z2252,(R (R (R Z5405 u56 56) u90 90) u120 120),Z2252,Z2252⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z5990 u28 28) u68 68),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z631,(R (R Z4412 u56 56) u120 120),(R Z7136 u28 28),Z631⟩,⟨(R u80 Z1640 80),(R (R Z5061 u84 84) u100 100),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z5626 u109 109),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3433,Z6284,Z3433,Z3433⟩⟩,⟨⟨Z864,(R Z4670 u127 127),(R Z7354 u28 28),Z864⟩,⟨Z1829,(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),Z1829,Z1829⟩,⟨Z2661,(R Z5727 u109 109),Z2661,Z2661⟩,⟨Z3647,Z6674,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3715,(R Z6731 u68 68),(R u65 Z21 65)⟩,⟨(R Z940 u3 3),(R (R (R Z4727 u56 56) u120 120) u127 127),(R Z7522 u28 28),(R Z940 u3 3)⟩,⟨(R Z1919 u109 109),(R (R Z5232 u56 56) u120 120),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R Z5757 u107 107) u117 117),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩⟩,⟨⟨Z295,Z3881,(R (R Z6839 u28 28) u68 68),Z295⟩,⟨(R u7 Z1132 7),(R (R (R Z4845 u76 76) u100 100) u117 117),(R Z7745 u28 28),(R u7 Z1132 7)⟩,⟨(R u57 Z2089 57),(R (R Z5352 u90 90) u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2962 121),(R (R Z5844 u56 56) u120 120),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z452,(R (R (R Z4179 u56 56) u84 84) u120 120),Z6990,Z452⟩,⟨Z1447,(R (R Z4943 u90 90) u107 107),Z1447,Z1447⟩,⟨Z2296,(R (R Z5531 u100 100) u127 127),Z2296,Z2296⟩,⟨(R u126 Z3306 126),Z6068,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4507 u100 100),Z7202,(R u7 Z719 7)⟩,⟨(R u65 Z1704 65),(R Z5110 u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2524 57),(R (R Z5662 u100 100) u127 127),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3512,Z6436,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3759,(R Z6753 u68 68),(R u1 Z37 1)⟩,⟨Z989,(R (R Z4755 u76 76) u84 84),(R Z7578 u28 28),Z989⟩,⟨Z1953,(R Z5260 u109 109),Z1953,Z1953⟩,⟨(R u62 Z2777 62),(R (R (R Z5783 u56 56) u117 117) u120 120),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z320 71),(R Z3996 u76 76),(R Z6869 u68 68),(R u71 Z320 71)⟩,⟨(R u71 Z1171 71),(R (R Z4864 u76 76) u117 117),Z7808,(R u71 Z1171 71)⟩,⟨Z2160,(R (R Z5372 u90 90) u127 127),Z2160,Z2160⟩,⟨(R u57 Z3030 57),(R (R Z5866 u56 56) u120 120),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u27 Z496 27),(R (R Z4244 u56 56) u120 120),(R Z7043 u28 28),(R u27 Z496 27)⟩,⟨Z1499,(R (R (R Z4999 u56 56) u100 100) u120 120),Z1499,Z1499⟩,⟨(R u62 Z2360 62),(R (R (R Z5563 u56 56) u109 109) u120 120),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3339,Z6151,Z3339,Z3339⟩⟩,⟨⟨(R u80 Z788 80),(R (R Z4591 u107 107) u109 109),Z7244,(R u80 Z788 80)⟩,⟨Z1755,(R Z5146 u84 84),Z1755,Z1755⟩,⟨Z2589,(R (R (R (R Z5684 u56 56) u100 100) u109 109) u120 120),Z2589,Z2589⟩,⟨Z3568,Z6516,Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z156,Z3806,(R Z6793 u68 68),Z156⟩,⟨(R Z1073 u117 117),(R (R Z4785 u76 76) u90 90),Z7620,(R Z1073 u117 117)⟩,⟨(R u35 (R u7 Z1984 7) 35),(R Z5279 u107 107),(R u35 (R u7 Z1984 7) 35),(R u35 (R u7 Z1984 7) 35)⟩,⟨(R Z2850 u56 56),(R (R (R Z5799 u56 56) u107 107) u120 120),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4039 u56 56) u76 76) u120 120),(R Z6891 u28 28),(R u7 Z338 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z4884 u76 76),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u35 Z2207 35),(R (R (R Z5389 u90 90) u107 107) u127 127),(R u35 Z2207 35),(R u35 Z2207 35)⟩,⟨Z3114,Z5950,Z3114,Z3114⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R Z4376 u100 100),Z7105,(R (R Z571 u16 16) u28 28)⟩,⟨(R Z1603 u127 127),(R Z5029 u109 109),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2425,(R (R Z5597 u100 100) u127 127),Z2425,Z2425⟩,⟨Z3385,Z6232,Z3385,Z3385⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4636 u109 109) u117 117),Z7308,(R u1 Z828 1)⟩,⟨(R u35 (R Z1790 u3 3) 35),(R (R Z5174 u84 84) u117 117),(R u35 (R Z1790 u3 3) 35),(R u35 (R Z1790 u3 3) 35)⟩,⟨(R u35 Z2629 35),(R Z5709 u109 109),(R u35 Z2629 35),(R u35 Z2629 35)⟩,⟨Z3615,Z6596,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3859,(R Z6814 u68 68),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1103,(R Z4820 u76 76),(R Z7693 u28 28),Z1103⟩,⟨Z2030,(R Z5299 u117 117),Z2030,Z2030⟩,⟨(R u57 Z2945 57),(R (R Z5819 u109 109) u117 117),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4099,Z6955,(R u1 Z402 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z4910 u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2256,(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),Z2256,Z2256⟩,⟨(R u62 Z3191 62),(R Z6008 u68 68),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z650 u109 109),(R Z4434 u107 107),Z7149,(R Z650 u109 109)⟩,⟨Z1650,(R (R Z5069 u84 84) u117 117),Z1650,Z1650⟩,⟨Z2485,(R (R Z5631 u109 109) u127 127),Z2485,Z2485⟩,⟨Z3441,Z6356,Z3441,Z3441⟩⟩,⟨⟨Z877,(R Z4696 u117 117),Z7375,Z877⟩,⟨Z1833,(R (R Z5196 u90 90) u100 100),Z1833,Z1833⟩,⟨(R Z2665 u99 99),(R (R Z5731 u109 109) u127 127),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3661,Z6688,Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3677,(R Z6714 u68 68),(R u1 Z6 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4706 u127 127),Z7496,(R (R Z911 u84 84) u90 90)⟩,⟨Z1844,(R Z5201 u90 90),Z1844,Z1844⟩,⟨Z2674,(R Z5739 u117 117),Z2674,Z2674⟩⟩,⟨⟨Z268,Z3864,(R Z6821 u68 68),Z268⟩,⟨Z1112,(R Z4832 u76 76),Z7720,Z1112⟩,⟨(R Z2055 u56 56),(R (R (R Z5307 u56 56) u117 117) u120 120),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2950 121),(R (R Z5827 u109 109) u127 127),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4128 u84 84) u90 90),Z6968,(R u65 Z421 65)⟩,⟨(R u27 Z1360 27),(R (R (R Z4918 u56 56) u84 84) u120 120),(R u27 Z1360 27),(R u27 Z1360 27)⟩,⟨Z2261,(R (R Z5417 u90 90) u127 127),Z2261,Z2261⟩,⟨(R u126 Z3201 126),(R Z6028 u68 68),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z661,(R Z4475 u100 100),Z7165,Z661⟩,⟨(R u35 (R u1 Z1663 1) 35),(R (R (R Z5076 u84 84) u90 90) u100 100),(R u35 (R u1 Z1663 1) 35),(R u35 (R u1 Z1663 1) 35)⟩,⟨Z2497,(R (R Z5644 u56 56) u120 120),Z2497,Z2497⟩,⟨Z3449,Z6384,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3725,(R (R Z6738 u28 28) u68 68),(R u65 Z26 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z4740 u76 76),(R Z7528 u28 28),(R (R Z968 u84 84) u91 91)⟩,⟨Z1924,(R Z5246 u127 127),Z1924,Z1924⟩,⟨Z2723,(R Z5763 u109 109),Z2723,Z2723⟩⟩,⟨⟨(R u7 Z304 7),(R Z3903 u84 84),(R (R Z6845 u28 28) u68 68),(R u7 Z304 7)⟩,⟨(R u7 Z1143 7),(R (R Z4851 u76 76) u109 109),(R Z7759 u28 28),(R u7 Z1143 7)⟩,⟨(R u121 Z2119 121),(R (R Z5358 u90 90) u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z5850 u56 56) u120 120),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z462,Z4200,Z7003,Z462⟩,⟨(R Z1469 u30 30),(R (R (R Z4949 u56 56) u90 90) u120 120),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2310,(R Z5542 u107 107),Z2310,Z2310⟩,⟨Z3320,Z6104,Z3320,Z3320⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z4542 u56 56) u120 120),Z7212,(R u80 (R u71 Z733 71) 80)⟩,⟨Z1723,(R (R (R Z5124 u56 56) u84 84) u120 120),Z1723,Z1723⟩,⟨(R u121 Z2547 121),(R Z5670 u100 100),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3524,Z6460,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3776,(R Z6760 u68 68),(R u1 Z42 1)⟩,⟨Z1038,(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),(R Z7589 u28 28),Z1038⟩,⟨Z1962,Z5266,Z1962,Z1962⟩,⟨(R u62 Z2792 62),(R Z5788 u127 127),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4012 u76 76),(R Z6877 u68 68),(R u71 Z326 71)⟩,⟨Z1193,(R (R Z4869 u76 76) u107 107),Z7813,Z1193⟩,⟨Z2171,(R Z5377 u90 90),Z2171,Z2171⟩,⟨(R u121 Z3046 121),(R (R (R Z5872 u56 56) u120 120) u127 127),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4275 u90 90),Z7066,(R (R Z540 u76 76) u91 91)⟩,⟨Z1563,(R Z5012 u107 107),Z1563,Z1563⟩,⟨(R u62 Z2368 62),(R Z5576 u127 127),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3355,Z6184,Z3355,Z3355⟩⟩,⟨⟨(R u80 Z804 80),(R Z4603 u107 107),(R Z7254 u28 28),(R u80 Z804 80)⟩,⟨(R Z1760 u100 100),(R (R Z5158 u84 84) u107 107),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2607,(R (R Z5692 u100 100) u127 127),Z2607,Z2607⟩,⟨Z3575,(R Z6538 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3823,(R Z6800 u68 68),(R Z163 u3 3)⟩,⟨Z1079,(R (R (R Z4791 u76 76) u90 90) u109 109),Z7627,Z1079⟩,⟨(R u7 Z1993 7),(R Z5285 u109 109),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R Z5807 u107 107) u117 117),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z363 71),Z4067,Z6897,(R u71 Z363 71)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R (R Z4891 u56 56) u76 76) u120 120),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2245,(R (R (R Z5396 u90 90) u109 109) u127 127),Z2245,Z2245⟩,⟨Z3120,(R Z5964 u68 68),Z3120,Z3120⟩⟩,⟨⟨Z615,(R Z4391 u109 109),Z7124,Z615⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5046 u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z5607 u127 127),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3413,Z6252,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4647 u109 109) u127 127),Z7328,(R u65 Z847 65)⟩,⟨(R u35 Z1822 35),(R Z5181 u84 84),(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨Z2635,Z5715,Z2635,Z2635⟩,⟨Z3632,Z6620,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3696,(R Z6720 u68 68),(R u1 Z14 1)⟩,⟨(R Z915 u90 90),(R (R (R Z4712 u56 56) u117 117) u120 120),(R Z7502 u28 28),(R Z915 u90 90)⟩,⟨Z1885,(R (R Z5207 u90 90) u127 127),Z1885,Z1885⟩,⟨Z2681,(R Z5748 u117 117),Z2681,Z2681⟩⟩,⟨⟨Z287,Z3874,(R Z6830 u68 68),Z287⟩,⟨Z1121,(R (R Z4837 u76 76) u127 127),Z7729,Z1121⟩,⟨(R Z2078 u100 100),(R (R (R Z5311 u56 56) u120 120) u127 127),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u121 Z2955 121),(R (R (R (R Z5832 u56 56) u109 109) u117 117) u120 120),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4146 u84 84),Z6977,(R u65 Z430 65)⟩,⟨(R (R u27 Z1365 27) u28 28),Z4930,(R (R u27 Z1365 27) u28 28),(R (R u27 Z1365 27) u28 28)⟩,⟨Z2266,Z5514,Z2266,Z2266⟩,⟨Z3230,Z6032,Z3230,Z3230⟩⟩,⟨⟨(R u80 Z679 80),(R Z4487 u100 100),Z7174,(R u80 Z679 80)⟩,⟨(R u35 (R u1 Z1674 1) 35),(R (R (R Z5080 u84 84) u90 90) u109 109),(R u35 (R u1 Z1674 1) 35),(R u35 (R u1 Z1674 1) 35)⟩,⟨(R Z2501 u110 110),(R (R Z5650 u56 56) u120 120),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3456,Z6408,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3735,(R Z6744 u68 68),(R u65 Z30 65)⟩,⟨Z974,(R Z4745 u76 76),Z7542,Z974⟩,⟨Z1931,(R Z5251 u100 100),Z1931,Z1931⟩,⟨Z2735,(R (R Z5767 u109 109) u127 127),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z310 7),(R Z3976 u76 76),(R Z6852 u68 68),(R u7 Z310 7)⟩,⟨(R u7 Z1149 7),(R (R (R Z4856 u56 56) u76 76) u120 120),(R Z7764 u28 28),(R u7 Z1149 7)⟩,⟨Z2143,(R (R (R Z5362 u90 90) u100 100) u127 127),Z2143,Z2143⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R (R Z5857 u56 56) u117 117) u120 120),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4218 u107 107),Z7026,(R (R Z487 u76 76) u90 90)⟩,⟨Z1485,Z4981,Z1485,Z1485⟩,⟨Z2319,(R Z5553 u107 107),Z2319,Z2319⟩,⟨Z3325,Z6128,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z742 71),(R Z4559 u109 109),Z7222,(R u71 Z742 71)⟩,⟨Z1729,(R (R (R Z5130 u84 84) u100 100) u109 109),Z1729,Z1729⟩,⟨Z2563,(R (R Z5674 u100 100) u107 107),Z2563,Z2563⟩,⟨Z3546,Z6484,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3783,(R Z6767 u68 68),(R u65 Z67 65)⟩,⟨Z1047,(R Z4774 u76 76),(R Z7594 u28 28),Z1047⟩,⟨(R Z1971 u110 110),Z5272,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R (R Z2821 u117 117) u120 120),(R (R (R Z5792 u107 107) u109 109) u117 117),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4019 u76 76) u109 109),(R Z6883 u68 68),(R u71 Z330 71)⟩,⟨(R Z1206 u56 56),(R (R (R Z4875 u76 76) u107 107) u127 127),Z7837,(R Z1206 u56 56)⟩,⟨(R Z2187 u110 110),(R (R Z5381 u90 90) u127 127),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R (R Z3093 u28 28) u64 64),Z5898,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z548,(R (R Z4280 u90 90) u107 107),(R Z7085 u28 28),Z548⟩,⟨Z1569,(R (R Z5018 u56 56) u120 120),Z1569,Z1569⟩,⟨Z2405,(R (R (R Z5581 u56 56) u117 117) u120 120),Z2405,Z2405⟩,⟨Z3373,Z6200,Z3373,Z3373⟩⟩,⟨⟨(R u80 Z808 80),(R (R (R Z4610 u56 56) u107 107) u120 120),Z7267,(R u80 Z808 80)⟩,⟨(R u35 Z1768 35),(R (R Z5165 u84 84) u109 109),(R u35 Z1768 35),(R u35 Z1768 35)⟩,⟨Z2612,(R (R Z5701 u100 100) u127 127),Z2612,Z2612⟩,⟨Z3593,(R Z6560 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3833,(R Z6805 u68 68),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1086,(R (R (R Z4795 u76 76) u90 90) u117 117),Z7641,Z1086⟩,⟨(R u71 Z2007 71),(R (R (R Z5289 u56 56) u109 109) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2938 57),(R (R Z5812 u107 107) u117 117),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4083,Z6911,(R u71 Z370 71)⟩,⟨(R u121 Z1279 121),(R (R Z4899 u76 76) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2249,(R Z5401 u90 90),Z2249,Z2249⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z5980 u68 68),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z623,(R Z4406 u117 117),(R Z7132 u28 28),Z623⟩,⟨Z1637,(R (R (R Z5055 u56 56) u120 120) u127 127),Z1637,Z1637⟩,⟨Z2456,(R (R Z5617 u107 107) u109 109),Z2456,Z2456⟩,⟨Z3425,Z6272,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4663 u56 56) u120 120),Z7337,(R u65 Z854 65)⟩,⟨(R u35 Z1826 35),(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),(R u35 Z1826 35),(R u35 Z1826 35)⟩,⟨Z2646,(R Z5723 u107 107),Z2646,Z2646⟩,⟨Z3642,Z6664,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3710,(R Z6726 u68 68),(R (R u1 Z18 1) u3 3)⟩,⟨(R u27 Z922 27),(R (R Z4723 u56 56) u120 120),(R Z7512 u28 28),(R u27 Z922 27)⟩,⟨Z1895,(R Z5227 u109 109),Z1895,Z1895⟩,⟨(R Z2691 u56 56),(R Z5752 u127 127),(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨Z291,Z3878,(R Z6835 u68 68),Z291⟩,⟨(R Z1127 u94 94),(R (R (R Z4841 u76 76) u100 100) u109 109),(R Z7742 u28 28),(R Z1127 u94 94)⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z5341 u90 90),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u121 Z2959 121),(R (R (R (R Z5836 u56 56) u109 109) u120 120) u127 127),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z443,(R Z4164 u84 84),Z6986,Z443⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R Z4940 u90 90) u100 100),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R Z5524 u100 100) u109 109),(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨(R Z3234 u64 64),Z6052,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R (R Z4502 u56 56) u100 100) u120 120),Z7179,(R (R Z703 u94 94) u110 110)⟩,⟨(R u65 Z1694 65),(R (R Z5086 u84 84) u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2518 57),(R (R Z5655 u100 100) u109 109),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3501,Z6420,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3741,(R Z6750 u68 68),(R u65 Z34 65)⟩,⟨Z982,(R (R Z4750 u76 76) u127 127),Z7561,Z982⟩,⟨Z1948,(R (R Z5257 u100 100) u127 127),Z1948,Z1948⟩,⟨Z2744,(R Z5773 u127 127),Z2744,Z2744⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R Z3983 u76 76),(R Z6859 u68 68),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u71 Z1165 71),(R Z4861 u76 76),Z7796,(R u71 Z1165 71)⟩,⟨Z2154,(R (R Z5369 u90 90) u117 117),Z2154,Z2154⟩,⟨(R u57 Z3021 57),(R (R (R Z5861 u56 56) u120 120) u127 127),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z491 u90 90),Z4228,Z7039,(R Z491 u90 90)⟩,⟨(R Z1496 u94 94),(R (R Z4993 u100 100) u107 107),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u62 Z2354 62),(R Z5560 u109 109),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3331,Z6138,Z3331,Z3331⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4579 u56 56) u120 120),Z7234,(R u71 Z749 71)⟩,⟨Z1743,(R Z5141 u84 84),Z1743,Z1743⟩,⟨Z2584,(R (R (R Z5679 u100 100) u107 107) u127 127),Z2584,Z2584⟩,⟨Z3563,Z6500,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3801,(R Z6774 u68 68),(R u65 Z71 65)⟩,⟨Z1060,(R (R Z4780 u76 76) u117 117),Z7604,Z1060⟩,⟨(R Z1976 u110 110),(R Z5276 u127 127),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2839,(R Z5796 u107 107),Z2839,Z2839⟩⟩,⟨⟨Z334,(R Z4030 u76 76),Z6888,Z334⟩,⟨Z1222,(R (R (R (R Z4880 u56 56) u76 76) u109 109) u120 120),Z7848,Z1222⟩,⟨(R u35 Z2198 35),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u35 Z2198 35),(R u35 Z2198 35)⟩,⟨Z3105,Z5930,Z3105,Z3105⟩⟩,⟨⟨(R (R Z567 u16 16) u28 28),(R (R Z4300 u90 90) u117 117),(R Z7097 u28 28),(R (R Z567 u16 16) u28 28)⟩,⟨(R Z1600 u91 91),(R Z5023 u107 107),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2413,(R Z5586 u127 127),Z2413,Z2413⟩,⟨Z3380,Z6216,Z3380,Z3380⟩⟩,⟨⟨(R u1 Z814 1),(R Z4627 u109 109),Z7285,(R u1 Z814 1)⟩,⟨(R u35 (R Z1787 u3 3) 35),(R (R (R (R Z5169 u56 56) u84 84) u109 109) u120 120),(R u35 (R Z1787 u3 3) 35),(R u35 (R Z1787 u3 3) 35)⟩,⟨(R u35 Z2623 35),(R (R (R Z5705 u56 56) u100 100) u120 120),(R u35 Z2623 35),(R u35 Z2623 35)⟩,⟨Z3610,Z6580,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3841,(R Z6810 u68 68),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1097 u30 30),(R Z4813 u76 76),(R Z7688 u28 28),(R Z1097 u30 30)⟩,⟨(R u71 Z2019 71),(R Z5294 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2942 57),(R (R Z5816 u107 107) u127 127),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4091 u109 109),Z6926,(R u1 Z396 1)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z4904 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2253,(R Z5406 u90 90),Z2253,Z2253⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z5992 u28 28) u68 68),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z646,Z4416,Z7141,Z646⟩,⟨Z1641,(R Z5063 u84 84),Z1641,Z1641⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z5627 u109 109),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3434,Z6288,Z3434,Z3434⟩⟩,⟨⟨Z869,(R (R Z4682 u56 56) u120 120),(R Z7357 u28 28),Z869⟩,⟨Z1830,(R (R Z5192 u84 84) u127 127),Z1830,Z1830⟩,⟨(R Z2662 u99 99),(R (R Z5728 u109 109) u117 117),(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3649,Z6675,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3716,(R Z6734 u68 68),(R u65 Z22 65)⟩,⟨Z956,(R Z4734 u76 76),(R Z7523 u28 28),Z956⟩,⟨(R Z1920 u117 117),Z5233,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2716 u84 84) u100 100),(R (R (R Z5758 u56 56) u107 107) u120 120),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨Z296,Z3882,(R (R Z6840 u28 28) u68 68),Z296⟩,⟨(R u7 Z1135 7),(R (R (R (R Z4846 u56 56) u76 76) u100 100) u120 120),(R Z7746 u28 28),(R u7 Z1135 7)⟩,⟨(R u57 Z2095 57),(R (R Z5353 u90 90) u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2963 121),(R Z5846 u127 127),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z453,(R (R (R Z4180 u56 56) u84 84) u120 120),(R Z6996 u28 28),Z453⟩,⟨Z1458,(R (R Z4944 u90 90) u109 109),Z1458,Z1458⟩,⟨Z2297,Z5537,Z2297,Z2297⟩,⟨(R (R Z3315 u120 120) u127 127),Z6080,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4518 u107 107),Z7204,(R u7 Z720 7)⟩,⟨(R Z1706 u99 99),(R (R Z5111 u84 84) u117 117),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u57 Z2525 57),(R (R Z5663 u100 100) u107 107),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3517,Z6440,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3760,(R (R Z6754 u28 28) u68 68),(R u1 Z38 1)⟩,⟨(R Z994 u28 28),(R (R (R Z4756 u76 76) u84 84) u100 100),Z7583,(R Z994 u28 28)⟩,⟨Z1954,Z5261,Z1954,Z1954⟩,⟨(R u62 Z2780 62),(R Z5784 u117 117),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4002 u76 76) u100 100),(R Z6872 u68 68),(R u71 Z321 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z4865 u56 56) u76 76) u120 120),Z7809,(R u71 Z1172 71)⟩,⟨Z2161,(R (R Z5373 u90 90) u107 107),Z2161,Z2161⟩,⟨(R u57 (R u27 Z3031 27) 57),(R (R (R Z5867 u56 56) u120 120) u127 127),(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩⟩,⟨⟨(R u27 Z499 27),(R Z4251 u127 127),Z7044,(R u27 Z499 27)⟩,⟨Z1553,Z5002,Z1553,Z1553⟩,⟨(R u62 Z2362 62),(R (R Z5565 u109 109) u127 127),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3341,Z6152,Z3341,Z3341⟩⟩,⟨⟨(R u80 Z794 80),(R (R Z4592 u107 107) u109 109),(R Z7248 u28 28),(R u80 Z794 80)⟩,⟨Z1756,(R (R Z5149 u84 84) u109 109),Z1756,Z1756⟩,⟨Z2598,(R (R Z5685 u100 100) u109 109),Z2598,Z2598⟩,⟨Z3569,Z6524,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z158,Z3808,(R Z6794 u68 68),Z158⟩,⟨(R Z1074 u117 117),(R (R (R Z4787 u76 76) u90 90) u100 100),Z7623,(R Z1074 u117 117)⟩,⟨(R u7 Z1986 7),(R (R Z5281 u107 107) u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z5800 u107 107),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4042 u76 76),Z6892,(R u7 Z340 7)⟩,⟨(R Z1232 u120 120),(R (R Z4885 u76 76) u117 117),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2212,(R (R Z5390 u90 90) u109 109),Z2212,Z2212⟩,⟨Z3115,(R Z5956 u68 68),Z3115,Z3115⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z4380,Z7107,(R (R Z572 u16 16) u28 28)⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R (R Z5033 u56 56) u109 109) u120 120),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2427,Z5598,Z2427,Z2427⟩,⟨Z3386,Z6240,Z3386,Z3386⟩⟩,⟨⟨(R u1 Z830 1),(R (R (R Z4638 u56 56) u109 109) u120 120),Z7309,(R u1 Z830 1)⟩,⟨(R u35 (R Z1791 u3 3) 35),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u35 (R Z1791 u3 3) 35),(R u35 (R Z1791 u3 3) 35)⟩,⟨(R u35 Z2630 35),Z5710,(R u35 Z2630 35),(R u35 Z2630 35)⟩,⟨Z3616,Z6600,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z247,Z3860,(R Z6816 u68 68),Z247⟩,⟨Z1105,(R (R Z4822 u76 76) u117 117),(R Z7695 u28 28),Z1105⟩,⟨Z2041,(R (R Z5300 u56 56) u120 120),Z2041,Z2041⟩,⟨(R u57 Z2946 57),(R (R (R Z5820 u56 56) u109 109) u120 120),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4108 u117 117),Z6957,(R u1 Z404 1)⟩,⟨(R u27 Z1352 27),(R Z4911 u84 84),(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨Z2257,(R (R Z5413 u90 90) u117 117),Z2257,Z2257⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6012 u68 68),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R Z651 u109 109),(R Z4439 u109 109),Z7158,(R Z651 u109 109)⟩,⟨(R u80 Z1651 80),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u80 Z2487 80),(R (R Z5635 u56 56) u120 120),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3443,Z6360,Z3443,Z3443⟩⟩,⟨⟨Z879,(R (R Z4698 u56 56) u120 120),Z7390,Z879⟩,⟨Z1834,(R Z5197 u90 90),Z1834,Z1834⟩,⟨Z2666,(R Z5734 u117 117),Z2666,Z2666⟩,⟨Z3663,Z6700,Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3689,(R Z6717 u68 68),(R u1 Z7 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4707 u127 127),Z7497,(R (R Z912 u84 84) u90 90)⟩,⟨Z1871,(R (R Z5204 u90 90) u117 117),Z1871,Z1871⟩,⟨Z2675,(R (R Z5740 u56 56) u120 120),Z2675,Z2675⟩⟩,⟨⟨Z269,Z3866,(R Z6825 u68 68),Z269⟩,⟨Z1114,(R (R Z4834 u76 76) u117 117),Z7723,Z1114⟩,⟨Z2058,(R Z5308 u117 117),Z2058,Z2058⟩,⟨(R u121 Z2952 121),(R (R Z5828 u109 109) u117 117),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4136 u84 84),(R Z6972 u28 28),(R u65 Z422 65)⟩,⟨(R u27 Z1361 27),(R Z4921 u90 90),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨Z2262,(R Z5509 u100 100),Z2262,Z2262⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),Z6029,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R (R Z4478 u100 100) u107 107),Z7167,(R (R Z675 u16 16) u30 30)⟩,⟨(R u1 Z1666 1),(R (R Z5077 u84 84) u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u80 Z2498 80),(R Z5646 u127 127),(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3451,Z6392,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3729,(R Z6739 u68 68),(R u65 Z27 65)⟩,⟨(R Z969 u91 91),(R Z4741 u76 76),(R Z7529 u28 28),(R Z969 u91 91)⟩,⟨Z1925,(R Z5247 u100 100),Z1925,Z1925⟩,⟨Z2729,(R (R Z5764 u109 109) u117 117),Z2729,Z2729⟩⟩,⟨⟨(R u7 Z305 7),Z3931,(R (R Z6846 u28 28) u68 68),(R u7 Z305 7)⟩,⟨(R u7 Z1145 7),(R Z4853 u76 76),(R Z7760 u28 28),(R u7 Z1145 7)⟩,⟨(R (R Z2131 u107 107) u109 109),(R (R (R Z5359 u90 90) u100 100) u117 117),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R (R Z5851 u56 56) u120 120) u127 127),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z464,(R Z4206 u100 100),Z7022,Z464⟩,⟨(R Z1470 u30 30),(R Z4950 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2313,(R Z5547 u117 117),Z2313,Z2313⟩,⟨Z3321,Z6108,Z3321,Z3321⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z4543 u56 56) u120 120),Z7213,(R u80 (R u71 Z736 71) 80)⟩,⟨Z1724,(R Z5125 u84 84),Z1724,Z1724⟩,⟨(R u121 Z2548 121),(R (R Z5671 u100 100) u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3530,Z6464,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3778,(R Z6761 u68 68),(R u1 Z43 1)⟩,⟨Z1041,(R (R Z4768 u76 76) u90 90),(R Z7591 u28 28),Z1041⟩,⟨Z1963,(R Z5268 u107 107),Z1963,Z1963⟩,⟨(R u126 Z2815 126),(R (R Z5789 u107 107) u109 109),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4014 u76 76) u107 107),(R Z6878 u68 68),(R u71 Z327 71)⟩,⟨Z1194,(R (R Z4870 u76 76) u107 107),Z7815,Z1194⟩,⟨Z2177,(R (R Z5378 u90 90) u117 117),Z2177,Z2177⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),(R Z5874 u68 68),(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4276 u90 90),Z7082,(R (R Z541 u76 76) u107 107)⟩,⟨(R u27 Z1564 27),(R Z5013 u109 109),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2401,(R Z5577 u117 117),Z2401,Z2401⟩,⟨Z3357,Z6188,Z3357,Z3357⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R Z4604 u107 107),(R Z7255 u28 28),(R u80 (R Z805 u76 76) 80)⟩,⟨(R Z1761 u100 100),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2608,(R (R (R Z5695 u56 56) u100 100) u120 120),Z2608,Z2608⟩,⟨Z3579,(R Z6548 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3824,(R Z6801 u68 68),(R Z164 u3 3)⟩,⟨Z1080,(R (R Z4792 u76 76) u90 90),Z7632,Z1080⟩,⟨(R u35 (R u7 Z1995 7) 35),(R Z5286 u109 109),(R u35 (R u7 Z1995 7) 35),(R u35 (R u7 Z1995 7) 35)⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R (R Z5808 u56 56) u107 107) u120 120),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z364 71),Z4068,Z6898,(R u71 Z364 71)⟩,⟨(R u57 Z1242 57),(R (R Z4893 u76 76) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2246,(R Z5397 u90 90),Z2246,Z2246⟩,⟨Z3121,(R Z5968 u68 68),Z3121,Z3121⟩⟩,⟨⟨Z618,(R Z4392 u109 109),Z7126,Z618⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5048 u56 56) u120 120),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z5609 u109 109),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3417,(R Z6256 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4648 u109 109) u127 127),Z7329,(R u65 Z849 65)⟩,⟨(R u35 Z1823 35),(R (R Z5182 u84 84) u127 127),(R u35 Z1823 35),(R u35 Z1823 35)⟩,⟨Z2640,(R (R Z5717 u107 107) u109 109),Z2640,Z2640⟩,⟨Z3633,Z6628,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3703,(R (R Z6721 u28 28) u68 68),(R u1 Z15 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4716 u117 117),Z7506,(R (R Z916 u84 84) u90 90)⟩,⟨Z1888,Z5222,Z1888,Z1888⟩,⟨Z2682,(R (R Z5749 u117 117) u127 127),Z2682,Z2682⟩⟩,⟨⟨Z288,Z3875,(R Z6831 u68 68),Z288⟩,⟨(R Z1123 u94 94),(R (R Z4838 u76 76) u100 100),(R Z7735 u28 28),(R Z1123 u94 94)⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z5312 u127 127),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u121 Z2956 121),(R (R Z5833 u109 109) u117 117),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4150 u84 84),Z6978,(R u65 Z431 65)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),Z4931,(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2280,Z5516,Z2280,Z2280⟩,⟨Z3231,Z6036,Z3231,Z3231⟩⟩,⟨⟨(R u80 Z680 80),(R Z4490 u100 100),Z7175,(R u80 Z680 80)⟩,⟨(R u1 Z1677 1),(R (R Z5081 u84 84) u90 90),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2507,(R (R (R Z5651 u56 56) u120 120) u127 127),Z2507,Z2507⟩,⟨Z3458,(R Z6410 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3737,(R Z6745 u68 68),(R u65 Z31 65)⟩,⟨Z976,(R Z4746 u76 76),Z7557,Z976⟩,⟨Z1937,(R (R Z5254 u100 100) u117 117),Z1937,Z1937⟩,⟨Z2738,(R Z5770 u117 117),Z2738,Z2738⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z3978 u76 76) u84 84),(R Z6854 u68 68),(R u7 Z314 7)⟩,⟨(R u71 Z1158 71),(R (R Z4858 u76 76) u127 127),(R Z7765 u28 28),(R u71 Z1158 71)⟩,⟨Z2147,(R Z5363 u90 90),Z2147,Z2147⟩,⟨Z3018,(R Z5858 u117 117),Z3018,Z3018⟩⟩,⟨⟨(R Z488 u76 76),(R Z4219 u107 107),Z7027,(R Z488 u76 76)⟩,⟨Z1487,(R (R Z4988 u56 56) u120 120),Z1487,Z1487⟩,⟨Z2320,(R (R Z5555 u107 107) u117 117),Z2320,Z2320⟩,⟨Z3326,(R Z6130 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z745 71),Z4570,Z7223,(R u71 Z745 71)⟩,⟨Z1734,(R (R (R Z5134 u84 84) u100 100) u117 117),Z1734,Z1734⟩,⟨Z2570,(R (R (R Z5676 u100 100) u107 107) u117 117),Z2570,Z2570⟩,⟨Z3547,Z6488,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3786,(R (R Z6769 u28 28) u68 68),(R u65 Z68 65)⟩,⟨Z1049,(R (R Z4775 u76 76) u107 107),(R Z7595 u28 28),Z1049⟩,⟨(R Z1972 u110 110),(R Z5273 u117 117),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2825,(R (R (R (R Z5793 u56 56) u107 107) u109 109) u120 120),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4020 u76 76) u109 109),Z6884,(R u71 Z331 71)⟩,⟨(R Z1207 u56 56),(R (R Z4876 u76 76) u109 109),Z7843,(R Z1207 u56 56)⟩,⟨(R Z2188 u110 110),(R (R (R Z5382 u90 90) u107 107) u109 109),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R (R Z3094 u28 28) u64 64),Z5902,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z550,(R (R Z4283 u90 90) u109 109),Z7090,Z550⟩,⟨Z1577,Z5019,Z1577,Z1577⟩,⟨Z2407,(R (R Z5583 u117 117) u127 127),Z2407,Z2407⟩,⟨Z3375,Z6202,Z3375,Z3375⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R Z4614 u107 107),Z7268,(R u80 (R Z809 u76 76) 80)⟩,⟨(R u35 Z1771 35),(R (R Z5166 u84 84) u109 109),(R u35 Z1771 35),(R u35 Z1771 35)⟩,⟨Z2613,(R (R (R (R Z5702 u56 56) u100 100) u117 117) u120 120),Z2613,Z2613⟩,⟨Z3594,(R Z6562 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3835,(R Z6806 u68 68),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,(R (R (R (R Z4796 u56 56) u76 76) u90 90) u120 120),(R Z7646 u28 28),Z1088⟩,⟨(R u71 Z2012 71),(R Z5290 u109 109),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2939 57),(R (R (R Z5813 u107 107) u117 117) u127 127),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z387,Z4084,Z6912,Z387⟩,⟨(R u121 Z1280 121),(R (R (R Z4900 u76 76) u117 117) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2250,(R (R Z5402 u90 90) u127 127),Z2250,Z2250⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z5984 u68 68),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z625,(R Z4408 u117 117),(R Z7133 u28 28),Z625⟩,⟨(R u80 Z1638 80),(R Z5059 u84 84),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2459,(R (R (R Z5622 u56 56) u107 107) u120 120),Z2459,Z2459⟩,⟨Z3427,Z6276,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4664 u56 56) u120 120),Z7338,(R u65 Z856 65)⟩,⟨(R u35 Z1827 35),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u35 Z1827 35),(R u35 Z1827 35)⟩,⟨Z2648,(R (R Z5724 u107 107) u127 127),Z2648,Z2648⟩,⟨Z3644,Z6672,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3712,(R Z6728 u68 68),(R u65 Z19 65)⟩,⟨(R u27 Z926 27),(R (R Z4724 u56 56) u120 120),Z7518,(R u27 Z926 27)⟩,⟨Z1897,Z5229,Z1897,Z1897⟩,⟨Z2694,(R (R Z5753 u107 107) u109 109),Z2694,Z2694⟩⟩,⟨⟨Z293,Z3879,(R Z6836 u68 68),Z293⟩,⟨(R Z1128 u94 94),(R (R Z4842 u76 76) u100 100),(R Z7743 u28 28),(R Z1128 u94 94)⟩,⟨Z2083,(R (R Z5348 u90 90) u117 117),Z2083,Z2083⟩,⟨(R u121 Z2960 121),(R (R Z5837 u109 109) u127 127),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z446,(R Z4171 u84 84),Z6988,Z446⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R Z4941 u90 90),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),(R Z5527 u100 100),(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨(R u126 Z3302 126),Z6056,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z705,(R (R (R Z4504 u56 56) u100 100) u120 120),Z7185,Z705⟩,⟨(R u65 Z1695 65),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2521 57),(R Z5656 u100 100),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3505,Z6428,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z35,Z3754,(R Z6751 u68 68),Z35⟩,⟨Z983,(R (R Z4751 u76 76) u84 84),Z7566,Z983⟩,⟨Z1949,Z5258,Z1949,Z1949⟩,⟨Z2745,(R (R Z5776 u56 56) u120 120),Z2745,Z2745⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z3988 u76 76) u90 90),(R Z6860 u68 68),(R u71 Z318 71)⟩,⟨(R u71 Z1167 71),(R Z4862 u76 76),Z7803,(R u71 Z1167 71)⟩,⟨Z2157,(R (R (R Z5370 u56 56) u90 90) u120 120),Z2157,Z2157⟩,⟨(R u57 (R u27 Z3022 27) 57),(R (R (R Z5863 u56 56) u117 117) u120 120),(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4231,Z7040,(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1497 u94 94),(R (R Z4994 u100 100) u109 109),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u62 Z2356 62),(R Z5561 u109 109),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3333,Z6148,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z751 71),Z4583,(R Z7238 u28 28),(R u71 Z751 71)⟩,⟨Z1744,(R (R Z5144 u84 84) u117 117),Z1744,Z1744⟩,⟨Z2585,(R (R Z5680 u100 100) u109 109),Z2585,Z2585⟩,⟨Z3564,Z6504,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3803,(R Z6775 u68 68),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1070,(R (R (R Z4781 u56 56) u76 76) u120 120),Z7608,Z1070⟩,⟨Z1977,(R (R Z5277 u107 107) u109 109),Z1977,Z1977⟩,⟨(R Z2848 u56 56),(R Z5797 u107 107),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4032 u76 76),Z6889,(R u7 Z335 7)⟩,⟨(R Z1229 u84 84),(R (R (R Z4882 u76 76) u109 109) u127 127),Z7849,(R Z1229 u84 84)⟩,⟨(R u35 Z2200 35),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R u35 Z2200 35),(R u35 Z2200 35)⟩,⟨Z3106,Z5934,Z3106,Z3106⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R (R Z4303 u56 56) u90 90) u120 120),Z7102,(R (R Z569 u16 16) u28 28)⟩,⟨(R (R Z1601 u91 91) u127 127),(R (R (R Z5026 u56 56) u107 107) u120 120),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2415,(R (R Z5589 u100 100) u107 107),Z2415,Z2415⟩,⟨Z3382,Z6218,Z3382,Z3382⟩⟩,⟨⟨(R u1 Z817 1),(R Z4631 u109 109),Z7287,(R u1 Z817 1)⟩,⟨(R u35 (R Z1788 u3 3) 35),(R (R (R Z5171 u84 84) u109 109) u127 127),(R u35 (R Z1788 u3 3) 35),(R u35 (R Z1788 u3 3) 35)⟩,⟨(R u35 Z2625 35),(R (R (R (R Z5706 u56 56) u100 100) u120 120) u127 127),(R u35 Z2625 35),(R u35 Z2625 35)⟩,⟨Z3613,Z6584,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3854,(R Z6812 u68 68),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1098 u30 30),(R Z4815 u76 76),(R Z7689 u28 28),(R Z1098 u30 30)⟩,⟨(R u71 Z2023 71),(R (R Z5295 u56 56) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2943 57),(R Z5817 u109 109),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4092 u109 109),(R Z6949 u28 28),(R u1 Z398 1)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z4905 u84 84) u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2254,(R (R Z5407 u90 90) u127 127),Z2254,Z2254⟩,⟨(R u62 Z3181 62),(R Z5996 u68 68),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z647 u109 109),(R Z4418 u127 127),Z7147,(R Z647 u109 109)⟩,⟨(R u80 Z1642 80),(R Z5066 u84 84),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R (R Z2479 u16 16) u64 64),(R (R Z5628 u109 109) u117 117),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3437,Z6292,Z3437,Z3437⟩⟩,⟨⟨Z873,(R (R Z4683 u56 56) u120 120),Z7367,Z873⟩,⟨Z1831,(R Z5194 u90 90),Z1831,Z1831⟩,⟨(R Z2663 u99 99),(R (R (R Z5729 u56 56) u109 109) u120 120),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3651,Z6680,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3718,(R Z6735 u68 68),(R u65 Z23 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z4735 u76 76) u90 90),(R Z7525 u28 28),(R (R Z964 u84 84) u91 91)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5234 u127 127),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),(R Z5759 u107 107),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩⟩,⟨⟨Z297,Z3883,(R (R Z6842 u28 28) u68 68),Z297⟩,⟨(R u7 Z1137 7),(R (R (R Z4848 u76 76) u100 100) u127 127),(R Z7754 u28 28),(R u7 Z1137 7)⟩,⟨(R u57 Z2097 57),(R (R (R Z5354 u90 90) u100 100) u107 107),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2964 121),(R (R (R Z5847 u56 56) u117 117) u120 120),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z456,(R Z4182 u84 84),(R Z6997 u28 28),Z456⟩,⟨Z1459,(R Z4945 u90 90),Z1459,Z1459⟩,⟨Z2299,(R Z5538 u117 117),Z2299,Z2299⟩,⟨Z3317,Z6084,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z722 7),(R Z4519 u107 107),(R Z7205 u28 28),(R u7 Z722 7)⟩,⟨Z1712,(R (R (R Z5112 u56 56) u84 84) u120 120),Z1712,Z1712⟩,⟨(R u121 Z2535 121),(R Z5665 u100 100),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3519,Z6448,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3762,(R Z6755 u68 68),(R u1 Z39 1)⟩,⟨(R Z995 u28 28),(R (R Z4758 u76 76) u84 84),Z7584,(R Z995 u28 28)⟩,⟨Z1956,Z5262,Z1956,Z1956⟩,⟨(R u62 Z2781 62),(R (R Z5785 u117 117) u127 127),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4003 u76 76) u100 100),(R Z6874 u68 68),(R u71 Z322 71)⟩,⟨(R u71 Z1174 71),(R Z4866 u76 76),Z7810,(R u71 Z1174 71)⟩,⟨Z2162,(R (R Z5374 u90 90) u109 109),Z2162,Z2162⟩,⟨(R u57 Z3032 57),(R (R (R Z5869 u56 56) u117 117) u120 120),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z500,(R Z4260 u90 90),Z7048,Z500⟩,⟨(R u27 Z1554 27),(R Z5004 u109 109),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u62 Z2364 62),(R (R Z5569 u56 56) u120 120),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3351,Z6168,Z3351,Z3351⟩⟩,⟨⟨(R u80 Z798 80),(R Z4594 u107 107),(R Z7251 u28 28),(R u80 Z798 80)⟩,⟨Z1757,(R (R Z5153 u84 84) u117 117),Z1757,Z1757⟩,⟨Z2599,(R (R (R Z5686 u100 100) u109 109) u127 127),Z2599,Z2599⟩,⟨Z3570,Z6528,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z160,Z3809,(R Z6795 u68 68),Z160⟩,⟨(R Z1075 u117 117),(R (R Z4788 u76 76) u90 90),Z7624,(R Z1075 u117 117)⟩,⟨(R u7 Z1987 7),(R (R (R Z5282 u56 56) u107 107) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z5803 u107 107) u117 117),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4052 u84 84),Z6893,(R u7 Z341 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z4886 u56 56) u76 76) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2242,(R (R (R Z5393 u90 90) u109 109) u117 117),Z2242,Z2242⟩,⟨Z3117,(R Z5958 u68 68),Z3117,Z3117⟩⟩,⟨⟨Z599,Z4383,Z7114,Z599⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R Z5039 u56 56) u120 120),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),Z5603,(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3388,Z6244,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4639 u56 56) u109 109) u120 120),(R Z7310 u28 28),(R u65 Z840 65)⟩,⟨(R u35 Z1819 35),(R (R Z5177 u84 84) u127 127),(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨Z2631,Z5712,Z2631,Z2631⟩,⟨Z3617,Z6612,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z261,Z3861,(R Z6817 u68 68),Z261⟩,⟨Z1106,(R (R (R Z4823 u56 56) u76 76) u120 120),Z7707,Z1106⟩,⟨Z2052,Z5301,Z2052,Z2052⟩,⟨(R u57 Z2947 57),(R (R Z5822 u109 109) u127 127),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4111 u56 56) u120 120),(R Z6961 u28 28),(R u1 Z405 1)⟩,⟨(R u27 Z1353 27),(R (R Z4913 u84 84) u109 109),(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨Z2258,(R (R (R Z5414 u90 90) u117 117) u127 127),Z2258,Z2258⟩,⟨(R u126 Z3195 126),(R Z6016 u68 68),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z652,(R (R Z4459 u56 56) u120 120),Z7161,Z652⟩,⟨(R u80 Z1652 80),(R Z5071 u84 84),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2488,(R Z5637 u127 127),Z2488,Z2488⟩,⟨Z3445,(R Z6364 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z882,(R (R Z4699 u56 56) u120 120),Z7396,Z882⟩,⟨Z1835,(R Z5198 u90 90),Z1835,Z1835⟩,⟨Z2668,(R (R Z5735 u56 56) u120 120),Z2668,Z2668⟩,⟨Z3668,Z6704,Z3668,Z3668⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3690,(R Z6718 u68 68),(R u1 Z12 1)⟩,⟨(R Z913 u84 84),(R (R (R Z4710 u56 56) u117 117) u120 120),Z7499,(R Z913 u84 84)⟩,⟨Z1876,(R (R (R Z5205 u56 56) u90 90) u120 120),Z1876,Z1876⟩,⟨Z2676,(R (R Z5744 u56 56) u120 120),Z2676,Z2676⟩⟩,⟨⟨Z270,Z3868,(R Z6827 u68 68),Z270⟩,⟨Z1115,(R (R (R Z4835 u56 56) u76 76) u120 120),Z7724,Z1115⟩,⟨Z2071,(R (R Z5309 u117 117) u127 127),Z2071,Z2071⟩,⟨(R u121 Z2953 121),(R (R (R Z5829 u56 56) u109 109) u120 120),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4142 u84 84) u100 100),Z6974,(R u65 Z424 65)⟩,⟨(R (R u27 Z1363 27) u28 28),Z4927,(R (R u27 Z1363 27) u28 28),(R (R u27 Z1363 27) u28 28)⟩,⟨Z2264,Z5510,Z2264,Z2264⟩,⟨Z3228,Z6030,Z3228,Z3228⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R (R Z4483 u100 100) u109 109),Z7168,(R (R Z676 u16 16) u30 30)⟩,⟨(R u1 Z1668 1),(R (R Z5078 u84 84) u90 90),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u80 Z2499 80),(R (R (R Z5647 u56 56) u117 117) u120 120),(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3452,Z6400,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3732,(R Z6740 u68 68),(R u65 Z28 65)⟩,⟨Z971,(R (R Z4742 u76 76) u107 107),(R Z7530 u28 28),Z971⟩,⟨Z1927,(R (R Z5249 u100 100) u107 107),Z1927,Z1927⟩,⟨Z2731,(R (R (R Z5765 u56 56) u109 109) u120 120),Z2731,Z2731⟩⟩,⟨⟨(R u7 Z308 7),(R Z3939 u107 107),(R Z6850 u68 68),(R u7 Z308 7)⟩,⟨(R u7 Z1146 7),(R Z4854 u76 76),(R Z7761 u28 28),(R u7 Z1146 7)⟩,⟨Z2136,(R (R (R (R Z5360 u56 56) u90 90) u100 100) u120 120),Z2136,Z2136⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z5852 u127 127),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z473,Z4211,Z7023,Z473⟩,⟨(R Z1471 u30 30),(R (R Z4951 u90 90) u127 127),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2316,(R (R Z5548 u56 56) u120 120),Z2316,Z2316⟩,⟨Z3322,Z6120,Z3322,Z3322⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4554 u107 107),Z7216,(R u80 (R u71 Z739 71) 80)⟩,⟨Z1725,(R (R Z5127 u84 84) u100 100),Z1725,Z1725⟩,⟨(R Z2556 u117 117),(R (R (R Z5672 u100 100) u107 107) u109 109),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3531,Z6472,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3780,(R Z6762 u68 68),(R u1 Z44 1)⟩,⟨Z1044,(R Z4771 u76 76),(R Z7592 u28 28),Z1044⟩,⟨Z1966,(R Z5269 u109 109),Z1966,Z1966⟩,⟨(R u126 Z2816 126),(R (R Z5790 u107 107) u109 109),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4015 u76 76) u107 107),(R Z6879 u68 68),(R u71 Z328 71)⟩,⟨Z1203,(R (R (R Z4872 u76 76) u107 107) u117 117),Z7834,Z1203⟩,⟨(R Z2183 u110 110),(R (R (R Z5379 u56 56) u90 90) u120 120),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3071,Z5878,Z3071,Z3071⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R (R Z4278 u90 90) u107 107),Z7083,(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R u27 Z1565 27),Z5015,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2402,(R (R Z5578 u56 56) u120 120),Z2402,Z2402⟩,⟨Z3359,Z6192,Z3359,Z3359⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R (R Z4607 u107 107) u117 117),Z7261,(R u80 (R Z806 u76 76) 80)⟩,⟨(R Z1762 u100 100),(R (R Z5163 u84 84) u107 107),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2610,(R Z5696 u100 100),Z2610,Z2610⟩,⟨Z3589,(R Z6551 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z166 u3 3),Z3825,(R Z6802 u68 68),(R Z166 u3 3)⟩,⟨Z1082,(R (R Z4793 u76 76) u90 90),(R Z7633 u28 28),Z1082⟩,⟨(R u35 (R u7 Z1996 7) 35),(R Z5287 u109 109),(R u35 (R u7 Z1996 7) 35),(R u35 (R u7 Z1996 7) 35)⟩,⟨(R u57 Z2935 57),(R (R Z5810 u107 107) u127 127),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4076 u100 100),Z6899,(R u80 (R u71 Z368 71) 80)⟩,⟨(R u57 Z1245 57),(R (R (R Z4895 u56 56) u76 76) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2247,(R (R Z5399 u90 90) u117 117),Z2247,Z2247⟩,⟨Z3123,(R Z5976 u68 68),Z3123,Z3123⟩⟩,⟨⟨Z620,Z4396,(R Z7128 u28 28),Z620⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z5051 u56 56) u117 117) u120 120),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),Z5612,(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3422,Z6260,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z851 65),(R Z4660 u117 117),(R Z7333 u28 28),(R u65 Z851 65)⟩,⟨(R u35 Z1824 35),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨Z2643,(R Z5718 u107 107),Z2643,Z2643⟩,⟨Z3635,Z6656,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3707,(R Z6722 u68 68),(R u1 Z16 1)⟩,⟨Z917,(R (R Z4718 u117 117) u127 127),Z7508,Z917⟩,⟨Z1893,Z5224,Z1893,Z1893⟩,⟨Z2686,(R (R Z5750 u56 56) u120 120),Z2686,Z2686⟩⟩,⟨⟨Z289,Z3876,(R Z6833 u68 68),Z289⟩,⟨(R Z1124 u94 94),(R (R Z4839 u76 76) u100 100),(R Z7736 u28 28),(R Z1124 u94 94)⟩,⟨(R Z2080 u120 120),(R (R Z5336 u90 90) u117 117),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2957 121),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z436,(R (R Z4154 u84 84) u107 107),Z6980,Z436⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z4934 u56 56) u120 120),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z5517 u117 117),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨(R Z3232 u64 64),Z6040,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z683,(R Z4491 u100 100),Z7176,Z683⟩,⟨(R u1 Z1678 1),(R (R Z5083 u84 84) u90 90),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u57 Z2509 57),(R Z5652 u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3498,(R Z6412 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3738,(R Z6746 u68 68),(R u65 Z32 65)⟩,⟨Z977,(R (R (R Z4748 u56 56) u76 76) u120 120),Z7558,Z977⟩,⟨Z1945,(R (R (R Z5255 u56 56) u100 100) u120 120),Z1945,Z1945⟩,⟨Z2740,(R (R Z5771 u56 56) u120 120),Z2740,Z2740⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z3980 u76 76) u84 84),(R Z6857 u68 68),(R u7 Z315 7)⟩,⟨(R u71 Z1161 71),(R (R Z4859 u76 76) u107 107),(R Z7768 u28 28),(R u71 Z1161 71)⟩,⟨Z2149,(R (R Z5365 u90 90) u109 109),Z2149,Z2149⟩,⟨(R u57 Z3019 57),(R (R Z5859 u117 117) u127 127),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4223 u109 109),Z7031,(R (R Z489 u76 76) u90 90)⟩,⟨Z1490,(R Z4991 u100 100),Z1490,Z1490⟩,⟨Z2321,(R (R (R Z5556 u56 56) u107 107) u120 120),Z2321,Z2321⟩,⟨Z3327,(R Z6132 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u71 Z746 71),(R Z4576 u117 117),Z7225,(R u71 Z746 71)⟩,⟨Z1735,(R (R (R (R Z5135 u56 56) u84 84) u100 100) u120 120),Z1735,Z1735⟩,⟨Z2581,(R (R (R (R Z5677 u56 56) u100 100) u107 107) u120 120),Z2581,Z2581⟩,⟨Z3550,Z6492,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3789,(R Z6770 u68 68),(R u65 Z69 65)⟩,⟨Z1051,(R Z4777 u76 76),(R Z7596 u28 28),Z1051⟩,⟨(R Z1974 u110 110),(R (R Z5274 u56 56) u120 120),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2836,(R (R Z5794 u107 107) u109 109),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z332 71),(R Z4022 u76 76),Z6885,(R u71 Z332 71)⟩,⟨(R Z1208 u56 56),(R (R Z4877 u76 76) u109 109),Z7844,(R Z1208 u56 56)⟩,⟨(R u35 Z2194 35),(R (R Z5383 u90 90) u107 107),(R u35 Z2194 35),(R u35 Z2194 35)⟩,⟨(R (R Z3097 u28 28) u64 64),Z5906,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z555,(R (R Z4284 u90 90) u109 109),Z7091,Z555⟩,⟨Z1581,(R Z5020 u127 127),Z1581,Z1581⟩,⟨Z2408,(R (R Z5584 u56 56) u120 120),Z2408,Z2408⟩,⟨Z3376,Z6204,Z3376,Z3376⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R (R Z4618 u107 107) u127 127),Z7283,(R u80 (R Z810 u76 76) 80)⟩,⟨(R u35 Z1773 35),(R (R Z5167 u84 84) u109 109),(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨(R u35 Z2619 35),(R (R Z5703 u100 100) u117 117),(R u35 Z2619 35),(R u35 Z2619 35)⟩,⟨Z3595,(R Z6568 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3837,(R Z6807 u68 68),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1089,(R (R Z4797 u76 76) u90 90),(R Z7647 u28 28),Z1089⟩,⟨(R u71 Z2013 71),(R (R Z5291 u109 109) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2940 57),(R (R (R Z5814 u56 56) u107 107) u120 120),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4086 u107 107),Z6918,(R u1 Z389 1)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R (R Z4901 u56 56) u76 76) u120 120),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2251,(R (R Z5404 u90 90) u117 117),Z2251,Z2251⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z5988 u68 68),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z628,(R (R Z4411 u56 56) u120 120),(R Z7134 u28 28),Z628⟩,⟨Z1639,(R Z5060 u84 84),Z1639,Z1639⟩,⟨(R Z2475 u64 64),(R Z5623 u107 107),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3430,Z6280,Z3430,Z3430⟩⟩,⟨⟨Z859,Z4666,Z7339,Z859⟩,⟨(R u35 Z1828 35),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨(R Z2660 u99 99),(R Z5725 u109 109),(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3645,Z6673,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3713,(R Z6729 u68 68),(R u65 Z20 65)⟩,⟨(R u27 Z932 27),(R (R (R Z4726 u56 56) u120 120) u127 127),Z7520,(R u27 Z932 27)⟩,⟨Z1898,(R Z5231 u117 117),Z1898,Z1898⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z5754 u107 107),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨Z294,Z3880,(R Z6837 u68 68),Z294⟩,⟨Z1129,(R (R Z4843 u76 76) u100 100),(R Z7744 u28 28),Z1129⟩,⟨(R u57 Z2086 57),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2961 121),(R (R Z5840 u56 56) u120 120),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z450,(R Z4172 u84 84),Z6989,Z450⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z4942 u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2294 u76 76) u100 100),(R (R (R Z5529 u56 56) u100 100) u120 120),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R u126 Z3303 126),Z6060,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4506 u100 100),Z7186,(R u7 Z716 7)⟩,⟨(R u65 Z1703 65),(R (R Z5107 u84 84) u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2522 57),(R (R (R Z5660 u56 56) u100 100) u120 120),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3506,Z6432,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,(R Z6752 u68 68),(R u1 Z36 1)⟩,⟨Z986,(R (R (R Z4752 u76 76) u84 84) u90 90),(R Z7568 u28 28),Z986⟩,⟨Z1951,(R Z5259 u107 107),Z1951,Z1951⟩,⟨Z2772,(R (R Z5780 u56 56) u120 120),Z2772,Z2772⟩⟩,⟨⟨(R u71 Z319 71),(R Z3995 u76 76),(R Z6861 u68 68),(R u71 Z319 71)⟩,⟨(R u71 Z1169 71),(R Z4863 u76 76),Z7806,(R u71 Z1169 71)⟩,⟨Z2159,(R Z5371 u90 90),Z2159,Z2159⟩,⟨(R u57 Z3029 57),(R Z5864 u117 117),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z493,(R (R Z4243 u56 56) u120 120),Z7041,Z493⟩,⟨(R Z1498 u94 94),(R Z4995 u100 100),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u62 Z2358 62),(R (R Z5562 u109 109) u117 117),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3337,Z6149,Z3337,Z3337⟩⟩,⟨⟨(R u80 Z787 80),(R (R Z4590 u107 107) u109 109),Z7243,(R u80 Z787 80)⟩,⟨Z1746,(R (R (R Z5145 u56 56) u84 84) u120 120),Z1746,Z1746⟩,⟨Z2586,(R (R (R Z5683 u100 100) u109 109) u117 117),Z2586,Z2586⟩,⟨Z3566,Z6512,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3805,(R Z6777 u68 68),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1072 u117 117),(R Z4782 u76 76),Z7609,(R Z1072 u117 117)⟩,⟨(R u7 Z1981 7),(R Z5278 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2849 u56 56),(R (R Z5798 u107 107) u117 117),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4038 u56 56) u76 76) u120 120),Z6890,(R u7 Z337 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z4883 u76 76),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u35 Z2206 35),(R (R Z5388 u90 90) u107 107),(R u35 Z2206 35),(R u35 Z2206 35)⟩,⟨Z3107,Z5942,Z3107,Z3107⟩⟩,⟨⟨(R Z570 u28 28),(R (R (R Z4304 u56 56) u90 90) u120 120),Z7103,(R Z570 u28 28)⟩,⟨(R (R Z1602 u91 91) u127 127),(R (R Z5028 u107 107) u127 127),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2417,(R (R (R Z5595 u56 56) u100 100) u120 120),Z2417,Z2417⟩,⟨Z3384,Z6224,Z3384,Z3384⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4635 u109 109) u117 117),Z7288,(R u1 Z823 1)⟩,⟨(R u35 (R Z1789 u3 3) 35),(R Z5172 u84 84),(R u35 (R Z1789 u3 3) 35),(R u35 (R Z1789 u3 3) 35)⟩,⟨Z2626,(R Z5708 u107 107),Z2626,Z2626⟩,⟨Z3614,Z6592,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3858,(R Z6813 u68 68),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1101 u30 30),(R (R Z4818 u76 76) u109 109),(R Z7692 u28 28),(R Z1101 u30 30)⟩,⟨(R Z2024 u99 99),(R Z5297 u127 127),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u57 Z2944 57),(R Z5818 u109 109),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u1 Z401 1),Z4096,Z6953,(R u1 Z401 1)⟩,⟨(R Z1312 u28 28),(R (R Z4909 u84 84) u100 100),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2255,(R (R (R Z5409 u56 56) u90 90) u120 120),Z2255,Z2255⟩,⟨(R u62 Z3182 62),(R Z6000 u68 68),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R Z649 u109 109),(R Z4420 u127 127),Z7148,(R Z649 u109 109)⟩,⟨(R u80 Z1649 80),(R Z5068 u84 84),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R (R Z2480 u16 16) u64 64),(R (R (R Z5629 u56 56) u109 109) u120 120),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3439,Z6352,Z3439,Z3439⟩⟩,⟨⟨Z875,(R (R Z4684 u56 56) u120 120),Z7372,Z875⟩,⟨Z1832,(R Z5195 u90 90),Z1832,Z1832⟩,⟨(R Z2664 u99 99),(R Z5730 u109 109),(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3656,Z6684,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3719,(R Z6736 u68 68),(R u65 Z24 65)⟩,⟨(R Z966 u84 84),(R Z4738 u76 76),(R Z7526 u28 28),(R Z966 u84 84)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5243 u117 117),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R Z5760 u107 107) u127 127),(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩⟩,⟨⟨Z298,Z3885,(R (R Z6843 u28 28) u68 68),Z298⟩,⟨(R u7 Z1139 7),(R Z4849 u76 76),(R Z7755 u28 28),(R u7 Z1139 7)⟩,⟨Z2105,(R (R (R Z5355 u90 90) u100 100) u109 109),Z2105,Z2105⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z5848 u117 117),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z459,(R Z4192 u90 90),(R Z6998 u28 28),Z459⟩,⟨Z1461,(R Z4946 u90 90),Z1461,Z1461⟩,⟨Z2304,(R (R Z5539 u56 56) u120 120),Z2304,Z2304⟩,⟨Z3318,Z6092,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z723 7),(R Z4523 u109 109),Z7210,(R u7 Z723 7)⟩,⟨Z1713,(R (R Z5114 u84 84) u127 127),Z1713,Z1713⟩,⟨(R u121 Z2541 121),(R Z5667 u100 100),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3521,Z6452,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3763,(R Z6756 u68 68),(R u1 Z40 1)⟩,⟨Z1023,(R (R (R Z4759 u76 76) u84 84) u107 107),Z7586,Z1023⟩,⟨Z1957,(R Z5264 u117 117),Z1957,Z1957⟩,⟨(R u62 Z2789 62),(R (R Z5786 u56 56) u120 120),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4007 u76 76),(R Z6875 u68 68),(R u71 Z324 71)⟩,⟨(R u71 Z1175 71),(R (R Z4867 u76 76) u127 127),Z7811,(R u71 Z1175 71)⟩,⟨Z2164,(R Z5375 u90 90),Z2164,Z2164⟩,⟨(R u57 (R u27 Z3033 27) 57),(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩⟩,⟨⟨(R u27 Z503 27),(R (R Z4266 u90 90) u100 100),Z7050,(R u27 Z503 27)⟩,⟨Z1557,Z5007,Z1557,Z1557⟩,⟨(R u62 Z2365 62),(R Z5571 u127 127),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3352,Z6172,Z3352,Z3352⟩⟩,⟨⟨(R u80 Z799 80),(R Z4598 u107 107),(R Z7252 u28 28),(R u80 Z799 80)⟩,⟨Z1758,(R (R (R Z5154 u56 56) u84 84) u120 120),Z1758,Z1758⟩,⟨Z2602,(R (R (R Z5690 u56 56) u100 100) u120 120),Z2602,Z2602⟩,⟨Z3572,Z6532,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z161,Z3818,(R (R Z6796 u28 28) u68 68),Z161⟩,⟨Z1076,(R (R Z4789 u76 76) u90 90),Z7625,Z1076⟩,⟨(R u35 (R u7 Z1990 7) 35),(R Z5283 u107 107),(R u35 (R u7 Z1990 7) 35),(R u35 (R u7 Z1990 7) 35)⟩,⟨(R (R Z2874 u117 117) u120 120),(R (R (R Z5804 u56 56) u107 107) u120 120),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z344 7),Z4055,Z6895,(R u7 Z344 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z4888 u76 76) u127 127),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2243,(R (R (R (R Z5394 u56 56) u90 90) u109 109) u120 120),Z2243,Z2243⟩,⟨Z3118,(R Z5960 u68 68),Z3118,Z3118⟩⟩,⟨⟨Z606,(R Z4387 u107 107),(R Z7118 u28 28),Z606⟩,⟨Z1606,(R Z5043 u117 117),Z1606,Z1606⟩,⟨(R (R Z2449 u107 107) u109 109),(R (R Z5605 u56 56) u120 120),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3390,Z6245,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4640 u56 56) u109 109) u120 120),Z7316,(R u65 Z843 65)⟩,⟨(R u35 Z1820 35),(R (R Z5179 u84 84) u117 117),(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨(R u35 Z2632 35),(R Z5713 u117 117),(R u35 Z2632 35),(R u35 Z2632 35)⟩,⟨Z3619,Z6614,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z265,Z3862,(R Z6818 u68 68),Z265⟩,⟨Z1108,(R (R Z4825 u76 76) u127 127),Z7708,Z1108⟩,⟨(R Z2053 u56 56),(R Z5302 u127 127),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2948 57),(R (R Z5824 u109 109) u117 117),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4112 u56 56) u120 120),Z6965,(R u65 Z415 65)⟩,⟨(R u27 Z1355 27),(R Z4914 u84 84),(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨Z2259,(R (R (R Z5415 u56 56) u90 90) u120 120),Z2259,Z2259⟩,⟨(R u126 Z3197 126),(R Z6020 u68 68),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z657,Z4464,Z7163,Z657⟩,⟨(R Z1654 u94 94),(R (R Z5072 u84 84) u127 127),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u80 Z2489 80),(R (R Z5640 u56 56) u120 120),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3446,Z6368,Z3446,Z3446⟩⟩,⟨⟨Z897,(R (R Z4700 u56 56) u120 120),Z7490,Z897⟩,⟨Z1836,(R (R Z5199 u90 90) u107 107),Z1836,Z1836⟩,⟨Z2669,Z5736,Z2669,Z2669⟩,⟨Z3670,Z6708,Z3670,Z3670⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38073 ok38073)
