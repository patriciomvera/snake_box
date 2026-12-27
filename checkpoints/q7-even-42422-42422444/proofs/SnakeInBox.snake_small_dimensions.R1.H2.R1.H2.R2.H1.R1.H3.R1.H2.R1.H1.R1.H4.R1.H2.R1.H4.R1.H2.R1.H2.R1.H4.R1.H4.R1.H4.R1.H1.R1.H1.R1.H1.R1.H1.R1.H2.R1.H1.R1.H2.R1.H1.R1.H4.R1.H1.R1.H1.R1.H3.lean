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
private def s20692 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1117012564825276444) (lf 155653) (lf 155653)) (node (lf 125905692565637) (lf 936838887815544840) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449747535) (lf 7674737335355692335136) (lf 7449747535) (lf 7449747535)) (lf 3211543)) (node (node (lf 95118293049477) (lf 1026943867054456884) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288719399) (lf 7010429357724455305228) (lf 3288719399) (lf 3288719399)) (node (lf 66526963769417) (lf 8191327243009885143088) (lf 66526963769417) (lf 66526963769417)) (lf 3375461)) (node (node (lf 10000416900) (lf 1785940) (lf 10000416900) (lf 10000416900)) (node (lf 12684992669) (lf 7305631310497920057364) (lf 12684992669) (lf 12684992669)) (lf 195720049893444) (lf 9328820276)) (node (node (lf 8117414157133615890572) (lf 118761215164496) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 126457663250566) (lf 8560009908611962896406) (lf 126457663250566) (lf 126457663250566)) (lf 202317522141232) (lf 105558753935384))) (node (node (node (lf 1335443) (lf 12483657772) (lf 1335443) (lf 1335443)) (node (lf 1035923583015338118) (lf 1044928579017981960) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040845519) (lf 8560081973902582349860) (lf 16040845519) (lf 16040845519)) (lf 3391789)) (node (node (lf 1302667) (lf 1786042) (lf 1302667) (lf 1302667)) (node (lf 16040452263) (lf 7674521151578461880332) (lf 16040452263) (lf 16040452263)) (node (lf 990912328639266970) (lf 1044953873154637912) (lf 990912328639266970) (lf 990912328639266970)) (lf 3375481)) (node (node (lf 48930482233367) (lf 15302606948) (lf 48930482233367) (lf 48930482233367)) (node (lf 106115691421857) (lf 8191102047635353419796) (lf 106115691421857) (lf 106115691421857)) (lf 131407277777123) (lf 1008918475777507404)) (node (node (lf 10671579287) (lf 675621309442588680) (lf 10671579287) (lf 10671579287)) (node (lf 48933166948361) (lf 7231916392896497319958) (lf 48933166948361) (lf 48933166948361)) (lf 2023655) (lf 123151745450008))) (node (node (node (lf 11074183301) (lf 14631141420) (lf 11074183301) (lf 11074183301)) (node (lf 102815948431523) (lf 130854232637448) (lf 102815948431523) (lf 102815948431523)) (node (lf 123159329734800) (lf 8560081975002093977638) (lf 123159329734800) (lf 123159329734800)) (lf 3162439)) (node (node (lf 3288473609) (lf 112155958018120) (lf 3288473609) (lf 3288473609)) (node (lf 12550824083) (lf 7305658327697637818380) (lf 12550824083) (lf 12550824083)) (node (lf 14967070879) (lf 8560226106682844512324) (lf 14967070879) (lf 14967070879)) (lf 9060122648)) (node (node (lf 120407194837147) (lf 13288128520) (lf 120407194837147) (lf 120407194837147)) (node (lf 13356277955) (lf 7305766418486741418004) (lf 13356277955) (lf 13356277955)) (lf 57731273498697) (lf 864776894657298456)) (node (node (lf 123708011454623) (lf 720658405899026440) (lf 123708011454623) (lf 123708011454623)) (node (lf 981897982089117834) (lf 7969885235038023893014) (lf 981897982089117834) (lf 981897982089117834)) (lf 1810621) (lf 1035951066443415576))) (node (node (node (lf 221195) (lf 1026932871938015284) (lf 221195) (lf 221195)) (node (lf 130303739125901) (lf 972891874627551240) (lf 130303739125901) (lf 130303739125901)) (node (lf 53332287348821) (lf 891813892698193962) (lf 53332287348821) (lf 53332287348821)) (lf 3375445)) (node (node (lf 10403094675) (lf 15435874376) (lf 10403094675) (lf 10403094675)) (node (lf 105016045559979) (lf 828744804740546580) (lf 105016045559979) (lf 105016045559979)) (lf 123710025113761) (lf 85770967089180)) (node (node (lf 88521223397517) (lf 114360618450986) (lf 88521223397517) (lf 88521223397517)) (node (lf 125907840311491) (lf 8560262109091584475156) (lf 125907840311491) (lf 125907840311491)) (lf 15638249700) (lf 4832264216)) (node (node (lf 11476967587) (lf 972862187813158920) (lf 11476967587) (lf 11476967587)) (node (lf 130306155323589) (lf 6493992592248802672672) (lf 130306155323589) (lf 130306155323589)) (lf 3482023) (lf 981890282352541724)))) (node (node (node (node (lf 1106053) (lf 102266124533804) (lf 1106053) (lf 1106053)) (node (lf 125355399856260) (lf 792724797103849480) (lf 125355399856260) (lf 125355399856260)) (node (lf 6375989319) (lf 828753601907441700) (lf 6375989319) (lf 6375989319)) (lf 3490073)) (node (node (lf 7526974222789667537028) (lf 15435874356) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228243499) (lf 7674512144379207122956) (lf 4228243499) (lf 4228243499)) (node (lf 16644833497) (lf 891820490707484740) (lf 16644833497) (lf 16644833497)) (lf 3506533)) (node (node (lf 5838675991) (lf 1117015860944044116) (lf 5838675991) (lf 5838675991)) (node (lf 12953575599) (lf 6272631656766815633428) (lf 12953575599) (lf 12953575599)) (lf 128108474425509) (lf 1138740)) (node (node (lf 4228128799) (lf 693631310173929480) (lf 4228128799) (lf 4228128799)) (node (lf 57729259987013) (lf 7231862349700968775702) (lf 57729259987013) (lf 57729259987013)) (lf 2007219) (lf 5771952152))) (node (node (node (lf 872488965) (lf 9150449846254446313516) (lf 872488965) (lf 872488965)) (node (lf 3288653833) (lf 936845484885409800) (lf 3288653833) (lf 3288653833)) (node (lf 44535388905489) (lf 936849888569327652) (lf 44535388905489) (lf 44535388905489)) (lf 3424565)) (node (node (lf 1433735) (lf 105558888316992) (lf 1433735) (lf 1433735)) (node (lf 401453) (lf 7231817308207136849932) (lf 401453) (lf 401453)) (node (lf 15101305037) (lf 7969876249829001691198) (lf 15101305037) (lf 15101305037)) (lf 3473785)) (node (node (lf 48929945329673) (lf 126458870415456) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115557171377) (lf 7969759133148945661972) (lf 106115557171377) (lf 106115557171377)) (lf 131407277777063) (lf 14630838358)) (node (node (lf 14966579351) (lf 747678904554258440) (lf 14966579351) (lf 14966579351)) (node (lf 57729796874249) (lf 936849887629803542) (lf 57729796874249) (lf 57729796874249)) (lf 25233924184) (lf 136347495596056))) (node (node (node (lf 1105927) (lf 9150611975841031946284) (lf 1105927) (lf 1105927)) (node (lf 837765199746654346) (lf 891820483057057800) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 186922882998340) (lf 972878685722574886) (lf 186922882998340) (lf 186922882998340)) (lf 3342663)) (node (node (lf 5436219409) (lf 123151745450056) (lf 5436219409) (lf 5436219409)) (node (lf 169328347742228) (lf 7969786150348663422988) (lf 169328347742228) (lf 169328347742228)) (node (lf 53332690018337) (lf 8560226107782356140102) (lf 53332690018337) (lf 53332690018337)) (lf 12483387416)) (node (node (lf 120409073901723) (lf 1103463281961631756) (lf 120409073901723) (lf 120409073901723)) (node (lf 13624729795) (lf 7453367392674450538516) (lf 13624729795) (lf 13624729795)) (lf 860263) (lf 119857236639768)) (node (node (lf 123708011454609) (lf 792716001010696200) (lf 123708011454609) (lf 123708011454609)) (node (lf 42336231399437) (lf 7969930271034297679894) (lf 42336231399437) (lf 42336231399437)) (lf 16040845503) (lf 774704901304713244))) (node (node (node (lf 1269899) (lf 125351037141044) (lf 1269899) (lf 1269899)) (node (lf 103915728511117) (lf 1044953867785797640) (lf 103915728511117) (lf 103915728511117)) (node (lf 53332287348809) (lf 882806693846089776) (lf 53332287348809) (lf 53332287348809)) (lf 3490133)) (node (node (lf 12013756563) (lf 1035940071327055948) (lf 12013756563) (lf 12013756563)) (node (lf 105015911276699) (lf 7674521155976508391444) (lf 105015911276699) (lf 105015911276699)) (lf 123709622460577) (lf 85771235786780)) (node (node (lf 103914386186381) (lf 1103509463866605616) (lf 103914386186381) (lf 103914386186381)) (node (lf 125357547602052) (lf 7305604289999667413014) (lf 125357547602052) (lf 125357547602052)) (lf 15906676909) (lf 125351036878872)) (node (node (lf 12013854883) (lf 101165807435784) (lf 12013854883) (lf 12013854883)) (node (lf 121509793800333) (lf 7231871362397781671968) (lf 121509793800333) (lf 121509793800333)) (lf 3260681) (lf 10469572636)))) (node (node (node (node (lf 1597573) (lf 94563771777068) (lf 1597573) (lf 1597573)) (node (lf 319523) (lf 936839987327189000) (lf 319523) (lf 319523)) (node (lf 14027448519) (lf 7453250307880231714852) (lf 14027448519) (lf 14027448519)) (lf 3178785)) (node (node (lf 385031) (lf 12482953300) (lf 385031) (lf 385031)) (node (lf 11879702699) (lf 8781316788803793485836) (lf 11879702699) (lf 11879702699)) (node (lf 16644833497) (lf 936857586492899398) (lf 16644833497) (lf 16644833497)) (lf 3309935)) (node (node (lf 86871553228934) (lf 126458467762262) (lf 86871553228934) (lf 86871553228934)) (node (lf 864796144299262110) (lf 7305649324896429572116) (lf 864796144299262110) (lf 864796144299262110)) (lf 9003074085041039229092) (lf 105562176553024)) (node (node (lf 6375596059) (lf 792710503452475400) (lf 6375596059) (lf 6375596059)) (node (lf 44535120453641) (lf 7231871356900223533078) (lf 44535120453641) (lf 44535120453641)) (lf 1859795) (lf 136347495497752))) (node (node (node (lf 1409392645) (lf 112161729380396) (lf 1409392645) (lf 1409392645)) (node (lf 7046832165) (lf 104465953177608) (lf 7046832165) (lf 7046832165)) (node (lf 101553310987325458780586000) (lf 7969885242734605287460) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3359031)) (node (node (lf 1695919) (lf 119859653034048) (lf 1695919) (lf 1695919)) (node (lf 106114751766673) (lf 6125039685380314759180) (lf 106114751766673) (lf 106114751766673)) (node (lf 12913153249393488019486) (lf 8560181067388035842110) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3219847)) (node (node (lf 10330573011789929414664) (lf 136354877866086) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 869299194305118384) (lf 7969786154746709934100) (lf 869299194305118384) (lf 869299194305118384)) (lf 9076870068535266394310) (lf 136348502523990)) (node (node (lf 53328528777241) (lf 855765297221763080) (lf 53328528777241) (lf 53328528777241)) (node (lf 1663051) (lf 8191210135125922136086) (lf 1663051) (lf 1663051)) (lf 136904835801273) (lf 126450683002904))) (node (node (node (lf 581639) (lf 1523764) (lf 581639) (lf 581639)) (node (lf 26941055131685) (lf 999906875724562440) (lf 26941055131685) (lf 26941055131685)) (node (lf 1531272257522401300) (lf 7969876236634862157862) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3260747)) (node (node (lf 11879587985) (lf 123151745466440) (lf 11879587985) (lf 11879587985)) (node (lf 20804255766) (lf 7674737324360576057356) (lf 20804255766) (lf 20804255766)) (lf 1585320401457315872) (lf 9060401176)) (node (node (lf 8043618172539944263818) (lf 118757188632596) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 15235375299) (lf 7453376399873705295892) (lf 15235375299) (lf 15235375299)) (lf 860261) (lf 1116978477548142616)) (node (node (lf 8265006124671624773776) (lf 891795194289242120) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 114912724082885) (lf 6125039693076896153626) (lf 114912724082885) (lf 114912724082885)) (lf 15973728446) (lf 85766739230748))) (node (node (node (lf 42334217805837) (lf 123151745466420) (lf 42334217805837) (lf 42334217805837)) (node (lf 6936768500368374268044) (lf 5534689831825006821388) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48934106505241) (lf 7305793455477668479024) (lf 48934106505241) (lf 48934106505241)) (lf 3277151)) (node (node (lf 29139004497941) (lf 136353133035596) (lf 29139004497941) (lf 29139004497941)) (node (lf 855787295844155546) (lf 7231817312605183361044) (lf 855787295844155546) (lf 855787295844155546)) (lf 1013431976446263456) (lf 94567060373548)) (node (node (lf 103914654638221) (lf 134704671424600) (lf 103914654638221) (lf 103914654638221)) (node (lf 47834058006599) (lf 6493974572352735019030) (lf 47834058006599) (lf 47834058006599)) (lf 1648378493358686254) (lf 112162668904472)) (node (node (lf 8338730055520019054755) (lf 972865486348091400) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8707800064226900869260) (lf 7305703374689027883040) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3326221) (lf 119857237098524)))) (node (node (node (node (lf 1597575) (lf 11543150636) (lf 1597575) (lf 1597575)) (node (lf 95668720124038) (lf 101166478606344) (lf 95668720124038) (lf 95668720124038)) (node (lf 14966972619) (lf 7305703376888051138596) (lf 14966972619) (lf 14966972619)) (lf 3457321)) (node (node (lf 1187975) (lf 1523796) (lf 1187975) (lf 1187975)) (node (lf 11745452199) (lf 6493929530858903093260) (lf 11745452199) (lf 11745452199)) (node (lf 120410684874907) (lf 972888582535184458) (lf 120410684874907) (lf 120410684874907)) (lf 3457393)) (node (node (lf 18143619768341) (lf 15033172054) (lf 18143619768341) (lf 18143619768341)) (node (lf 1441187619047604256) (lf 6494001592850987663380) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 1892455) (lf 123154362794056)) (node (node (lf 10805829787) (lf 909804095508938760) (lf 10805829787) (lf 10805829787)) (node (lf 48933703852101) (lf 8560036930209727168534) (lf 48933703852101) (lf 48933703852101)) (lf 2040053) (lf 1026932871938015256))) (node (node (node (lf 4630683653) (lf 11543412780) (lf 4630683653) (lf 4630683653)) (node (lf 1333122666856742920) (lf 114361557975048) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 1008921229322190992) (lf 828759099599880230) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3440961)) (node (node (lf 2214731789) (lf 123158187999296) (lf 2214731789) (lf 2214731789)) (node (lf 864788446912544912) (lf 6493992581253686394892) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123710025195679) (lf 7969885260326791331908) (lf 123710025195679) (lf 123710025195679)) (lf 112159246352395)) (node (node (lf 10404098780955983101962) (lf 10066509832) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 869298094524989600) (lf 936849887495585812) (lf 869298094524989600) (lf 869298094524989600)) (lf 9076870068535266164902) (lf 1117018061242564708)) (node (node (lf 87046200935750735069642768) (lf 936830091722391560) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 120410416439491) (lf 7969876227838769135638) (lf 120410416439491) (lf 120410416439491)) (lf 2007277) (lf 125358956118040))) (node (node (node (lf 4899086345) (lf 5637734452) (lf 4899086345) (lf 4899086345)) (node (lf 1351106279510458404) (lf 999907975236206600) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 52232641372183) (lf 8560181054193896308774) (lf 52232641372183) (lf 52232641372183)) (lf 3457357)) (node (node (lf 1543675923) (lf 1035951066443415624) (lf 1543675923) (lf 1543675923)) (node (lf 16644571321) (lf 5903633724897170210836) (lf 16644571321) (lf 16644571321)) (lf 123710025212113) (lf 126452897726488)) (node (node (lf 18143888236557) (lf 118758262374436) (lf 18143888236557) (lf 18143888236557)) (node (lf 55530505183301) (lf 8560181044298291658772) (lf 55530505183301) (lf 55530505183301)) (lf 991337) (lf 94563771711512)) (node (node (lf 2617548835) (lf 999881586956746760) (lf 2617548835) (lf 2617548835)) (node (lf 121509793849541) (lf 891813891624452122) (lf 121509793849541) (lf 121509793849541)) (lf 3227907) (lf 10469408796))) (node (node (node (lf 86321394720901) (lf 125358956118068) (lf 86321394720901) (lf 86321394720901)) (node (lf 8707709974640019669132) (lf 6124985642184786214924) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53332287332377) (lf 7674737344151785357360) (lf 53332287332377) (lf 53332287332377)) (lf 3440993)) (node (node (lf 83418980732527781374738436) (lf 704596) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12685107373) (lf 6051252713483388846100) (lf 12685107373) (lf 12685107373)) (lf 15369789603) (lf 1026915282100977708)) (node (node (lf 8117288054694580748428) (lf 1103490773510832196) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 98531217821735768226848774) (lf 7305631311597431685142) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 7449944113) (lf 123157785346072)) (node (node (lf 3557072901) (lf 792723697592205320) (lf 3557072901) (lf 3557072901)) (node (lf 1695823) (lf 1044936279357980704) (lf 1695823) (lf 1695823)) (lf 3260687) (lf 1116978477548601372))))) (node (node (node (node (node (lf 548869) (lf 123155772080156) (lf 548869) (lf 548869)) (node (lf 94569074278532) (lf 972867685371379720) (lf 94569074278532) (lf 94569074278532)) (node (lf 5302214727) (lf 8560181050895361425440) (lf 5302214727) (lf 5302214727)) (lf 3227927)) (node (node (lf 112710479093893) (lf 15033172020) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228259887) (lf 7231790286609372577804) (lf 4228259887) (lf 4228259887)) (node (lf 53332287234073) (lf 8781695110963702595632) (lf 53332287234073) (lf 53332287234073)) (lf 3391845)) (node (node (lf 85771907383428) (lf 136354072559700) (lf 85771907383428) (lf 85771907383428)) (node (lf 864795044787617948) (lf 7969714097152671875092) (lf 864795044787617948) (lf 864795044787617948)) (lf 195720049893412) (lf 9060401204)) (node (node (lf 1302559) (lf 127557845188696) (lf 1302559) (lf 1302559)) (node (lf 1035941177349128326) (lf 6125057705276382412822) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 202317119488048) (lf 119859652853784))) (node (node (node (lf 1597587) (lf 981890283426283564) (lf 1597587) (lf 1597587)) (node (lf 3288653861) (lf 101166881308680) (lf 3288653861) (lf 3288653861)) (node (lf 1712209) (lf 8781442902787499622436) (lf 1712209) (lf 1712209)) (lf 3440941)) (node (node (lf 1433739) (lf 15302344804) (lf 1433739) (lf 1433739)) (node (lf 16040583343) (lf 8559964867118130970636) (lf 16040583343) (lf 16040583343)) (node (lf 15101305051) (lf 1071975470918910040) (lf 15101305051) (lf 15101305051)) (lf 3408249)) (node (node (lf 48929945346057) (lf 15436824678) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115691389105) (lf 8560036929110215540756) (lf 106115691389105) (lf 106115691389105)) (lf 128108608643271) (lf 9060401236)) (node (node (lf 12819095707) (lf 693635708220506120) (lf 12819095707) (lf 12819095707)) (node (lf 57729259970569) (lf 7674638250666331865110) (lf 57729259970569) (lf 57729259970569)) (lf 2039929) (lf 125351037141016))) (node (node (node (lf 13221666949) (lf 8412724198492798189612) (lf 13221666949) (lf 13221666949)) (node (lf 102816082649251) (lf 891817184522125320) (lf 102816082649251) (lf 102816082649251)) (node (lf 14698569923) (lf 882806693175001126) (lf 14698569923) (lf 14698569923)) (lf 3211591)) (node (node (lf 5435957257) (lf 1035940071326974024) (lf 5435957257) (lf 5435957257)) (node (lf 102266595197074) (lf 7969759128750899150860) (lf 102266595197074) (lf 102266595197074)) (node (lf 1008928926708908190) (lf 8191327254005001420868) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 9328558104)) (node (node (lf 102814874558611) (lf 134704670638088) (lf 102814874558611) (lf 102814874558611)) (node (lf 13624713411) (lf 7969849205141493235732) (lf 13624713411) (lf 13624713411)) (lf 7047274597) (lf 85766739034136)) (node (node (lf 106113677893777) (lf 738672804676943880) (lf 106113677893777) (lf 106113677893777)) (node (lf 1679437) (lf 8191246163922941165590) (lf 1679437) (lf 1679437)) (lf 134156258083004) (lf 15033171992))) (node (node (node (lf 352267) (lf 13690830900) (lf 352267) (lf 352267)) (node (lf 103915728511141) (lf 999913472794427400) (lf 103915728511141) (lf 103915728511141)) (node (lf 48934106603593) (lf 1044936280029069354) (lf 48934106603593) (lf 48934106603593)) (lf 3391829)) (node (node (lf 10403111059) (lf 1008918473160163404) (lf 10403111059) (lf 10403111059)) (node (lf 105016045559963) (lf 7010438369321756573716) (lf 105016045559963) (lf 105016045559963)) (lf 123709890961617) (lf 85771235524636)) (node (node (lf 103914654638235) (lf 12349472816) (lf 103914654638235) (lf 103914654638235)) (node (lf 125907840311429) (lf 8560289130689348747284) (lf 125907840311429) (lf 125907840311429)) (lf 16644907238) (lf 5637570584)) (node (node (lf 12013838499) (lf 738678302235164680) (lf 12013838499) (lf 12013838499)) (node (lf 114912724033677) (lf 7305649331493499338784) (lf 114912724033677) (lf 114912724033677)) (lf 3514795) (lf 105563585773596)))) (node (node (node (node (lf 1138821) (lf 94562832252972) (lf 1138821) (lf 1138821)) (node (lf 1026915284114751620) (lf 101166210138120) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449731143) (lf 7305658340891777351716) (lf 7449731143) (lf 7449731143)) (lf 3195163)) (node (node (lf 7527046280383705464964) (lf 16643981364) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449468971) (lf 7969660049559096819724) (lf 7449468971) (lf 7449468971)) (node (lf 1835225) (lf 936856486981271620) (lf 1835225) (lf 1835225)) (lf 3539301)) (node (node (lf 47830836371475) (lf 15301640276) (lf 47830836371475) (lf 47830836371475)) (node (lf 12953575583) (lf 6493992585651732906004) (lf 12953575583) (lf 12953575583)) (lf 130307766132901) (lf 12483387464)) (node (node (lf 6375612447) (lf 720652908340805640) (lf 6375612447) (lf 6375612447)) (node (lf 40136939708425) (lf 7674584207470803320854) (lf 40136939708425) (lf 40136939708425)) (lf 2023651) (lf 123151745351704))) (node (node (node (lf 1409359877) (lf 94563637723180) (lf 1409359877) (lf 1409359877)) (node (lf 7046832167) (lf 972874282441244680) (lf 7046832167) (lf 7046832167)) (node (lf 6510223437) (lf 1044936279626416164) (lf 6510223437) (lf 6510223437)) (lf 3473717)) (node (node (lf 1695879) (lf 119859653017664) (lf 1695879) (lf 1695879)) (node (lf 4362477613) (lf 7305604284502109274124) (lf 4362477613) (lf 4362477613)) (node (lf 15101304989) (lf 8191237178713918963774) (lf 15101304989) (lf 15101304989)) (lf 3506553)) (node (node (lf 48930482233353) (lf 136354475212896) (lf 48930482233353) (lf 48930482233353)) (node (lf 106115557171361) (lf 828759098391920660) (lf 106115557171361) (lf 106115557171361)) (lf 135805324288167) (lf 123154362794070)) (node (node (lf 14966841503) (lf 765693303332175880) (lf 14966841503) (lf 14966841503)) (node (lf 57730333745161) (lf 972878684648833046) (lf 57730333745161) (lf 57730333745161)) (lf 206716307046488) (lf 14630436888))) (node (node (node (lf 73735) (lf 136350985551916) (lf 73735) (lf 73735)) (node (lf 837764100167843978) (lf 909834881834975240) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 186922882998292) (lf 1044936279760633894) (lf 186922882998292) (lf 186922882998292)) (lf 3408201)) (node (node (lf 10805715085) (lf 126450682986568) (lf 10805715085) (lf 10805715085)) (node (lf 169328347742228) (lf 891813890684928012) (lf 169328347742228) (lf 169328347742228)) (node (lf 53332689952801) (lf 8560262136579375169606) (lf 53332689952801) (lf 53332689952801)) (lf 9060286488)) (node (node (lf 120409073868947) (lf 114358605185036) (lf 120409073868947) (lf 120409073868947)) (node (lf 14161600707) (lf 7674728321559367811092) (lf 14161600707) (lf 14161600707)) (lf 7047274569) (lf 1026906483658555416)) (node (node (lf 864779649745649808) (lf 101165136265224) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 44535388872717) (lf 8560226081394077073430) (lf 44535388872717) (lf 44535388872717)) (lf 16510730462) (lf 774704903452196892))) (node (node (node (lf 1400971) (lf 126450682986548) (lf 1400971) (lf 1400971)) (node (lf 130304007577741) (lf 1071975465952673800) (lf 130304007577741) (lf 130304007577741)) (node (lf 66526963769431) (lf 891813893100847152) (lf 66526963769431) (lf 66526963769431)) (lf 3539285)) (node (node (lf 14161240211) (lf 14631403596) (lf 14161240211) (lf 14161240211)) (node (lf 105015911211163) (lf 7969669061156398088212) (lf 105015911211163) (lf 105015911211163)) (lf 1013431976714764496) (lf 85770967367708)) (node (node (lf 88521223348365) (lf 134703329247300) (lf 88521223348365) (lf 88521223348365)) (node (lf 125358017388676) (lf 7674539171474529533974) (lf 125358017388676) (lf 125358017388676)) (lf 15906480301) (lf 126450682724376)) (node (node (lf 15235080355) (lf 882793492458504200) (lf 15235080355) (lf 15235080355)) (node (lf 130305886822541) (lf 7305658338692754096160) (lf 130305886822541) (lf 130305886822541)) (lf 3178765) (lf 918820091528314908)))) (node (node (node (node (lf 1138823) (lf 119858310578220) (lf 1138823) (lf 1138823)) (node (lf 385063) (lf 972868784883023880) (lf 385063) (lf 385063)) (node (lf 14966989007) (lf 7969759141945038684196) (lf 14966989007) (lf 14966989007)) (lf 3211553)) (node (node (lf 647215) (lf 14631256148) (lf 647215) (lf 647215)) (node (lf 11879702695) (lf 6051207673089068548108) (lf 11879702695) (lf 11879702695)) (node (lf 122610245066955) (lf 972886383511928902) (lf 122610245066955) (lf 122610245066955)) (lf 3342703)) (node (node (lf 86871553228934) (lf 136354072559702) (lf 86871553228934) (lf 86871553228934)) (node (lf 1581121) (lf 7674584206371291693076) (lf 1581121) (lf 1581121)) (lf 9003056068993060733092) (lf 105562176651328)) (node (node (lf 4228112407) (lf 101164465094664) (lf 4228112407) (lf 4228112407)) (node (lf 57730333745223) (lf 7305658333195195957270) (lf 57730333745223) (lf 57730333745223)) (lf 1859763) (lf 112155823800344))) (node (node (node (lf 2483134469) (lf 94563772039212) (lf 2483134469) (lf 2483134469)) (node (lf 7046733833) (lf 107764488110088) (lf 7046733833) (lf 7046733833)) (node (lf 123709085573325) (lf 8560181053094384680996) (lf 123709085573325) (lf 123709085573325)) (lf 3408183)) (node (node (lf 7600842271574581133446) (lf 12885606464) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 864788446912544912) (lf 7231844329804901122060) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1576312102153994270) (lf 7969930293024530235454) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3416479)) (node (node (lf 10330573015638421438472) (lf 134700106678280) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 869299194305118368) (lf 8560081965106489327636) (lf 869299194305118368) (lf 869299194305118368)) (lf 9076870068535266394278) (lf 1026943869403299936)) (node (node (lf 53330676293661) (lf 882786895388639240) (lf 53330676293661) (lf 53330676293661)) (node (lf 12175202411205714526218) (lf 7305793441184017317910) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 1121531563521933528) (lf 704536))) (node (node (node (lf 1237127) (lf 105558753935412) (lf 1237127) (lf 1237127)) (node (lf 26941055131661) (lf 1044942872669356040) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232775721031) (lf 8191237165519779430438) (lf 52232775721031) (lf 52232775721031)) (lf 3293515)) (node (node (lf 14027071633) (lf 704584) (lf 14027071633) (lf 14027071633)) (node (lf 20804059158) (lf 7969885229540465754124) (lf 20804059158) (lf 20804059158)) (lf 1585320401457250336) (lf 9328836632)) (node (node (lf 8043618172539877081226) (lf 1103489670912180246) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8338874188302428700867) (lf 7674737328758622568468) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 8121032805) (lf 94561490010136)) (node (node (lf 1008911880453079184) (lf 909809593067159560) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 121510062301387) (lf 7231844337501482516506) (lf 121510062301387) (lf 121510062301387)) (lf 135255903944894) (lf 119857236836380))) (node (node (node (lf 80999653353768227677749252) (lf 125351037157428) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707709976289488486564) (lf 5682263784414951669772) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 66526426882073) (lf 7674728336952530599984) (lf 66526426882073) (lf 66526426882073)) (lf 3318163)) (node (node (lf 46731190542357) (lf 123151745466452) (lf 46731190542357) (lf 46731190542357)) (node (lf 846779546229620890) (lf 7305604288900155785236) (lf 846779546229620890) (lf 846779546229620890)) (lf 1013430876934635680) (lf 94567060389932)) (node (node (lf 121506840682637) (lf 14497022040) (lf 121506840682637) (lf 121506840682637)) (node (lf 56630687899719) (lf 828750302432985110) (lf 56630687899719) (lf 56630687899719)) (lf 16040911055) (lf 12482936856)) (node (node (lf 1351717) (lf 1044923081459761160) (lf 1351717) (lf 1351717)) (node (lf 8707854109071898132620) (lf 7969786161343779700768) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3162383) (lf 1026906483659014172)))) (node (node (node (node (lf 1204363) (lf 1116987273641361452) (lf 1204363) (lf 1204363)) (node (lf 1035923583015338118) (lf 882798990016725000) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040714443) (lf 7453277329477995986980) (lf 16040714443) (lf 16040714443)) (lf 3522857)) (node (node (lf 1302673) (lf 123157785346134) (lf 1302673) (lf 1302673)) (node (lf 12819226795) (lf 7231799293808627335180) (lf 12819226795) (lf 12819226795)) (node (lf 999920078253867210) (lf 1044946176573243466) (lf 999920078253867210) (lf 999920078253867210)) (lf 3482023)) (node (node (lf 13745439023113) (lf 1117015860944044118) (lf 13745439023113) (lf 13745439023113)) (node (lf 175926222913568) (lf 7305658332095684329492) (lf 175926222913568) (lf 175926222913568)) (lf 57731273252903) (lf 126452897726536)) (node (node (lf 10805829783) (lf 936825693675814920) (lf 10805829783) (lf 10805829783)) (node (lf 57729796874309) (lf 6494019608349008805910) (lf 57729796874309) (lf 57729796874309)) (lf 2007269) (lf 1035940071326973976))) (node (node (node (lf 10000375941) (lf 1008900880974135340) (lf 10000375941) (lf 10000375941)) (node (lf 1333122667527831560) (lf 118759604551688) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 114912791199888) (lf 7305703377987562766374) (lf 114912791199888) (lf 114912791199888)) (lf 3522881)) (node (node (lf 3288473613) (lf 125357211287616) (lf 3288473613) (lf 3288473613)) (node (lf 105564995960976) (lf 7305649320498383061004) (lf 105564995960976) (lf 105564995960976)) (node (lf 15101321423) (lf 8560181070686570725444) (lf 15101321423) (lf 15101321423)) (lf 9060401163)) (node (node (lf 1270031589404983306) (lf 16443179016) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 4765294659) (lf 972878684514615316) (lf 4765294659) (lf 4765294659)) (lf 9076870067985174806694) (lf 16644137080)) (node (node (lf 87046201075363972919787536) (lf 972858889278226440) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 927853687049044106) (lf 8191237156723686408214) (lf 927853687049044106) (lf 927853687049044106)) (lf 2007229) (lf 126458467762200))) (node (node (node (lf 4899151881) (lf 126450682888244) (lf 4899151881) (lf 4899151881)) (node (lf 1351106279510458380) (lf 1044943972181000200) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1540282755513507862) (lf 7969930279830390702118) (lf 1540282755513507862) (lf 1540282755513507862)) (lf 3539277)) (node (node (lf 1812111379) (lf 15033172040) (lf 1812111379) (lf 1812111379)) (node (lf 2031801) (lf 6051207677487115059220) (lf 2031801) (lf 2031801)) (lf 123710025212065) (lf 1138712)) (node (node (lf 15944730714125) (lf 1103509463061299236) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042054213) (lf 7674755343157132083220) (lf 55531042054213) (lf 55531042054213)) (lf 860233) (lf 119858310512664)) (node (node (lf 2885984291) (lf 1044917583901540360) (lf 2885984291) (lf 2885984291)) (node (lf 130305886871749) (lf 972878684917268506) (lf 130305886871749) (lf 130305886871749)) (lf 3293443) (lf 1116978477548339228))) (node (node (node (lf 95118293082253) (lf 126458467762228) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709976289488437388) (lf 6272559594774731063308) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 66526426865737) (lf 7969885249331675054128) (lf 66526426865737) (lf 66526426865737)) (lf 3490145)) (node (node (lf 85771907383428) (lf 136347495612500) (lf 85771907383428) (lf 85771907383428)) (node (lf 12685107357) (lf 6125039689778361270292) (lf 12685107357) (lf 12685107357)) (lf 15504007331) (lf 1116987274916986924)) (node (node (lf 8117414157133615939732) (lf 1103496271069052996) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 98531217821735768159698950) (lf 7674566193072293806102) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 7449747505) (lf 125356808634392)) (node (node (lf 6778429477) (lf 101166075904008) (lf 6778429477) (lf 6778429477)) (node (lf 5436465227) (lf 7305766425083811184672) (lf 5436465227) (lf 5436465227)) (lf 3293455) (lf 1026906483659030556))))) (node (node (node (node (node (lf 548883) (lf 125354795368476) (lf 548883) (lf 548883)) (node (lf 125355869642914) (lf 1044925280483049480) (lf 125355869642914) (lf 125355869642914)) (node (lf 6375989323) (lf 7969930276531855818784) (lf 6375989323) (lf 6375989323)) (lf 3277079)) (node (node (lf 112711552966797) (lf 15301640244) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449485359) (lf 7305577262904345001996) (lf 7449485359) (lf 7449485359)) (node (lf 66526963769369) (lf 972881985465417790) (lf 66526963769369) (lf 66526963769369)) (lf 3424613)) (node (node (lf 10470203524) (lf 1026943867054456916) (lf 10470203524) (lf 10470203524)) (node (lf 1564735) (lf 8560009907512451268628) (lf 1564735) (lf 1564735)) (lf 1603338648727093284) (lf 126452897726516)) (node (node (lf 2214846491) (lf 666609712007053320) (lf 2214846491) (lf 2214846491)) (node (lf 44535120453701) (lf 6272631657866327261206) (lf 44535120453701) (lf 44535120453701)) (lf 2023669) (lf 112155286896664))) (node (node (node (lf 1597603) (lf 8412580083304722071596) (lf 1597603) (lf 1597603)) (node (lf 2617548809) (lf 882802288551657480) (lf 2617548809) (lf 2617548809)) (node (lf 53331750395977) (lf 882806693040783396) (lf 53331750395977) (lf 53331750395977)) (lf 3457325)) (node (node (lf 1695883) (lf 16644522104) (lf 1695883) (lf 1695883)) (node (lf 1450033) (lf 6051225687487578062860) (lf 1450033) (lf 1450033)) (node (lf 14832853197) (lf 1071984267011932264) (lf 14832853197) (lf 14832853197)) (lf 3424633)) (node (node (lf 18143619751945) (lf 16644784248) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115691389089) (lf 6494019607249497178132) (lf 106115691389089) (lf 106115691389089)) (lf 135805726957799) (lf 14630871124)) (node (node (lf 14966579355) (lf 720657306387382280) (lf 14966579355) (lf 14966579355)) (node (lf 57730333810761) (lf 7969786155846221561878) (lf 57730333810761) (lf 57730333810761)) (lf 206716307046488) (lf 126450682986520))) (node (node (node (lf 13221798021) (lf 123156845821996) (lf 13221798021) (lf 13221798021)) (node (lf 6862972516324592599178) (lf 936853181466918920) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698569875) (lf 891813892429758502) (lf 14698569875) (lf 14698569875)) (lf 3227975)) (node (node (lf 3288604689) (lf 13690830920) (lf 3288604689) (lf 3288604689)) (node (lf 20669964324) (lf 7231916387398939181068) (lf 20669964324) (lf 20669964324)) (node (lf 1843297) (lf 8560262135479863541828) (lf 1843297) (lf 1843297)) (lf 12482445319)) (node (node (lf 120407060603027) (lf 134705744510984) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161584323) (lf 8560145015501272629268) (lf 14161584323) (lf 14161584323)) (lf 8121032807) (lf 85767544340504)) (node (node (lf 123705863938193) (lf 747680004065902600) (lf 123705863938193) (lf 123705863938193)) (node (lf 44535388921925) (lf 8560181045397803286550) (lf 44535388921925) (lf 44535388921925)) (lf 16577847487) (lf 15301640216))) (node (node (node (lf 614411) (lf 5772050484) (lf 614411) (lf 614411)) (node (lf 97318390243469) (lf 1044949469739221000) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526426882133) (lf 7674737340853250474026) (lf 66526426882133) (lf 66526426882133)) (lf 3424597)) (node (node (lf 12013723795) (lf 13690896460) (lf 12013723795) (lf 12013723795)) (node (lf 103916399583387) (lf 7231799298206673846292) (lf 103916399583387) (lf 103916399583387)) (lf 123709890961569) (lf 102265051504668)) (node (node (lf 86322065875085) (lf 1103489672657010736) (lf 86322065875085) (lf 86322065875085)) (node (lf 125358017388738) (lf 5903651740395191353366) (lf 125358017388738) (lf 125358017388738)) (lf 16644907236) (lf 5771788312)) (node (node (lf 15235063971) (lf 747685501624123400) (lf 15235063971) (lf 15235063971)) (node (lf 121510062301325) (lf 7969732118148251156512) (lf 121510062301325) (lf 121510062301325)) (lf 3178761) (lf 918820090991411228)))) (node (node (node (node (lf 1204357) (lf 918828887084269612) (lf 1204357) (lf 1204357)) (node (lf 125355869642884) (lf 882796790993436680) (lf 125355869642884) (lf 125355869642884)) (node (lf 7449862223) (lf 7969741127546529169444) (lf 7449862223) (lf 7449862223)) (lf 3244315)) (node (node (lf 7527046286980976582794) (lf 119859653853248) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228243495) (lf 8191020978444014092300) (lf 4228243495) (lf 4228243495)) (node (lf 16644833497) (lf 972885284000301124) (lf 16644833497) (lf 16644833497)) (lf 3359079)) (node (node (lf 5838725143) (lf 16643981396) (lf 5838725143) (lf 5838725143)) (node (lf 12819325103) (lf 828752501322055700) (lf 12819325103) (lf 12819325103)) (lf 128108474179749) (lf 12483387478)) (node (node (lf 2080595991) (lf 738667307118723080) (lf 2080595991) (lf 2080595991)) (node (lf 48933703852103) (lf 7969732112650693017622) (lf 48933703852103) (lf 48933703852103)) (lf 2023635) (lf 125351037042712))) (node (node (node (lf 2483101701) (lf 918828887755554860) (lf 2483101701) (lf 2483101701)) (node (lf 7046750217) (lf 1044931877552914440) (lf 7046750217) (lf 7046750217)) (node (lf 6510223433) (lf 7305766427282834440228) (lf 6510223433) (lf 6510223433)) (lf 3506485)) (node (node (lf 1433759) (lf 1008911876090396736) (lf 1433759) (lf 1433759)) (node (lf 532529) (lf 7969687071156861091852) (lf 532529) (lf 532529)) (node (lf 14832738461) (lf 7674737351848366751806) (lf 14832738461) (lf 14832738461)) (lf 3539321)) (node (node (lf 10330320810210796666888) (lf 9150621013826612281444) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 106115557105825) (lf 7305703368091958116372) (lf 106115557105825) (lf 106115557105825)) (lf 128108608413863) (lf 125353386082390)) (node (node (lf 1318945) (lf 792714901499052040) (lf 1318945) (lf 1318945)) (node (lf 99135754527527676485877828) (lf 1044936278686892054) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 136905775456441) (lf 123151745466392))) (node (node (node (lf 188423) (lf 123157785346100) (lf 188423) (lf 188423)) (node (lf 837765199679471754) (lf 936856480001851400) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1531272257522401300) (lf 7305793449980110340134) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3457353)) (node (node (lf 11879456909) (lf 688200) (lf 11879456909) (lf 11879456909)) (node (lf 4228177943) (lf 1044936278015803404) (lf 4228177943) (lf 4228177943)) (node (lf 53332287299617) (lf 8191327260602071187536) (lf 53332287299617) (lf 53332287299617)) (lf 9060384792)) (node (node (lf 6862900449933387776138) (lf 1103489670777962516) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 15235342531) (lf 7969876226739257507860) (lf 15235342531) (lf 15235342531)) (lf 8121032805) (lf 1035913683047514136)) (node (node (lf 1008894837821505680) (lf 855766396733407240) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1495239061920104516) (lf 8560262110191096102934) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 16510730430) (lf 8412490002516081475612))) (node (node (node (lf 1663115) (lf 688180) (lf 1663115) (lf 1663115)) (node (lf 103915460010125) (lf 1044957166320730120) (lf 103915460010125) (lf 103915460010125)) (node (lf 53332287348761) (lf 972878686393663536) (lf 53332287348761) (lf 53332287348761)) (lf 3359063)) (node (node (lf 7748434236364146507923) (lf 8412724216084984234060) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 855787295844221098) (lf 6051225691885624573972) (lf 855787295844221098) (lf 855787295844221098)) (lf 1013431976714764448) (lf 1008892087498440732)) (node (node (lf 103914654638229) (lf 134703463465030) (lf 103914654638229) (lf 103914654638229)) (node (lf 1630279) (lf 8191048005539336503318) (lf 1630279) (lf 1630279)) (lf 130307430383788) (lf 426008)) (node (node (lf 12013887651) (lf 891800691847462920) (lf 12013887651) (lf 12013887651)) (node (lf 8707854109071898132676) (lf 7969741125347505913888) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3195149) (lf 112160655638556)))) (node (node (node (node (lf 1204359) (lf 1008900880973856812) (lf 1204359) (lf 1204359)) (node (lf 843815) (lf 1044926379994693640) (lf 843815) (lf 843815)) (node (lf 16040730831) (lf 828759099465662500) (lf 16040730831) (lf 16040730831)) (lf 3244321)) (node (node (lf 81605370723245044590002182) (lf 123157785346132) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819243183) (lf 6124994649384040972300) (lf 12819243183) (lf 12819243183)) (node (lf 122610245066907) (lf 999907981276201030) (lf 122610245066907) (lf 122610245066907)) (lf 3408241)) (node (node (lf 10134634630) (lf 1026943867054456918) (lf 10134634630) (lf 10134634630)) (node (lf 175926223028272) (lf 7969732111551181389844) (lf 175926223028272) (lf 175926223028272)) (lf 9003074083391570215076) (lf 105562176667712)) (node (node (lf 6375596055) (lf 882782497342062600) (lf 6375596055) (lf 6375596055)) (node (lf 48933166964745) (lf 7674593214670058078230) (lf 48933166964745) (lf 48933166964745)) (lf 1728691) (lf 112155958018072))) (node (node (node (lf 4630618117) (lf 1008900880974118956) (lf 4630618117) (lf 4630618117)) (node (lf 7046832137) (lf 108863999754248) (lf 7046832137) (lf 7046832137)) (node (lf 123709085556881) (lf 7969930278730879074340) (lf 123709085556881) (lf 123709085556881)) (lf 3350935)) (node (node (lf 1187857) (lf 14631305280) (lf 1187857) (lf 1187857)) (node (lf 105564995961004) (lf 7305631306099873546252) (lf 105564995961004) (lf 105564995961004)) (node (lf 123710025195727) (lf 7453376426261984362564) (lf 123710025195727) (lf 123710025195727)) (lf 3383707)) (node (node (lf 1269787) (lf 9932275720) (lf 1269787) (lf 1269787)) (node (lf 869299194305052832) (lf 882806691967041556) (lf 869299194305052832) (lf 869299194305052832)) (lf 8781695141208057757862) (lf 1035951068658057312)) (node (node (lf 53330676293657) (lf 891794094777597960) (lf 53330676293657) (lf 53330676293657)) (node (lf 120410416455883) (lf 7453367393773962166294) (lf 120410416455883) (lf 120410416455883)) (lf 1121531563521933496) (lf 136347495612440))) (node (node (node (lf 1368199) (lf 119859652853812) (lf 1368199) (lf 1368199)) (node (lf 24741897609229) (lf 936857579513495560) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232775720983) (lf 7674737338654227218470) (lf 52232775720983) (lf 52232775720983)) (lf 3391821)) (node (node (lf 14027202705) (lf 136347495612488) (lf 14027202705) (lf 14027202705)) (node (lf 1573049) (lf 7969930265536739541004) (lf 1573049) (lf 1573049)) (lf 1585320401054597152) (lf 14630871064)) (node (node (lf 1286173) (lf 1103490770423824406) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 7969885233938512265236) (lf 1613893) (lf 1613893)) (lf 7047258185) (lf 94562832187416)) (node (node (lf 1008911880453062800) (lf 936831191234035720) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 130306155323595) (lf 7305631313796454940698) (lf 130306155323595) (lf 130306155323595)) (lf 3162371) (lf 1026906483658752028))) (node (node (node (lf 81000833945388945089052676) (lf 126450683002932) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707655931444491223180) (lf 5903624713299868942348) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53332287332425) (lf 7969876242132420296752) (lf 53332287332425) (lf 53332287332425)) (lf 3342687)) (node (node (lf 46732801155093) (lf 125351037157460) (lf 46732801155093) (lf 46732801155093)) (node (lf 855786745484361882) (lf 7969687075554907602964) (lf 855786745484361882) (lf 855786745484361882)) (lf 15504023779) (lf 119858311290924)) (node (node (lf 103914386137229) (lf 134705745166440) (lf 103914386137229) (lf 103914386137229)) (node (lf 98530627489893313900199942) (lf 7010483406417541988374) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16040911023) (lf 12482953240)) (node (node (lf 3557138469) (lf 747687700647411720) (lf 3557138469) (lf 3557138469)) (node (lf 8707854107422429315212) (lf 891813892027105312) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3211535) (lf 1035913683047972892)))) (node (node (node (node (lf 1335435) (lf 102266124812332) (lf 1335435) (lf 1335435)) (node (lf 126455045701766) (lf 891806189405683720) (lf 126455045701766) (lf 126455045701766)) (node (lf 14966972615) (lf 7674638258362913259556) (lf 14966972615) (lf 14966972615)) (lf 3195179)) (node (node (lf 1433745) (lf 125356808634454) (lf 1433745) (lf 1433745)) (node (lf 16040452267) (lf 7305586270103599759372) (lf 16040452267) (lf 16040452267)) (node (lf 999920078253867162) (lf 972891881070067792) (lf 999920078253867162) (lf 999920078253867162)) (lf 3539313)) (node (node (lf 48929945346069) (lf 16643981398) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115691421881) (lf 7674593213570546450452) (lf 106115691421881) (lf 106115691421881)) (lf 61029808136231) (lf 1105992)) (node (node (lf 12819112095) (lf 972854491231649800) (lf 12819112095) (lf 12819112095)) (node (lf 44535120437257) (lf 7305676347593705472022) (lf 44535120437257) (lf 44535120437257)) (lf 2040055) (lf 5772050456))) (node (node (node (lf 11074117765) (lf 1026915279752052780) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 122058139484168) (lf 1400875) (lf 1400875)) (node (lf 1008921229322190992) (lf 7674638259462424887334) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3547567)) (node (node (lf 5435957261) (lf 136352327729216) (lf 5435957261) (lf 5435957261)) (node (lf 105564995944592) (lf 7453223273088327909388) (lf 105564995944592) (lf 105564995944592)) (node (lf 15101321375) (lf 7969930296323065118788) (lf 15101321375) (lf 15101321375)) (lf 85770966892568)) (node (node (lf 87421711769747) (lf 134703328296968) (lf 87421711769747) (lf 87421711769747)) (node (lf 5033730115) (lf 999900282278887444) (lf 5033730115) (lf 5033730115)) (lf 1908841) (lf 774704900767711256)) (node (node (lf 106113677910173) (lf 1044916484389896200) (lf 106113677910173) (lf 106113677910173)) (node (lf 981897982156300426) (lf 8560172038198548529174) (lf 981897982156300426) (lf 981897982156300426)) (lf 1941725) (lf 1785880))) (node (node (node (lf 79791760533807327459983364) (lf 589876) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 97318390292645) (lf 936859778536783880) (lf 97318390292645) (lf 97318390292645)) (node (lf 1540279456911376406) (lf 8191327237512327004198) (lf 1540279456911376406) (lf 1540279456911376406)) (lf 3211601)) (node (node (lf 1812127763) (lf 1117015860944044104) (lf 1812127763) (lf 1812127763)) (node (lf 16644571321) (lf 6124994653782087483412) (lf 16644571321) (lf 16644571321)) (lf 123710025179345) (lf 136348502523928)) (node (node (lf 18143888187405) (lf 12349390886) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042086981) (lf 7969930269934786052116) (lf 55531042086981) (lf 55531042086981)) (lf 136904835916005) (lf 1026915279751708696)) (node (node (lf 2886000675) (lf 720660604922314760) (lf 2886000675) (lf 2886000675)) (node (lf 112713566560397) (lf 7674737332057157451802) (lf 112713566560397) (lf 112713566560397)) (lf 3350935) (lf 1026922980091658268))) (node (node (node (lf 112710479126669) (lf 1785908) (lf 112710479126669) (lf 112710479126669)) (node (lf 1433647) (lf 6493920523659648335884) (lf 1433647) (lf 1433647)) (node (lf 48933972287513) (lf 8560181059691454447664) (lf 48933972287513) (lf 48933972287513)) (lf 3514795)) (node (node (lf 85771907383428) (lf 125358956118100) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953559213) (lf 828750302298767380) (lf 12953559213) (lf 12953559213)) (lf 1035953273856082082) (lf 12483387444)) (node (node (lf 8117414157133615939724) (lf 1103500669115629636) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 113263053914246) (lf 7969714098252183502870) (lf 113263053914246) (lf 113263053914246)) (lf 202317522337872) (lf 1523736)) (node (node (lf 55528894341157) (lf 882795691481792520) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436465223) (lf 7305793446681575456800) (lf 5436465223) (lf 5436465223)) (lf 3326223) (lf 1035913683047989276))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 136349911810076) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 1071946878649925640) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449731147) (lf 6494001601647080685604) (lf 7449731147) (lf 7449731147)) (lf 3408153)) (node (node (lf 6346382602072256233604) (lf 1117018059967332404) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3154468903) (lf 7453151215494289850380) (lf 3154468903) (lf 3154468903)) (node (lf 66526426767385) (lf 1044939579503476798) (lf 66526426767385) (lf 66526426767385)) (lf 3457381)) (node (node (lf 1237015) (lf 15033172052) (lf 1237015) (lf 1237015)) (node (lf 12953575611) (lf 6125057704176870785044) (lf 12953575611) (lf 12953575611)) (lf 128108474425541) (lf 1105972)) (node (node (lf 2214846487) (lf 675616911396012040) (lf 2214846487) (lf 2214846487)) (node (lf 48933166964805) (lf 6493992586751244533782) (lf 48933166964805) (lf 48933166964805)) (lf 2007251) (lf 5637734424))) (node (node (node (lf 7158066364012550996100) (lf 105564659515436) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046750245) (lf 891809487940616200) (lf 7046750245) (lf 7046750245)) (node (lf 5436448841) (lf 891813892295540772) (lf 5436448841) (lf 5436448841)) (lf 3391797)) (node (node (lf 1302663) (lf 112163071557696) (lf 1302663) (lf 1302663)) (node (lf 4362477613) (lf 6125012663782550487052) (lf 4362477613) (lf 4362477613)) (node (lf 14832853149) (lf 7305793463174249873470) (lf 14832853149) (lf 14832853149)) (lf 3449251)) (node (node (lf 48930482233365) (lf 125359358771296) (lf 48930482233365) (lf 48930482233365)) (node (lf 106115691323553) (lf 828755799856988180) (lf 106115691323553) (lf 106115691323553)) (lf 131407277777095) (lf 126452897726548)) (node (node (lf 12819095703) (lf 738671705165299720) (lf 12819095703) (lf 12819095703)) (node (lf 48933703852041) (lf 891813891356016662) (lf 48933703852041) (lf 48933703852041)) (lf 25233924200) (lf 688152))) (node (node (node (lf 882795696851353733) (lf 125355869110316) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 783720904639398026) (lf 972881979022753800) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 119860928987282) (lf 936849888703545382) (lf 119860928987282) (lf 119860928987282)) (lf 3260743)) (node (node (lf 5436088337) (lf 5772050504) (lf 5436088337) (lf 5436088337)) (node (lf 20669964308) (lf 7305703363693911605260) (lf 20669964308) (lf 20669964308)) (node (lf 53332690018385) (lf 7969930297422576746566) (lf 53332690018385) (lf 53332690018385)) (lf 12483354648)) (node (node (lf 120409073885339) (lf 15570108424) (lf 120409073885339) (lf 120409073885339)) (node (lf 15235326147) (lf 7305793440084505690132) (lf 15235326147) (lf 15235326147)) (lf 7047274569) (lf 85767678558232)) (node (node (lf 123708011454621) (lf 765694402843820040) (lf 123708011454621) (lf 123708011454621)) (node (lf 44535388921869) (lf 7674755344256643710998) (lf 44535388921869) (lf 44535388921869)) (lf 16577716415) (lf 16643981336))) (node (node (node (lf 1155211) (lf 14630420532) (lf 1155211) (lf 1155211)) (node (lf 130304007577765) (lf 999917870841004040) (lf 130304007577765) (lf 130304007577765)) (node (lf 48934106603545) (lf 7969885246033140170794) (lf 48934106603545) (lf 48934106603545)) (lf 3473749)) (node (node (lf 14161207443) (lf 1008918473160179788) (lf 14161207443) (lf 14161207443)) (node (lf 105015911276715) (lf 7305586274501646270484) (lf 105015911276715) (lf 105015911276715)) (lf 123709890896033) (lf 85770967351324)) (node (node (lf 103914386186389) (lf 114361021104176) (lf 103914386186389) (lf 103914386186389)) (node (lf 112163408068740) (lf 7231817313704694988822) (lf 112163408068740) (lf 112163408068740)) (lf 15906676941) (lf 14630158360)) (node (node (lf 11476983971) (lf 792721498568917000) (lf 11476983971) (lf 11476983971)) (node (lf 130306155323533) (lf 6494001599448057430048) (lf 130306155323533) (lf 130306155323533)) (lf 3227913) (lf 85767544700956)))) (node (node (node (node (lf 1335429) (lf 94563637559340) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 891803990382395400) (lf 1368103) (lf 1368103)) (node (lf 14027448523) (lf 8560036937906308562980) (lf 14027448523) (lf 14027448523)) (lf 3277083)) (node (node (lf 385035) (lf 119860459159628) (lf 385035) (lf 385035)) (node (lf 7449468967) (lf 8559955859918876213260) (lf 7449468967) (lf 7449468967)) (node (lf 2031833) (lf 909835988728627270) (lf 2031833) (lf 2031833)) (lf 3285391)) (node (node (lf 84023517438318590189256710) (lf 125358956118102) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819325087) (lf 7010501419716539875348) (lf 12819325087) (lf 12819325087)) (lf 9003074085041039229124) (lf 1523851)) (node (node (lf 4228112411) (lf 765688905285599240) (lf 4228112411) (lf 4228112411)) (node (lf 57729796874311) (lf 6494001593950499291158) (lf 57729796874311) (lf 57729796874311)) (lf 2023603) (lf 589848))) (node (node (node (lf 4630585349) (lf 8265060173910305767468) (lf 4630585349) (lf 4630585349)) (node (lf 3288637449) (lf 1071953475719790600) (lf 3288637449) (lf 3288637449)) (node (lf 53331750363153) (lf 7674737337554715590692) (lf 53331750363153) (lf 53331750363153)) (lf 3522869)) (node (node (lf 1695903) (lf 12885590080) (lf 1695903) (lf 1695903)) (node (lf 106114751783085) (lf 6051252709085342334988) (lf 106114751783085) (lf 106114751783085)) (node (lf 1826911) (lf 7969885257028256448574) (lf 1826911) (lf 1826911)) (lf 3187075)) (node (node (lf 10330573015638421454868) (lf 136354743648356) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 106115288670369) (lf 7674638249566820237332) (lf 106115288670369) (lf 106115288670369)) (lf 131407143297191) (lf 126452897726550)) (node (node (lf 35736342732825) (lf 101165002031112) (lf 35736342732825) (lf 35736342732825)) (node (lf 99135754527527676485861384) (lf 7969849206241004863510) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 136905775325369) (lf 125351037157400))) (node (node (node (lf 319495) (lf 125356808634420) (lf 319495) (lf 319495)) (node (lf 1417261) (lf 972885277557686280) (lf 1417261) (lf 1417261)) (node (lf 186922681532436) (lf 7674728331454972461094) (lf 186922681532436) (lf 186922681532436)) (lf 3195211)) (node (node (lf 14026940557) (lf 136347495596104) (lf 14026940557) (lf 14026940557)) (node (lf 170428463366166) (lf 7305793435686459179020) (lf 170428463366166) (lf 170428463366166)) (node (lf 1585320401457315920) (lf 8560262142076933308496) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 9328820248)) (node (node (lf 8043492070650799079562) (lf 1103490770289606676) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 14161633475) (lf 8191237155624174780436) (lf 14161633475) (lf 14161633475)) (lf 7047258185) (lf 10469212184)) (node (node (lf 1008911880453079196) (lf 882787994900283400) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1495239061920104460) (lf 6051252716781923729434) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 16510599358) (lf 94568469331996))) (node (node (node (lf 1155085) (lf 136347495596084) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 1071984262045827080) (lf 130303739076749) (lf 130303739076749)) (node (lf 66526426882121) (lf 1044936280431722544) (lf 66526426882121) (lf 66526426882121)) (lf 3424599)) (node (node (lf 1220629) (lf 123158993305676) (lf 1220629) (lf 1220629)) (node (lf 855787295844221082) (lf 6125012668180596998164) (lf 855787295844221082) (lf 855787295844221082)) (lf 1013431976714698912) (lf 10469212171)) (node (node (lf 121506840682645) (lf 13960151120) (lf 121506840682645) (lf 121506840682645)) (node (lf 56629748359235) (lf 6125039690877872898070) (lf 56629748359235) (lf 56629748359235)) (lf 1957999) (lf 136347495333912)) (node (node (lf 15235113123) (lf 936836688792256520) (lf 15235113123) (lf 15235113123)) (node (lf 8117504253868195217548) (lf 7231916398394055458848) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3244301) (lf 85767679016988)))) (node (node (node (node (lf 1335431) (lf 1026915279751774252) (lf 1335431) (lf 1335431)) (node (lf 127005338427555) (lf 792726996127137800) (lf 127005338427555) (lf 127005338427555)) (node (lf 13893198023) (lf 7231916400593078714404) (lf 13893198023) (lf 13893198023)) (lf 3277089)) (node (node (lf 1187979) (lf 125356808634452) (lf 1187979) (lf 1187979)) (node (lf 16040468655) (lf 6272568601973985820684) (lf 16040468655) (lf 16040468655)) (node (lf 122610245001371) (lf 1044943977549987910) (lf 122610245001371) (lf 122610245001371)) (lf 3441009)) (node (node (lf 10604437638) (lf 1035951066443415638) (lf 10604437638) (lf 10604437638)) (node (lf 175926223028256) (lf 8191093040436098662420) (lf 175926223028256) (lf 175926223028256)) (lf 9003074085041038983332) (lf 9060401224)) (node (node (lf 6375858207) (lf 891789696731021320) (lf 6375858207) (lf 6375858207)) (node (lf 57729259986953) (lf 7969741119849947774998) (lf 57729259986953) (lf 57729259986953)) (lf 1108019663920054450) (lf 1008918473160097816))) (node (node (node (lf 2483200005) (lf 1026915279752036396) (lf 2483200005) (lf 2483200005)) (node (lf 1333122667527847972) (lf 111063023042568) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 123159329751244) (lf 8781695104366632828964) (lf 123159329751244) (lf 123159329751244)) (lf 3408193)) (node (node (lf 1140957193) (lf 1117012567241195584) (lf 1140957193) (lf 1140957193)) (node (lf 97318457409680) (lf 7969714092754625363980) (lf 97318457409680) (lf 97318457409680)) (node (lf 15101321435) (lf 7674737355146901635140) (lf 15101321435) (lf 15101321435)) (lf 9059893259)) (node (node (lf 10404098780955983101962) (lf 134700240912392) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 869299194036617376) (lf 891813891221798932) (lf 869299194036617376) (lf 869299194036617376)) (lf 9076843046387410583718) (lf 1117015861950873696)) (node (node (lf 87045020344130017658339344) (lf 909808493555515400) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 120410282221763) (lf 7674728322658879438870) (lf 120410282221763) (lf 120410282221763)) (lf 1121531563521802424) (lf 123159932829720))) (node (node (node (lf 1630343) (lf 12885426228) (lf 1630343) (lf 1630343)) (node (lf 26941055082509) (lf 972886377069330440) (lf 26941055082509) (lf 26941055082509)) (node (lf 48934106488855) (lf 7969885243834116915238) (lf 48934106488855) (lf 48934106488855)) (lf 3440973)) (node (node (lf 1204243) (lf 1785928) (lf 1204243) (lf 1204243)) (node (lf 16644571321) (lf 5682272796012252938260) (lf 16644571321) (lf 16644571321)) (lf 123710025212121) (lf 123154362794008)) (node (node (lf 18143888236565) (lf 1103490771363348516) (lf 18143888236565) (lf 18143888236565)) (node (lf 46734412161093) (lf 8191246162823429537812) (lf 46734412161093) (lf 46734412161093)) (lf 8121032777) (lf 94563637493784)) (node (node (lf 1335331) (lf 972859988789870600) (lf 1335331) (lf 1335331)) (node (lf 114912724082829) (lf 7969714100451206758426) (lf 114912724082829) (lf 114912724082829)) (lf 3195139) (lf 1035913683047710748))) (node (node (node (lf 81000834017446539126980612) (lf 704564) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709976289488486540) (lf 6051198665889813790732) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 66526963769429) (lf 8191237171017337569328) (lf 66526963769429) (lf 66526963769429)) (lf 3408225)) (node (node (lf 46732801187861) (lf 126450683002964) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953559227) (lf 8559982885914686996500) (lf 12953559227) (lf 12953559227)) (lf 15369789635) (lf 1008900883591462956)) (node (node (lf 6936696433977169445004) (lf 15570763880) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 98531217785703672605851654) (lf 7231844335302459260950) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 131407076245678) (lf 14631256088)) (node (node (lf 6778363941) (lf 765702099425329160) (lf 6778363941) (lf 6778363941)) (node (lf 8707854109071898083468) (lf 972878685319921696) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3244303) (lf 10469670940)))) (node (node (node (node (lf 1597579) (lf 1026922981165400108) (lf 1597579) (lf 1597579)) (node (lf 126455515504774) (lf 972870983906312200) (lf 126455515504774) (lf 126455515504774)) (node (lf 16040714439) (lf 7969786163542802956324) (lf 16040714439) (lf 16040714439)) (lf 3309867)) (node (node (lf 1695889) (lf 125358956822628) (lf 1695889) (lf 1695889)) (node (lf 12819226791) (lf 7453160222693544607756) (lf 12819226791) (lf 12819226791)) (node (lf 999920078253801626) (lf 1044949475108126800) (lf 999920078253801626) (lf 999920078253801626)) (lf 3252619)) (node (node (lf 18143619768329) (lf 15034171488) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115691421873) (lf 7969741118750436147220) (lf 106115691421873) (lf 106115691421873)) (lf 1612349146718330950) (lf 112159246434380)) (node (node (lf 14966595743) (lf 1044912086343319560) (lf 14966595743) (lf 14966595743)) (node (lf 57730333745221) (lf 7969759134248457289750) (lf 57730333745221) (lf 57730333745221)) (lf 16712130791) (lf 14630420504))) (node (node (node (lf 13221601413) (lf 11543429164) (lf 13221601413) (lf 13221601413)) (node (lf 10994466657705893576714) (lf 127555697704968) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 123159329751184) (lf 7969786164642314584102) (lf 123159329751184) (lf 123159329751184)) (lf 3195205)) (node (node (lf 2214731785) (lf 112155823800392) (lf 2214731785) (lf 2214731785)) (node (lf 12550824099) (lf 7969732107153134878732) (lf 12550824099) (lf 12550824099)) (node (lf 14967070927) (lf 8191291225207982391364) (lf 14967070927) (lf 14967070927)) (lf 85771235328024)) (node (node (lf 102815008792731) (lf 134703462531080) (lf 102815008792731) (lf 102815008792731)) (node (lf 5033746499) (lf 1071957876316946452) (lf 5033746499) (lf 5033746499)) (lf 7047274597) (lf 102265050595352)) (node (node (lf 123705863954589) (lf 693636807732150280) (lf 123705863954589) (lf 123705863954589)) (node (lf 981896882577490058) (lf 7674737329858134196246) (lf 981896882577490058) (lf 981896882577490058)) (lf 1941693) (lf 136354072559640))) (node (node (node (lf 106507) (lf 112155823800372) (lf 106507) (lf 106507)) (node (lf 130304007577771) (lf 972888576092618760) (lf 130304007577771) (lf 130304007577771)) (node (lf 1777753) (lf 7969786166841337839658) (lf 1777753) (lf 1777753)) (lf 3244369)) (node (node (lf 10134659219) (lf 1117018059967332424) (lf 10134659219) (lf 10134659219)) (node (lf 16644571321) (lf 6493929535256949604372) (lf 16644571321) (lf 16644571321)) (lf 123710025179297) (lf 774704906874748956)) (node (node (lf 88521223397525) (lf 1103490771497566246) (lf 88521223397525) (lf 88521223397525)) (node (lf 97926090784102505085681668) (lf 8560226080294565445652) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 136355080093924) (lf 11543085080)) (node (node (lf 11208532131) (lf 101165404733448) (lf 11208532131) (lf 11208532131)) (node (lf 121510062301381) (lf 6125057710773940551712) (lf 121510062301381) (lf 121510062301381)) (lf 3449251) (lf 864776895999770652))) (node (node (node (lf 112711552868493) (lf 136354072559668) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719403) (lf 828743704692031500) (lf 3288719403) (lf 3288719403)) (node (lf 66526426865689) (lf 7969930285327948841008) (lf 66526426865689) (lf 66526426865689)) (lf 3539297)) (node (node (lf 10470203538) (lf 126458467762260) (lf 10470203538) (lf 10470203538)) (node (lf 12953559197) (lf 7231844334202947633172) (lf 12953559197) (lf 12953559197)) (lf 1876069) (lf 9060384820)) (node (node (lf 8117414155484147122316) (lf 1103500669249847366) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 126457193447558) (lf 8191075027137100775446) (lf 126457193447558) (lf 126457193447558)) (lf 202317522337840) (lf 136351925075992)) (node (node (lf 125905692565667) (lf 891802890870751240) (lf 125905692565667) (lf 125905692565667)) (node (lf 6376005711) (lf 8560172043696106668064) (lf 6376005711) (lf 6376005711)) (lf 3227925) (lf 14631010332))))))
set_option maxRecDepth 524288 in
private def p20692 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x36ae20e83809ae335c421845ff883a0df207cc5e70bfe180c07c805c9b53027404d83108c6f0b1431386370629369e29383829b3714346bfc5b10ac909be137826d0b8535d61a0837c9a8f137421f461f821e187c09c427584ea0c426a1c3410705342e00b820284eb0a8c2e5427184ea16fc1384d05807a032c1368171010d1ad628682048d67044411f40f981f2118c08746b181a607321a3c4a903a10d161a383450b2d1abe01e826f07d6022a353c5b10ac5075600881d48ca3017c328469f8172351a2eec4030bb91a6e2028d428d2714f4685469180ae366a347c1871ae91a361fe8d7e8d0b0104101467d874e341202ec04b00b901de02f80768273018409c413b80c204ea1bbc05106ed01ce02f807286eb01441ba437b80a20dea1bcc05106f1043e026810e876701941d9407580be01d2337c6a70cdd195635386848c7b1acc32a46218d661882003c69f000d17fe34f85fe8be71abc2f945d58d5e175231dc63d0c7518be31e862e8c3718f430d467b8cfa19ea334c67d0cd1196634d86588c9b1a6c32646878d361a1a33ac6b50d1918d631a86928ce718d433a46718ce61a4231fc68f0ce1185e34786168baf1ac42eb45d98d6218fa003c5d9000d175e2eb80068bab17540034da5808203ea6c8c4111b21356602a8d589a3f01ac68f4d1580d6345268bc06b1a2d33a602b8ce899e7034c679408b80ce022a288c59b0a210eee03683ba877f01b41df421d80aa087210dc05504350936035824c848b01ac122424780d6091a125c06b049516ce2cc85b28113019c044408780ce021a046c0670119044e02981128a1f166c28745178b36145a289c59b0a2514562cd85148b6b16642da45b78b3216da66ac06919a9053e034814e829b01a40a6437f80ae0dfa1c0c0570701340e1a48d02844301541104da38ace170a6d0c3e30875189634d86249b3f170c2b382069ad3066c08b417980a635a20bbc1790b8205da139c56b04e533ee2708cfa82d705ac01d81048707015c1c1421980aa008410c4d9d80d206946cc469980aa1a6266fc1df054234e22fcc06b19bd02562fc80949b37035420880b29b3303546bbc413016517be0038d770bdd194632880769b2f0a5c15d46418c8217922eec04b00ca17746be469d8d3a365631e863b0635364e30586429b23015429683809b1f0f0c21d4d8d81aa362a327c6430d62193a6c5c06b052202ca1dec06d077934f604a8d3d021d36260668d86878301b41e04d8780aa0a4c0594d85813e360e05882b6843f015410f4d81813e0aea6bec3fb00960cfc6be4d7f809635f61c883769af719440394d7989d210fa2fec5fd012935de34f85d89aeb012c08f810e9ae7026c05682b69ae3179c32f4d6f815a029c10c45f38be602526b6c34106cd35ae12782b28c3f180c30641118ce6187a06fc0df0221045602981149ad3066c08946498c6a19226a2c5a305b519466a280948beb17d404a4137812a194409b4d678bce17ba6a8c0551aa108fe031823e854f0a9c18d4d6581360aea6b1c0d10575358602081009abf0a4c15d4d5d8d4a18e26adcd5b0eda21b407987d89ab7356c07880f50fed356e3d380f70e9d176e30f80070ce6176a6acc2930431355e31586198d3618626aac5b105b5354e02980df0229178e2f186689aa30a4c34c46a58d4e1a922fdc5fb0129198e35986629a9f071c19a4d4d882a02ca088c053034e04426a5c1a7022d179e34f85e6822f014c08b45ed8d6217b230ec6b10c3935260e383389a8f06140ac809500ea35162f986af0bd5177632480950bba17f22fbc5f70129191634f86449a870cfc22c837a9a8301b469fc40f0165180e34f86029a7b180c34f85f69a770a7c69cc0550431183e347860e8c171ac430546418d5e1902328c60b0d6217d2124c60f0d1e19420dbc0c5036e025469c861082a301a40a8420d80d60a6c1244205840a003c1064d398d5e17ca69bc055053e1a660ef82188bc3178434c4d3580ae0d041bf4d3380220094101415380d2054a698c1e903d6165a68ec2ff095a34722f1c5e30d5534be0d884d09a5b01f41fb46278d66189a2efc6a50bbe18e418a46318d6a18c2168c10905a1199635386649a5716742e646098bc61822694c05b08e2275a693c1c709e53496330866d8d6a19b2691c2ef05e20afc12346298d4e18a227ec021004613f2690c4ad00fa07140be4d1f83de0a741234d1d838601f40be4d1b88da042422d4d1985fe170a68bc29b0489345614c82468883133c35286a70cf110de21b809f0881344e23184489a23003401183669a1f0bbc179806b03c20a6c1234d0d80da105c1a483c09a17342c530838f14ad342e6828a6507262952684c09b013e130a683c2fd0b8534161d2838d14b50df602b837c8c0b1a3c30241e5814a02ac01341e383c607942cb4d0380ae105c1be4d018b62124267fc421016533f625483f299f7104c67cc19f098507560118102839f075404d81ce99ef15ac2e14cf58b3216742db4cf389c233c6209843e99df034419782ba99db139c2e14ceb89b2170a26dc19f039a136c2e14ce988220df2673c56b0b0e339625683010b85338e2c382ff19c312b42e14cdf853a092266ec5a719b7140c35186838d661a0a66cc5870ad6335e25485c299ab03ac0a7422183ce0a641104cd3842a08da668c3730759) (ReplayFast.packedGroup 6 0xaec004801704123ad47328a009d6b088c7328a289d5f122c2db8eae9d67088c1128a2a9d631b941624c05942630146064eaf815602a404c8055057610fc5308ead98b608a463f4eab80a62f965c68a03023e2f92754c22902522c2a753c9c9023a26b2752c05500a6284c751cb97023e2fb22dbc48b00aa16dc36c8e6518b530fe1978c05845e30fa2dbc5b70db31b64602872b09061c5a602c46d08e21c6236cc6d70d9611a436845b7891602ac04c85b7087e29822dbc5b7091639940298bc90012005c2ce8229044a16cc63f8c35065e0824602855d023e1b62750c22917493a7e2ce85b2990337046404e9d842a1cd252cc05700a6299c4ec845714b13a6e09186d09d330ab438a472f842a1cba74bca3b0242272a749cafd1d2626bc0298e958232272a749c05313d22bf657e811f024a2b8257ecafd02362dca748c015001204025d4c11b17513a3e053809903a60bfc0e64e8d8e4603d43814e8b844628b2105c009002e159c2b5820a8d030c043404e89894e051c0bd4e878c4e0b1a0dac7190d9606d43884e859cda0da2741c1090e2d1b6610a86d89d03170c73fc4ad06cd39f602b8055072e08b462a4e7b8152026415d4e7985ee0cd2360c6e10d8139de25385c29ceb2ccc4d6822d163139ce36c86cb06e61b42738c055141630e41178c089cdf08a41128c148e37085438d4e6d80ae0154735c4f50a6d39a602b8a35044a309a733c009002e08226ffce051bfd39960558099087d17a62f4864707220dd4001805c9cc716442ca81f09cc30cec1c383749cbf07941c14e5d883e0e0a718c52d1c61396e057809f03a5338624a81528c3f34c469c416585f63382082c165020903760c680dd02ae046430f4e59839210d427747f3860205f46ec80e102a51d2e20d835107751bfe0df8e4e8dcf1b9c37f874b01ea1fca37fc0f101ee1e8a373c7690faa03cc43446c18d7a1b3407b86c08dc31bfc37080f50dcd1bfe07980f10dfd2b6e5888b1508ae2b6a72bc055043600740594e5585ee170a729c5a10b9539461ad844d889a19ac31782c89c9f12ac2774d4f8b7e353a702c54f06b63812726c3010ad6021413b46558caa1a5a725c59d0b69134e25784d29c8f07dc2824e4581de112a71fce3f15420f1454d4e3f878e0f245db4b0f850e17ca2dbc59d091616da56bc01d1a711c96033801b001601a4386c10102fd1c2e26185d08d9f128c3674701858e18bc37ec6ad0b511bd6033806b04ee09c42b48e3e8dd3153466e46e58d0e18aa35fc2ff00ce01a435f46d583ea1b5416246e395f2056453b46d58c5e1ab436446cf80da01a425b849e8d9315642d346bf8956071c0be412d9c8a028c00e8d39025a1bf417f8e47064a0cbc35f46c38aa2140a35fc0670036002c035801d00d204040bf85bd094e09dc10187250daa1bd407a81f515b62c1c1668b0e825b04b435f86c90d8603dc36746c981e603c438046bf8d7e1b8c07a86e8825b1b9400d800b01f6028c00e8d391c8a1b2437e82c70c5a182438681ad064a04b402d870a825b04b44d882cd13511c36033806915ae04243864ad795ae29c40ac8ad89a4b119c225445b8212119c079845b1a4a112a724c2c70c5e19aa723c0670036002c034810102ed3916050801b0225148629085969c8717842be4e418146025c15d4e3f801600741044e3d84ce0ada71bc62f1c6d178e2f1844a9c77028c04b82b699b7336c2d24e398d06140a71bc6ad0b4d2ade0ad8ab6807f00fc0454e3583da07bc2cb4e3380c609fc2fd4e3183be086a717ce07060202222eac04f03b217521bdc407067e14741bd4e2d81ba34f2531c065080a17ca266c28d032e17da264c4c9099a298a715c1a305d60532714c0d11c4f06740594e2581a2388e0cf80b29c43107c1c04e1f882210ea70ec19d052a0c9c1884e1b878e0f145414e198afe385e2f086a88c8319041ba4e159516048c5384e1385aa16da708c3a7073a2ee2707c18d01ba04e2706c295062134f60268d3c9c170114704c50d0411038e0d080e302250af60d182eb05360c4215ac2bd013a0ad2314c6290c711a062568085030119d6230844a86d719d4340410581c2053207fc105001a03fa1b2c36500220daa703c0cf0115381634185009c07051c0bf4e01894e37f26ffc677099d37f60a3849c9bf713e4013465d8bb219726fcc1b509a937de27c84f7004d37d623b844b089203bc1aa818107ee06b421184d49be7163424d4df185f2170a0dfc1c5037e02ca6f7c305062d37b6032805f08560f3a6f5c41b0aed37a603380cb0165379e00682029bcb12b468e82ff0166378e033817c9bc312942504ddf807e02226eec041041135de0cf80d31aed376e2cd82089bb312ac0c04dd7805e0e2c1bb86418c8201726eacc7518f60e846384c7587160e5463a4dd3852e374620a857682f3038c0bc4dcf80d212ec25b80b3002a053a6d7c56b07e9335624a8cd480e701cc6d781b89b9b05340a880eb0935372e058843a869b035415b434b869a0d2c2cb413780c60a2409b4dc9852a0c8c6e04dc7865a170a6e2c4110705370e262843e9b83035415d4dbf8652170a6b3c05d1ace01d26dec297056d36ee05681ca9b730a546b14db789d234026dac323052a0aea6d9c2950356366267fc1ab19fd36c60dc80751b5f17b43094dad883a0e0a67fc2a319fd)) (q (ReplayFast.packedGroup 6 0x367e02b8ead0e22367c1d38e99845231e26cfc0570e2208a463d493d8d9a367c4a6893d1cca0e2c1ca8e991d7608a45984ebb895e3c0c7828c749d3312bc02a8b1f1d3231426cfc6cd127a3994257805700aa367c62b8b1b07423c0c7828c4c9b3f1b344a6893d1cca12bc02b8d9f165a375474ccf031e09319e1298c669b3f08a449e4c6d845231b249ece651d32253436684af015602a404c805700a6002400b8f03127a250c5158a5713ae116421d8a250ad60f9c37982471b3e2672512c9430b8524f63668e99129a24f249fc393073e292249ec4af1e0602ac054809900ae014c0048017087624f449f8a2713a211542e1856b07ce1bcc1238d9f132d24f604c80ab087612bc7818453070e3c1449e8a250152002400b85c30ad60f9c3798247132a367e6cf8eba9e0b3adc6a385c29e0705b42764e99929a1b34257805700a626b44da89af126626844dd8459070e26cc6a38e990156026421f8e9b8b860cac276494d8152026402b8e911da225344da893313760e1c78189b2929b3a4476880a901323a6c1c58395129a2d34781cdc11a8e341c15b4e9b8d9a015c0298ae71d362d52780c4550da13b4602b8ed11e022d541d38b529e030e541c88b5c9da3015c76889b49d37115474d4ee780ae3b9c77ecefd072a3bfe1c88c9c9dfb324c77bc3a71921332e02b8ef50d263bdc1c68a6492ff25fc65c83ab197525fe1d083a3199525e64bf83a112f13bee1c58397072a331277ac3951de93be602989f114c2275c26584590e551326257805700a627b452b84c913a211543954ef780ae1a4c5344ef587220e5c6674edb802a002476d4ef392fa02ac0548099191a370467b843a98eb08a463a4ef185961b94282497d9d6e25f2756c395072201547564eef844a30ba342c2630d09351e05580991a8d33de1948cf7056d3bb61148c4c8e270aac3894eeb854a08a43974ccd844a3062640cc81199905b600a800902da03ea774c019001212a41b34ee780ae28d451d838d14713b9617c814c9443288412986f29dc7296c1c38a52927b015c4a1893f070e24f2770c3291b813b7e1118a269dbb005400480fa9db70c040814ebb84a6095c4fb47158e2a0aac3794eb7803200242cd83689a8f0f8421d4a1b87fa01246a38a1b00c60a1c2f985eb0aca02ac04c80190012159c2b4850b01160eec4fe8995149609541e380769a8f02a400b82470ad2159252eca5d0792266a655c0ab01320f5421d4c9f988e0e5c5abcc9f17aa2d5a5a7c05700aa0e445a746cd9d221b3263bc01900120da42b38366985332ac6e48c7696c710ec2b3856496af08946144b4f988a0ea464b8bd51cd12c861668cac963b37741128b1c8e23015c02a8c570e22315258ecc31074e30ba589cb13074e0ea46654b13998e0eac66446cd9626015c4da86cd16a60ea45ac8dd71623015458d8bd5044a2c4258bc01900120d9a366c057162626d45ab805315ce399426e8b5502461b4423186cc962702ac04c893507220e5c1ca8b1316c22d7c6a38b62962724d45898e6507160e4475d4b13926a0e2c1ca839100aa2c5c5908b1d16262d2a590c4dd169a01545ea8eb6962f01545908b4f17aa089458b4ed98156026421d4ed782b22ad276ac1211da7115c3684ed193760e344dc473386aa141c28087329d9f10fc4dc42398c56186411c4ecd87122932765c4f50a213b2600a8009095a040a745ce8b14293b1e2b2856309ea1452762c0a9013215942b482b69d870bfc16f4ec198b632f46ee8ebf844a30d26eec50d1bb914e621f8b5e8a6b14e42c585349d7b029c04c81d29d772d2c02a8b1d16272f541128b12929b0064004859b06d2253275cceb907560e5464b4eb999260e5c6504e719922322e1c58c8a9ccf39bc7384167802a00240b3810297ab143473342078a1a09941034ab580be00a403a85eb042617ca555caab17aa056c55a4aab82ba055c555426984d20aca716c56b010a0fda244c1b5091127760c68e2c9347029c00a814f02ca054a4c5c6a30c4e0b124c4c989134a26140ac89a2931326244c5815b13b926260ae815713113aae053809903a630fa35cc05f00ca1ae44c983dd146d1aee35d8d3c9d4b307451a4e9380ae28d41c78a3e9d13015c02989db071e2742741c2fb1d11375e02b8dd707220e745a34dd780ae26d41c289b2987f014c7494c1d87220e7464446cb8ad2341a0dac48b036916de2b485c2836b3a7c6eb86d90b6e015402986cb036a30747418b96836b1c6c0da86d900aa002400b8cf504123aac7528c3f18193aae11282291d560cbc60f4eb7963e089458a4eb581ea114238dc2d519e906d66eb86d9014e026467a859d0b661c6c0e981b513e13abe1118a028e370154509805313ae002400b871b0412280c1118a2b06463a761668a469baf1b642db805700aa0064004859d0b66375c52b8a13070a293c60e83689baf016c61ec42d0dad30762ae871b085a3a725c1c4571705302e19d8dd68e5f015c02a8a0f0e33302c1178c3a8e23015c02a838d074e283a2dbc48b0b3a16dc2d987111d5d1c5e38b871908c61caa38bc46108ea1c5a388c72f0152026402b80551cca284462a82bb072a30f415687108e5f3ad4397855d18391cbe74e84690e5d3ad638d8c1d8012005c10480a901320aec75a82250452399460e471b8aba1c6a75ac0990152) (q (ReplayFast.packedGroup 6 0xe6c52d40fd8e46294c1c28a6481f705bc68080bb82ce00a40b786cd0152015c0298049002e10140ba85f1017629244f689d1136a13a40ca8a5502d60ffc4cb8035017a0f2c6778a27050219441278253048e287205dc0fb0d8e014c05d89b3139e27ac0ca845909d21c5c0b68723149a05ac07e8a53132a02f450d803313fa142c2b240bb817613a474889a481770e1420484c501520124379872d13de065422c816b133633bc51484c700be0a0405d85fc8be305d40b3802902de015c51a8a3313d20e142748a3882eb10142628167005205bc366805703161a1449d89af146a28cc20483851472138c49985f113261c7c0ba8edc8be317c405580990092005402f80b9006a17f41468287087628c450c83c300ea05540ac894f9c56277a499c057146a014c4e584590812131a342c16700ae1a1474889b48e3f170c34fc0ab01320f9c21d46858d9a12bc0d6816f0052059c07d871f0d0a014c74889b313420e2422c89bd01fa1a7a07dc0150012138c25580fb0de51cb602989cf070a2752391c38f1d991c7e014816702de1b1c36686850b851bce6eb89b88d8f0054004810112651a7e2de869f09dd03f600a80090b3216c44de8a530e4603f41ad835709561cb46d1871e8a73014c49b89cf070a0e244ea89db09c616c429c468580a61b1c34289a113b63b742d88ec28d8f0e2474889b28d0b116405480170d8e1bcc4a789bd133e3b743428edb05f628b41228a20929f17042dd85bf0012005c2d882031a0e0b5a379c009002e09b410146c788b216fc36385bf137a281428b8edb0de61c0c0fe872c8e6336fc6e0440582ce015474889a882cf015c02a8167080a3a4458d45398d3e170a202c16702de015c20285390e62138c4a78b3712da170c76e8009002e0c041018e68929f138c05480571d222b7c4a78dbf136d2b7e6e089b784522cb2398ce650a7314e41ce816700ae3a445a9471782da170a363c5b11d8d10163638539005e0e740b3802902de1b3405580a90132015c0298049002e39c45d38cab0c8e065421d8c8f17ea0f0c2b583e7080a02fc1238acb18c20a1c3288253056e31aa363c5390746059c36380a90132015c114822518fa38f461946c782de14e41ce816700ae16c47628e990d3f02ac04c8b628c8f13a4732453982ce00a40b780570a7232dc1d480571912355465d45398156026421f80570052059c02a8c4d045a14e231fc4f50a1d14e6014816700ae014c5d9816f09d22ff408f84231912117c65d83ad0b62193436e84c98d5216aa0b3c05b02cd082e140869e82cf1b34014838b0722059c10583af88b21b42105c0ab0132015402980150012254c5db8ae5172210fc25480fb0d8e0bec2e1822504162e220b3c391071600a436680ab0132014c02d86d108b210ec5db4029803200241b3801500120404014410380a6062c0ca89c080530f0c36680290812040c75b816f095e02a4053809900aa0124264853909521c5c0ca83af0c7e0e5c5af8b231a8e0f441f184e9151e2c142e1816704520b3457b8b33168a0b8c6df82b90d02373231fc459032a13142048055009226e44d489bd07a2146c4db869b0c8e12c631f84b0875f1b34014816f0206132429c871708b20d5422f853d0b622b7c1d7864d0d5216ac3984adf82de040c56f853895d308a453e4adf9d6e12a42d8893d0aca143456f805515cf08a41178b0695bf015458c894d844a2c2a49ecec50e511c5e2548eb70152014c5748d470b861c5c7708ade8e2f014c4d0805504522b7229cc4c90052040c0b78717072e340429c47299b7e39ea29cc0ab013214e238bc0ab01323b3a264c02902060e441c789bd0e2e14344d380551352014c4d08223059a26b426489b08e2f00a41c88103071e26f46bf816e8053015c0148e9116a6015c4da83a916b2015c58889b489930c8c73d402982de1b347328e9109c6015c75b8d470b8613a400c8009160200a41b34455814e00540a982fb029d00a602b89b500a62b9c08f80bf032a015458d84c5095e029c02483c307a20f8c5a88a85080a00a40b38af308aa37340aa8db088ab015c0298ae700aa2c6c17182cd1681059e05f8ed682073adc0b786cd0156026402b80530032002408184551a8e0d9c1e183d107c6132459b8ba7191e2b2c0ca8405087e015c51a80b700aa311402484e917ea170c0b38ed717b11b6624f872889933a4422a816f0d9a02ac04c805315c2116421f84e9187e1b4222ac05508aa132464f8a38899311540048015072204044d744c78ce612c222ac0571922015c5a78a348207015c22a81031d222cda22ace91135d040e00c800906ce12b41ef80150722040c59c416f898e006400a800902de12a4255836708aa040c2644455802a0024081805708aa26d41d08b4688ab0e541c389b282df05bc26380ab013210e41ef84550db2132602b89bb16aa0e2c5a64455898e05bc05580991d9210e20b7c4c70d9a015c00b8ed1127a05bc4a684c90e222c4c22a8cc7073a2c7465c445580ae014c38b83a7177e1154391494d927a05bc4a6871708a61c8a4a6cccb00aa005c77c838b07223b020b7c0a7013205bc0e6493d802a002425580fa898f1b3402a8017129a24f47688d9f098e332c7568a2b14c2284c1c28a4f1bba3aba756c4af09d61b62263c057095e014c52a8a5713a2131c22a84eb0e55) (ReplayFast.packedGroup 6 0x27a435b8187018e10b436b86df0c06043c22c8a3d0426025430b81b902aa055c6e789de842701541098a0a8dbf014c4e5818700aa282c02480150c2a17dc0dc828d050e05540ab8a31129e2862342c0ab013210fc3428059017613a42708a3b147a114c368468580a601644e580bb13d23b543688a3b08b2137451e42b3815602646d0405980b20aca309c01900120fa41b342b381760e5c1c8805700aa0acc7388b57188d0ace05d838b072a02ac054809900aa0acc646896b188608941148c2518d20adc6e08267087e138c68342b3856610145ea8e66880b351c75b80ab015202646e0843b056e0f7c68342b381760e5c05580990566326c1a3c3d108750ace05d8397005201546258053175a015c75c802b00920194201833f0c8e2fe40c38613042617da0b5c19508b2043a05dc0ab0132015c0b580bb05660d1c2028c1d0d0910161a3816b00ae0acc05d80ab0132101464b83a90d0b35e4648440580ae0acc0b58055188a002400b82251c12309a1a3c16b0052014c02b82b3174e046c05d8efd192639942708f0119290ace05d816b00ae09b41598347080a31ec1d58c7d00ae015461d822517aa3062202c347056602ec0b5805700aa101434283ab0d3f08a462c45f1803200241e88366880b09b42024347856605ac05d826d0c8e0d1c202cbd508090d1e136805700aa0d1c62c822918f90d1e1d48e7c856702ec0b58057056625fc3238346856705ac02b8029017617c46aa82b28be309b402b80ab0152026400b86471baa39942f8869f0876159c2b582470d5e1c5436f86f90de20d6c2318cb88dbf015c389846318ce2b4a357c1c70d8117c673284e109ce015c35786471d3617c2357cdb712f11a1602b80550d5d17c6136805700aa17c46ea86850d5f08a462b468580ae01541d08eec8be313a475e4347868e0e741d18cc8868f32dc1d48cba85cb098c38b42b385660e9c1d08cb6856732e41ce8cc684db0cbc73d4269814e0264256834681f305c42e140bb82d6015c05d8bf501f22fc402b805316f201545f58225059a08b45f18bfb18062f546e48bfd073a300207cc16b0176015402b822917d502ee07c80bb02d6015c02a826902d6015c02a839d075210141368229189a2f5462c426d80ae31c45ea8c7c817702ec0b5802900ae03bc04c805504da0acc172896d188a17c460e84ab1bb239a4263c6af0b850b96172832305a90b960b582b3073a0ea407c826d098e0e9c1728684898f015c02a801900121c444af8c4d098e3162342c05700a60064004895517662f045e284c78b6239fc49e42e580ae0b341128ca719622f5461642b381f2015c02a8053192231545df8e7b06462c82136c4c702d600a409286bc84d33a6462a416f894a0fca05dc0f902d600a402b8099001216fc2dd85c1017613bc13482b302aa055c172839d02de2aac043826d17b21ca420242e580ae2b440b48bdc856705ac01481250d7a0bfc18080a901321bca0b7c5bf00ae0064004845502d2125c0b78ace84d303e42e080bb09de16fc0b58029024a03bc0538019002a0024037815d0d7a0bec0bb8153092e33f438f839d06ce057405f805700aa014c0248c4d176632d40c383c707f62ad205dc0f902d600a4092802b017601bc0ae86850dee10b402a805718aa0b94114871704c631e205dc0f90be20acc01480ef00ae02ec0bb8aab15a210b437640bb8b8216ec2df816b017610146df826885cb015c02a8eef18a90ace0b5805700aa05a41728ac1056608a456342b380aa015c56085c10b7616fc05480991b7e0acc1128263157517c607c816b0052049402b8c3d19210b96014815d02d21a142df816b024a00ac0538057002a1bdc216871f029a0be417286df0be2319238fc05500ae3154054809906020bfc11482b318f11bde0c380bf0152026403986ed049e0bfc379c2b30e2e1012342c02900ae014c5d38bbf153a10b43424169814e026400a800902d23b9404346858b7e02a402b8053002e057437682fb0602091437b8b9d0be3094c12a85f081f302ac04c805700a603e40c3818503162da45e1868508aa12dc21f468581f2061c029805703162f0c4aa816b005204940778e6519d61364263869f03021af207cc0ab013203e421f461381b2084400345f18b8216ec02b87170de63062134c0a9013209a2202ceeb00ae1c8a07cc16b00520494077809900121a1430a85f1080a03e471786bd0152026402b8009002e1a0415b82030e5d03e62028125017e00ac02b805500a6184c5c9895f01b203e43638c568c27101409280ef0156026411482250c261b1c35e843b0152026402b868107c60adc6ea46c789c61c7a309c0570012005c6ed89568be305ac014812501de17c46ec84c70d7917c60b58029017e00ac30985ed015602642f886c71b1e01d2397ceeb0e47333439747178012342a379c0a901321b366df82b28d8f17042dd85bf00ae02a402a8acb158208a43988ac68be302a4053809900ae015400a815502ba2aac560814d04520bdc17c85f08d0b13140b58029024a02fc26381b88be30acc56344c7805210160aa86c082eb057405c807482df33f41b3416d961e17aa0b5c0571281059e63b85c281f705746d840bb8012005c1378202805302ac04c80bb087e059c014805701f628d45198385147103ee014816701f6015c07e8a4914aa)))) (q (q (ReplayFast.packedGroup 6 0x3a247748eb700a631dc5ea89c301fa1ca44e440fd80a60154064c2231389031605d805900ee014c02a8391072e2f2c5ca8bd5044a2e2a03bc0530e5a0e2c1c88bb680b3032402c8039017603f41c58391072e05c40628cc10b6201dc02a8c4f045206d46398cbf1d8a135c0b640c989120162062c0590c8e0164244802901fa046c05d8397071605c402c80d9007202a402a84c509ba138c08680bf036a314c11480c9018906d601480fd02360ebc05d410d80aa2fa45ff810f021903f60b88059005200e405d81b5023203f424741b982c2022207ec5b101fa108c3238213071227aa0dac059091205c402c8039017606d436e85b101fa1b4426e845914a20e2453641b580b2168c247417180b200e46aa817100b200e405d8029037206d408d801900120da41228e6d0b5e123a122c0550426091428d8a110c8e2792122c72701ea1c12109ca650c8e27ca103c6630cee13520dcc029023206d602c80390176006400481b50b5e3a1473941b5891e01620b8c17101760e441c7894682e301646aa803882db36fc16f416b8bd60cfc2ea416789c6170a087c0ab015202642d88dc11d8a10fc2b282b709c6166c683410d84522fba062c18701b203143018615037206ec0ae83131b822b12064c4c5030e02fc054809900120acc06286030c2a06e40dd822502aa0c4c04382bb12ca09bc60b40c582d60b3461440779d6e25ea02cc077017601641c883950716031465e8ee9007213cc064826d18fd032602a822918b5031603b802900b2046c05d83af018a13641c5839500aa032405d80770052016408d810d075e03141ca838b12fa02a402a82b31a8e33ac087816717da37041148bf282cf046c0b384b708a9059e07781770d7a04de0ae81571559043e17f86c0818b02ec1ca838b12fa00e46618d471dd23a6c062410d80ee02ec02c8395071625f4014811b0072139c270810d1a8e3a6c36884590189043603b84e700b202ec1c5839500aa03266288ef318e9031605d8391072a02a402a8c5d0452320203bc0ab013210fc05d805907220e541c58cbd00aa316c6658bd51d7d01d60d6867b09a9016601480590176047476940598176016403a83710da101d602c802900ea1adc4f88055142600e405d82cd148e01dc05d8a61070a10b452786d71dd213ca03bc18700aa284c06c80ab013201246e48a2b0502031404a8d3d0c2e116452c843f0152029c04c84c5037205540ab8dcf13c101d605d807514c20e1452780771dd2015450982cd148e13ac2e4810d019228aa086c26d007103262bd8a6a80ef00e405d807502ce00a406c805914c20ff403b8385149e02ac05480a7013201240e88155021e04dc52380c90622043404a8d3d0c1e116452c8e0f19f2051c4f0410d80ea2984086842d0e55059e02a8a1301520a046778a2a8193250c2178429017a0324390899d145609a41f58728826f01541668a12821f017c030899d02c2278203bc05514260c9474e407580b202ec0558099087e13841d78a6680b302ec01480a7013204644f88059149e0e14530807503a6138453384591d1901d63578e6480b300a408c89f11286029c04c8019001201640e68e8f18ee3a0202cc029007204644f889431dd20164195816680b33ba405d8029007204644f8805914c2029c04c81cb00ea31dc512407582aa0ff406c80a9014e012400b817102c60c0417d899d13c2091405e818d143e04dc1888a4680b3250c05380990be2351c7328ee909c233b45338e9b08b2072c0b186d8807300a402c803900ea046c08e8a3a80eb00e405d805313960e545d54039805203bc02c8c3f0176014c01c89cb0722191c5d44039805203bc02c8c3f0176046c03a803908b228f426f848880eb00a40778059187e02ec51983850c8e28e201cc03900b200a408d893b01de30fc05d80a70132191c51c83fd00ee3aac0e58ee909be28f40ca8b1707861ae40b3815500aa282c0548049002e05c418082fb1326091405e807502da286203bc05500b200a408d8a0b01de30fc3238a39021e27ec0ec8039003200240da807706cd06d602c802901de30fc0e386eb01e21c0a03bc0590052046c1e186b901b203bc61f80bb014e026402481cd02aa12b403b83eb07b6264c51b80bd00ea0cfc2f7410f80b200a408d8bd51d2501de02c8029023624ec0778c3f1d1e170a01cc0590052046c49d80ef187e02640188039006e264c51989fb0c2634142634059817600a40298009002e01644e580d90d0a28e41c283fd1d2628cc0da819508b2084c5118077006200dc4c9820713f501de35d83c30b8e01640148053139603643428a3901760ff41c28a33036a065422c82131446132430085ed021e3a4c02a8a0b127602a404c804918ee2f544fd81d90bae0cfc51b83d907ba371c4c980bd1ad601da35dc0590d0a28e405d8385162e28ca2e3c05901761a1451c838514661ae41e18b168427014c4e5805514160a0406486ba836b043c02c80bb0d0a28e41c28a331d260e3c773845f147a137c21681b50e6e28f402989cb00aa282c02b82cd042628c2264c10f00b202ec3428a39070a28cc749838f1dce117c01480531396036402a8a0b00ae0b34518816b147a137c21681b50e6e084e2e485c71482147439a853b0e661a1c264410f80b21a1451c80bb07fa00a402989cb01b202a405380990092) (ReplayFast.packedGroup 6 0x1c762b388390fee22bc48682ab0e3a17aa35bc4dd120e211440188b901ee0aac38f86b712561c8626b86d9060a0c3420d874b0c6e15dc0f9855d0a251c7e2b387030c7e24aa1e7c827114e01c62158071079d1c4e07b82c68c430bec31084a7028e12742c885951a1e14542b3824a8c43137448f8621077a02c404f840f0572210445a88eb0cbb0aac21589668c43159c381891f09ba24942b382fb120211dc42088b5055616a435186ad0cba1884313863b00de0b1418a825b03e60c1411e87130a291c7629e85570a8a143c27a88e08e07180c2ce84d70b960c346f544dd85ee13743814719916a210449082ab03fa18da27dc4fb0b2d04ce02d81328e2f0bcc177829b048d1c5621284ce8bd706cc2f547138b260bb22a1c543048d177e2ef85a68e230a9436e470d895a34b22a1c4f90a851c1669c853686bf01141b442b38196021a125c5bd0566092c20d835e8e070c1c10946f99c9211420a4c149061e127437bc58d0b9d1bce0d68dee8de3145c28883631bf51bb672486748dd703d43a146e5931616a2366c2fb028e1b32370c07d0e191b7e72481b48dbb06b418d46d98b3a172a36bc1fd058909b625382fb04d91b4617b85ae8d9b12742c385c28d8f106c05946c38b1a1272360c4770d7b03dc30946bb807a022235cc6e5059118fe31f86128d6f18a430946af888a052c24e469b881e0eea227c62d0cd2113a109c2130b9d1a4e17e85ae8013002438e468580460044080467d8ab615f232fc0f5058d197625686a30d56198c33d8df48c8f19a434441ef83de0784288463f88ee18a623289188c2f15142d246158aae1692309c5e30b51183e331844a8b57262c2d544dd860e13722f8c55d09ea17c2301c55d0c7d180634a857c8be3167c2984103821234a207ec0fd020517be07b80f50e8117b61638629063517ae18d85e99aba169a2eec011041117662c285c28bab005c054824c8b8f0ac413d45af8b32170a2a1c1e10a2914fe1ad8d128a770df429d420788c203dc0d982070ce914e623a846111a5140e1b182010a29139e0cc80b289c7233423488f889c3079c14c824c89bb17442e785a10271136604e809b049a00840a644d78b3a173a266c47508ee118446a41d183320742264c4ab0fe5131e06185e88913013c266445d8186177222acefb12fd10e60c8813a8863035470f442f852a38a2214c289047d1016028869a85c7129c17143af83d208721cbc4ad1c590e4e29f85028177069405d438f834a3352134c26906e2022a125c3bd077600941a78dfd04950dc60078011048e02c41dd435f8b7a172c2e8858d05d61272171c147093d0ace2df85bd04db051c24e859505e509a604e809f048e00941dd42498856133a122c41b0b95084e2c782ec8417071c72741b581ea34920c2c1fb0d8505d62a181f70a0505c6149821e82db0084006820882d7077c10e41698b06385c2d5413988360a742bb413788ca1172087c137156e2f5a07ec0fd0d250436179825d1a1d040e07e8a650cfa29a207ecef5162503ee2ad855911bd036e28286550afd02ee0758ce0814f11dc66d40778a4e3972039c1e71a29016638c822919990126294821e807300e43e481fb0f9900e60fa81f70fa900c61cc83cb006a02f41fe833b0062398432186450bb2197c1af8479086100c61cc83cb006a02f4233846d06be1974218402b88ce11b423989088013014c004805500b202ec0158395172e0e445e4838b17721014750402b80a601544eb89c5071a0e1c1c989d5139e276c20289c917aa00a611189c28013014c02c8039017600c401480091382191c4ea8d011d11002605580990032002407d838b072200ac053809900a612b402481cd16f50126029864707be2dda015c0ab013210fc1c580fd072e0e44029805500ee2e545e58bd50b6224f45c58223174500a6018805300b200e405d802900aa01cc015838b07220e5c07e8103027201247328b95179616c449e810c80930f0c07e805300aa01242de84a51346036c1ef83d317222ef454d8b67176a043c02f840304162e8206dc3c300aa014c03b8b9517962a845b583d917aa017c0ba80db178e05ac5c54139820604e430983e500ed04e60558099087e0e2c07e839100a6015403b8b9507d61ca4086c2291745040e05580990032002407dc43906ce01da062c4ad030101ce02c8053127100c602c8039017600a40628031071601cc07e802b09c6137427484c500a602ac04c85c30d8e351c5bb8bbb153602fc092818b1b1e03ea07ec0531d6e254a039c4dd09d202a4053805300e6040c0c2818903162db407e8bb08207014c05480a716fe06440cb8b6516ea03f6171831d062101ce1cb84e900a601540398b6f1702043c1148b7080e70e5c1c5805500a601cc07e8b91177a043c1148ba081fb014c02a82b315462a540878229153101ce09280bf0056131407d83c31db100c606284dd09d2014c02c8039017600a449b89c113b2040c07e816700e600c44c340738812014c04c8009056638bc0b489cf07860f5c4df833b13a6036c0ab83b3049204e2018c05300b2031449b80bb007203f40b384e909ba276408189c109c61314014803101720574086824f06021b84039410d80b2014c02a89c5126e00e405480990e2e270c11186cd139103f62df8d470a7103160298059018a275401c80bb00ee)) (q (ReplayFast.packedGroup 6 0xbec2c6844700320d141a7825b054f0c3422782ec84b712ac12c83ef02c201f472784bb0165096621a84330165092e03882fb0d6e12ac0a384b705de1c5c0a482e30d9a0c3400b824b1a421c84059423b895e17420b4c4af0cb1029e154823a80e3029c0388927014e01c417d816900ea051c4904169814e01c4423816900e2029c48584771176248417d8147094e221415586e082d3029c12d8071125d029e17d80a700ea051c48f80a702d20964153847705f601d40a38316854f0bec03a814710f9096605382fb00ea051c12d892482d3029c17d8075028e2402053c0a7120e05a412c8845123207f423286e484b3029c441416984b624aa053c0a704b2160423b8169054e0c5e37281fd10810a9e12c80a70b0221f40b4c47705f6051c25382a706e2184c37e816901de18ec2ca817b02fe12840d68083076e133418b42a785f6051c2538477103221dc2d486fd0d4618ec331867501de05ec0d682a68b03096c49280a704b60bec0a3888b047b212c2c081fd0c6e08f416240a784b216ac42b882703fa153405345ab84b622f212cc25b121a21b435e854d0b5607f441c4169828e05a211ec3050c560bc4312823d04b10ae615c80b289631a2c30d8cd2812b12c404a43158d161a0c31d8695062a174c2bf462185f6008431044c389ae1c8c26147318a7a150a397c08301891cb623a872c8e57046c5d244cd860a133212dc2fb04b61caa34ec69d0b05195632a85828e3f1c7c695472d885a37fa300ce050c011cae2ce848b1c251c9e31386068e4734ac21084d682d312b439082fb0d6e1c5c17982ef001e005c010829b061e05a2390c4bf076a127a381c71705e60084381471d86960e0a381c025088e38d2323c6470a09113607a844c884b109446884670f151b7e2158df88dbb1084261467f81ce045232bc42d00b62982307c5a10b99174e2b783051a5514e670b858288c30aa42bf442588c611f43d6407180e2118421285d3086e183c32b842b1302138e29c84e28caf23144728475085a2602307c42500e2174c2d884370c1e2314216896e8c1f10ac4b7454385aa392a299c021004a111a212c07105f6109412dc075028e096a230c48b1d3d110607a86de884b174c21b82b5108a23bc45c88db0556109c4b3407180e2222c21285d300e2118443684770a6612bc22088628a670bec0a384a7093a127c2ca824b0a851106215844088c3220c038c425028e0bec0388075860e14ca038c075117a174c17d8425028e01d432b84a7121a23c42158581123a118403884af099e183c36e867e80e301c424f460f899e183c33b465780ea24aa314c4190775150e17982ef0536150a03ac425028e129c2e982fb0c52195c23b837108ee229c21587010b5203bc355807502f5195e32b86bd88d623e2314c5d3084a1af4314837111711af617d8425028e129c41a88ad11e60aac35e86e18b521c0435686dd81de18ec36e817a8d2f0d5c6894657915e0dc60a384a705f61c0437e80ef0c76195c0bd800f035a1c5c18b8595060a12841b882f08cb315bc2e5462383c214da212c5d30c450f3623a8357084a11241e686590ccd188e480891f124a11dc31186a30b51110622085a88caf05ec0bf80cb0115150e2a182470c7f003c01283668c47198c22488eb06ae235a266c2fb05de0bc426682bf0c45133603480130c7d090e2ef82ec83e3005c0f88243016500ae32b84cd09021ea401588fa8caf1b8431486968c47195c31146e191e61af6484846f11911ade034801d0e2d1a5e46e8463123519965d58c49059a321232ecc4918da28ea12dc59d060e0d0c69584210986028412d465b8832106c36c46578152091a2abc55710b918fe17782f100d6177a31cc06900d60bc2242c42119f11206242846b09021e22311c2fb0bbe009c310c1430e2d17ae2f58473090e23422f5c78b08de1eb22efc2bf0582009a299c2f105de01ac2c785328b030aac42545378522091a12dc1a504b514ce1838d2305e2113e14e85cc879f02c426143bf85da347c2cb4343860e173a18dc34307750ae60e1833484d314dc299841f06f9096e05681ab1a45081e17d86230c720c5418d8305035a0bb40c0823d00de096a0f7c687030905a637080b280e30ec41e7834303de13741df8169077601c4058809f081e106c15c86d9040e1f3c3f6865d0fc5081e3608207117905a626e83550b36159c1ec83d107ba113c26e82690f9e1fa43f1842d08ea0aac0b488070db215bc2c084490cca1a5a227c8390fee2334457842d0556113c48684d70b860c141708637129609544b0444f8aae17aa1dfc355120e200c134c0f7089e0b1a0f7c3cf06860d5403682fb09ba174c1df83bb094e051c136824b0162106c6918269048e07bc36c830502fe14f407785df089e18fc42585ed83ea0b122efc839115e243415585de8ba7166c2b3816482d3155c0b443cf8762188426e86b70ba601c432d80f7040e0f3c32b86650cea22ca103c0f70bda20c42158207107d196e26e86b70ba60ec403887cf0fc60aac32d8721100d196e3f6842b08ee15640b44071907223943fb88af00e206cc1558d950cb5174e26e85670e061c742e98807109622f407b85ed83660aac2f645d388ee1af42b387cf0fc60aac2d486a30d521ab431385e10c760b1418a81f3060a145428b858b0a7a174c38fc56f0afd) (q (ReplayFast.packedGroup 6 0x1ac03482f905e11cc603580690a7a392c398812d129f0bdc178494b929614f4725873892970b54183812c880b10146c984388e73154439c4947931e27dc12b8a168de3159c37842c984720b22161c02500460b0a287c5670a1d13ee2d084fa8bab09e413d85d51b15195601184431bc222cc24d45538aa6195215cc3010571250e1da84b509350bce2c485bb05e61c3a443ce370589206e44381f71035250644081f71029210e0fd81f5108522ee75885048573209c15c43d787ae033c45d47f9838e13b21f1c3e31bbd1f6e3fc80f50fb51d963b2874701ee1e7249ecc4b175a0b3464342379aae08da1a7c34f09260f0249dc30706611e465008395185d19560fd8cdc87d710843c842ef8caa141207cc1a505dd00fe2cd80f907d615a401f493992723a2c5024939927208a41128c209273303c1178c40926f012c026805113a124ce2de85bf02f924be012801d002e003c17d8242925b128c255814e903f207c0fd88088a2f159c28b492b82ba055c553429d853a093248dc4110701244e4898c2b18de088c6254913922608c41138c38922730541158c0892131d8c2e748fb89d6034c27648f991f2056c0ab8ab291f32aa40ae8bd291c3238454248df91be29e2478ca8b15ea056458148ef95e2056457f48e19602056457948df95de056457d48db8ab2236a46ec1f503ee221a46dc5510a9224b246bcad701652356016805c919f3a5c095811f17552316462812b023e2e92462c8cf13911906462812b0c81233e0908a2a918b280c09089c2917b0bfc0be48bb881e10ea45cc09b015e10ea459c1a5029922b60d48116840f081c176451189ea157428848a783ce0a6469c4417882e0d241c14865881a1004267484b809a013c1694847894612dc24e46598542087a314c0f51d0d0d462c8849d09420d44314424b8496196241fc19900d2034c69f41738332053207cc17301f120d62b582b4906334c410e472187420f246b3468f8642170a300c42d0c01192e331864a8c83047c5c64605891a049226ec4dd0935178e70b85a68ba7178c2d24503810a174a263c4a50e4110d62b5850287e3129c21a43ef844a3aa2017c3f10b7a0fba002c39d005e0172000c11f098e0e44302868f000a0004320482785620abc059474389461d0a403c59d0b960a8c26b467d8d2e199c2f0867c8fef15f470b87f388e616923f4c5a10aea173229cc5390d911f8e6e985d08fab010c1b3431983921d8a155c2ab06311ed607887008f5b0ed424d4791852e38923b1c30b061202ca3a5c3090b9a0a5c6a74743896e13ba3a0cb3b1476046c5d545c780f6171a1fac06700da0fd239bc06900da12821c4c455149e0e2453447358b1a163c076473385fe071c6ec471f8332054a38cc18102fa03846b04717833a05da381cafd13d23a544d742f380d201ac17946fd957a306c1298c1085df06ac17746e98dd2317c5648255183d1ba6374825104ae2b0a374cabf04a6304a21ac14508691b960d181528dc300846f34125824a2c0c4dd811f15d5049608c89d7024a2df208cc119023627c236bc29b0499081e2ca8593040d1b3614f821a827b04f40bd819b01d916ae22c89dc87130e2452b41e5894e11140a281e50c5212820f2c4a70b5612741dd814503c919d60a0849c8c6f18dc5a146258b1a09a22f5c62513f639bc6044481890217aa11bc1f5046d039e07385968c4b19d431246bd8542086a35bcc9d193231246428c931476328c5ed828f0a3a063c22e46a5828a128233ac22f0446282a32ccc6f0452312a31bcbaf0236291a312cc391cde288a310c0430201186e16a85b48497092c61c822d1445174e2568dae8b57129c24d44c980f605f2227c1bf016601ec2644435888a1272125c22b046a282a11ec4430775006600c823d08be01c425581c709e610d417d8307066a113c1254467852e1732227cdbd1a550d4e227835308fa119c46a423d847a16ac00c447b88f6121c3ce45ab8b56174c232847f0eb1174e41984730ead16ae30d85d30b56219230dc46508fe1eca2e9c4730ec616ae0fe86e88b030f542e1423d85f6160444588bd047a051c4924581803216ac2c087b308c61e3a2c0c47d08ce234a227c8fb0f5211c446743538f22118c3da43179206244c23387be857f13ac27984bb037d081e1a985de8033006410385a3049701c40f8c2fb03e1081e00c820704961654266807084b704245d5424b862e21f2103c24b0032096c480884100e212ac155820684b7092c45a42078b521a8c352844f040d006600c825b0b2a01c4266892484b7096c03882fb05820afc2c9858f0b2a13342e981c7060e16022e9c5ab10fa22d442088d703fa0aac1ad854f062a14122d5c8af119a20e443682ab0a9e07f436b86370c560c142f0871e8b030ccc19a8d59095634ac39182970aee0adc03e84351bb213cc08085b1002209a2266c4b71c01113e3318e44827f0bec187813f05dd0dc61ad85551c8d006600c824b124a096e17d8071095615b42d740198496096c00c41f1838e0c1c16d83328033092c038862105f61adc0f8844f0496249412580710c420bec35b85990e0600641b883050e3107c60e38075060e0d0c19a813f05da173425d80730522347c1238017004a07840f88259088e0f0403e83710b7233f2227c24b10f90dc61df85cc84b716744924019827e) (ReplayFast.packedGroup 6 0x99c1318ced03a50146028819703162a0453a896f1b710146205828b00c606ac028851d02cd0146031828b0816014406185fd0c920e4406381a88357014406185fd0c920e44063851903530d9c08b8a7083430a2c11f416782e229e2085c2970aed041e53e8a8f0af22a42063c985020e059c54480c7150a02bc1ce857a820f059c544810b14f2041c1ff8a8d035206ac28d4107930a042c53c810700c229cc0d081a30a35041e0858a790376184453a81671512030c0638a85021629e405781071522149c6a18a8303d60a341438a8114f606ac2eb8139151a00141e484cb1ae107ae05780c7150a041c54885271a862a0c0b38a890186042c53c804f030617dc2f3800514fe1a9c0f5410782ce2a2406180c7150a042c53c804f030602bc083828f0bee179c002857a8c23042c53c819b033a146e4c68a708187030c4c24453842a29e20ddc22d151d031e0858a79037629c40d38a81051a060c0d08a7300c2059c544819b14ea031c027898507220ff42fb864508a6146c1bb8225045a0cec53b8a7f151e366c541451b837629c40858a79034e06a428c851b151e135c2b1445382ce2a240dd8a71033629d40d48a8d09962a2c278838d08a623420ddc10b14f206ec22c8a8d035626320ddc167151206ec53a83fd018e103600089848377042c53c819d1319059e4c2810b14f2059c5408a7f1b922ba20b3c8d5151e042c53c8183015e026c056828d12e229c40d081a9033629cc5468a7500c202fc0b3899314fa266c2068611037510360858a79009e060c53185f3150e10342048a91150a0d2403b499b862637024c9c10b131708a453c41bb9b8606ea0b3c10b14f2252408381eb152229fc57488b9015e026c21f80ad1dc236f42b5816692e3042c4a5c2cd14f12356085822d14f1175e0ce81a714ea047c538457b9aea2a0a1a7ce35049903060608984821702b469c81df02162614083834f152113ee2058a908217261404d80ad1a72077c53b822f14fa0aec4c28a7f045e29f41978323021629d21a7ca7704660d3c54743799a7229e2083c10703d72a2c70a812b033629d2083c107151e355453f4107815a08b453c8107132629c2083c11f14ea29fc08381eb1c290d9e22c837883d702bc04d80ad19de29f42bd8d791511042e0858a8f130a02fc5408183015e026c056804b12921a6469c88a7043e29fc53b800f004a07ac0f48a7b0a3214b42958529045e165c5428a9114fa102c4be8c0b0bce2a0c46a839115123b841b382b719b210fa1a7c0af015a14a42bb410b821626120f3c25d056d042e6b7823303be29da00bc1e714f6018c0ef8a7714e225c414f8459151a06ac0eb85191292005c1a78a8702162a2406a894a869f027c0f4834f09f5005e53b8a7108b22a340eb801d002e02cc209841915122a1c4c2810b867e01440168d7d08ba190c08585d692e3079c53d81df14ee009400e801705162a444b88cff151a1164542852f1cb925c61458a9104fe29f44c58970932f106454649939a72008408a49919aa229da4c7c519053229ec1498a7d05422a44026827d1c6619c6338857092ab255421d498d859a2a024c5c9850a5208cc54740e781ca039a4b8c0d51512262c4c2822514f202744b88a85131a086a4b8c0d114ea261408f818700c6012c06a8a89016a0e44000845911aa2a342f285e70be625f4145897115012636012809f0705262e1fd83fd150e105c5424987823e25b24c0c45912d925fe12e82b492fb018c14485f692f70a041438a7d1b1a29ea4bcc34919d125c62e48a90929708bc53e4191832a06444a5496f864629fa4b6c11314e125ae1978a7e92cf15ec548418f8af62a220bcc1890326063c53a8a7102f229ca4b2c419069d258653d82bd14e5252e4a58a7092bf15e45474957845226124aac3d11505254e1178a769297038c53945258306045a290c5250a41251e4a38a4f072232f24a3c385071629823e5cbf713d2048c5b94757824604a40958ad884ab26ac08e89c684a7094c12a82511531094e5498253170d1cf639e87570f9603d43e4475781e203cc407473d8eae1cf407b87528ceb129c33a49399c362d2a1e4c93916b60f24544493987960f1454347f5891a25c2113c2271856312c1128a3e844f1fd4116822713f51fd6604823314151f5e3a687f501ea1f5a371ce750dc626f41148b2281d303a40a646e38dc608ac4d448e19272252c47089471272252c47089f8929724e41188233044e28224a3c22b13e923c617f80fe894310ac26a42f580da01ac03482f105ea17042ca84a0821f043c47847318956170a009c55900251b8e11682351631150e12a82531615092e2b58ce48027004c052801f06f9056e2c785930a61028e17b870e8027004c2a140a18dc62bb204bcaaf179e056c57c401380261cc416a40138026028405280970146235c398853d0146025c12547318e621c3a470c22d046a08cc603424b8576092a398c3070e711c160ad8ab08a87150c71d87050e1e0c1c4a947059c82150a37dcaab11c1150e39887050e1e1bec18385428df7019c03585691295150e005801d0a7a080c4a385430df5251e033806b0e77251c39d898d04a2264239dc25304aa27e2382c73b0e62028c00e853d0b3a255427a870492ab34ac05280a30aed252e17c82768e7301ac034894e8e63252c398873892a7))))) (q (q (q (ReplayFast.packedGroup 6 0x91c15d82b50522093c0bc8a7b0bf60774359405380a22a1409a80c71512029454380ab14f601ac6c58d8714f204340298a71130a03b422e828d013103b60c3819301d902ae5428135130a2a240528a87028a056c53c8287015611742928a7082b7014406380550526235a0a2c0a5150e2a1454481450297357c53c4145826a26146be86430c3a0774143845d1b2e2a440bc81a1052a35aa052ca8900a2001c063806d1b0e29e405282bb052a2a04166896c821b031c73d8d8a814b0144063806d1b0e29e454280a515220a5c059805314e202ae53f8323131902961fe89850722030c09a804b000e031c147822514ee29fc197832314ea2a040c480d714f606a44be864506ee000c4c3805c80a32a1405881450576360c1fc8135020e26140a58a7912d629d405f80a5151201445488421083604345468a870c8a0194244809992de2a02028c985051e089453b8a7f04ba0c8c53d817900a2117404c40a5930a25ac53a80bf07f202c405580a50096001c063801f1b32103c0e98a91151a2a1c0c580650bee19144c0837a821b261400f841b021a2a220a5cd830b8216f44538d5104f1051605882b707f202c44c2804b049e051415d825f04ce29ec53b806303b629fc677832314ea2a0405f8189051217ec0888428828b02c415d8143929236fc53f40ed81da2a0209ac4530a3205c2083c985045a08cc4c88a7881db0c9c53a40eb94fa29dc06bc29103cd02a615b824f034102664cb8a86811f05c420e8a7d0706009435e8966809329ec0c4897c803f023c4c2801f14fa2a3c4c5809d0091023e00f8a7d151e1054063813b054214a472b401f882a252406a82970876005453f80d519ee370200ac43b095210fa009c0d5032d002e4c2800b011e29f402b8a8508062a1c02a8a7914fe02a404c83f91292089453b82b705ca099c3948ceb07a610f2005c00b018e005414b8d988017001c00e800b003e01b40098a87151e100c54285271cbd023e02a898a802b261453e822914f2261400a801b8d32254a00ac2a11315001e01180eb150a023c539800707f21024201814b1519001e06b8a8d003604d4003808f14e603ac542809114e200540a18a7d1b3a2a24076840d14e903b600d814314fa0244538810701da29e20a1c1070277255c53c401b820e29e4048813b14e1001e06b8a8d000e030c0608135151229f40588366800f03ac542809114e2115c545810714f2035c546808f14e6005400d8007030e064c53a8a8109be26140a1822914fa38941938e5a8287137c04e80b119f20c240a281d0800f050c0488a71020e29e453f815b1502023c539804d000e17d430e821112ae29f419182bd14f608fc12782b482b7024453881071295050e06b8a8d011e29cc0118065150e10640a1414b950e050e24b83c0820f0864083829314fa03040488a71053e2a040c9898e826b005400d80c7016a030c05984131511035e06b8a7905d629f4060809114e20654010821d131e34e206bc09114e20b34540895714fa035c2578a7f06461b6416e40ed859a2a0453f83231ac5035e4ab8a7d012229c40478a73018e0a5c07680d7059a29d4540832701a20c440a181ca81db023c53980230042018c0328a7b01da2a1a06bc95714fa0a5c0ec809114e206540758a8508b2001c06b8d3d023e2612076c41b049a052c1e0408f82b604d454880ed14f20244538806101d62a1400380150036031c14b81d9011e02cc06880d5130a29d4544811f07fa16ac54682cd0b922a02047c13515220244538818d00c203ac542804d000e0fe420d8421082a17f45438a8d1512192419f8459011e0dd20adc0eb150a02445388135152229f40768a79059a2a042e48a8d08b203040c6800700c201340ad85fd0ce612ca0adc09114e203b453c82cd150204d454880eb150a10242e48a8c826b03b453c809114e204d409dc985059a10e4540413581d62a140768a790a3a024453880d7002a006c0638135016a030c0598a890826103c5468405150d04d60488a7101d62a14205818d000e018402685f50c16035c09d410d9afa2a1a076c0ed020f008410e40ed81da2a3c29480eb150a2a44205809114e20634030804d000e035c1758a7d018217d4305813a81db024407581350a7a03b4150821881db1cd40ad85310b2203b2075c09114e2041c53c8a7f059a2a044c283450046003400a801b018e252421c895714fa0c8c18885a10bbe08b41128a8f14ee148c2cb80eb056a0be40864439852a2ba2083c345004214bc2968d59020d0d9e0488a71002a006c0638db301aa2a046c3894a868b008c1bf42eb85260862123cdc914fd07ae116898483b3005400d80c7016a030c0598415151102460638116800f09f40108d39000d023e1c88984800f008c0068015003629e41468281050e2a0453e8a7b130a001c2ef82eb05c204341128a76800f29e41408a7d018e006c13e8007051a2a0400a80b3050e29ec0108d1705620c42003ca79051e2a4420d8a87083e2a1419f8421151a0a1c53d828114fa0a345408091011e09f406b8021048e093412e82eb14ee29cc0ec84390c1a001c016898483a70a3c54880c7082a25ea0ddc4010816101c5448a85150e01b434841ab818625240028a83068a01741c883a9150a2a3c296837e8353013c53d80630bca17cc0bcc1791501065e14b8d4c82cf) (ReplayFast.packedGroup 6 0x10bc37f88570fb203fc07982ad165d04be025888b10da21dc36c856f09ae0c143b6885d100e166438387090846109c2778863035a00fc18c86ff10ae1f640798d250cd618ec15588190ad637c4428403f8b32027c088865b11120dcc2a3803f110a0d6c0cb836b0a0100fe0ce85670d1e0fb41f9803f0395012e43b804b084613bc3b685590fe604bc350856f0c62074c2e8412f829621b422f87f30d521aac2f086090afe076c0d681c70fb20424079812e809721dc0a5845f0eda16a4350866d0212012c09b886c8097052c0ec856f0eda042422f85a90d4218c435485e106da06ac2be83050b8a14f42a6804b059e22141078e6a83b70ab442b41d98296117c2e88e531112185c35086310eda074e43b830505a1052e0d084eb0846052c42b876d10ee06ac0e8c30710a106ae26b85d1017e222c2b7804b0fed052e0d084eb0846052c0d084eb09da23ec3838709037606ac36c888a83571c2438381a111f613b427581bb1ca606ac02585e88377105400b41ab83421bcc27641a988e6096a0a5c4d70ba202fc445856f0096052a0d0c4a310f9065e2a0851e8327152c10a8c5880af015c663419181ee11420c7c18f08de11ea0c7c18f08e611fc463418f8f0e11943c4418d89c6109446487a108e223ca037c06f04a62a5a0c4c21502120b4a054c109015105ee35c8392821b04342e741679a621af20adc1b30d3905160a2816702b505e617b893a82cf11e43aa415b828a20aa0a5c5e30af9051623a84691065050e0fe8e38827703d441b413588d616a2096c0f101ea1f7a08fc5290cb104462d084bb0ae6172a086c33306620fac2e64107949a0f1c52540ed9c7e2ed2037c06f04a62e1412b8b9a81d70d2c1be40c7813a36ea061c021004a18fc378836881831f5c06080f301ee1daa060c7a501e221aa046c0cb011902fe2d085ce815709d42e7403b82fa00ec0bd40a981e204bc39382c6814b12e433a409983f63bc2049c0930132279c1128be6813308bc11189e481272f844f1822917bd0246215857c811f0d74280406d80da1fc4078886680db03cc07a87d280ab01b402a82a10d8d018603684191c4501763a0805d15c204a44e5405d824604744d74057928e0e7452b405385fe0bdc0a640518ad610ea025c5451111012606a8cf0805b233c3e5401f8ad2145200dc56b00e1005e1518e2680170bfc19a400783461c5a002c02f0ad6343425283f6800700ac59d4001800626140008a7905020a34143822514fa2a0453d8a7714fe0c8c4bf40018006024c0008a810506007c53e40018006024c0004003800e29f44c2822914f2001c53e8003130a00144a940078006002c5428007013e027406380d503762a2454883fb002e2a1c53c834903d6369c547401780162a141ff8401151a2a44297808e80170ff4205840915122a440058a8c800b077c003809d130a086c0028a7d046a2a3c718852909f62a12002c007013a031c06a81bb15122a441fe852f1509000e00d800314f200060488a71000e02d404e89851a72087c69b8a77045e08cc53e8a8f01aa03442968a8914ea2a1400b80008007006c0488a71000e02d404f8985009608a453e8a7f01aa03441918a8914ea047c0c380510be617dc2f28645000a01245418003042a1a34016405180c601844b04049800e02d404f8985000a01745418391005b35d4542401b812229c4540894b003629f4540801f930a354453b802d000e05c40488a7101a229d408f80d51512064c05a804b046635644538a8f03d229ec295897d0bce06aa00dc985045e08a400d8a7703be29e200dc007013a26141148378802b103c1a34007802a04ec00a801b05422a440c7801b05422a4400a895f000e36445424007930a001c00a816b12a5001e00d82a115220a6453d8063053e2a0413e80b1002a085c00f8a87068e2a0c19d8006803f2a4453d8063067e001e28c840b018226140258007018e08bc53b8e0b15060e2c1bb8645022617dc0c98a708037005400d8984802b29f40838a8f0092005453c852d02e1005600a8a8914fa012402b80c700a2007c20083fb15222a1c14b806d0165007e0288a7f14fa012402b80c7003e2a4414b8d97016604b41918738803f29f409a801f14f60a1c00a8a8901862614025805300c617f431a857080a729fc53e8db502f1014600f8a7b03ba0a1c4c280151512030c53e8049009602c41fc841d083e2a34548819100c617ec08880a8803f261411280ea802b29f40638107151e0124208805114f2007c00a8431106a0ad44c2822514ee098c53f85af05ad0146149852d1cad007e08380490822007c54880c700ae362c53d828b002a10c41e1813502860f541f08a871506101c19e83b30ce2194a024c135020e2a140288053003e2a44024843b002a02641e1840b130a050c1ea83e1150e2a0c1c583b30c9e0dda04cc33f0676255454340658ad6341a024c14b00a60144542898500ca2a1c1a38a8307162a14083805100a60194543834715060cec00f8a91081604d44c2804b06ee1914123809905762a0453a8291017e012204cc053130a031c4a48225056a059c53b4065950a041c029801f1522102c0288135130a0cfc03280bf14ea02641bb86430c3a0aec15a8291049e29ec0ee81a0813326141ca843f09d22a2a032c065020e014c00f8a91051e2a1420589850096)) (q (ReplayFast.packedGroup 6 0x11fe14e853488f70d6c1ac8792808f020c02342fb82362f32120c1c709561ccc07088bc8103129c74182fb035a020426884af0481103604d840c8513168414444758fc60cd2239c413082a172a237c8df12561c145e844699216249c3608804885f0704217445d8022021a22cc4b70506173a160c1a50581114e06786ba88a3166c2b38cd6889f0fac0a084b70155111e07f8000879f02b41e7443f8602012a21ece5d1b5a172a0c0c3610a1d010601e804103010d0627a8e6b068209a221cc4ab1a310c7618e85c28863128c217c4b909dd109604e80888843224423588948833128c2e1408b801a022a206c1bd05fe129c0a0840b8076022c45e428989460a221dcc4b50936079c10583b90d35102621082b8880f15d42b980b2880b10ac461440385b632820d8c1c7001505d62588174815306c423680a887ff02746e543fd8ba2067418843fb813e02bc0e54261860e09ac130826302c2253a1e5c1c3037a0c9439187e901650f1620a802e84eb0c9c13a4107820e29741e283cb13310fde387837a87e712f42bb85d087d71b940a984bd0b9d0c16182817e87c7173c24285cc87c30b6c19c43cd82a622f21bbc4bb097a0c241bb43c7858a0b1c0f980ef0d021c4413d433f86020cfa1e1c2c301d50efe1e181bf0166033c6ec438f81e61baa1aec30706861b742e642c1871e053c16083be825f04dc09784bd06b90c3e25b830e825f12ac097415782122ee2004c00902ad0b3e00482ce8533002414c428b80120a2a13ac00904e906ee00481ba821b0024086406180120182061c00901850f0e00486fe878300246a040138012004a00bc009002d0ae600482b8876700246fb43b180122422121c0090485081e0048206875b002446b43938012209a1bdc0090ec50c66004831886f3002441f4259801209621bbc009089d0dd600485de86db0024217436b801237a20dfc009037d0da60048de486cf00246bb435d80123662059c0090165009e004802681e703dc0798760857f0d743c2412f80120afa00cc12f003108f625b8847047a127a1a9cdf3066d0d466e6849e86930024105801305d50d1e24784ea868b00242d0811112110a6e2b58692849b093414e829b0b990cfe2b5808504f1076e004810d06160b3c41381da867b033c21d433b8036233446984410f1d0bee17d8e028513002425b86cf05120cda04ac45901290cde25b85ca861f0d0c2c684a309b909b625b84ec848300241368e0104820a2a182c71f03010be62b08e9e85db03546c340e781ce044a083c10713290bae17f8d4885d309240b4809085cb0b6c19b42e1963225344d6412b81e62b72064c72b166100a601489c48127024c462812b0242032432042dd844a2e3a037c73b0dd2048c037427b860202142b5827a85a3070c26442cf8ec6043215dc29b03f90aae23b880e80e7138403982e104f5031606284ad0b7e0fda050c8431281025e04b80a082af01a42734097812e05740ab8aa4853f128c22340fb8aa203ea14cc59705171114221802681db38fc0768a9f07962f1a144c5cf09da06ec275428788360eea141c1a305d203a2140c09b015e10fa027c2f705d90136026804f173109f62a1800084eb17341f585ce82ef05dc0c084a70dc9099e06a843e84c70c1c005425b88c6344c32583ac84a706940a842478a9e180210bc42b0b0502f605e8216847f26c40918ae2843304844d0406d80da1e7c07b8766842f0f1c1fd8650842308443ed80f301e221ba108c7a90ea203dc3b7420f8b8216fc1a8851483fb163c2c48595069d06ee06981ba83d70edc32a41d1804207420f4c2ff0b8d073e2c881ce803313fc00c41e78946250a0f2c0671b11077e2548e5883bb033c1f141d38b3e14ea0e8c00d03c9073e22186248233047408c41b9831e0d4a03ac2f700e9052626081488367032c0dc41ab863e170a02bc057128e0e541c683871499015e02b81ab07420e6452a41ab996e0e9c524405780ae32e20d0cea5192100fe14f821e803706ac44581a1007e220c43684770ba621442d286ab0cf621f4077801b0942218c351866308920d5426a842303a61f64079876c8037006c42b803f110606b40d98e830fb106ae01f88830356218c215885d03a206ac431886d06ae00fc441801b10ae21f442883cd08920ec433186770e2a135425781b305c61f620d5c03f0b3206ac428816582ca01c20d5c1d1035600fc00d81cf0eda215c44187d9036621b407f80f3160505962b58164835700fc245401b90ee00fc44181ab111616642ce81d110fa21441a184af0eda077468d88630cde129433c8e551a5e006c3ec41dd8eda00fc441842b03a2133c33c866f1a3621da0e8c877007e220c236876c835700fc441887708d606ac0ee86a10cda07442578d1b0ed907460e885d083bb21dc01f888308d615bc42e8557085a185472186a883b7070c19c41d98b3e17c47358cdf1d95074e1cb80708357185442e41a18ab6217201fc03f096e21f20cbce190b4d052e2558d26826f12ac3fc412f8ad637c2025c59b0b6d00fe0d087070e12012c44584d7100e1b6442e886d0ade21dc097803f0cfa218c12c830f10a100fe097814b0096222c43b86d90ade21b442e84d708be13bc09b8111007e222443185470d2e0d5c333864d19a104de277812f0096222c436876d100e135c38387090632) (q (ReplayFast.packedGroup 6 0x15b41e68585066e08ee16d802b0fe9085e36185ca8123085c155809102f3154c00d4091803e0bf4234888110c210ac36485390d521aac15285e10cf6213c048830702f215bc19a887308d608ea155c2ab0aa621441f982168557007c10b82ab08320fce2d18465054a0fcc2b7819687e70c1c39c860f0ba20fcc25d83928557213c1878878842f085c22a85530a36134c18382f7102a2034364842b0d521aac29c85e10cf60a940488179066a15bc155823a88ab120422a82170a372024269c1f719b912062a9821688ab168c2404217803e134c10b86c90a561a8c3138454842f205c43088810552085a269c01f0b46228c240c2f7060e0c3c03a84651ae6053c010800d004614dc121446585b605e220cc7dd112e22742328418814b1afc25583b9014911de07b8ef088bb003c2714455906e205c38987cc88930bfc16d83308817115422e43cd85fe39da174c5cb1ba2393a142c28509e5090607f8d5b12a106b602c84d113fd022e04581ac83e3071c25582ff081506b60e384ab04820f3200fc1ad010207c42b4859b087212040f88569035a020423b85590b36169435486ab0bc219ec21c8449003e162c48f82e911d5112623b890106aa15642d286a30cc6112223bc1f10ad206b42cd84a71a0e02020f8c01b0daa20840d680710102168c0f8441981ee174a0d6c081035a1064480830f1131106600d85590b4e1a8c3138713010206b42cd85ed0f9e0bf42b484190ffd06b62ac85a70d5619ec35485e1010211dc28d8899120e0c1c29c857d05ee0a942b783350ba206b42694477803615642d386a30c4e1c4c3f6801b0ab2169c35186270e261a84318884b0d5619ec35485e10cc60204189847706aa200c377852e88ef15642d386a30c4e17b438986ab0cf61aa42f0855910061f3c23b801f0b160ba2297c4771d6a062a10bc5a70d52178410b452b8b4e1a8c31385ec8a4b128c24e45238a6634c2209c41508261742268c0591dbe283a1b0c2ad09a104f61b0813c8a3b198c28e451f82e2002a28ec6770d2a0ba228dc9070856239228bc3090fd11346154882882b70ab40ad423b835a0c9411d84d0811f169c351889f0d06224c047888e89f70c2c0a643f3815a02bc18583f282570854084812a89df201c2bb43b386ae1e62107c5bf041e145403483b2849323e447780008437086c3668248841b17e410685cc89cf0454015860489c31b940a981a50ba11216260867488df13ec237447f84fa2c22210c48d09090f26210846508ee226a083c4e108fd029605280b281db0f24083811b01d912f6058821a874b0e944ce42bf8f0e0afc3c641318c0e04c21c8ccb3148e0e44657439b8736291a1a7c34f04e11176482835711d911561ac835b11c5099e6c28266875713bc25e43a589ce2b521cfc4f309da0354209843a85f72d8417d8a68812f025c4c4439d97ca0894751439b99660e74654439987320e6c1d5839f074a29321c4c38908aa24fc22e450f87422622280c2150e99056637d8989071623e4000850102b22bc21e4c3c912722d22280caff07162c021d4c9a7044626a21ccc39b07520e841cc8a648753294c1d38cc082ef05dc19a43a3979238444eb439b87520e8c1cd839d14d10e8e53083a3199d107e20f85ca88eb0dec23a446f8f0a10ac3c54097812e089423744e7874e0e44569442f885e139a27dc42d084e1e5a27bc1a106750e1e5078387141913be2778a110742313a277c3a707322832273cc931dfe28ea1d4ccc5197a0ea452744e39ab234ec19a44dd980a3acc5018229183d13565018c35072230c2064c4d50452032226acb1f02362e5a267c36500ad132e2868056899333b435844bd942631441ce8c5a897312e4508838d141d12e61ca83a718a912862508a12896b284c62b839118b512ce6358c690716288a258cdd504521286628838b18ad073604e80ad0399122612e862288231044133445d88aa3b8a142c41309d906860d08285191628e2217c42f14720e3451a442f872a3bda1e3c43700ad0e3e6d58e210db10e166a588ad0b9d0aee02d8130847b128c11e4285983a0e14519424786b6191c29f4169848e05a4396426d80460532124c2a10b9906de251826c831710ac04884a10492160c4328285031606da13cc06b00ce09e214ec58f053a0aec2e6430188ba00ba163c4b71ca504f62b38ec70a2d02060c785590b4a1a8c313838f010212c43af4081871e02043a785590b4a1a8c31387a70e26006a040c77d00360c0436d85590b4a1aac33d86a30c4e0b1c22c813d01de166c2b487310f8602043de438f8ab216943518627071e006c6ad82c6871f0f1c2ac85a50d46189c00d85ed071d0f1e00d8301091215642d286ad0c761aac33d86a30c4e0f1c32f84b30b3615a4398842e896715642d286a30c4e197c22c890a896317b400d44898ab2169435186270036197c457445983f60b12096c5ef025a1e02217c7a711ca1b7c483438f8ebe197c41c436b885a20ba09ec90b0cbe1f12079c0f3071e1f42063c0c706d502de08a811701ca04f201ac0b700690fde251842e85a30c1c1fb4019895a0062061c2fd05a1007600e80c285cf163c22c41eb894a07aa0e8c02303a1060627b818085770b9c15d42078c72081a01ac0350e4107662ae81d88187003c06142438c72090a242c02b194111662ca8459108d) (ReplayFast.packedGroup 6 0x1c9401a8517030e004c69c800f0106031419a80a100fa0dea062c1c3037a0eb2050c2ff020205da041c013006a061c28b82ff095a01dc2b585b9025e0594392858d1ae609d4023c2ed03ca0da407380c4802700d40c3851705fe12b403b856b0b7204bc0b2872506d608142c6820d088616542c88e6303a60a64023806f1ae609d400980e706d101be47083910bd500d617f84ad00ee15ac2dc812f02ca1c941b582050b1a083422285950b22055409582dd074e398c08982990106042c68e84c7007605fc16882cf076209d407785cd12ca23842b785b109ba067c11a80a1006a245c0bd8870806b14f40a282a90e7601bc37e80db006a2ae2085c58d092a12642e583c504ad039e0828499005d01de1b5856b0b72039c04e810b040a01da085c21f0b42187a03bc0e71a3a01f425681970216035401783b7092e050c36c84d70646392c03b84f682870dac0a183230aca089a0a1c0bf03d1042e07382ff038604bc1b5833911c20e442b240e78b7207842568737090a065c097856b06d60bfc1bd80b30fd208cc695859d0ade0a8408582cf0016039c05c817502ce0a4429e81428523059c2d884dc8287117c0cf81430469028605081f7028908d647a87af08f224520bace5d05861c720a1c01b02ea05140a1869508c105d64228175125108ce2568197090a1cdc1bd80b30fd20dac2af88db0892361c16d8117127907a62e8810b089107862668164827f0cfc13d856b0a060e5c0f48ce7052212141e040b986d60bfc2568205010a15ac2818ce703c217641da8485027e0e4c05c827684632c34595822f135d059e4708167046608c4537822f186d08c611a8231140d08ce6418a2f0466308a1dcc3e700a2381a145c33709c105d615481f702e9009e14586a5004d0e9e05784c104ad0e462d8818d09b907fe31f81fe86eb167c2d940f381e61e1c3f380f110b107f61ba81fc871b166c125438b810222921bec50d06c90ae6267833a83b70e441be82b8833f067c26e407f896e15ac25485870b76161424e83370b9e068c15181db04b201fc26c874301a209da000c00108fd0df61d383951959080e25c84b48007124400140418082080a1bbc37711ba21221bbc1fb103504f62d1813d003d0dae17f819b8b36066a1a7c1b1038e0e7a12fc59f04bd09a627a855d0b3e09a434c80b105420df42f842378a920aa410a82370bd908b6156822c869713543c883a7071a27fa1a4c38d136a04744e8422d85522092115c22d0692296c1158a0e869308d434f422d98fa289c1168c3a85f7032c35d42f3906e07d443442ef873237141c4412f896e04ba147cd03123634d41f6422987860df2111c5271c41078e29981e284330f4c2c0419f851e067c10c822309a2115c4e2421993fe115c4e1419f80b208bc1148b82825306740cf84d6824704a41f7812315b9049609287570432046409389c084331d5c10c89a485bb0d2c21e428f851e115c5c382dd13910a5670682951ac9024e04984dc857f137c0b985248573290c1c68a4485632ca450f811b173d0abe0588d80847f18dc11f8129023a2732155c6e3054e0aac08e8129139208ac4e242ab8192284c1158a2a854f0bec08e812913b50a76453817104e10a3e2688c18825700fc32c8d2a81db03b43f288bf118604ac460427d842a042456e426f966e26bc1c58b3484db0354386426b884e0daa12fc55d0b69095e27786d883ff15a427c81ff0a290916252829a833712b46d140e78336039a11dc0bb069d07c60fd81f710250006000827d04ae2c920f6c1f703f61d4a073c0e709fa044a0f3c42705dd07862c4824a800b104400241db89521cdc0f380b283a316341dc4197897e1eb20c5c37d19d21074105406180c2091209fc2ff060e04fc1538343081217320c3c4bf0ae6394a097c6bf038e0bfc10581df068a10cc23a4069825e0abc0344153804a1772097c1c70d7e04dc0d881b704c60dda061c6ab0cf61aa42f086a30c7a37b40c540bb84de1c62045c1f10116054a05cc1e104990246011814e811f00cc040407b88f60afa036c1ed053901a635f812e80cf0554036404d84da1a6a019c559012208ec0cb8307006601a41588e1d009a15cc033404d803e065c0348323009901a60cb80330b8a08ec2ac809105fe168c37a82ab0ae60b6c0ed4067860e0c2c17f837b00d2019c49985d4809b15642d1855f12ed00ce0cb801f0ab200cc183808e8067065c183830b0476007c2ac809105fe168c25381d1022601ec1588e1d0066394c25f837b00d2378a019ce1d0646093c0aa855f007e1c3c0268bf912ea30ac6258ca5175a0e4c1e6828f030e0fe412f826b18c62b340318033017235ea03dc5590122129c0cb8307061208ec17f86f50556168472984bf06f607a4061807b0b7202ec1a742ab832e00fc2d1801f0abe0b6c48941978b4615640488449055615bc15281968557007c2ac85a30122112411d82af0556006c2a98920855717342c685d1094e130425f8737057108ee00f855901220aac11d841905fe168c2248e3b1b0a042c2d083f284770aac00f85590122168c206856d079a0bcc21585c9069208ea215c56d079a0bcc2c282ff0b460fce16d810c86930b6c1a442ab803e156404885a3055615b41f98419860e156404743f385fe11242e68d731b0a1614398870a8557007c2ac80910b46)))) (q (q (ReplayFast.packedGroup 6 0x11609a85590d821cfc362831306d6030c3b8403582f21dfa00ec4f50aba145c0228513006a007469c407b8a9e0d640f3407786b603dc04c40738dce0d641ad807b0fd603c442f406b895610fa034c06b03f901860b5829c80bf001c1f5405581ca0452029c4a5032d01361608252808b15741348181008a34ca025c325007e27945098127024226a406f89c4808f35cc08b40358b3e15741a085128013002442640178aa2026200ac3590aaa07ec45d40099136241c2208778800f001c004848f0511001e004804b096e0b1c36781110aea001c0598015002e168402380bf03760b9c2cc80eb05aa1664725825f0a52148419d844303420d7c2f540178d9e002408882c70aea001c05980150512012c3a18259002e16c4293855d06760d9401a80ff003612cc13782ad025900d600482c7000e1b3c2d085750e86096408884b7047a012c1f88147089d005e725804b05a9005606880d50e85001e00484b7017e012c2518149052a0024144809b025210c425b84a3017e068c24f801511720f542cc821907ae211c222897902920b1c02580071ac20b5472585290bd5001e19d81a3034e04a40038159002e16c4381874e802f073c69b8073002d00260268009096e1d0c01a8256809b002424781b6806b12dc251840f082a0d4a004c6cf096e128c004804d038a057c423849f0b1a00d40308046809b03fc004401784e20c0a004c04d009612dc251800909ae173c2e8858d0936211c0718199002e0154029805d91b6157c49e405389ae0b5a00bc009096e173c2c685d10946126c20d809d0aed0026004804b096e128c0ce8017013a027c05a81c501a6032c6d486af0226095c02584b70946131416c8577066e163424d8847082e0af449b80810216084402f8b39164e2cac5708b3d166e2cfc200827f032a025200bc19d00961b3c25b8053002e0a8c20d831105c6072a029c19d009a002402584b709460cdc2c6849b108e0af402980b1039601fc02e8e4d04e2054c1dd405d896e012c36c807680a712dc19b858d108e012c36780530165002602586cf00120abc1b6400981a212dc25185cf0ba2163414b849b08360022026c04b096e128c026849f093606642c680ab006a0cdc0a383fb0aed013602584b7009a174419b858d108e1b6416c808101c601a4274837900ba0c343bf407f82c2031a034c4b7009a1b64251834680a702c41fd814707f9013620d804d0aed002636784b70012005c37b8846809b012c251809d015a013421f81ca809b106c04e80350b1a211c25b8807054602b409c804d07760c6c011801100d2014c109406980960e2a029cd33041d0136025845102c6072a025c6cf096e128c034804b0632135c1a38069096e012c0e384a3061e07041a886cf063217440e480b30b9e1634423817300460eec2c2829700aa135c27483d51d3606e432e404b80d212dc18784a30e8601fc02582170ba20c2c16881df0099012e03f874300d20c3c25b84a30096026c0ef804d0479012e0458069009612dc367834505a20ec426b83350b1a211c05280ad0542014c2b186e111c1029625b80690d9e0d142bb408b8e86012c14b834c80ff1d0c25b807f0362173c2e8829701aa029203fc74300d20b440db86cf06120bfc25b830b077e035417583f1091e04046b085b1001e138c4704069809612dc18784a30162027c05780690e86103c219841501160d42034c187015e027c058804b096e0c3c25181c706a2103c20d806109d617442c682bf064a0c9c01086cd0dc217aa025c4b7061e1b3c25182fd009605d4034817700fe126c05d80af081e106c0a687430ba2008400681b3064e1b5c0b68270820b156449840bb80d21b3c03f817a80d305d425b86cf041605040be839305d601a42ce82da80d312dc03486cf041605d40a0816706120bf4187817d077e0e4c1758105038e0b6c2518599047501a603486cf096e082c0ba814102ce0c2417e830f02fa0efc1c982eb020a071c1f884a30b0e163411480bb091e040417482710b62003c083417d89460744239407f861e128c03f806482f7128c25b830f02ea05dc24d82fd0776008c0a6817301360fdc1a2847482ef163422284fb0b9d05d617e84b70946211c24f82170886336414341678362104c1c94155883a107a0a2ccf5064a135a0a1c55d06e904fe6b48d4b066901360268dcc825f03cc06083730ec9023e0f6808e816f354c33f80b682170844223403b82fa00ec07dc0cf0771022e2e5808b014b163405240e78b361b2a06dc21512b9031625485ae8173154405c40458ad2180c28881d9008a35b205cc2ad062a0612050c0e3115a19fc24e407d83ee204203bc07702f201f2047c75d03ea1da203ec22d00fa0ad416f856518dd020e254808e80fb156403bc2b506c208141bb82d71829011e0df8035896e0cdc15185ce8027004c25683f5017204fc6718197079a0bfc2d7836b006a03ec2b2894512b608bc4b44035895a0fd417f85d904da0adc1bd846680270dac17f84ad0b7215ac097807702ca16342c88595041a081400980351ae6361471d8275008e398c14c803b0e5e0b6c07380d5059d011e2c682750526011a01ac01305fe0f84009856b06d601dc09782050b1a0bfc25681c3037a1c94246802b09ba00d42e684070cb100d61bd8187007d004e03b85b9025e059422282ff095a) (q (ReplayFast.packedGroup 6 0x1e9a01ac005095200840e3813702960bfc2cc82f90b3e0a1435f8439007606943a58258804300142548021005f35a445684ec804333d400280130ace12a40058143051e16646df812b033d004e2cc82050dc2159c21c8cf51b4a0454009850d0952159c3688143051e05ac2cc84511d360cac45984f3024a012c3c780350175004e67a85670952050c147816b0b32018c21c8dbf004d001600280210026002c0c6802f007a010c0238b15018203cc1b98215186202d4606404783ea1cf4598822f1375010e0a180430072023c054884280872c5460f82a90e7900f60098021000a00bc67a818d065e00f4021855d1ae6045c092808f12b1010e009800519ea0634010802f02e2011c014878f1b0a099c1c0834b040607d4112873d137500f667a832f0b66167c01e8047024900f63c78267014d00be67a85991a66081437081430ace04541bf802f065e36fc092878f007a0bbc1ef80a6807b099c265402f99ea34cc102814306fe05ac0c686e1022a166402180270d6a12c403b89bb13ae295c195803c800b001474f402784561b8c155812e800b004c2b58027048a0bf40108cf50b3216b4017814304021434284816b00f20cbc191826504ba001403d878f024a19fc02a859680f7143426580bb0502086408b820702a200d203cc599027e0e3c03bc18d0086015c25882811376275c52b84c9007b0464097402f804e09142cc8cf50b5a078c2b582fd02a60d7c104803d005e0cec02b828109860d74191824d04ed010e3c780f3019226ea013c2fd0ad609e414d8245049e00840098cf50b32009c456859d1a123a7c26d8125008601dc19184c31a5606343c78cf10446060c0ed89370696015c10181f907d20f64112828d074a297c05e8a6080ef002c19a819f02aa0dea021c52309c5009e2ce8cf50b66135c36c8323023e356c04a4021802633d42cc82ff095a05941b580210d020914042832f060a05b413d40218b3205943be836b0016004c256859902ca0bfc05b8021004e081407a890708da04245c6402783ea07ec09d808e8043081403b818d1629004e07f86850b3223c425681650b5e1c9445080130c42010c1ed8021004d004e00980fe80ef07d440f406381fe358412586e0805f340c674802e80bf04241ce89d680a302a42208906804b0bfc25580b7038e0492005c0250b3e16cc29e833b003601440fd800b00b60b1431586870a0a0d6c3ce400b804a167c2d9805100f2006c19d853d0016018c3a387ef01ea017a031c33b00c601dc3ce406381e224d2028c079003600942cf85b30676157400587af0ff6016c078859f0b6615743d7833b137611f447a4029824a0cbc014404f812a088410e821f00c209cc00784248097033c01e86bb010e0f94349403f869603ca01bc50b0ac100d6092878f0a020924287810e804b0cec01a82150256009469a80c6804b002c0128035042a04ac19d803701fe26a41ca8b1a806f03fc58f4025804a002c3b24025867600d42a5800b00b600fc10a80ef067633d42cc804b00f608841d7821d02d6087c0b880b5009e008401281d7013a02c408a8125054e08fc49b832b039a16b4418829f0b5e014452b89d701320ac4501836f01b2018c12880370bb610a2028c0ef0676047412a8ea70692270c12889d500a2207203dca13024e04744f28d69138901e600580fe80bf26ec23e87ee807f0cec02d8035001603fc10a812b135100d619d800b0f62016c43a87b10ffa03c419d80ff11ee11f44dd40298052137200bc42d0809002e74f833b0016005c01a856b0ace08143d9805b1232120c501803f00fa21ca01fc1fb015500d617f84ad0b5d005e17f800b018a002c0e3814b095a0a1409b86bf05fe159c01d8561034a145c12c400b99ea16b417f80170956071c0a582850b5e0e7c01d807900160384183805e802f00d401f855d086e0cec2cc8017079a06341b287ab00b6024c2058a4e802f33d417f8437067616f405b801700361e5436987af03f601ec152877d0796098a00bc05b0126006c48a88e706b2109c53089d5023a005a049c483085a298201fc43706761ec4474891700b6109c06940358b32146419d803f1d3e15841c68569012610e402d81ff043a00d2053c0fd1a6a0e62049c03f0a3216641c68569087206340ff821d042a284a01fc01b0a320bfc06580a70b1a19fc2d985610336035425581c70b5e0e7c01f850b0125035605382ff0a3216342d9856103360cec00d80cb00b610dc06a883b04d6034a06ac54b03ea085411c85ec814f33d400d80cb014e08dc19d854b0a321664419821508fa03d45b08b1f0b5a20c2053c33b19ea006c065805b0a96146417f80ef014e085402582c903f620f40cd80d509560d3a06ac33b105a109c41d843701a7120c53040a783ea0b2c3158619014d00fe01f851e80f30bfc255814b0b5e1ccc21d807901f500d621b82150f1e146401a40cb846e1d62063c91b0755030e0b68d60817f118c22540bb89420e1c1d08395189902d61bf8381004a12f2059c03f02e20cc2056c10915d502ae0fa883c814b168c015c0070055022e27280e680530254091808b023a00a204ccba5023628aa04ac2e115ce0ea2045c1231d4d01fe29385ff0db101161ad844c806b0eac69a820280130024003877680131dfc1e48009006a1dec3ba801b0ee6123402282df12e5) (ReplayFast.packedGroup 6 0x43c37487c90e7a1c02007c01f06d6001c2d1802d092212942cd85671caa0284032806d00a635d401580250b9e13040748de107ba0f4416d8031065a003a018c0ff0dd21cf4118402d8b36007c25285670b4600ac28a858b09f213d401680310b9e22b46a2801f0ace14542c584f509f2086c3324031863a06ac36685ea805b001c2464021898a1f7c429878100a222a200ec201086a007a00cc019002a248200cc0170b3a1c6c30d82d50aba04ac00c80db0f750066095802106760e3c22f859d070a006401640178036000419d8015002e1ee43d5801d0f760e3c2ad83730f7604ac10a8032802f005401888fd01ea0054487800108be0cec02d8109002d00c6000801d006100ce4ae85b118b100c619d838f08be16741c2812b00320084488855b00b616c410a8a148033042400c80f50c52181c15d401991fe08541b98b92802f18a40984015802a02e400d401589fe005400c801703e20cec2a7835b0a0a1a2c317801b0676000422f81f1008a17b43ad4019802a13fc10281f10676153c2cc88ab10aa0ad4014835b182e00c41b280191119005600d84ff067600540fd803306760d6c2a781fb0a0a1a24334800108be064417e859d02d2113472887b70e921df407784ab0b5e098439940338f0611f4022403188ee1f82017c30700d60bdc0d881c7095612244978040805b036c43d402985520ab441140238b3a0b6c0114025894a368a011c025000a001c2d080b312ba16742c280290b86159c01180330ab2142c21040298b3a16840148215020900a6252859d0b4208544988033004f07cc443801a804b168405983330b3a157c46d8d69127900162d080b3066616746b4805d0b4202cc2ce8023004a114419885a1066607046b481c701a202cc01980d7000a009c045818f0cc9009e06885a1056e36146998297077a0e0c2e8818f19f6137c35b40258b4202cc2d0859d004615642ce85a10ac61082011c0db1261008606d8910802f219c00ac8fd08b207bc315400d86860d7417b80f8800b05440a7800d0009004e00387be802307341b3400f805a002e217878e800b090c04882f0800300442cf85b3001614b40028001086e050c15c400b801600440a1800506ca167c2d98001086e054c00a400b801600440028001086e050c1b28cf5031a01bc191800f022a00a4009400f80020044002843702860d942cf85b300460052005ccf50022050c0618d53000a000421b8365031a003c037800b0646004e3c7839b07460b341d5400f8022050c0008005086e0d9400780570675002e67a80110286030c0058d5300020634037832f00bd0046000800500160be40c684370036005c48380110f1e11bc01087c0802306d407a86610c6200440c488d88023004c34287d50021005e67a800b000a000474f853d0b5a006c0c68437002e1e3c23780210f4a1e6c28e8696804308541b98c5b001e331a00bc4370212195c00b821505a618cc31488cc802f005c4658bc901ea354c5ae4015867601fc02b401182860dfc1e3400f816a167c29685b28003001400084ab038e052c142800f067a1cca007ccf5001e1e3c00084ab038e0a1417f814b026e00142cc86850faa062c1c48439073e16b401d833501c21724131828a801f000425581c7050a002c01782ff029600142cc80250d0a10e41cf818b007603846b0810108ba067a000c0050002045c6b488ad013602bc21d84f08003001400580010b3e050c2d983650a7a003c00880f300e611c40ab40118016001400081430b3e16cc29e800f01fe0cec013800a801f0d9407f801b0f1e003c0088463169a11ec1d940118f2600543d1400f80361b9c0fd8247002a1e4a000c005001600046818381016a34d41bf891b013e0044044800f00421e3c10a83aa804303fc08180ec801f03fc060800f00260082000c0ff000a002c00080c1001e0084013c4710159008642d84411195004e02d84711375003e060801b0f1e1e6c3d2835708c61be2000ccf501fe001400580010846003c010878f00260dcc2a583550c7e096c10e821503261d1458d8a0f15820df402c815d065e2faa010ccf5000203fc2cc8125065e0cac6768021006e05ac013402199ea03fc0008125039200140148dcb043d004e002878f042a02ec1ff821e801f33d407f800508a6033c0ee8089001e0874014878f042a02ea000ccf501fe001400580010026015c3c780f3024a0cbc19582fb009e0232009c0ff0c7e377c10e80cd033e0df4013400199ea03fc002800b0002344431f821d00421e3c053837304060df40d68501065e0e7c04b801309e1008667a8005024a00a4197837d05550006018800101fe002c0b58020800333d407f80310016015c01480f3114e05c40308001101611044154021804209f2018c0570f1d0086060821502122e5c5c98b91152a00c45ca4013834a24b2002c01b0b3200142548065000a12a4009814509d9004e002803f008600d40108013001612a401784af19e603fc01c812515b600f4373403f808600d401080050026002c254802f09d612bc07f8039007e2b6a01cc1fb0072023c22d82f2808700d400284a91a06010c27584f3083a17fc0e48d750601010e67a800b006a00840028013095200bc48d8ce90b3e07542d98d9100521e3c04782c50c5a19a401e86e7017e1e8a01ec2c50c561a1c3c7875f06e2))) (q (ReplayFast.packedGroup 4 0x3e31486070265003648f87ff0006003442a802101ee1bb4458400d8ffe0cec216855b02b5002e07880f50fe1000e00b80031249002649280058102000e004800b0006039c0418559004d000e007800b05fa000c2d18307001a0b6c002400d8012002c18382fd00060d0c1f1835d001a0f3c6848e79034a164c178801d00d2035c09e400b80062284004801106d6002a008c00f0012007c01180710012002e00583070b9a0d0c2cd82f700060042011c00b060e17341a180090b360bdc001802f0023013403a400f80062282005c5a10006006c4208237124500260bc89210007000c0bc88a3060e0bd417b85a305b6008c08640038006166c00483cd0ab2168c015850b000e12342d184028013001c2d1848d014a0902001c0070b46156401584911306007c1b58007005a0d8c2cd80250ace1294032800f0b1a028c00182b30642173c249801102dd000e00f84a50b3600942d1802b06d603fc2b38e5503d6001c248800f0b1a111400580a100660c2c18e814d000600240d48bf7175603745ed40098b460022005c0070b461244194832d063e173c27385ff0092002a007c5a3005a141c018800e8067168c17240318b42158a007c01f094a0dac00385a3005a12442cd85671caa009407f802b00ca165c036800f064206ac1418de107ba) (q (ReplayFast.packedGroup 2 0x6c48e890d08821f1a001c007000622d400480151242003400483130e36002c420806b09150036127831300520ad416a89628017002c007800d0032004a007c0030101002e19d80190016001443f400b8016019c00c8003002222dc18b8903035e003a008c4870f6a002e00c87d31002121c00586130fe1) (ReplayFast.packedGroup 0 0x2000c67a800480030b5400280010007000c2454005800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20692 : (runProg 6 (evenMask 217) (s20692,get4 s20692 0) p20692).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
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
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6475 := (m.poolC false [20, 39] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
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
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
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
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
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
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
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
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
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
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h20 h27 h28 h30 h46 h54 h56 h61 h64 h68 h76 h84 h90 h91 h100 h106 h107 h117 h120 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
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
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s20692 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5034 u45 45),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z909,(R Z6801 u68 68),Z909,Z909⟩,⟨(R u7 Z1987 7),Z7469,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3424⟩,⟨⟨Z290,(R Z5397 u90 90),Z290,Z290⟩,⟨(R u7 Z1135 7),Z6892,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2259,Z7727,Z2259,Z2259⟩,Z3775⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R (R Z5764 u45 45) u53 53) u106 106) u117 117),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R u126 Z1546 126),Z7075,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R (R (R Z2581 u49 49) u54 54) u58 58),(R (R Z4276 u90 90) u106 106)⟩,⟨⟨Z704,(R u61 Z6675 61),Z704,Z704⟩,⟨(R (R Z1816 u100 100) u107 107),Z7200,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R Z4828 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5231 u29 29) u53 53) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z969 u91 91),(R Z6827 u68 68),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u71 Z2023 71),Z7520,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3528⟩,⟨⟨(R u71 Z324 71),(R (R (R (R Z5562 u29 29) u45 45) u53 53) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1174 71),Z6912,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2346 u125 125),(R Z7764 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3858⟩,⟨⟨Z553,(R (R (R Z5824 u45 45) u53 53) u117 117),Z553,Z553⟩,⟨Z1635,Z7104,Z1635,Z1635⟩,Z2640,Z4526⟩,⟨⟨(R u71 Z742 71),(R Z6731 u68 68),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1833,Z7240,Z1833,Z1833⟩,(R u127 (R u121 Z3055 121) 127),(R (R Z4861 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5288 u45 45) u53 53) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1054,(R (R Z6847 u28 28) u68 68),Z1054,Z1054⟩,⟨(R (R Z2082 u100 100) u120 120),Z7586,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,Z3642⟩,⟨⟨(R u7 Z340 7),(R (R Z5654 u100 100) u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1280 121),Z6964,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u127 Z2443 127),Z7810,(R u127 Z2443 127),(R u127 Z2443 127)⟩,(R (R Z3986 u76 76) u90 90)⟩,⟨⟨Z629,(R (R u61 Z6003 61) u68 68),Z629,Z629⟩,⟨(R u65 Z1689 65),Z7138,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2669,(R Z4738 u76 76)⟩,⟨⟨Z794,(R Z6749 u68 68),Z794,Z794⟩,⟨(R Z1923 u117 117),Z7274,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u126 Z3209 126),(R Z4884 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5367 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1112,(R Z6874 u68 68),Z1112,Z1112⟩,⟨Z2243,(R Z7645 u28 28),Z2243,Z2243⟩,Z3707⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5698 u53 53) u100 100) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1475,(R Z7043 u28 28),Z1475,Z1475⟩,Z2489,(R Z4058 u90 90)⟩,⟨⟨Z680,(R u61 Z6475 61),Z680,Z680⟩,⟨Z1744,Z7168,Z1744,Z1744⟩,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z4787 u76 76) u90 90) u100 100)⟩,⟨⟨(R u65 Z843 65),(R Z6775 u68 68),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1962,Z7400,Z1962,Z1962⟩,Z3335,(R Z4983 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5194 u29 29) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z6807 u68 68),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1995 7),(R Z7491 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3437⟩,⟨⟨Z295,(R (R (R Z5408 u53 53) u90 90) u117 117),Z295,Z295⟩,⟨(R u7 Z1143 7),Z6896,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u107 107),(R Z7741 u28 28),(R (R (R Z2289 u100 100) u106 106) u107 107),(R (R (R Z2289 u100 100) u106 106) u107 107)⟩,Z3782⟩,⟨⟨(R u27 Z503 27),(R Z5772 u106 106),(R u27 Z503 27),(R u27 Z503 27)⟩,⟨(R u127 Z1588 127),Z7083,(R u127 Z1588 127),(R u127 Z1588 127)⟩,Z2590,(R (R (R Z4300 u53 53) u90 90) u117 117)⟩,⟨⟨(R u7 Z713 7),(R Z6715 u68 68),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1821,Z7207,Z1821,Z1821⟩,(R u121 Z2953 121),(R (R (R Z4840 u76 76) u100 100) u107 107)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5245,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z976 20),(R Z6834 u68 68),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2043,(R Z7526 u28 28),Z2043,Z2043⟩,Z3566⟩,⟨⟨(R u71 Z328 71),(R (R Z5608 u106 106) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),Z6924,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u126 Z2388 126),Z7772,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3862⟩,⟨⟨Z561,(R (R Z5843 u53 53) u117 117),Z561,Z561⟩,⟨Z1643,Z7114,Z1643,Z1643⟩,Z2646,(R (R Z4590 u45 45) u107 107)⟩,⟨⟨(R u71 Z749 71),(R Z6735 u68 68),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1837,(R Z7252 u28 28),Z1837,Z1837⟩,(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R Z4866 u76 76) u106 106)⟩⟩,⟨⟨⟨Z88,Z5301,Z88,Z88⟩,⟨(R Z1073 u117 117),(R Z6856 u68 68),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R (R (R Z2157 u41 41) u46 46) u58 58),(R Z7593 u28 28),(R (R (R Z2157 u41 41) u46 46) u58 58),(R (R (R Z2157 u41 41) u46 46) u58 58)⟩,Z3651⟩,⟨⟨(R u7 Z344 7),(R (R Z5665 u100 100) u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),Z6988,(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨Z2461,Z7825,Z2461,Z2461⟩,(R (R Z3996 u29 29) u76 76)⟩,⟨⟨Z641,Z6030,Z641,Z641⟩,⟨(R u65 Z1698 65),Z7146,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u56 (R u20 Z2673 20) 56),(R (R Z4743 u45 45) u76 76)⟩,⟨⟨Z804,(R Z6753 u68 68),Z804,Z804⟩,⟨Z1931,Z7283,Z1931,Z1931⟩,(R u127 Z3257 127),(R Z4921 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5376 u90 90) u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1116,(R Z6879 u68 68),Z1116,Z1116⟩,⟨Z2247,(R Z7689 u28 28),Z2247,Z2247⟩,Z3713⟩,⟨⟨(R u65 Z430 65),(R Z5720 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1485,Z7048,Z1485,Z1485⟩,Z2498,(R Z4084 u106 106)⟩,⟨⟨Z686,Z6526,Z686,Z686⟩,⟨(R (R Z1762 u100 100) u106 106),Z7181,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,(R u126 Z2816 126),(R (R Z4793 u76 76) u90 90)⟩,⟨⟨(R u65 Z851 65),(R (R Z6783 u28 28) u68 68),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1968,Z7415,Z1968,Z1968⟩,Z3355,(R (R (R Z4998 u53 53) u100 100) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5199 u90 90) u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u27 (R u20 Z919 20) 27),(R Z6813 u68 68),(R u27 (R u20 Z919 20) 27),(R u27 (R u20 Z919 20) 27)⟩,⟨(R u71 Z2010 71),Z7506,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3469⟩,⟨⟨(R u7 Z312 7),(R (R (R Z5542 u29 29) u106 106) u107 107),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1158 71),Z6900,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u106 106),(R Z7749 u28 28),(R (R (R Z2294 u76 76) u100 100) u106 106),(R (R (R Z2294 u76 76) u100 100) u106 106)⟩,Z3824⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z5791 u45 45) u107 107),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R Z1600 u91 91),Z7088,(R Z1600 u91 91),(R Z1600 u91 91)⟩,Z2608,(R Z4422 u100 100)⟩,⟨⟨(R u7 Z720 7),(R Z6720 u68 68),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1825,Z7219,Z1825,Z1825⟩,(R u121 Z2961 121),(R (R Z4847 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5264 u53 53) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z983 20),(R (R Z6839 u28 28) u68 68),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z2052,Z7548,Z2052,Z2052⟩,Z3572⟩,⟨⟨(R u71 Z332 71),(R (R Z5617 u45 45) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1222,Z6933,Z1222,Z1222⟩,⟨(R Z2426 u63 63),Z7780,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3868⟩,⟨⟨(R Z570 u28 28),(R (R Z5864 u53 53) u117 117),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R Z1654 u128 128),Z7124,(R Z1654 u128 128),(R Z1654 u128 128)⟩,Z2660,(R Z4614 u107 107)⟩,⟨⟨Z771,(R Z6739 u68 68),Z771,Z771⟩,⟨Z1871,Z7262,Z1871,Z1871⟩,Z3117,(R (R Z4871 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R (R Z5336 u29 29) u53 53) u90 90) u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1077,(R Z6860 u68 68),Z1077,Z1077⟩,⟨(R (R Z2162 u46 46) u58 58),Z7608,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3666⟩,⟨⟨(R u71 Z368 71),(R (R Z5673 u100 100) u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59),Z7017,(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59),(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59)⟩,(R (R Z2477 u46 46) u64 64),(R (R Z4014 u76 76) u107 107)⟩,⟨⟨Z649,(R u61 Z6155 61),Z649,Z649⟩,⟨(R u65 Z1704 65),Z7152,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u56 (R u20 Z2679 20) 56),(R Z4749 u76 76)⟩,⟨⟨Z808,(R Z6757 u68 68),Z808,Z808⟩,⟨Z1951,Z7294,Z1951,Z1951⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R Z4940 u90 90) u100 100)⟩⟩,⟨⟨⟨Z267,(R (R Z5383 u90 90) u107 107),Z267,Z267⟩,⟨Z1123,Z6884,Z1123,Z1123⟩,⟨Z2251,Z7705,Z2251,Z2251⟩,Z3754⟩,⟨⟨Z452,(R (R Z5748 u53 53) u117 117),Z452,Z452⟩,⟨(R Z1497 u125 125),Z7060,(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R Z2505 u128 128),(R Z4214 u106 106)⟩,⟨⟨Z692,(R Z6554 u28 28),Z692,Z692⟩,⟨Z1770,Z7191,Z1770,Z1770⟩,(R (R Z2851 u53 53) u63 63),(R (R Z4815 u29 29) u76 76)⟩,⟨⟨Z859,(R Z6789 u68 68),Z859,Z859⟩,⟨Z1973,Z7437,Z1973,Z1973⟩,Z3380,(R (R Z5013 u45 45) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5204 u53 53) u90 90) u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z6819 u28 28) u68 68),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u71 Z2018 71),Z7515,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3512⟩,⟨⟨(R u71 Z319 71),(R (R (R (R Z5547 u29 29) u53 53) u106 106) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1167 71),Z6906,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2339,(R Z7755 u28 28),Z2339,Z2339⟩,Z3829⟩,⟨⟨Z547,(R (R (R Z5798 u53 53) u107 107) u117 117),Z547,Z547⟩,⟨(R (R Z1630 u30 30) u64 64),Z7096,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,Z2613,(R Z4486 u100 100)⟩,⟨⟨(R u71 Z733 71),(R Z6725 u68 68),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1829,Z7225,Z1829,Z1829⟩,(R u126 (R u121 Z2992 121) 126),(R Z4853 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5273 u53 53) u106 106) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u20 Z994 20) u28 28),(R (R Z6843 u28 28) u68 68),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R Z2078 u100 100),(R Z7578 u28 28),(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3616⟩,⟨⟨(R u7 Z336 7),(R (R Z5634 u53 53) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1232 u120 120),Z6948,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2431,Z7799,Z2431,Z2431⟩,Z3931⟩,⟨⟨(R Z621 u45 45),(R (R u61 Z5963 61) u68 68),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R Z1658 u128 128),(R Z7132 u28 28),(R Z1658 u128 128),(R Z1658 u128 128)⟩,Z2664,Z4688⟩,⟨⟨Z780,(R Z6743 u68 68),Z780,Z780⟩,⟨Z1908,Z7268,Z1908,Z1908⟩,(R u126 Z3204 126),(R (R Z4877 u45 45) u76 76)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R (R Z5353 u90 90) u100 100) u106 106),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z6866 u68 68),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2207,Z7616,Z2207,Z2207⟩,Z3675⟩,⟨⟨(R u1 Z389 1),(R Z5688 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),Z7038,(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,Z2482,(R Z4030 u76 76)⟩,⟨⟨Z654,(R u61 Z6387 61),Z654,Z654⟩,⟨Z1724,Z7156,Z1724,Z1724⟩,(R u56 (R u20 Z2684 20) 56),(R (R Z4775 u76 76) u107 107)⟩,⟨⟨(R u1 Z814 1),(R Z6761 u68 68),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1955,(R Z7355 u28 28),Z1955,Z1955⟩,Z3321,(R (R (R Z4948 u53 53) u90 90) u117 117)⟩⟩,⟨⟨⟨Z284,(R (R Z5391 u45 45) u90 90),Z284,Z284⟩,⟨Z1127,Z6888,Z1127,Z1127⟩,⟨Z2255,Z7713,Z2255,Z2255⟩,Z3760⟩,⟨⟨Z462,(R (R (R (R Z5757 u53 53) u106 106) u107 107) u117 117),Z462,Z462⟩,⟨(R u126 Z1535 126),Z7068,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u121 Z2542 121),Z4230⟩,⟨⟨Z700,Z6602,Z700,Z700⟩,⟨Z1790,Z7195,Z1790,Z1790⟩,(R u56 Z2885 56),(R (R Z4819 u29 29) u76 76)⟩,⟨⟨(R u20 Z878 20),(R Z6795 u68 68),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1977,(R Z7451 u28 28),Z1977,Z1977⟩,Z3386,(R Z5019 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5038 u53 53) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z6802 u68 68),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),Z7472,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3425⟩,⟨⟨Z291,(R (R (R Z5399 u53 53) u90 90) u117 117),Z291,Z291⟩,⟨(R u7 Z1137 7),Z6893,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2260,Z7732,Z2260,Z2260⟩,Z3776⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z5766 u45 45) u106 106),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R Z1547 u90 90),Z7078,(R Z1547 u90 90),(R Z1547 u90 90)⟩,(R (R (R Z2582 u49 49) u54 54) u58 58),(R (R Z4278 u90 90) u107 107)⟩,⟨⟨Z705,(R u61 Z6695 61),Z705,Z705⟩,⟨(R Z1817 u107 107),Z7202,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R Z4830 u45 45) u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5239 u45 45),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z971 20),(R (R Z6829 u28 28) u68 68),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2030,Z7521,Z2030,Z2030⟩,Z3530⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5573 u29 29) u53 53) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1175 71),Z6915,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u126 Z2377 126),(R Z7765 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3859⟩,⟨⟨Z555,(R (R (R Z5828 u45 45) u53 53) u117 117),Z555,Z555⟩,⟨Z1637,Z7105,Z1637,Z1637⟩,Z2642,(R (R Z4554 u106 106) u107 107)⟩,⟨⟨(R u71 Z745 71),(R Z6732 u68 68),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1834,Z7243,Z1834,Z1834⟩,Z3071,(R (R Z4862 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5292,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1060,(R Z6849 u68 68),Z1060,Z1060⟩,⟨(R u121 Z2126 121),(R Z7589 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3644⟩,⟨⟨(R u7 Z341 7),(R Z5658 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1282 u90 90) u91 91),Z6978,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R Z2449 u107 107),Z7812,(R Z2449 u107 107),(R Z2449 u107 107)⟩,(R (R Z3988 u76 76) u90 90)⟩,⟨⟨Z631,(R Z6014 u68 68),Z631,Z631⟩,⟨(R u65 Z1692 65),Z7141,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u20 Z2670 20),(R (R Z4739 u76 76) u100 100)⟩,⟨⟨Z798,(R Z6750 u68 68),Z798,Z798⟩,⟨Z1924,Z7275,Z1924,Z1924⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R (R Z4885 u53 53) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5369 u53 53) u90 90) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1113,(R Z6875 u68 68),Z1113,Z1113⟩,⟨Z2244,(R Z7650 u28 28),Z2244,Z2244⟩,Z3708⟩,⟨⟨(R u65 Z424 65),(R Z5710 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1476,Z7044,Z1476,Z1476⟩,Z2491,(R Z4060 u90 90)⟩,⟨⟨Z681,(R u61 (R Z6495 u28 28) 61),Z681,Z681⟩,⟨Z1757,Z7170,Z1757,Z1757⟩,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z4789 u76 76) u90 90) u106 106)⟩,⟨⟨(R u65 Z845 65),(R Z6779 u68 68),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1963,Z7404,Z1963,Z1963⟩,Z3337,(R (R Z4987 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5196 u90 90) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z915 u90 90),(R (R Z6808 u28 28) u68 68),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1996 7),Z7494,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3443⟩,⟨⟨Z296,(R (R (R Z5413 u53 53) u90 90) u117 117),Z296,Z296⟩,⟨(R u7 Z1145 7),Z6897,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R (R Z2290 u76 76) u100 100) u106 106) u107 107),(R Z7743 u28 28),(R (R (R (R Z2290 u76 76) u100 100) u106 106) u107 107),(R (R (R (R Z2290 u76 76) u100 100) u106 106) u107 107)⟩,Z3783⟩,⟨⟨Z506,(R (R (R Z5775 u53 53) u106 106) u117 117),Z506,Z506⟩,⟨(R u127 Z1589 127),Z7084,(R u127 Z1589 127),(R u127 Z1589 127)⟩,Z2599,(R (R Z4376 u29 29) u100 100)⟩,⟨⟨(R u7 Z714 7),(R Z6716 u68 68),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1822,Z7210,Z1822,Z1822⟩,(R u121 Z2955 121),(R (R Z4842 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5248 u100 100) u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z977 20),(R Z6835 u68 68),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u56 Z2044 56),(R Z7529 u28 28),(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3568⟩,⟨⟨(R u71 Z329 71),(R (R Z5609 u45 45) u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u56 Z1197 56),Z6925,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u126 Z2390 126),Z7773,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3863⟩,⟨⟨Z564,(R (R Z5848 u53 53) u117 117),Z564,Z564⟩,⟨Z1644,(R Z7118 u28 28),Z1644,Z1644⟩,Z2648,(R Z4594 u107 107)⟩,⟨⟨(R u71 Z751 71),(R Z6736 u68 68),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1838,(R Z7253 u28 28),Z1838,Z1838⟩,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z4868 u45 45) u76 76) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5308 u53 53) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1074 u117 117),(R Z6857 u68 68),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R (R (R Z2159 u41 41) u46 46) u58 58),(R Z7595 u28 28),(R (R (R Z2159 u41 41) u46 46) u58 58),(R (R (R Z2159 u41 41) u46 46) u58 58)⟩,Z3653⟩,⟨⟨(R u71 Z362 71),(R (R Z5667 u100 100) u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z6994 u28 28),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2463,Z7828,Z2463,Z2463⟩,(R (R Z4002 u76 76) u100 100)⟩,⟨⟨Z644,(R u61 Z6083 61),Z644,Z644⟩,⟨(R u65 Z1700 65),Z7147,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u20 Z2676 20),(R Z4745 u76 76)⟩,⟨⟨(R Z805 u76 76),(R (R Z6754 u28 28) u68 68),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1937,Z7285,Z1937,Z1937⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z4927 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5377 u90 90) u106 106),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1118,(R Z6880 u68 68),Z1118,Z1118⟩,⟨Z2248,(R Z7690 u28 28),Z2248,Z2248⟩,Z3715⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5728 u45 45) u53 53) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1487,Z7049,Z1487,Z1487⟩,(R Z2501 u128 128),(R Z4086 u107 107)⟩,⟨⟨Z689,(R Z6538 u28 28),Z689,Z689⟩,⟨(R (R Z1764 u100 100) u106 106),Z7183,(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,(R u126 Z2818 126),(R (R Z4794 u76 76) u90 90)⟩,⟨⟨(R u65 Z853 65),(R Z6785 u68 68),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1969,Z7416,Z1969,Z1969⟩,Z3372,(R Z5002 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5200 u45 45) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u27 (R u20 Z922 20) 27),(R Z6814 u68 68),(R u27 (R u20 Z922 20) 27),(R u27 (R u20 Z922 20) 27)⟩,⟨(R u71 Z2012 71),Z7508,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3470⟩,⟨⟨(R u7 Z316 7),(R (R (R Z5543 u29 29) u45 45) u106 106),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1161 71),Z6903,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2332,(R Z7750 u28 28),Z2332,Z2332⟩,Z3825⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z5794 u45 45) u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1606,Z7090,Z1606,Z1606⟩,Z2610,(R Z4430 u106 106)⟩,⟨⟨(R u7 Z722 7),(R (R Z6721 u28 28) u68 68),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1826,Z7220,Z1826,Z1826⟩,(R u121 Z2962 121),(R (R Z4849 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5268 u106 106) u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z986 20),(R (R Z6840 u28 28) u68 68),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2058,Z7550,Z2058,Z2058⟩,Z3574⟩,⟨⟨(R u71 Z333 71),(R (R (R Z5621 u53 53) u107 107) u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1229 u84 84),Z6938,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2427 u45 45) u63 63),Z7787,(R (R Z2427 u45 45) u63 63),(R (R Z2427 u45 45) u63 63)⟩,Z3875⟩,⟨⟨(R Z572 u28 28),(R Z5958 u68 68),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R Z1655 u128 128),Z7126,(R Z1655 u128 128),(R Z1655 u128 128)⟩,Z2661,Z4650⟩,⟨⟨Z774,(R Z6740 u68 68),Z774,Z774⟩,⟨(R Z1893 u45 45),Z7265,(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R Z3118 u128 128),(R (R (R (R Z4872 u53 53) u76 76) u107 107) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5342 u90 90) u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1079,(R Z6861 u68 68),Z1079,Z1079⟩,⟨Z2194,Z7609,Z2194,Z2194⟩,Z3668⟩,⟨⟨(R u71 Z369 71),(R (R (R (R Z5676 u53 53) u100 100) u107 107) u117 117),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59),Z7018,(R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59),(R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59)⟩,(R (R Z2478 u46 46) u64 64),(R (R Z4016 u76 76) u107 107)⟩,⟨⟨Z651,Z6202,Z651,Z651⟩,⟨Z1706,Z7153,Z1706,Z1706⟩,(R u20 Z2681 20),(R (R Z4768 u76 76) u90 90)⟩,⟨⟨(R Z809 u76 76),(R Z6758 u68 68),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1952,Z7299,Z1952,Z1952⟩,(R u127 (R Z3263 u125 125) 127),(R (R Z4944 u45 45) u90 90)⟩⟩,⟨⟨⟨Z268,(R (R Z5384 u90 90) u107 107),Z268,Z268⟩,⟨Z1124,Z6885,Z1124,Z1124⟩,⟨Z2252,Z7707,Z2252,Z2252⟩,Z3756⟩,⟨⟨Z453,(R (R Z5754 u106 106) u107 107),Z453,Z453⟩,⟨(R Z1498 u125 125),Z7061,(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R Z2506 u128 128),(R Z4218 u107 107)⟩,⟨⟨Z693,(R u61 (R Z6555 u28 28) 61),Z693,Z693⟩,⟨Z1773,(R Z7192 u28 28),Z1773,Z1773⟩,(R u127 Z2868 127),(R (R (R Z4816 u29 29) u76 76) u106 106)⟩,⟨⟨Z864,(R Z6791 u68 68),Z864,Z864⟩,⟨Z1974,Z7440,Z1974,Z1974⟩,Z3382,(R Z5015 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5206 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z966 u84 84),(R Z6821 u68 68),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2019 71),Z7516,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3515⟩,⟨⟨(R u71 Z320 71),(R (R Z5552 u29 29) u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1169 71),Z6909,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2342 u125 125),(R Z7757 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3830⟩,⟨⟨Z548,(R Z5800 u107 107),Z548,Z548⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7100,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2623,(R Z4494 u100 100)⟩,⟨⟨(R u71 Z736 71),(R Z6726 u68 68),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1830,Z7227,Z1830,Z1830⟩,(R u126 (R u121 Z2996 121) 126),(R Z4854 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5278 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u20 Z996 20) u28 28),(R (R Z6844 u28 28) u68 68),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R (R Z2079 u100 100) u120 120),Z7581,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,Z3619⟩,⟨⟨(R u7 Z337 7),(R (R Z5639 u53 53) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1233 u84 84) u120 120),Z6952,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u127 Z2435 127),Z7801,(R u127 Z2435 127),(R u127 Z2435 127)⟩,(R Z3939 u107 107)⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R (R Z5990 u28 28) u68 68),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨(R u1 Z1663 1),(R Z7133 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2665,(R (R Z4716 u53 53) u117 117)⟩,⟨⟨Z783,(R Z6744 u68 68),Z783,Z783⟩,⟨(R Z1920 u117 117),Z7269,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u126 Z3206 126),(R (R Z4878 u45 45) u76 76)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z5358 u90 90) u100 100),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z6867 u68 68),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z2212 u41 41) u59 59),Z7623,(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,Z3679⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5689 u53 53) u100 100) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),Z7039,(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,Z2484,(R (R (R Z4036 u53 53) u76 76) u117 117)⟩,⟨⟨Z657,Z6394,Z657,Z657⟩,⟨Z1726,Z7158,Z1726,Z1726⟩,(R u56 (R u20 Z2685 20) 56),(R (R Z4776 u45 45) u76 76)⟩,⟨⟨(R u1 Z817 1),(R Z6762 u68 68),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1956,(R Z7358 u28 28),Z1956,Z1956⟩,Z3325,(R Z4950 u90 90)⟩⟩,⟨⟨⟨Z287,(R (R Z5392 u45 45) u90 90),Z287,Z287⟩,⟨Z1128,Z6889,Z1128,Z1128⟩,⟨Z2256,Z7714,Z2256,Z2256⟩,Z3762⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z5759 u106 106) u107 107),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u126 Z1536 126),Z7069,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u121 Z2548 121),Z4248⟩,⟨⟨Z701,Z6610,Z701,Z701⟩,⟨Z1791,Z7197,Z1791,Z1791⟩,(R u56 Z2888 56),(R (R Z4820 u29 29) u76 76)⟩,⟨⟨(R u20 Z879 20),(R (R Z6796 u28 28) u68 68),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u7 Z1981 7),Z7454,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3388,(R Z5023 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5043 u53 53) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z6804 u68 68),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1992 7),Z7479,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3427⟩,⟨⟨Z293,(R (R (R Z5404 u53 53) u90 90) u117 117),Z293,Z293⟩,⟨(R u7 Z1139 7),Z6894,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2261,(R Z7737 u28 28),Z2261,Z2261⟩,Z3778⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R Z5768 u106 106),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨Z1553,Z7080,Z1553,Z1553⟩,(R (R Z2586 u54 54) u58 58),(R Z4294 u90 90)⟩,⟨⟨(R u7 Z707 7),(R Z6713 u68 68),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1819,Z7203,Z1819,Z1819⟩,(R u121 Z2949 121),(R (R Z4838 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5241,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z973 20),(R Z6831 u68 68),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2041,(R Z7523 u28 28),Z2041,Z2041⟩,Z3531⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5582 u29 29) u53 53) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1182,Z6918,Z1182,Z1182⟩,⟨(R u126 Z2382 126),(R Z7768 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3860⟩,⟨⟨Z557,(R (R (R Z5833 u45 45) u53 53) u117 117),Z557,Z557⟩,⟨Z1638,Z7107,Z1638,Z1638⟩,Z2644,(R (R Z4560 u45 45) u106 106)⟩,⟨⟨(R u71 Z746 71),(R Z6733 u68 68),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1835,Z7244,Z1835,Z1835⟩,(R (R (R Z3092 u58 58) u59 59) u64 64),(R (R Z4863 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5294 u53 53) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1070,(R Z6851 u68 68),Z1070,Z1070⟩,⟨(R u121 Z2128 121),(R Z7590 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3645⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5659 u53 53) u100 100) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),Z6984,(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2454,Z7813,Z2454,Z2454⟩,(R (R Z3993 u29 29) u76 76)⟩,⟨⟨Z632,(R Z6022 u68 68),Z632,Z632⟩,⟨(R u65 Z1694 65),Z7143,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u56 Z2671 56),(R (R Z4741 u76 76) u106 106)⟩,⟨⟨Z799,(R Z6751 u68 68),Z799,Z799⟩,⟨Z1925,Z7276,Z1925,Z1925⟩,(R u127 Z3255 127),(R (R (R Z4890 u53 53) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1114,(R Z6876 u68 68),Z1114,Z1114⟩,⟨Z2245,Z7668,Z2245,Z2245⟩,Z3710⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5713 u53 53) u106 106) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1481,Z7045,Z1481,Z1481⟩,Z2493,(R Z4068 u29 29)⟩,⟨⟨Z683,Z6502,Z683,Z683⟩,⟨(R (R Z1759 u100 100) u106 106),Z7173,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z4790 u76 76) u90 90) u107 107)⟩,⟨⟨(R u65 Z847 65),(R Z6780 u68 68),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1965,Z7407,Z1965,Z1965⟩,Z3351,(R Z4991 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5197 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z6810 u68 68),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1997 7),Z7497,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3445⟩,⟨⟨Z297,(R (R Z5513 u29 29) u45 45),Z297,Z297⟩,⟨(R u7 Z1146 7),Z6898,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R Z7744 u28 28),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,Z3784⟩,⟨⟨(R u27 Z512 27),(R (R (R Z5784 u53 53) u106 106) u117 117),(R u27 Z512 27),(R u27 Z512 27)⟩,⟨(R u127 Z1594 127),(R Z7085 u28 28),(R u127 Z1594 127),(R u127 Z1594 127)⟩,Z2602,(R (R Z4388 u29 29) u107 107)⟩,⟨⟨(R u7 Z716 7),(R Z6717 u68 68),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1823,Z7211,Z1823,Z1823⟩,(R u121 Z2956 121),(R (R Z4843 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5259 u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z980 20),(R Z6837 u68 68),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u56 Z2047 56),Z7532,(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3569⟩,⟨⟨(R u71 Z330 71),(R Z5610 u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u56 (R u20 Z1200 20) 56),Z6928,(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u126 Z2394 126),Z7777,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3864⟩,⟨⟨(R Z567 u28 28),Z5855,(R Z567 u28 28),(R Z567 u28 28)⟩,⟨Z1646,Z7121,Z1646,Z1646⟩,Z2649,(R Z4598 u107 107)⟩,⟨⟨Z758,(R Z6737 u68 68),Z758,Z758⟩,⟨Z1839,(R Z7255 u28 28),Z1839,Z1839⟩,Z3106,(R (R Z4869 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5333 u29 29) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1075 u117 117),(R Z6858 u68 68),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R (R Z2160 u41 41) u58 58),Z7605,(R (R Z2160 u41 41) u58 58),(R (R Z2160 u41 41) u58 58)⟩,Z3656⟩,⟨⟨(R u71 Z363 71),(R (R (R (R Z5668 u53 53) u100 100) u106 106) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u27 Z1358 27),(R Z6999 u28 28),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2472,Z7843,Z2472,Z2472⟩,(R (R Z4010 u76 76) u106 106)⟩,⟨⟨Z646,Z6138,Z646,Z646⟩,⟨(R u65 Z1701 65),Z7148,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u56 Z2677 56),(R Z4746 u76 76)⟩,⟨⟨(R Z806 u76 76),(R Z6755 u68 68),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R (R Z1945 u46 46) u54 54),Z7288,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128),Z4931⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R (R Z5378 u53 53) u90 90) u106 106) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1119,(R Z6881 u68 68),Z1119,Z1119⟩,⟨Z2249,(R Z7693 u28 28),Z2249,Z2249⟩,Z3716⟩,⟨⟨Z436,Z5732,Z436,Z436⟩,⟨(R Z1495 u125 125),Z7054,(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R Z2503 u128 128),Z4094⟩,⟨⟨Z690,(R Z6542 u28 28),Z690,Z690⟩,⟨Z1765,Z7185,Z1765,Z1765⟩,(R (R Z2821 u117 117) u120 120),(R (R (R (R Z4795 u53 53) u76 76) u90 90) u117 117)⟩,⟨⟨(R u65 Z854 65),(R Z6786 u68 68),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1971,Z7419,Z1971,Z1971⟩,Z3373,(R (R Z5008 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5201 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 (R u20 Z926 20) 27),(R Z6816 u68 68),(R u27 (R u20 Z926 20) 27),(R u27 (R u20 Z926 20) 27)⟩,⟨(R u71 Z2013 71),(R Z7512 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3471⟩,⟨⟨(R u7 Z317 7),(R (R Z5544 u29 29) u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1163 71),Z6904,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2334,(R Z7751 u28 28),Z2334,Z2334⟩,Z3827⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z5796 u107 107),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7091,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2611,(R Z4434 u107 107)⟩,⟨⟨(R u7 Z723 7),(R Z6723 u68 68),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1827,Z7222,Z1827,Z1827⟩,(R u121 Z2963 121),(R (R Z4850 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5270 u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z989 20),(R (R Z6841 u28 28) u68 68),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z2071,Z7557,Z2071,Z2071⟩,Z3613⟩,⟨⟨Z334,(R (R (R Z5628 u45 45) u53 53) u117 117),Z334,Z334⟩,⟨(R (R Z1230 u84 84) u120 120),Z6939,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2429,Z7797,Z2429,Z2429⟩,Z3881⟩,⟨⟨Z599,(R (R u61 Z5959 61) u68 68),Z599,Z599⟩,⟨(R Z1656 u128 128),(R Z7129 u28 28),(R Z1656 u128 128),(R Z1656 u128 128)⟩,Z2662,Z4654⟩,⟨⟨Z777,(R Z6741 u68 68),Z777,Z777⟩,⟨Z1899,Z7266,Z1899,Z1899⟩,(R Z3119 u128 128),(R (R Z4874 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5344 u45 45) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1082,(R Z6864 u68 68),Z1082,Z1082⟩,⟨Z2196,Z7613,Z2196,Z2196⟩,Z3672⟩,⟨⟨(R u71 Z370 71),(R (R Z5678 u100 100) u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),Z7027,(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,(R (R Z2480 u46 46) u64 64),(R (R Z4020 u45 45) u76 76)⟩,⟨⟨Z652,Z6206,Z652,Z652⟩,⟨Z1712,Z7154,Z1712,Z1712⟩,(R u20 Z2682 20),(R (R Z4772 u76 76) u100 100)⟩,⟨⟨(R Z810 u76 76),(R Z6759 u68 68),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1953,Z7300,Z1953,Z1953⟩,Z3317,(R Z4946 u90 90)⟩⟩,⟨⟨⟨Z269,(R (R Z5385 u90 90) u107 107),Z269,Z269⟩,⟨Z1125,Z6886,Z1125,Z1125⟩,⟨Z2253,Z7708,Z2253,Z2253⟩,Z3757⟩,⟨⟨Z456,(R (R Z5755 u106 106) u107 107),Z456,Z456⟩,⟨(R Z1499 u125 125),Z7064,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u121 Z2535 121),(R Z4224 u45 45)⟩,⟨⟨Z695,(R Z6562 u28 28),Z695,Z695⟩,⟨Z1787,Z7193,Z1787,Z1787⟩,(R u127 Z2869 127),(R (R (R Z4817 u29 29) u76 76) u107 107)⟩,⟨⟨(R u20 Z875 20),(R Z6793 u68 68),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1975,(R Z7446 u28 28),Z1975,Z1975⟩,Z3384,(R Z5016 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5226 u29 29) u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z6822 u68 68),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u71 Z2021 71),Z7517,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3519⟩,⟨⟨(R u71 Z321 71),(R (R Z5553 u29 29) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1171 71),Z6910,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2344 u125 125),(R Z7759 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3832⟩,⟨⟨Z550,(R (R (R Z5812 u53 53) u107 107) u117 117),Z550,Z550⟩,⟨Z1633,Z7102,Z1633,Z1633⟩,Z2632,(R (R (R Z4498 u53 53) u100 100) u117 117)⟩,⟨⟨(R u71 Z739 71),(R Z6727 u68 68),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1831,Z7231,Z1831,Z1831⟩,(R u127 (R u121 Z3045 121) 127),(R (R (R Z4859 u76 76) u106 106) u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5279 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1023,(R (R Z6845 u28 28) u68 68),Z1023,Z1023⟩,⟨(R Z2080 u120 120),Z7583,(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3620⟩,⟨⟨(R u7 Z338 7),(R (R Z5648 u53 53) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1234 u84 84) u120 120),Z6953,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u127 Z2437 127),Z7808,(R u127 Z2437 127),(R u127 Z2437 127)⟩,(R Z3974 u76 76)⟩,⟨⟨Z626,(R Z5998 u68 68),Z626,Z626⟩,⟨(R u1 Z1666 1),(R Z7134 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2666,(R Z4734 u76 76)⟩,⟨⟨Z787,(R Z6746 u68 68),Z787,Z787⟩,⟨(R Z1921 u117 117),Z7270,(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u126 Z3207 126),(R (R (R (R Z4879 u45 45) u53 53) u76 76) u117 117)⟩⟩,⟨⟨⟨Z163,(R (R (R (R Z5359 u53 53) u90 90) u100 100) u117 117),Z163,Z163⟩,⟨Z1103,(R Z6869 u68 68),Z1103,Z1103⟩,⟨(R (R Z2213 u41 41) u59 59),Z7627,(R (R Z2213 u41 41) u59 59),(R (R Z2213 u41 41) u59 59)⟩,Z3690⟩,⟨⟨(R u1 Z398 1),(R Z5691 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),Z7040,(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,Z2485,(R Z4042 u76 76)⟩,⟨⟨Z663,(R u61 (R Z6411 u28 28) 61),Z663,Z663⟩,⟨Z1729,Z7163,Z1729,Z1729⟩,Z2694,(R Z4778 u76 76)⟩,⟨⟨(R u1 Z823 1),(R Z6764 u68 68),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1957,Z7378,Z1957,Z1957⟩,Z3328,(R Z4973 u29 29)⟩⟩,⟨⟨⟨Z288,(R (R (R (R Z5393 u45 45) u53 53) u90 90) u117 117),Z288,Z288⟩,⟨Z1129,Z6890,Z1129,Z1129⟩,⟨Z2257,Z7716,Z2257,Z2257⟩,Z3763⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R Z5762 u45 45) u106 106),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R u126 Z1541 126),(R Z7072 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R Z2556 u117 117),(R (R Z4260 u29 29) u90 90)⟩,⟨⟨Z702,Z6614,Z702,Z702⟩,⟨(R (R Z1813 u100 100) u107 107),Z7198,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R (R (R Z4822 u29 29) u53 53) u76 76) u117 117)⟩,⟨⟨Z882,(R Z6798 u68 68),Z882,Z882⟩,⟨(R u7 Z1984 7),Z7461,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3390,(R Z5024 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5052 u53 53) u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z913 u84 84),(R Z6805 u68 68),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1993 7),Z7490,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3433⟩,⟨⟨Z294,(R Z5406 u90 90),Z294,Z294⟩,⟨(R u7 Z1141 7),Z6895,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2262,(R Z7739 u28 28),Z2262,Z2262⟩,Z3780⟩,⟨⟨Z493,(R (R (R Z5770 u53 53) u106 106) u117 117),Z493,Z493⟩,⟨(R u127 Z1583 127),Z7082,(R u127 Z1583 127),(R u127 Z1583 127)⟩,Z2589,(R (R (R Z4298 u53 53) u90 90) u117 117)⟩,⟨⟨(R u7 Z710 7),(R Z6714 u68 68),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1820,Z7204,Z1820,Z1820⟩,(R u121 Z2952 121),(R (R (R Z4839 u76 76) u100 100) u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5243 u53 53) u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z974 20),(R Z6832 u68 68),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u56 Z2042 56),(R Z7524 u28 28),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3564⟩,⟨⟨(R u71 Z327 71),(R (R Z5604 u53 53) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u20 Z1193 20),Z6919,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u126 Z2384 126),Z7769,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3861⟩,⟨⟨Z559,(R (R Z5839 u53 53) u117 117),Z559,Z559⟩,⟨Z1640,(R Z7108 u28 28),Z1640,Z1640⟩,Z2645,(R Z4570 u106 106)⟩,⟨⟨(R u71 Z748 71),(R Z6734 u68 68),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1836,(R Z7250 u28 28),Z1836,Z1836⟩,(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z4864 u53 53) u76 76) u106 106) u117 117)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z5299 u53 53) u117 117),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R Z1072 u117 117),(R Z6852 u68 68),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z7592 u28 28),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3647⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5663 u100 100) u106 106) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),Z6985,(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2459,Z7823,Z2459,Z2459⟩,(R (R Z3994 u29 29) u76 76)⟩,⟨⟨Z635,(R (R u61 Z6023 61) u68 68),Z635,Z635⟩,⟨(R u65 Z1695 65),Z7145,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u56 Z2672 56),(R (R Z4742 u76 76) u107 107)⟩,⟨⟨Z800,(R Z6752 u68 68),Z800,Z800⟩,⟨Z1928,Z7278,Z1928,Z1928⟩,(R u127 Z3256 127),(R (R (R Z4899 u53 53) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5374 u45 45) u90 90) u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1115,(R Z6878 u68 68),Z1115,Z1115⟩,⟨Z2246,Z7669,Z2246,Z2246⟩,Z3712⟩,⟨⟨(R u65 Z428 65),(R Z5718 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1484,Z7046,Z1484,Z1484⟩,Z2495,(R Z4082 u106 106)⟩,⟨⟨Z684,(R u61 Z6515 61),Z684,Z684⟩,⟨(R (R Z1760 u100 100) u106 106),Z7180,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,(R u126 Z2815 126),(R (R (R Z4791 u45 45) u76 76) u90 90)⟩,⟨⟨(R u65 Z849 65),(R Z6782 u68 68),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1966,Z7412,Z1966,Z1966⟩,Z3353,(R (R Z4992 u100 100) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5198 u90 90) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z917,(R Z6811 u68 68),Z917,Z917⟩,⟨(R u71 Z2007 71),Z7499,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3446⟩,⟨⟨(R u7 Z309 7),(R (R Z5534 u29 29) u45 45),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1148 7),Z6899,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R (R Z2292 u76 76) u100 100) u106 106) u107 107),(R Z7748 u28 28),(R (R (R (R Z2292 u76 76) u100 100) u106 106) u107 107),(R (R (R (R Z2292 u76 76) u100 100) u106 106) u107 107)⟩,Z3823⟩,⟨⟨Z515,(R (R Z5790 u45 45) u107 107),Z515,Z515⟩,⟨(R u127 Z1595 127),Z7086,(R u127 Z1595 127),(R u127 Z1595 127)⟩,Z2607,(R (R (R Z4408 u29 29) u53 53) u117 117)⟩,⟨⟨(R u7 Z719 7),(R Z6719 u68 68),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1824,Z7216,Z1824,Z1824⟩,(R u121 Z2957 121),(R (R (R (R Z4845 u53 53) u76 76) u100 100) u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5261,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z982 20),(R Z6838 u68 68),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2048,Z7547,Z2048,Z2048⟩,Z3570⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5613 u53 53) u106 106) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1210,Z6932,Z1210,Z1210⟩,⟨Z2401,Z7778,Z2401,Z2401⟩,Z3866⟩,⟨⟨(R Z569 u28 28),(R (R Z5858 u53 53) u117 117),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1649,Z7123,Z1649,Z1649⟩,Z2658,(R Z4602 u107 107)⟩,⟨⟨Z770,(R (R Z6738 u28 28) u68 68),Z770,Z770⟩,⟨Z1844,Z7261,Z1844,Z1844⟩,Z3107,(R (R Z4870 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5334 u29 29) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1076,(R Z6859 u68 68),Z1076,Z1076⟩,⟨(R (R (R Z2161 u41 41) u46 46) u58 58),Z7607,(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R (R Z2161 u41 41) u46 46) u58 58)⟩,Z3663⟩,⟨⟨(R u71 Z364 71),(R (R Z5670 u100 100) u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R u27 (R Z1362 u25 25) 27) u28 28),Z7009,(R (R u27 (R Z1362 u25 25) 27) u28 28),(R (R u27 (R Z1362 u25 25) 27) u28 28)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7844,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,(R (R Z4012 u76 76) u106 106)⟩,⟨⟨Z647,Z6142,Z647,Z647⟩,⟨(R u65 Z1703 65),Z7149,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u56 Z2678 56),(R (R (R Z4747 u53 53) u76 76) u117 117)⟩,⟨⟨(R Z807 u76 76),(R Z6756 u68 68),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R (R Z1948 u46 46) u54 54),Z7293,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R Z4933 u53 53) u117 117)⟩⟩,⟨⟨⟨Z247,(R (R Z5380 u90 90) u106 106),Z247,Z247⟩,⟨Z1121,(R Z6883 u68 68),Z1121,Z1121⟩,⟨Z2250,(R Z7695 u28 28),Z2250,Z2250⟩,Z3719⟩,⟨⟨Z440,(R (R Z5734 u53 53) u117 117),Z440,Z440⟩,⟨(R Z1496 u125 125),Z7055,(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R Z2504 u128 128),(R (R Z4107 u53 53) u117 117)⟩,⟨⟨Z691,(R u61 (R Z6551 u28 28) 61),Z691,Z691⟩,⟨Z1768,Z7189,Z1768,Z1768⟩,Z2825,(R (R Z4797 u76 76) u90 90)⟩,⟨⟨(R u65 Z856 65),(R Z6788 u68 68),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1972,Z7436,Z1972,Z1972⟩,Z3375,(R (R Z5012 u106 106) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5202 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z956,(R Z6818 u68 68),Z956,Z956⟩,⟨(R u71 Z2016 71),Z7514,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3472⟩,⟨⟨(R u71 Z318 71),(R (R Z5545 u29 29) u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1165 71),Z6905,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2336,(R Z7752 u28 28),Z2336,Z2336⟩,Z3828⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z5797 u107 107),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7092,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2612,(R (R Z4478 u100 100) u107 107)⟩,⟨⟨(R u7 Z725 7),(R Z6724 u68 68),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1828,Z7223,Z1828,Z1828⟩,(R (R u121 Z2964 121) u125 125),(R Z4852 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5271 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R Z6842 u28 28) u68 68),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R (R Z2077 u100 100) u120 120),Z7566,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,Z3615⟩,⟨⟨(R u7 Z335 7),(R Z5630 u45 45),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6942,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u127 Z2430 127),Z7798,(R u127 Z2430 127),(R u127 Z2430 127)⟩,(R Z3895 u76 76)⟩,⟨⟨(R Z620 u29 29),(R Z5962 u68 68),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R Z1657 u128 128),(R Z7130 u28 28),(R Z1657 u128 128),(R Z1657 u128 128)⟩,Z2663,Z4666⟩,⟨⟨Z779,(R Z6742 u68 68),Z779,Z779⟩,⟨Z1902,Z7267,Z1902,Z1902⟩,(R Z3120 u128 128),(R (R Z4876 u45 45) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5348 u53 53) u90 90) u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1088,(R Z6865 u68 68),Z1088,Z1088⟩,⟨Z2198,Z7614,Z2198,Z2198⟩,Z3674⟩,⟨⟨Z387,(R (R (R (R Z5683 u45 45) u53 53) u100 100) u117 117),Z387,Z387⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z7037,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,Z2481,(R Z4022 u76 76)⟩,⟨⟨Z653,Z6374,Z653,Z653⟩,⟨Z1723,Z7155,Z1723,Z1723⟩,(R u56 Z2683 56),(R (R Z4774 u76 76) u106 106)⟩,⟨⟨Z811,(R Z6760 u68 68),Z811,Z811⟩,⟨Z1954,Z7303,Z1954,Z1954⟩,Z3319,(R Z4947 u90 90)⟩⟩,⟨⟨⟨Z270,(R (R (R (R Z5386 u53 53) u90 90) u107 107) u117 117),Z270,Z270⟩,⟨Z1126,Z6887,Z1126,Z1126⟩,⟨Z2254,Z7709,Z2254,Z2254⟩,Z3759⟩,⟨⟨Z459,(R (R Z5756 u106 106) u107 107),Z459,Z459⟩,⟨(R u126 Z1530 126),Z7066,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u121 Z2541 121),Z4226⟩,⟨⟨Z699,(R u61 (R Z6563 u28 28) 61),Z699,Z699⟩,⟨Z1788,Z7194,Z1788,Z1788⟩,(R (R Z2874 u117 117) u120 120),(R (R (R Z4818 u29 29) u45 45) u76 76)⟩,⟨⟨(R u20 Z877 20),(R Z6794 u68 68),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1976,(R Z7449 u28 28),Z1976,Z1976⟩,Z3385,(R (R (R Z5017 u53 53) u106 106) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5229 u29 29),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z6825 u68 68),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u71 Z2022 71),Z7518,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3524⟩,⟨⟨(R u71 Z322 71),(R (R Z5560 u29 29) u45 45),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1172 71),Z6911,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2345 u125 125),(R Z7761 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3854⟩,⟨⟨Z551,(R (R (R Z5819 u45 45) u53 53) u117 117),Z551,Z551⟩,⟨Z1634,Z7103,Z1634,Z1634⟩,(R (R Z2634 u49 49) u59 59),(R Z4518 u107 107)⟩,⟨⟨(R u71 Z740 71),(R Z6729 u68 68),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1832,Z7234,Z1832,Z1832⟩,(R u121 Z3046 121),(R (R (R Z4860 u45 45) u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5281 u53 53) u107 107) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1044 u29 29),(R (R Z6846 u28 28) u68 68),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R (R Z2081 u100 100) u120 120),Z7584,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,Z3633⟩,⟨⟨(R u7 Z339 7),(R (R Z5653 u100 100) u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1279 121),Z6955,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u127 Z2441 127),Z7809,(R u127 Z2441 127),(R u127 Z2441 127)⟩,(R Z3976 u76 76)⟩,⟨⟨Z628,(R Z6002 u68 68),Z628,Z628⟩,⟨(R u1 Z1672 1),(R Z7136 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u56 Z2667 56),(R (R Z4737 u29 29) u76 76)⟩,⟨⟨Z788,(R Z6748 u68 68),Z788,Z788⟩,⟨(R Z1922 u117 117),Z7273,(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R u126 Z3208 126),(R (R Z4881 u45 45) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5363 u90 90) u106 106),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1106,(R Z6870 u68 68),Z1106,Z1106⟩,⟨Z2242,Z7639,Z2242,Z2242⟩,Z3691⟩,⟨⟨(R u65 Z415 65),(R Z5696 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z7042,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,Z2487,Z4054⟩,⟨⟨Z679,Z6422,Z679,Z679⟩,⟨Z1734,Z7165,Z1734,Z1734⟩,(R (R Z2714 u84 84) u120 120),(R (R (R Z4780 u53 53) u76 76) u117 117)⟩,⟨⟨(R u65 Z840 65),(R (R Z6769 u28 28) u68 68),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1961,Z7398,Z1961,Z1961⟩,Z3333,(R Z4981 u106 106)⟩⟩,⟨⟨⟨Z289,(R (R Z5395 u45 45) u90 90),Z289,Z289⟩,⟨(R u7 Z1132 7),(R Z6891 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2258,Z7723,Z2258,Z2258⟩,Z3764⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R (R Z5763 u45 45) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R u126 Z1542 126),Z7074,(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2560,(R (R Z4274 u90 90) u106 106)⟩,⟨⟨Z703,Z6638,Z703,Z703⟩,⟨(R (R Z1815 u100 100) u107 107),Z7199,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R Z4824 u29 29) u76 76)⟩,⟨⟨Z897,(R Z6799 u68 68),Z897,Z897⟩,⟨(R u7 Z1986 7),Z7466,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3415,(R (R (R Z5032 u45 45) u53 53) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20692 ok20692)
