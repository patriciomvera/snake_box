import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s33219 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1035920282332479528) (lf 90117) (lf 90117)) (node (lf 11879653513) (lf 9150666016837537234984) (lf 11879653513) (lf 11879653513)) (node (lf 62128917192781) (lf 9150666053121420951658) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056419) (lf 7674755338759085572108) (lf 2056419) (lf 2056419))) (node (node (lf 614411) (lf 112161729380396) (lf 614411) (lf 614411)) (node (lf 132504104607913) (lf 963870387895713846) (lf 132504104607913) (lf 132504104607913)) (node (lf 6510288981) (lf 1103492969715548186) (lf 6510288981) (lf 6510288981)) (node (lf 3260681) (lf 7453232291282698944544) (lf 3260681) (lf 3260681))) (node (node (lf 10403094675) (lf 15704342612) (lf 10403094675) (lf 10403094675)) (node (lf 4362477601) (lf 7896044233139708969014) (lf 4362477601) (lf 4362477601)) (node (lf 15772475619) (lf 138004280197194) (lf 15772475619) (lf 15772475619)) (node (lf 3227975) (lf 7674737355146901635140) (lf 3227975) (lf 3227975))) (node (node (lf 6375612447) (lf 7527136358968959959068) (lf 6375612447) (lf 6375612447)) (node (lf 129206509478091) (lf 1035940071327170636) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175177963) (lf 1044931879700398088) (lf 16175177963) (lf 16175177963)) (lf 3252619))) (node (node (node (lf 1597573) (lf 1008918476045942860) (lf 1597573) (lf 1597573)) (node (lf 129205167022243) (lf 7084387488397454164012) (lf 129205167022243) (lf 129205167022243)) (node (lf 5839167571) (lf 1103492968507588616) (lf 5839167571) (lf 5839167571)) (node (lf 8121147447) (lf 7453367392674450538516) (lf 8121147447) (lf 8121147447))) (node (node (lf 7526974222789667537028) (lf 14631207002) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12282388627) (lf 105565196550208) (lf 12282388627) (lf 12282388627)) (node (lf 1558295504352788506) (lf 1130496976098770982) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211543) (lf 7674638259462424887334) (lf 3211543) (lf 3211543))) (node (node (lf 1237015) (lf 15033204832) (lf 1237015) (lf 1237015)) (node (lf 15235342531) (lf 8633941019886220738618) (lf 15235342531) (lf 15235342531)) (node (lf 131407277777123) (lf 7231754255613330292744) (lf 131407277777123) (lf 131407277777123)) (node (lf 3391829) (lf 7969930297422576746566) (lf 3391829) (lf 3391829))) (node (node (lf 123158188531856) (lf 7895981175048344272936) (lf 123158188531856) (lf 123158188531856)) (node (lf 42336231399437) (lf 123152013983828) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449927759) (lf 8781559980984648679432) (lf 7449927759) (lf 7449927759)) (lf 3359103))) (node (node (node (lf 4630618117) (lf 131950455947364) (lf 4630618117) (lf 4630618117)) (node (lf 130304007577771) (lf 8855301941074556616748) (lf 130304007577771) (lf 130304007577771)) (node (lf 52232641372183) (lf 1130500272888872972) (lf 52232641372183) (lf 52232641372183)) (node (lf 136905708437736) (lf 7674728322658879438870) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1695889) (lf 136351656640566) (lf 1695889) (lf 1695889)) (node (lf 4362526761) (lf 117659824472148) (lf 4362526761) (lf 4362526761)) (node (lf 6376087583) (lf 1103492970789290026) (lf 6376087583) (lf 6376087583)) (node (lf 3162407) (lf 8781559997477323096102) (lf 3162407) (lf 3162407))) (node (node (lf 85231410240267290920763402) (lf 810740302372732956) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 6912860231) (lf 8043699256020504772672) (lf 6912860231) (lf 6912860231)) (node (lf 9076870068535266394278) (lf 5903651732698609958920) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3473761)) (node (node (lf 11611218053) (lf 8486340035802906968104) (lf 11611218053) (lf 11611218053)) (node (lf 1062962225558880396) (lf 1117010363385938006) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1657386792661942320) (lf 7231790286609372577804) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 12483387450))) (node (node (node (lf 1122439) (lf 128653330300956) (lf 1122439) (lf 1122439)) (node (lf 62125695672361) (lf 9150548925446248644652) (lf 62125695672361) (lf 62125695672361)) (node (lf 122609976533143) (lf 1130491477466808342) (lf 122609976533143) (lf 122609976533143)) (node (lf 3162371) (lf 6494001596149522546714) (lf 3162371) (lf 3162371))) (node (node (lf 10805715085) (lf 126456722931776) (lf 10805715085) (lf 10805715085)) (node (lf 1126002723126591642) (lf 1035947773143072858) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1585320401457315920) (lf 1130534360165761072) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3244337) (lf 1044946175633473578) (lf 3244337) (lf 3244337))) (node (node (lf 18143888236557) (lf 8633850931400998748188) (lf 18143888236557) (lf 18143888236557)) (node (lf 5973352519) (lf 9150593972437638709312) (lf 5973352519) (lf 5973352519)) (node (lf 61030076604459) (lf 7674593206973476683784) (lf 61030076604459) (lf 61030076604459)) (lf 3457387)) (node (node (lf 127005875298467) (lf 8855401018067335692328) (lf 127005875298467) (lf 127005875298467)) (node (lf 16040730831) (lf 8855491117547673960538) (lf 16040730831) (lf 16040730831)) (node (lf 974965) (lf 7231871351402665394188) (lf 974965) (lf 974965)) (lf 16644137080)))) (node (node (node (node (lf 286727) (lf 1035922481624170540) (lf 286727) (lf 286727)) (node (lf 1044931881915957384) (lf 98967589912620) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 132505178595533) (lf 138001997799494) (lf 132505178595533) (lf 132505178595533)) (node (lf 1859763) (lf 1044949472155140108) (lf 1859763) (lf 1859763))) (node (node (lf 1663115) (lf 123156845821996) (lf 1663115) (lf 1663115)) (node (lf 1080969475564863656) (lf 1053942380443287606) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 136904298930391) (lf 1130525562596212762) (lf 136904298930391) (lf 136904298930391)) (node (lf 3244301) (lf 1044942876427452448) (lf 3244301) (lf 3244301))) (node (node (lf 12013723795) (lf 123159664394326) (lf 12013723795) (lf 12013723795)) (node (lf 1597507) (lf 8043744286519220420662) (lf 1597507) (lf 1597507)) (node (lf 15772442787) (lf 1130534362313244752) (lf 15772442787) (lf 15772442787)) (node (lf 3408201) (lf 7969903274725300846660) (lf 3408201) (lf 3408201))) (node (node (lf 1318945) (lf 8486367050803601473564) (lf 1318945) (lf 1318945)) (node (lf 120410416439491) (lf 9150621000632472748108) (lf 120410416439491) (lf 120410416439491)) (node (lf 16175177901) (lf 7969876220142187741192) (lf 16175177901) (lf 16175177901)) (lf 3449251))) (node (node (node (lf 1204363) (lf 9060515924) (lf 1204363) (lf 1204363)) (node (lf 8633913990596238000266) (lf 837764095402262572) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14698602707) (lf 1130525561388253192) (lf 14698602707) (lf 14698602707)) (node (lf 7986798679) (lf 8191264177221939052564) (lf 7986798679) (lf 7986798679))) (node (node (lf 139275) (lf 15704948842) (lf 139275) (lf 139275)) (node (lf 134152566751380) (lf 105565196681280) (lf 134152566751380) (lf 134152566751380)) (node (lf 1126021967331868874) (lf 909818392046288934) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3326231) (lf 7305793449980110340134) (lf 3326231) (lf 3326231))) (node (node (lf 10256777044239291965446) (lf 136354475212896) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1613893) (lf 8043744288718243676218) (lf 1613893) (lf 1613893)) (node (lf 131407277777095) (lf 1044912088490803208) (lf 131407277777095) (lf 131407277777095)) (node (lf 3359063) (lf 1044953874094030918) (lf 3359063) (lf 3359063))) (node (node (lf 1400995) (lf 8486276985408123666472) (lf 1400995) (lf 1400995)) (node (lf 1495239061920055308) (lf 1053968763756265556) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 132507192090831) (lf 8781587002582412951560) (lf 132507192090831) (lf 132507192090831)) (lf 3473791))) (node (node (node (lf 1122437) (lf 1080990363466727526) (lf 1122437) (lf 1122437)) (node (lf 15906250925) (lf 918828888695078956) (lf 15906250925) (lf 15906250925)) (node (lf 119311441748167) (lf 1130517865075179532) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056427) (lf 7674737329858134196246) (lf 2056427) (lf 2056427))) (node (node (lf 1187857) (lf 119859250413626) (lf 1187857) (lf 1187857)) (node (lf 171528109342760) (lf 126455917625428) (lf 171528109342760) (lf 171528109342760)) (node (lf 123710025195727) (lf 138004279935018) (lf 123710025195727) (lf 123710025195727)) (node (lf 3309863) (lf 1071984265803972646) (lf 3309863) (lf 3309863))) (node (node (lf 85232590957989897410068490) (lf 756690506016423964) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 118211393151171) (lf 963875879145603136) (lf 118211393151171) (lf 118211393151171)) (node (lf 9076870067985174806694) (lf 7453178234893030866952) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391845)) (node (node (lf 98967590600866) (lf 8043645199630836695080) (lf 98967590600866) (lf 98967590600866)) (node (lf 5436465223) (lf 9150639020528540401750) (lf 5436465223) (lf 5436465223)) (node (lf 132507192074449) (lf 7969660049559096819724) (lf 132507192074449) (lf 132507192074449)) (lf 1138772))) (node (node (node (lf 1122313) (lf 100066832859176) (lf 1122313) (lf 1122313)) (node (lf 91880723694654925561987088) (lf 8634058105779951190060) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 8191327264458147414166) (lf 909809595953266710) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3252619) (lf 7453367395972985421850) (lf 3252619) (lf 3252619))) (node (node (lf 11879456905) (lf 13690896460) (lf 11879456905) (lf 11879456905)) (node (lf 4362575917) (lf 1035951071677956192) (lf 4362575917) (lf 4362575917)) (node (lf 123710025179297) (lf 1130525565414785092) (lf 123710025179297) (lf 123710025179297)) (node (lf 3211577) (lf 7674728336952530599984) (lf 3211577) (lf 3211577))) (node (node (lf 10478020867438799912972) (lf 918833290499686428) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 5436383241) (lf 9150620994035402981440) (lf 5436383241) (lf 5436383241)) (node (lf 1630361895557480490) (lf 8781397851398063046664) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3285391)) (node (node (lf 1035927981061849222) (lf 8634058103580927934504) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14966972615) (lf 9150621011627589025888) (lf 14966972615) (lf 14966972615)) (node (lf 811091) (lf 7674611223571009454092) (lf 811091) (lf 811091)) (lf 1053928084040663068)))) (node (node (node (node (lf 286739) (lf 105565197000768) (lf 286739) (lf 286739)) (node (lf 58827831877675) (lf 1035926881885274156) (lf 58827831877675) (lf 58827831877675)) (node (lf 132505178579089) (lf 1130488177992351752) (lf 132505178579089) (lf 132505178579089)) (node (lf 958565) (lf 7969687075554907602964) (lf 958565) (lf 958565))) (node (node (lf 81000833945388945089052676) (lf 131952938975276) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1466419) (lf 102266661666874) (lf 1466419) (lf 1466419)) (node (lf 136354476007638) (lf 1130496975696117792) (lf 136354476007638) (lf 136354476007638)) (node (lf 3211535) (lf 7969903254934091546656) (lf 3211535) (lf 3211535))) (node (node (lf 7748434236364146507923) (lf 131955757547606) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 5570617411) (lf 8855401025763917086774) (lf 5570617411) (lf 5570617411)) (node (lf 195720855199812) (lf 138004280361054) (lf 195720855199812) (lf 195720855199812)) (node (lf 3293515) (lf 8191327254005001420868) (lf 3293515) (lf 3293515))) (node (node (lf 10625756967207516225552) (lf 8633995046589074866204) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 8043708269824413548682) (lf 117654455763028) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129856929895) (lf 7453376393276635529224) (lf 62129856929895) (lf 62129856929895)) (lf 3219847))) (node (node (node (lf 1597587) (lf 981902375571374166) (lf 1597587) (lf 1597587)) (node (lf 26941055131661) (lf 9150422824656682041388) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569875) (lf 1103463281961631756) (lf 14698569875) (lf 14698569875)) (node (lf 16712130743) (lf 7453205264187376533526) (lf 16712130743) (lf 16712130743))) (node (node (lf 253963) (lf 112162400469046) (lf 253963) (lf 253963)) (node (lf 3691307031) (lf 1116998272784728128) (lf 3691307031) (lf 3691307031)) (node (lf 9224371956382669815962) (lf 1130522264866586662) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3277083) (lf 1044942876830105638) (lf 3277083) (lf 3277083))) (node (node (lf 117657878806662) (lf 16643981412) (lf 117657878806662) (lf 117657878806662)) (node (lf 6778691653) (lf 8486484160886587736122) (lf 6778691653) (lf 6778691653)) (node (lf 131407143526599) (lf 6272568599774962565128) (lf 131407143526599) (lf 131407143526599)) (node (lf 3440987) (lf 1044953874765119568) (lf 3440987) (lf 3440987))) (node (node (lf 12013854883) (lf 837768498012176424) (lf 12013854883) (lf 12013854883)) (node (lf 112713566560397) (lf 1117021358502264916) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080995317913796814) (lf 1044957168468213768) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 10470121500))) (node (node (node (lf 13221601413) (lf 1117024658043895920) (lf 13221601413) (lf 13221601413)) (node (lf 3288719403) (lf 94564711563308) (lf 3288719403) (lf 3288719403)) (node (lf 122610110881943) (lf 1130485979774369812) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056429) (lf 1044946174291296278) (lf 2056429) (lf 2056429))) (node (node (lf 5435957261) (lf 131953878499386) (lf 5435957261) (lf 5435957261)) (node (lf 33539064422427) (lf 981902378591273046) (lf 33539064422427) (lf 33539064422427)) (node (lf 123160269373654) (lf 1130512369932877872) (lf 123160269373654) (lf 123160269373654)) (node (lf 3244331) (lf 7969876238833885413418) (lf 3244331) (lf 3244331))) (node (node (lf 120409073868947) (lf 6715389547731715719196) (lf 120409073868947) (lf 120409073868947)) (node (lf 963883583311200390) (lf 1053947873035190336) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136905372803241) (lf 7305631303900850290696) (lf 136905372803241) (lf 136905372803241)) (lf 3539301)) (node (node (lf 98967590600836) (lf 8265060171711282511912) (lf 98967590600836) (lf 98967590600836)) (node (lf 6375989323) (lf 9150593986731289870426) (lf 6375989323) (lf 6375989323)) (node (lf 132507057856689) (lf 7453160222693544607756) (lf 132507057856689) (lf 132507057856689)) (lf 15033524320))) (node (node (node (lf 79174032212100) (lf 123156577386536) (lf 79174032212100) (lf 79174032212100)) (node (lf 91882494649641645491159056) (lf 8634112148975479734316) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 9076798001593970114710) (lf 1130534358420930582) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3416479) (lf 7969885237237047148570) (lf 3416479) (lf 3416479))) (node (node (lf 14027202705) (lf 128656551526476) (lf 14027202705) (lf 14027202705)) (node (lf 12886425782) (lf 128654940913764) (lf 12886425782) (lf 12886425782)) (node (lf 123709958062240) (lf 1130525565549002822) (lf 123709958062240) (lf 123709958062240)) (node (lf 3359035) (lf 7674755358550294872112) (lf 3359035) (lf 3359035))) (node (node (lf 88521223348365) (lf 1053941279321047068) (lf 88521223348365) (lf 88521223348365)) (node (lf 1663051) (lf 112156897607756) (lf 1663051) (lf 1663051)) (node (lf 131407411962027) (lf 1044928581165465608) (lf 131407411962027) (lf 131407411962027)) (lf 3408241)) (node (node (lf 2751782921) (lf 8855446054063609479208) (lf 2751782921) (lf 2751782921)) (node (lf 1712209) (lf 1080990361923141732) (lf 1712209) (lf 1712209)) (node (lf 2056437) (lf 7305793435686459179020) (lf 2056437) (lf 2056437)) (lf 98967321116683)))) (node (node (node (node (lf 1106053) (lf 1035927978913873974) (lf 1106053) (lf 1106053)) (node (lf 90068884532267570048622602) (lf 6863008545114027376684) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1080978823360118928) (lf 1130500272620437512) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2023543) (lf 6494019607249497178132) (lf 2023543) (lf 2023543))) (node (node (lf 112711552868493) (lf 12886376512) (lf 112711552868493) (lf 112711552868493)) (node (lf 12148170915) (lf 1053944579466543162) (lf 12148170915) (lf 12148170915)) (node (lf 52232909840411) (lf 1130514567882424352) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326223) (lf 7453250308979743342630) (lf 3326223) (lf 3326223))) (node (node (lf 99516339626131) (lf 126458467762266) (lf 99516339626131) (lf 99516339626131)) (node (lf 14161584323) (lf 864793388674187322) (lf 14161584323) (lf 14161584323)) (node (lf 65428391780391) (lf 5534653800828964536328) (lf 65428391780391) (lf 65428391780391)) (node (lf 3490125) (lf 7969903275824812474438) (lf 3490125) (lf 3490125))) (node (node (lf 123708011454609) (lf 8634112140179386712092) (lf 123708011454609) (lf 123708011454609)) (node (lf 8634058124478159274122) (lf 1117010363385823316) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211023) (lf 1044943974328483848) (lf 7584211023) (lf 7584211023)) (lf 3441021))) (node (node (node (lf 872488965) (lf 1053962166686400519) (lf 872488965) (lf 872488965)) (node (lf 11068316686594672508940) (lf 8265006130714777223212) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 12544308434414017740820) (lf 720652914045222924) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2039929) (lf 7453277321781414592534) (lf 2039929) (lf 2039929))) (node (node (lf 647215) (lf 123157516910646) (lf 647215) (lf 647215)) (node (lf 12282290327) (lf 1008918478797406284) (lf 12282290327) (lf 12282290327)) (node (lf 6510338135) (lf 1130500274902138922) (lf 6510338135) (lf 6510338135)) (node (lf 3211553) (lf 8191246172719034187814) (lf 3211553) (lf 3211553))) (node (node (lf 50029859676187) (lf 131957099724906) (lf 50029859676187) (lf 50029859676187)) (node (lf 112163408068740) (lf 8855473085556978401338) (lf 112163408068740) (lf 112163408068740)) (node (lf 135805726941351) (lf 7674521149379438624776) (lf 135805726941351) (lf 135805726941351)) (node (lf 3318163) (lf 1071984269159415896) (lf 3318163) (lf 3318163))) (node (node (lf 11611218083) (lf 1080962877890625576) (lf 11611218083) (lf 11611218083)) (node (lf 130305886822541) (lf 8855419057754612645974) (lf 130305886822541) (lf 130305886822541)) (node (lf 1974385) (lf 5903624713299868942348) (lf 1974385) (lf 1974385)) (lf 1474695))) (node (node (node (lf 73735) (lf 102265050841116) (lf 73735) (lf 73735)) (node (lf 7449468971) (lf 1116987273641623596) (lf 7449468971) (lf 7449468971)) (node (lf 122609976631495) (lf 1103492969312894996) (lf 122609976631495) (lf 122609976631495)) (node (lf 210014640652382) (lf 1044953870872805398) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 3288604689) (lf 117660629778496) (lf 3288604689) (lf 3288604689)) (node (lf 1414163272302936090) (lf 1080981570393604182) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 1843297) (lf 1130517867491098672) (lf 1843297) (lf 1843297)) (node (lf 3457325) (lf 1044943976610185258) (lf 3457325) (lf 3457325))) (node (node (lf 8043618171440365453450) (lf 774704903452196892) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8486466157489704943750) (lf 8634040102376557953088) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136355080093864) (lf 6272640657369000624136) (lf 136355080093864) (lf 136355080093864)) (lf 3457383)) (node (node (lf 88859811084653856798556166) (lf 1053934678895657000) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449862223) (lf 1117012562409193562) (lf 7449862223) (lf 7449862223)) (node (lf 1085498367919587504) (lf 7969687071156861091852) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 15704342539))) (node (node (node (lf 92368641532036) (lf 136350717116456) (lf 92368641532036) (lf 92368641532036)) (node (lf 106114751766673) (lf 9150638997438796218412) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526426882133) (lf 1130500273828397082) (lf 66526426882133) (lf 66526426882133)) (node (lf 3383707) (lf 8191264180520473935898) (lf 3383707) (lf 3383707))) (node (node (lf 1812111379) (lf 14630469716) (lf 1812111379) (lf 1812111379)) (node (lf 1523894) (lf 1080992565509881962) (lf 1523894) (lf 1523894)) (node (lf 6913040483) (lf 1130517869235929162) (lf 6913040483) (lf 6913040483)) (node (lf 3408193) (lf 8781560002974881234992) (lf 3408193) (lf 3408193))) (node (node (lf 86321998758028) (lf 837755298235498524) (lf 86321998758028) (lf 86321998758028)) (node (lf 99740291233317385855918090) (lf 8265105227498765598796) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 9224444023324234498218) (lf 7453277314084833198088) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3359091)) (node (node (lf 15637749927) (lf 8634112146776456478760) (lf 15637749927) (lf 15637749927)) (node (lf 7583965263) (lf 1117024657037197412) (lf 7583965263) (lf 7583965263)) (node (lf 2056439) (lf 8781532961585907662860) (lf 2056439) (lf 2056439)) (lf 92368305553448))))) (node (node (node (node (node (lf 155653) (lf 1035920280117379083) (lf 155653) (lf 155653)) (node (lf 15637815465) (lf 819754099771097132) (lf 15637815465) (lf 15637815465)) (node (lf 7584096337) (lf 137997837049864) (lf 7584096337) (lf 7584096337)) (node (lf 2056403) (lf 7969903243938975268876) (lf 2056403) (lf 2056403))) (node (node (lf 1155211) (lf 11543412780) (lf 1155211) (lf 1155211)) (node (lf 132503030800529) (lf 981884786405228598) (lf 132503030800529) (lf 132503030800529)) (node (lf 66526963769429) (lf 1130514567479771162) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293449) (lf 7453250305681208459296) (lf 3293449) (lf 3293449))) (node (node (lf 12013707411) (lf 16107044948) (lf 12013707411) (lf 12013707411)) (node (lf 1441187618913386528) (lf 7896071254737473241142) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 15504007363) (lf 1130534361910591562) (lf 15504007363) (lf 15504007363)) (node (lf 3260743) (lf 7969885260326791331908) (lf 3260743) (lf 3260743))) (node (node (lf 2080595991) (lf 864776895999770652) (lf 2080595991) (lf 2080595991)) (node (lf 120410282221763) (lf 1080976068271964236) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906726093) (lf 7305793433487435923464) (lf 15906726093) (lf 15906726093)) (lf 3375481))) (node (node (node (lf 1204359) (lf 112159246549068) (lf 1204359) (lf 1204359)) (node (lf 837764100167843978) (lf 7527109346167288709164) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 6107603027) (lf 1130514566271811592) (lf 6107603027) (lf 6107603027)) (node (lf 974951) (lf 7453376399873705295892) (lf 974951) (lf 974951))) (node (node (lf 7527046280383705464964) (lf 15033860192) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550824099) (lf 963875885453852736) (lf 12550824099) (lf 12550824099)) (node (lf 122610245066955) (lf 1130500274633703462) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227927) (lf 7969786164642314584102) (lf 3227927) (lf 3227927))) (node (node (lf 10256632915856606773254) (lf 126458870415456) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 14161633475) (lf 8855301948771138011194) (lf 14161633475) (lf 14161633475)) (node (lf 128108608643271) (lf 7453115184498247565320) (lf 128108608643271) (lf 128108608643271)) (node (lf 3424597) (lf 8191291226307494019142) (lf 3424597) (lf 3424597))) (node (node (lf 1335331) (lf 8043555127638289121320) (lf 1335331) (lf 1335331)) (node (lf 44535388872717) (lf 1117015860944044116) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927727) (lf 7969930263337716285448) (lf 7449927727) (lf 7449927727)) (lf 3383707))) (node (node (node (lf 4630683653) (lf 136348502524004) (lf 4630683653) (lf 4630683653)) (node (lf 11611234445) (lf 9150449846254446313516) (lf 11611234445) (lf 11611234445)) (node (lf 103367511432038939215151174) (lf 1130512367516958732) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905708437720) (lf 7969876227838769135638) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1695883) (lf 112162668904506) (lf 1695883) (lf 1695883)) (node (lf 8120705079) (lf 119858847760468) (lf 8120705079) (lf 8120705079)) (node (lf 6376054815) (lf 1130514568553513002) (lf 6376054815) (lf 6376054815)) (node (lf 3211559) (lf 7969930279830390702118) (lf 3211559) (lf 3211559))) (node (node (lf 85232590831888008332066826) (lf 7527028272577902870556) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 6912925767) (lf 918839883811356736) (lf 6912925767) (lf 6912925767)) (node (lf 8781695141208057757862) (lf 6272586614173472079880) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3490145)) (node (node (lf 12148088965) (lf 8633913988392851816488) (lf 12148088965) (lf 12148088965)) (node (lf 1062963875027648652) (lf 8634112172065223917654) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 202317723467824) (lf 7305577262904345001996) (lf 202317723467824) (lf 202317723467824)) (lf 12886007872))) (node (node (node (lf 1237127) (lf 136349911810076) (lf 1237127) (lf 1237127)) (node (lf 62126769446957) (lf 8265123224305089069100) (lf 62126769446957) (lf 62126769446957)) (node (lf 135804653068439) (lf 1130496975025029142) (lf 135804653068439) (lf 135804653068439)) (node (lf 3187075) (lf 7453232287984164061210) (lf 3187075) (lf 3187075))) (node (node (lf 11879456909) (lf 128655746220096) (lf 11879456909) (lf 11879456909)) (node (lf 4362575931) (lf 1053962171652587610) (lf 4362575931) (lf 4362575931)) (node (lf 1585320401457315872) (lf 1103492972534120516) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3309873) (lf 8781559999676346351658) (lf 3309873) (lf 3309873))) (node (node (lf 15944730714125) (lf 8855211860285916020764) (lf 15944730714125) (lf 15944730714125)) (node (lf 5436399625) (lf 1053947873035321408) (lf 5436399625) (lf 5436399625)) (node (lf 58830516477995) (lf 7969741112153366380552) (lf 58830516477995) (lf 58830516477995)) (lf 3162479)) (node (node (lf 819747502366670982) (lf 9150548923247225389096) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 13893198023) (lf 9150639022727563657306) (lf 13893198023) (lf 13893198023)) (node (lf 958547) (lf 7453232280287582666764) (lf 958547) (lf 958547)) (lf 774704907143184412)))) (node (node (node (node (lf 155659) (lf 1053936880133685292) (lf 155659) (lf 155659)) (node (lf 1400875) (lf 963869287847215148) (lf 1400875) (lf 1400875)) (node (lf 132506252353743) (lf 138003608412254) (lf 132506252353743) (lf 132506252353743)) (node (lf 1728691) (lf 1044953870201716748) (lf 1728691) (lf 1728691))) (node (node (lf 1155085) (lf 11543543852) (lf 1155085) (lf 1155085)) (node (lf 1080961228892078224) (lf 1080963978207559734) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 15034163414) (lf 138004279803930) (lf 15034163414) (lf 15034163414)) (node (lf 3260685) (lf 7453376406470775062560) (lf 3260685) (lf 3260685))) (node (node (lf 14161207443) (lf 14362116182) (lf 14161207443) (lf 14161207443)) (node (lf 4765294659) (lf 8265105215404137693238) (lf 4765294659) (lf 4765294659)) (node (lf 1053968771877191842) (lf 134705745428568) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3195211) (lf 1044946177378304068) (lf 3195211) (lf 3195211))) (node (node (lf 53330676293661) (lf 8633941003393546321948) (lf 53330676293661) (lf 53330676293661)) (node (lf 129206509461699) (lf 9150639015030982262860) (lf 129206509461699) (lf 129206509461699)) (node (lf 15906480301) (lf 8191237149027105013768) (lf 15906480301) (lf 15906480301)) (lf 3473785))) (node (node (node (lf 1335435) (lf 126452897726548) (lf 1335435) (lf 1335435)) (node (lf 1053944578863022218) (lf 8486340038001930223660) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14430134467) (lf 138004279656456) (lf 14430134467) (lf 14430134467)) (node (lf 7986798647) (lf 8781559987581718446100) (lf 7986798647) (lf 7986798647))) (node (node (lf 253969) (lf 16107602032) (lf 253969) (lf 253969)) (node (lf 1499191) (lf 1035933479491911744) (lf 1499191) (lf 1499191)) (node (lf 1126021967331868826) (lf 1103492970520854566) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3162395) (lf 7453367402570055188518) (lf 3162395) (lf 3162395))) (node (node (lf 84023517546408279781031942) (lf 15435874404) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 46734412128323) (lf 8265105217603160948794) (lf 46734412128323) (lf 46734412128323)) (node (lf 131407277777063) (lf 7453151213295266594824) (lf 131407277777063) (lf 131407277777063)) (node (lf 3424599) (lf 1044957172628963398) (lf 3424599) (lf 3424599))) (node (node (lf 1466531) (lf 8633850937998068514856) (lf 1466531) (lf 1466531)) (node (lf 114912724082885) (lf 1080990361923141716) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507192058063) (lf 8191327221019652587528) (lf 132507192058063) (lf 132507192058063)) (lf 3506559))) (node (node (node (lf 13221568645) (lf 1117019160485757030) (lf 13221568645) (lf 13221568645)) (node (lf 130304007577741) (lf 9150503889449974857772) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311441748119) (lf 1130525561656688652) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056411) (lf 7969885235038023893014) (lf 2056411) (lf 2056411))) (node (node (lf 1140957193) (lf 123157785346106) (lf 1140957193) (lf 1140957193)) (node (lf 1405189058732671016) (lf 128654940913748) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 123710025162959) (lf 1130534359763107882) (lf 123710025162959) (lf 123710025162959)) (node (lf 3326247) (lf 7453277332776530870314) (lf 3326247) (lf 3326247))) (node (node (lf 102814874558611) (lf 8633832917002489233436) (lf 102814874558611) (lf 102814874558611)) (node (lf 127007486173379) (lf 981890277923520576) (lf 127007486173379) (lf 127007486173379)) (node (lf 136905372803303) (lf 1044919785072312328) (lf 136905372803303) (lf 136905372803303)) (lf 3424613)) (node (node (lf 94569275605124) (lf 864783494143279144) (lf 94569275605124) (lf 94569275605124)) (node (lf 6376005711) (lf 9150666042126304673878) (lf 6376005711) (lf 6376005711)) (node (lf 132507192074417) (lf 8191020978444014092300) (lf 132507192074417) (lf 132507192074417)) (lf 14362402902))) (node (node (node (lf 2751602697) (lf 105564391079976) (lf 2751602697) (lf 2751602697)) (node (lf 91882494649641645491191848) (lf 9150566939844758159404) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 9076798002144061571222) (lf 1130514567211335702) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3285391) (lf 7969876230037792391194) (lf 3285391) (lf 3285391))) (node (node (lf 14026940553) (lf 119860458373196) (lf 14026940553) (lf 14026940553)) (node (lf 4362575901) (lf 1053965470187470944) (lf 4362575901) (lf 4362575901)) (node (lf 123710025113761) (lf 1130534361507938372) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227961) (lf 7453376415266868084784) (lf 3227961) (lf 3227961))) (node (node (lf 88521223397525) (lf 98966516170780) (lf 88521223397525) (lf 88521223397525)) (node (lf 5973254153) (lf 9150639008433912496192) (lf 5973254153) (lf 5973254153)) (node (lf 131407546245347) (lf 7231889363602151653384) (lf 131407546245347) (lf 131407546245347)) (lf 3309935)) (node (node (lf 1384489) (lf 8855419032465845207080) (lf 1384489) (lf 1384489)) (node (lf 16040714439) (lf 8855491120846208843872) (lf 16040714439) (lf 16040714439)) (node (lf 679987) (lf 7453277316283856453644) (lf 679987) (lf 679987)) (lf 774711497837576199)))) (node (node (node (node (lf 548883) (lf 136351522545784) (lf 548883) (lf 548883)) (node (lf 58827831894059) (lf 1053941280394788908) (lf 58827831894059) (lf 58827831894059)) (node (lf 132506252353681) (lf 1130491476527284232) (lf 132506252353681) (lf 132506252353681)) (node (lf 958549) (lf 7453205263087864905748) (lf 958549) (lf 958549))) (node (node (lf 81000834017446539126980612) (lf 136350985551916) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3959873587) (lf 963872586918969402) (lf 3959873587) (lf 3959873587)) (node (lf 16644833497) (lf 1130500274231050272) (lf 16644833497) (lf 16644833497)) (node (lf 3244303) (lf 8191264183819008819232) (lf 3244303) (lf 3244303))) (node (node (lf 1220629) (lf 136353804124246) (lf 1220629) (lf 1220629)) (node (lf 6644359235) (lf 8634058111277509328950) (lf 6644359235) (lf 6644359235)) (node (lf 1892455) (lf 1130534363252768862) (lf 1892455) (lf 1892455)) (node (lf 3342667) (lf 1044953873959813188) (lf 3342667) (lf 3342667))) (node (node (lf 106113677893777) (lf 1116978477548601372) (lf 106113677893777) (lf 106113677893777)) (node (lf 8634004080183119200394) (lf 1035945568885194836) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584211051) (lf 7674737322161552801800) (lf 7584211051) (lf 7584211051)) (lf 3375485))) (node (node (node (lf 1597603) (lf 1080981567373705302) (lf 1597603) (lf 1597603)) (node (lf 33538124898317) (lf 7527136367765052981292) (lf 33538124898317) (lf 33538124898317)) (node (lf 981902380672499858) (lf 1130484879725854732) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577781975) (lf 8191075027137100775446) (lf 16577781975) (lf 16577781975))) (node (node (lf 253959) (lf 12214501430) (lf 253959) (lf 253959)) (node (lf 7986405415) (lf 112162266316876) (lf 7986405415) (lf 7986405415)) (node (lf 1826911) (lf 1130525563401519142) (lf 1826911) (lf 1826911)) (node (lf 3326235) (lf 7453376409769309945894) (lf 3326235) (lf 3326235))) (node (node (lf 963870385950048390) (lf 128658296356966) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 55531042086981) (lf 8634058113476532584506) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143526567) (lf 7231799291609604079624) (lf 131407143526567) (lf 131407143526567)) (node (lf 3473755) (lf 8781650092559614853200) (lf 3473755) (lf 3473755))) (node (node (lf 15235080355) (lf 864790095776448552) (lf 15235080355) (lf 15235080355)) (node (lf 130306155323589) (lf 1117024657037197396) (lf 130306155323589) (lf 130306155323589)) (node (lf 131957436268750) (lf 1071984263790706696) (lf 131957436268750) (lf 131957436268750)) (lf 11275395112))) (node (node (node (lf 1220741) (lf 94568469331996) (lf 1220741) (lf 1220741)) (node (lf 3288719399) (lf 1035922479140995116) (lf 3288719399) (lf 3288719399)) (node (lf 135804250415303) (lf 1130488178797658132) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007277) (lf 7969930271034297679894) (lf 2007277) (lf 2007277))) (node (node (lf 2214731785) (lf 136351925076026) (lf 2214731785) (lf 2214731785)) (node (lf 32439015923739) (lf 1008923976355545174) (lf 32439015923739) (lf 32439015923739)) (node (lf 123160269373646) (lf 909823889604427824) (lf 123160269373646) (lf 123160269373646)) (node (lf 3260715) (lf 1044942877098541098) (lf 3260715) (lf 3260715))) (node (node (lf 837755303000948874) (lf 6862963500321660567580) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1035941177349128326) (lf 1116998268757901376) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136355549880550) (lf 7453205256490795139080) (lf 136355549880550) (lf 136355549880550)) (lf 3359079)) (node (node (lf 56628540153895) (lf 918826689671823400) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449731147) (lf 1035947767908565082) (lf 7449731147) (lf 7449731147)) (node (lf 132507057660081) (lf 6272586616372495335436) (lf 132507057660081) (lf 132507057660081)) (lf 1106020))) (node (node (node (lf 756683911430455428) (lf 11275108392) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 106114751766697) (lf 8855473077860397006892) (lf 106114751766697) (lf 106114751766697)) (node (lf 1777753) (lf 1130491477735243802) (lf 1777753) (lf 1777753)) (node (lf 3449251) (lf 1044943975536443418) (lf 3449251) (lf 3449251))) (node (node (lf 7674638256168252833928) (lf 131955086458956) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12886425782) (lf 131953475846244) (lf 12886425782) (lf 12886425782)) (node (lf 123709957996704) (lf 138004280164422) (lf 123709957996704) (lf 123709957996704)) (node (lf 3391803) (lf 7969903263730184568880) (lf 3391803) (lf 3391803))) (node (node (lf 720662262378037388) (lf 1080962877085319196) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 58829979623499) (lf 1053954470104957004) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407411765419) (lf 8781415865796572561416) (lf 131407411765419) (lf 131407411765419)) (lf 3441009)) (node (node (lf 3288670217) (lf 9150593959243499175976) (lf 3288670217) (lf 3288670217)) (node (lf 5436465229) (lf 1117019159478976612) (lf 5436465229) (lf 5436465229)) (node (lf 2007267) (lf 7453367388276404027404) (lf 2007267) (lf 2007267)) (lf 98967321927720)))) (node (node (node (node (lf 1138821) (lf 1080963975187660854) (lf 1138821) (lf 1138821)) (node (lf 90068884532267569981440010) (lf 7084369473998944649260) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1080987069898670224) (lf 1130511267736879112) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 991351) (lf 7453250299084138692628) (lf 991351) (lf 991351))) (node (node (lf 112710479093893) (lf 13691682892) (lf 112710479093893) (lf 112710479093893)) (node (lf 12148170899) (lf 1080966177230815290) (lf 12148170899) (lf 12148170899)) (node (lf 1558297154224275530) (lf 1130517866417356832) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195157) (lf 1044928583178731558) (lf 3195157) (lf 3195157))) (node (node (lf 99516339626117) (lf 128657491050586) (lf 99516339626117) (lf 99516339626117)) (node (lf 15235326147) (lf 8265006138411358617658) (lf 15235326147) (lf 15235326147)) (node (lf 61029808136231) (lf 5682227753418909384712) (lf 61029808136231) (lf 61029808136231)) (node (lf 3178833) (lf 8191264204709729747014) (lf 3178833) (lf 3178833))) (node (node (lf 105563922071696) (lf 8855473069064303984668) (lf 105563922071696) (lf 105563922071696)) (node (lf 1679437) (lf 1053962166686400596) (lf 1679437) (lf 1679437)) (node (lf 7449960551) (lf 7674755336560062316552) (lf 7449960551) (lf 7449960551)) (lf 3473789))) (node (node (node (lf 1409359877) (lf 1053962168901124186) (lf 1409359877) (lf 1409359877)) (node (lf 1351112876781576204) (lf 864785693166534700) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 12544308436063486509076) (lf 1130491476795719692) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1693419988264583256) (lf 7969786155846221561878) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 81605370723245044590002182) (lf 12214632502) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16577388711) (lf 112162266447948) (lf 16577388711) (lf 16577388711)) (node (lf 6510338079) (lf 1130511270018580522) (lf 6510338079) (lf 6510338079)) (node (lf 3244321) (lf 7674755353052736733222) (lf 3244321) (lf 3244321))) (node (node (lf 50031738724379) (lf 136355146301546) (lf 50031738724379) (lf 50031738724379)) (node (lf 13222035588) (lf 8855491099955487916090) (lf 13222035588) (lf 13222035588)) (node (lf 131407143297191) (lf 7969669054559328321544) (lf 131407143297191) (lf 131407143297191)) (lf 3342687)) (node (node (lf 12148088995) (lf 8633895973994342301736) (lf 12148088995) (lf 12148088995)) (node (lf 1062963875027697860) (lf 9150566962934502342742) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 62129856716849) (lf 6124985642184786214924) (lf 62129856716849) (lf 62129856716849)) (lf 1474571))) (node (node (node (lf 188423) (lf 10469670940) (lf 188423) (lf 188423)) (node (lf 7449468967) (lf 8043744281021662281772) (lf 7449468967) (lf 7449468967)) (node (lf 122609976631447) (lf 1130514567077117972) (lf 122609976631447) (lf 122609976631447)) (node (lf 25636552814) (lf 7453205266386399789082) (lf 25636552814) (lf 25636552814))) (node (node (lf 5436088337) (lf 119859653066816) (lf 5436088337) (lf 5436088337)) (node (lf 12550824107) (lf 1117010367412633686) (lf 12550824107) (lf 12550824107)) (node (lf 53332690018385) (lf 1130522265537675312) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522861) (lf 7674755355251759988778) (lf 3522861) (lf 3522861))) (node (node (lf 981886983751221386) (lf 7895981168451274506268) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 5436399685) (lf 981890278594658368) (lf 5436399685) (lf 5436399685)) (node (lf 1117024664621465768) (lf 7231871349203642138632) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3359083)) (node (node (lf 88859811120685952419553286) (lf 1080956277062533160) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14027448523) (lf 8634112174264247173210) (lf 14027448523) (lf 14027448523)) (node (lf 1085498367919390896) (lf 7453205258689818394636) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 15704612970))) (node (node (node (lf 106507) (lf 12081004588) (lf 106507) (lf 106507)) (node (lf 132504104607917) (lf 9150666019036560490540) (lf 132504104607917) (lf 132504104607917)) (node (lf 6510288983) (lf 1130511268944838682) (lf 6510288983) (lf 6510288983)) (node (lf 3178761) (lf 1044946174559731738) (lf 3178761) (lf 3178761))) (node (node (lf 1812127763) (lf 15033172052) (lf 1812127763) (lf 1812127763)) (node (lf 1581121) (lf 1117021362528911466) (lf 1581121) (lf 1581121)) (node (lf 7181475939) (lf 1130522267282505802) (lf 7181475939) (lf 7181475939)) (node (lf 3547567) (lf 8191327243009885143088) (lf 3547567) (lf 3547567))) (node (node (lf 87971467526284) (lf 8633913981795782049820) (lf 87971467526284) (lf 87971467526284)) (node (lf 99740291233317385788735498) (lf 9150548943038434689100) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9224444023324234301610) (lf 7674638242969750470664) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3391859)) (node (node (lf 97318121824393) (lf 8855473075661373751336) (lf 97318121824393) (lf 97318121824393)) (node (lf 62128917192783) (lf 8855491124144743727206) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023651) (lf 7453376395475658784780) (lf 2023651) (lf 2023651)) (lf 963862688294420520))))) (node (node (node (node (node (lf 286725) (lf 1053934681110429736) (lf 286725) (lf 286725)) (node (lf 15637749897) (lf 837768498280611884) (lf 15637749897) (lf 15637749897)) (node (lf 101553901350691461298487312) (lf 137999045009434) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2056371) (lf 8191264172823892541452) (lf 2056371) (lf 2056371))) (node (node (lf 1269899) (lf 117659287601196) (lf 1269899) (lf 1269899)) (node (lf 132504104607889) (lf 1008906384169500726) (lf 132504104607889) (lf 132504104607889)) (node (lf 8120901717) (lf 1130517866014703642) (lf 8120901717) (lf 8120901717)) (node (lf 3178765) (lf 7453277327278972731424) (lf 3178765) (lf 3178765))) (node (node (lf 14161191059) (lf 16643981396) (lf 14161191059) (lf 14161191059)) (node (lf 12953460897) (lf 8633995060882726027318) (lf 12953460897) (lf 12953460897)) (node (lf 15504007331) (lf 1130525566220091472) (lf 15504007331) (lf 15504007331)) (node (lf 3293511) (lf 1044943978355015748) (lf 3293511) (lf 3293511))) (node (node (lf 6375596059) (lf 7896071240443822080028) (lf 6375596059) (lf 6375596059)) (node (lf 129206375243971) (lf 1117004865827799116) (lf 129206375243971) (lf 129206375243971)) (node (lf 15906726061) (lf 7453367386077380771848) (lf 15906726061) (lf 15906726061)) (lf 3408249))) (node (node (node (lf 1335431) (lf 1053954472319729740) (lf 1335431) (lf 1335431)) (node (lf 1053936882281627786) (lf 837764094328520748) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5704933443) (lf 1130517864806744072) (lf 5704933443) (lf 5704933443)) (node (lf 974935) (lf 7674755343157132083220) (lf 974935) (lf 974935))) (node (node (lf 7527046286980976582794) (lf 1474660) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12550824083) (lf 981890283963367488) (lf 12550824083) (lf 12550824083)) (node (lf 122610245066907) (lf 1130511269750145062) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277079) (lf 8191147093527231856678) (lf 3277079) (lf 3277079))) (node (node (lf 10256777031044682629126) (lf 128657893703776) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 15235375299) (lf 9150449853951027707962) (lf 15235375299) (lf 15235375299)) (node (lf 128108608643239) (lf 7674476113383164837896) (lf 128108608643239) (lf 128108608643239)) (node (lf 3473749) (lf 1044949476047454278) (lf 3473749) (lf 3473749))) (node (node (lf 2886000675) (lf 8264916056523206393896) (lf 2886000675) (lf 2886000675)) (node (lf 1495239061920104516) (lf 131948912345172) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 110620845065368920025317422) (lf 8191291192222633558024) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3408255))) (node (node (node (lf 9463472261) (lf 1053968763756265479) (lf 9463472261) (lf 9463472261)) (node (lf 15906218155) (lf 7896125292435443646508) (lf 15906218155) (lf 15906218155)) (node (lf 103367511432038939215151126) (lf 1103492968776024076) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1121531563521933528) (lf 1044942875756363798) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1695879) (lf 12482936890) (lf 1695879) (lf 1695879)) (node (lf 8120623145) (lf 123157382692948) (lf 8120623145) (lf 8120623145)) (node (lf 105784551419033653416149022) (lf 1130517867088445482) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227943) (lf 8191291208715307974694) (lf 3227943) (lf 3227943))) (node (node (lf 85232590957989897477251082) (lf 8043537106642709839900) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 56630687948871) (lf 8633995066380284166208) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076843046387410583718) (lf 6493947543058389352456) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3514795)) (node (node (lf 12148121733) (lf 8855274917277769089064) (lf 12148121733) (lf 12148121733)) (node (lf 1695823) (lf 9150621006130030886998) (lf 1695823) (lf 1695823)) (node (lf 132507192107241) (lf 7453151215494289850380) (lf 132507192107241) (lf 132507192107241)) (lf 13691314252))) (node (node (node (lf 1368199) (lf 94569274638376) (lf 1368199) (lf 1368199)) (node (lf 62125695672337) (lf 981879283478380588) (lf 62125695672337) (lf 62125695672337)) (node (lf 135804116066455) (lf 1130500273559961622) (lf 135804116066455) (lf 135804116066455)) (node (lf 3195139) (lf 7453250302382673575962) (lf 3195139) (lf 3195139))) (node (node (lf 14026940557) (lf 131954281152576) (lf 14026940557) (lf 14026940557)) (node (lf 4094124077) (lf 1080983769416859738) (lf 4094124077) (lf 4094124077)) (node (lf 1585320401054597152) (lf 1130514570298343492) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3326257) (lf 1044953872214982698) (lf 3326257) (lf 3326257))) (node (node (lf 18143888187405) (lf 9150359765465805717532) (lf 18143888187405) (lf 18143888187405)) (node (lf 5973270537) (lf 1116998268758032448) (lf 5973270537) (lf 5973270537)) (node (lf 1630363545429098570) (lf 8191102041038283653128) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3211631)) (node (node (lf 1035920284480454790) (lf 8265123222106065813544) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14966972619) (lf 9150666044325327929434) (lf 14966972619) (lf 14966972619)) (node (lf 974947) (lf 7231889365801174908940) (lf 974947) (lf 974947)) (lf 837755301926486044)))) (node (node (node (node (lf 286731) (lf 1080958477897957420) (lf 286731) (lf 286731)) (node (lf 32438747504683) (lf 1008905284121002028) (lf 32438747504683) (lf 32438747504683)) (node (lf 132506252353741) (lf 1130480481410842632) (lf 132506252353741) (lf 132506252353741)) (node (lf 9224480056518695862450) (lf 7453160227091591118868) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 42334217805837) (lf 126455380754476) (lf 42334217805837) (lf 42334217805837)) (node (lf 1080969475564863632) (lf 1116992775226589238) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 136354476007638) (lf 1130534358689366042) (lf 136354476007638) (lf 136354476007638)) (node (lf 3293453) (lf 1044943975939096608) (lf 3293453) (lf 3293453))) (node (node (lf 12013756563) (lf 126458199326806) (lf 12013756563) (lf 12013756563)) (node (lf 5033730115) (lf 963870382527004726) (lf 5033730115) (lf 5033730115)) (node (lf 1603345245797105732) (lf 138004280311896) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3244363) (lf 7969930296323065118788) (lf 3244363) (lf 3244363))) (node (node (lf 10625612834976808796176) (lf 8855301932278463594524) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 129207314800843) (lf 981902372551442516) (lf 129207314800843) (lf 129207314800843)) (node (lf 1080994218401956012) (lf 1044942874816839688) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3506553))) (node (node (node (lf 1597579) (lf 131950455947348) (lf 1597579) (lf 1597579)) (node (lf 1417261) (lf 8633913990591875072044) (lf 1417261) (lf 1417261)) (node (lf 14430134419) (lf 1130534357481406472) (lf 14430134419) (lf 14430134419)) (node (lf 16712130791) (lf 1044953870738587668) (lf 16712130791) (lf 16712130791))) (node (node (lf 385041) (lf 16644472952) (lf 385041) (lf 385041)) (node (lf 3691405351) (lf 1053947878001426496) (lf 3691405351) (lf 3691405351)) (node (lf 1126021967331803290) (lf 1130514568285077542) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3195163) (lf 7674728331454972461094) (lf 3195163) (lf 3195163))) (node (node (lf 118209782145171) (lf 15704342628) (lf 118209782145171) (lf 118209782145171)) (node (lf 5704884293) (lf 8634040099078023069754) (lf 5704884293) (lf 5704884293)) (node (lf 135805324288199) (lf 5682272789415183171592) (lf 135805324288199) (lf 135805324288199)) (node (lf 3359067) (lf 1071984267951456326) (lf 3359067) (lf 3359067))) (node (node (lf 1859747) (lf 8855211866882985787432) (lf 1859747) (lf 1859747)) (node (lf 130306155323595) (lf 1117019159478976596) (lf 130306155323595) (lf 130306155323595)) (node (lf 131407411994831) (lf 1044953869933281288) (lf 131407411994831) (lf 131407411994831)) (lf 1105931))) (node (node (node (lf 10000375941) (lf 1080992560946429959) (lf 10000375941) (lf 10000375941)) (node (lf 15906218125) (lf 963864884029325356) (lf 15906218125) (lf 15906218125)) (node (lf 122610110881991) (lf 138004279689228) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056379) (lf 8191246163922941165590) (lf 2056379) (lf 2056379))) (node (node (lf 2214731789) (lf 12483067962) (lf 2214731789) (lf 2214731789)) (node (lf 171531867521064) (lf 131953475846228) (lf 171531867521064) (lf 171531867521064)) (node (lf 122610245099727) (lf 1103489672657010736) (lf 122610245099727) (lf 122610245099727)) (node (lf 3162411) (lf 7453367404769078444074) (lf 3162411) (lf 3162411))) (node (node (lf 120407060603027) (lf 8855193845887406506012) (lf 120407060603027) (lf 120407060603027)) (node (lf 127008023044291) (lf 105559827841088) (lf 127008023044291) (lf 127008023044291)) (node (lf 132506789404841) (lf 6125039683181291503624) (lf 132506789404841) (lf 132506789404841)) (lf 3457381)) (node (node (lf 98967322116228) (lf 9150449844055423057960) (lf 98967322116228) (lf 98967322116228)) (node (lf 7449747535) (lf 8634085152666482901082) (lf 7449747535) (lf 7449747535)) (node (lf 132507191877809) (lf 1044916486805815308) (lf 132507191877809) (lf 132507191877809)) (lf 14630838362))) (node (node (node (lf 9740061023700435124228) (lf 112161460944936) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 91882494582086001678942224) (lf 1053936877919043628) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9076770979996205891734) (lf 1130517865746268182) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293443) (lf 1044942876024799258) (lf 3293443) (lf 3293443))) (node (node (lf 11879587985) (lf 123158993305676) (lf 11879587985) (lf 11879587985)) (node (lf 4094009373) (lf 1080987067951743072) (lf 4094009373) (lf 4094009373)) (node (lf 123709622460577) (lf 1130514570432561222) (lf 123709622460577) (lf 123709622460577)) (node (lf 3277113) (lf 7674737344151785357360) (lf 3277113) (lf 3277113))) (node (node (lf 88521223397517) (lf 963869286773473308) (lf 88521223397517) (lf 88521223397517)) (node (lf 5973352457) (lf 9150666030031676768320) (lf 5973352457) (lf 5973352457)) (node (lf 130307900334283) (lf 7453250292487068925960) (lf 130307900334283) (lf 130307900334283)) (lf 3342703)) (node (node (lf 3288670247) (lf 9150566937645734903848) (lf 3288670247) (lf 3288670247)) (node (lf 16040845519) (lf 9150639026026098540640) (lf 16040845519) (lf 16040845519)) (node (lf 13651122103079349665842) (lf 7674638245168773726220) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 774711497837576203)))) (node (node (node (node (lf 548899) (lf 136351522578552) (lf 548899) (lf 548899)) (node (lf 58827831861283) (lf 1080962878159061036) (lf 58827831861283) (lf 58827831861283)) (node (lf 1080987069898670284) (lf 1130494775062216712) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 2040053) (lf 7969714097152671875092) (lf 2040053) (lf 2040053))) (node (node (lf 95118293082253) (lf 12215287862) (lf 95118293082253) (lf 95118293082253)) (node (lf 12282405043) (lf 1008908583192756282) (lf 12282405043) (lf 12282405043)) (node (lf 1794139) (lf 1130512368859136032) (lf 1794139) (lf 1794139)) (node (lf 3260687) (lf 8781559994178788212768) (lf 3260687) (lf 3260687))) (node (node (lf 1243008891726479364) (lf 123159932829786) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 13356277955) (lf 9150566945342316298294) (lf 13356277955) (lf 13356277955)) (node (lf 61029808365607) (lf 138004683096174) (lf 61029808365607) (lf 61029808365607)) (node (lf 3440973) (lf 1071984267817238596) (lf 3440973) (lf 3440973))) (node (node (lf 123705863938193) (lf 8486484144393913319452) (lf 123705863938193) (lf 123705863938193)) (node (lf 8634058124478226456714) (lf 1053959967663112276) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 7584211047) (lf 7969885227341442498568) (lf 7584211047) (lf 7584211047)) (lf 3391869))) (node (node (node (lf 7158066364012550996100) (lf 1008926172627337306) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538393350157) (lf 864785692092792876) (lf 33538393350157) (lf 33538393350157)) (node (lf 12544308436063486623812) (lf 1130485979237498892) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16577781943) (lf 7453232285785140805654) (lf 16577781943) (lf 16577781943))) (node (node (lf 385055) (lf 117659958689846) (lf 385055) (lf 385055)) (node (lf 12282388647) (lf 963882482523619404) (lf 12282388647) (lf 12282388647)) (node (lf 53332690034775) (lf 138004279902246) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522845) (lf 7674737338654227218470) (lf 3522845) (lf 3522845))) (node (node (lf 117659959222406) (lf 131956831289446) (lf 117659959222406) (lf 117659959222406)) (node (lf 13691822274) (lf 1116994970223149114) (lf 13691822274) (lf 13691822274)) (node (lf 127008828350631) (lf 7305586267904576503816) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490139) (lf 1044957173836922968) (lf 3490139) (lf 3490139))) (node (node (lf 12013887651) (lf 98967321477160) (lf 12013887651) (lf 12013887651)) (node (lf 114912724033677) (lf 981902373222563926) (lf 114912724033677) (lf 114912724033677)) (node (lf 131957436235982) (lf 5534689831825006821388) (lf 131957436235982) (lf 131957436235982)) (lf 11543830572))) (node (node (node (lf 13221666949) (lf 12080873500) (lf 13221666949) (lf 13221666949)) (node (lf 7449485359) (lf 1053936877918912556) (lf 7449485359) (lf 7449485359)) (node (lf 119311441649815) (lf 1130491477332590612) (lf 119311441649815) (lf 119311441649815)) (node (lf 16779215084) (lf 8191291199919214952470) (lf 16779215084) (lf 16779215084))) (node (node (lf 3288473609) (lf 112163071557696) (lf 3288473609) (lf 3288473609)) (node (lf 1414163272303001642) (lf 117659824586838) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 123160269340878) (lf 1103492971191943216) (lf 123160269340878) (lf 123160269340878)) (node (lf 3309867) (lf 7453376411968333201450) (lf 3309867) (lf 3309867))) (node (node (lf 981870491076804746) (lf 7084324429206577840156) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1035945575395639430) (lf 8043744292016778559552) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1117024664621465768) (lf 7674566185375712411656) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3408231)) (node (node (lf 56628540203047) (lf 8855355982071061905448) (lf 56628540203047) (lf 56628540203047)) (node (lf 6375989319) (lf 1053962166686482522) (lf 6375989319) (lf 6375989319)) (node (lf 132506789224625) (lf 7305604284502109274124) (lf 132506789224625) (lf 132506789224625)) (lf 1138788))) (node (node (node (lf 92368171745412) (lf 128654135607336) (lf 92368171745412) (lf 92368171745412)) (node (lf 97318390276241) (lf 9150620983040286703660) (lf 97318390276241) (lf 97318390276241)) (node (lf 53332287348821) (lf 1130494776270176282) (lf 53332287348821) (lf 53332287348821)) (node (lf 3482023) (lf 7674755346455666966554) (lf 3482023) (lf 3482023))) (node (node (lf 1204243) (lf 136353133035596) (lf 1204243) (lf 1204243)) (node (lf 1573050) (lf 1080990366486626406) (lf 1573050) (lf 1573050)) (node (lf 123709555343520) (lf 1130534361642156102) (lf 123709555343520) (lf 123709555343520)) (node (lf 3473723) (lf 8191264192615101841456) (lf 3473723) (lf 3473723))) (node (node (lf 87971467575444) (lf 1116991674104348700) (lf 87971467575444) (lf 87971467575444)) (node (lf 99739700883462732043010058) (lf 1117004865827668044) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 129207851638955) (lf 7231916385199915925512) (lf 129207851638955) (lf 129207851638955)) (lf 3457393)) (node (node (lf 11879653543) (lf 1080956277062664232) (lf 11879653543) (lf 11879653543)) (node (lf 53331750412365) (lf 1080992560946430052) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007251) (lf 7969876222341210996748) (lf 2007251) (lf 2007251)) (lf 819747500218302504)))) (node (node (node (node (lf 1204357) (lf 1008908580441292858) (lf 1204357) (lf 1204357)) (node (lf 102815948431523) (lf 819749695819005996) (lf 102815948431523) (lf 102815948431523)) (node (lf 1080987069898653840) (lf 1130512367248523272) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 8121147495) (lf 7453277320681902964756) (lf 8121147495) (lf 8121147495))) (node (node (lf 112711552966797) (lf 1474644) (lf 112711552966797) (lf 112711552966797)) (node (lf 12550856883) (lf 1116994974249844794) (lf 12550856883) (lf 12550856883)) (node (lf 1558297154224275482) (lf 1130525562998865952) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227925) (lf 7231916401692590342182) (lf 3227925) (lf 3227925))) (node (node (lf 85771907383428) (lf 131956025983066) (lf 85771907383428) (lf 85771907383428)) (node (lf 13624729795) (lf 864793389747929146) (lf 13624729795) (lf 13624729795)) (node (lf 13208400242012121219142) (lf 6124949611188743929864) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3244369) (lf 1044946177512521798) (lf 3244369) (lf 3244369))) (node (node (lf 123156108116112) (lf 810742502201327656) (lf 123156108116112) (lf 123156108116112)) (node (lf 44535388921925) (lf 1080983764853276756) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449960527) (lf 8191264170624869285896) (lf 7449960527) (lf 7449960527)) (lf 3506557))) (node (node (node (lf 4630585349) (lf 1117012563415990362) (lf 4630585349) (lf 4630585349)) (node (lf 11879686315) (lf 8486367059599694495788) (lf 11879686315) (lf 11879686315)) (node (lf 1761367) (lf 1130494775330652172) (lf 1761367) (lf 1761367)) (node (lf 136905775456473) (lf 7305793441184017317910) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1187979) (lf 128655075131446) (lf 1187979) (lf 1187979)) (node (lf 16577388695) (lf 1053954475071193164) (lf 16577388695) (lf 16577388695)) (node (lf 6376087639) (lf 1130512369530224682) (lf 6376087639) (lf 6376087639)) (node (lf 3277089) (lf 8191264187117543702566) (lf 3277089) (lf 3277089))) (node (node (lf 50031738740763) (lf 136355548954736) (lf 50031738740763) (lf 50031738740763)) (node (lf 13691822212) (lf 918839882737614912) (lf 13691822212) (lf 13691822212)) (node (lf 135805189808295) (lf 8191029983444245594120) (lf 135805189808295) (lf 135805189808295)) (lf 3408225)) (node (node (lf 12148121763) (lf 8043618178033072422952) (lf 12148121763) (lf 12148121763)) (node (lf 936861435992506508) (lf 8855446079352376918102) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 202317723713616) (lf 6272559594774731063308) (lf 202317723713616) (lf 202317723713616)) (lf 1474699))) (node (node (node (lf 319495) (lf 117658213859356) (lf 319495) (lf 319495)) (node (lf 1450033) (lf 8265105209906579554348) (lf 1450033) (lf 1450033)) (node (lf 118211661586583) (lf 1130534358286712852) (lf 118211661586583) (lf 118211661586583)) (node (lf 25636552798) (lf 7969714100451206758426) (lf 25636552798) (lf 25636552798))) (node (node (lf 5436219409) (lf 123158187999296) (lf 5436219409) (lf 5436219409)) (node (lf 12550824091) (lf 1008926175378800730) (lf 12550824091) (lf 12550824091)) (node (lf 53332690018337) (lf 1130525564072607792) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178801) (lf 7969903260431649685546) (lf 3178801) (lf 3178801))) (node (node (lf 1286173) (lf 774704904525938716) (lf 1286173) (lf 1286173)) (node (lf 5973270597) (lf 8634058116775067467840) (lf 5973270597) (lf 5973270597)) (node (lf 136355549880488) (lf 7305658325498614562824) (lf 136355549880488) (lf 136355549880488)) (lf 3391851)) (node (node (lf 88859811120685952352403462) (lf 1116985074618368040) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027448519) (lf 8855473103149164445786) (lf 14027448519) (lf 14027448519)) (node (lf 1085498367650955440) (lf 7969714092754625363980) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 16107233392))) (node (node (node (lf 221195) (lf 100067101294636) (lf 221195) (lf 221195)) (node (lf 132503030833297) (lf 837769598329110582) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526963769431) (lf 1130512368456482842) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211529) (lf 8781559990880253329434) (lf 3211529) (lf 3211529))) (node (node (lf 5570256915) (lf 819284) (lf 5570256915) (lf 5570256915)) (node (lf 4362575921) (lf 1117024661063794800) (lf 4362575921) (lf 4362575921)) (node (lf 7181492323) (lf 1130525565817438282) (lf 7181492323) (lf 7181492323)) (node (lf 3162439) (lf 1044953872617635888) (lf 3162439) (lf 3162439))) (node (node (lf 2214846491) (lf 8855274910680699322396) (lf 2214846491) (lf 2214846491)) (node (lf 113813212455107) (lf 9150566957436944203852) (lf 113813212455107) (lf 113813212455107)) (node (lf 9224435015574619766954) (lf 7969786148149640167432) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3424627)) (node (node (lf 128104984289447) (lf 9150620980841263448104) (lf 128104984289447) (lf 128104984289447)) (node (lf 6510223437) (lf 9150639029324633423974) (lf 6510223437) (lf 6510223437)) (node (lf 2023635) (lf 8191246158425383026700) (lf 2023635) (lf 2023635)) (lf 981877087072370728))))) (node (node (node (node (node (lf 548869) (lf 837764098019508268) (lf 548869) (lf 548869)) (node (lf 128104984289417) (lf 918833291573428268) (lf 128104984289417) (lf 128104984289417)) (node (lf 123709085573325) (lf 137999850315814) (lf 123709085573325) (lf 123709085573325)) (node (lf 1859795) (lf 1044946173620207628) (lf 1859795) (lf 1859795))) (node (node (lf 1400971) (lf 119858310889516) (lf 1400971) (lf 1400971)) (node (lf 864788446778294416) (lf 100067638542390) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 8120967257) (lf 1130522264061280282) (lf 8120967257) (lf 8120967257)) (node (lf 3195149) (lf 7453367399271520305184) (lf 3195149) (lf 3195149))) (node (node (lf 10403111059) (lf 119861129461846) (lf 10403111059) (lf 10403111059)) (node (lf 12953452704) (lf 1053942375477051446) (lf 12953452704) (lf 12953452704)) (node (lf 15772442819) (lf 138004280246352) (lf 15772442819) (lf 15772442819)) (node (lf 3342663) (lf 7674755369545411149892) (lf 3342663) (lf 3342663))) (node (node (lf 6375596055) (lf 864776897073512476) (lf 6375596055) (lf 6375596055)) (node (lf 129207314784459) (lf 8634112166567665778764) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175177933) (lf 7674728314962298044424) (lf 16175177933) (lf 16175177933)) (lf 3424633))) (node (node (node (lf 1597575) (lf 117656804573268) (lf 1597575) (lf 1597575)) (node (lf 1053944578930204810) (lf 8264979109117012951084) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 6107619411) (lf 1130522262853320712) (lf 6107619411) (lf 6107619411)) (node (lf 974903) (lf 7969903248337021779988) (lf 974903) (lf 974903))) (node (node (lf 7527046286980775231620) (lf 15436513382) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12148170901) (lf 1008911881727639616) (lf 12148170901) (lf 12148170901)) (node (lf 122610245001371) (lf 1130512369261789222) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293463) (lf 1044931881713664038) (lf 3293463) (lf 3293463))) (node (node (lf 10256777044238822162438) (lf 131956428636256) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8338874188302428700867) (lf 1116994970223018042) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805726957799) (lf 7969624018563054534664) (lf 135805726957799) (lf 135805726957799)) (node (lf 3490133) (lf 8191327255104513048646) (lf 3490133) (lf 3490133))) (node (node (lf 1368227) (lf 774711501595705384) (lf 1368227) (lf 1368227)) (node (lf 1495237412451287052) (lf 136347495727188) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132507192090855) (lf 1044949471886704648) (lf 132507192090855) (lf 132507192090855)) (lf 3441023))) (node (node (node (lf 10000343173) (lf 1053968765702455398) (lf 10000343173) (lf 10000343173)) (node (lf 11879686285) (lf 8043699245025388494892) (lf 11879686285) (lf 11879686285)) (node (lf 122610110882003) (lf 1130514566540247052) (lf 122610110882003) (lf 122610110882003)) (node (lf 136905574121688) (lf 7453376400973216923670) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 113259362467974) (lf 117660227125306) (lf 113259362467974) (lf 113259362467974)) (node (lf 8120705065) (lf 12080414804) (lf 8120705065) (lf 8120705065)) (node (lf 123710025195735) (lf 1130525563669954602) (lf 123710025195735) (lf 123710025195735)) (node (lf 3260711) (lf 1044953871946547238) (lf 3260711) (lf 3260711))) (node (node (lf 85232590957988797898440714) (lf 8264898035527627112476) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 98531217821735768159698950) (lf 9150503900445091135552) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870068535266164902) (lf 7305604282303086018568) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375461)) (node (node (lf 810742502202294404) (lf 864783493069537320) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 5436465227) (lf 8855491115348650704982) (lf 5436465227) (lf 5436465227)) (node (lf 132507192107217) (lf 7674512144379207122956) (lf 132507192107217) (lf 132507192107217)) (lf 1106004))) (node (node (node (lf 1630343) (lf 12080971816) (lf 1630343) (lf 1630343)) (node (lf 62126769446953) (lf 8486484153190006341676) (lf 62126769446953) (lf 62126769446953)) (node (lf 9076798002144061571270) (lf 1130512368188047382) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3219847) (lf 7453277323980437848090) (lf 3219847) (lf 3219847))) (node (node (lf 10805715081) (lf 136352327729216) (lf 10805715081) (lf 10805715081)) (node (lf 4094124061) (lf 1117012566435889242) (lf 4094124061) (lf 4094124061)) (node (lf 123710025179345) (lf 1130517868833275972) (lf 123710025179345) (lf 123710025179345)) (node (lf 3178809) (lf 7453367408067613327408) (lf 3178809) (lf 3178809))) (node (node (lf 10478020865789331144716) (lf 837768497206870044) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 5973352517) (lf 8634112159970596012096) (lf 5973352517) (lf 5973352517)) (node (lf 1630363545429098538) (lf 1044926382142177288) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3244399)) (node (node (lf 1035927981128999046) (lf 8486484150990983086120) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 16040714443) (lf 1035951066443448416) (lf 16040714443) (lf 16040714443)) (node (lf 974931) (lf 7453250294686092181516) (lf 974931) (lf 974931)) (lf 981870490002604060)))) (node (node (node (node (lf 548875) (lf 1116987274648551468) (lf 548875) (lf 548875)) (node (lf 58827026571307) (lf 98967590043692) (lf 58827026571307) (lf 58827026571307)) (node (lf 123709085556881) (lf 1130485978969063432) (lf 123709085556881) (lf 123709085556881)) (node (lf 991349) (lf 7453178241490100633620) (lf 991349) (lf 991349))) (node (node (lf 80999653353768227677749252) (lf 128654404042796) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1080969475564830864) (lf 918836590645182522) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 16644776150) (lf 1130494776672829472) (lf 16644776150) (lf 16644776150)) (node (lf 3162383) (lf 7674755349754201849888) (lf 3162383) (lf 3162383))) (node (node (lf 14161240211) (lf 128657222615126) (lf 14161240211) (lf 14161240211)) (node (lf 5033746499) (lf 8634040096878999814198) (lf 5033746499) (lf 5033746499)) (node (lf 195720855199842) (lf 1130534362850115672) (lf 195720855199842) (lf 195720855199842)) (node (lf 3260747) (lf 1044949475913236548) (lf 3260747) (lf 3260747))) (node (node (lf 10625756950164884652048) (lf 9150449837458353291292) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 129207314768067) (lf 1008923970718318676) (lf 129207314768067) (lf 129207314768067)) (node (lf 1957999) (lf 8781532959386884407304) (lf 1957999) (lf 1957999)) (lf 3187075))) (node (node (node (lf 1335443) (lf 136348502523988) (lf 1335443) (lf 1335443)) (node (lf 33538393350187) (lf 8855274919476792344620) (lf 33538393350187) (lf 33538393350187)) (node (lf 14698569923) (lf 666609718516678668) (lf 14698569923) (lf 14698569923)) (node (lf 16712130775) (lf 7453178242589612261398) (lf 16712130775) (lf 16712130775))) (node (node (lf 647185) (lf 105565330604086) (lf 647185) (lf 647185)) (node (lf 3691405335) (lf 1080969475765698624) (lf 3691405335) (lf 3691405335)) (node (lf 1126020317460381850) (lf 1130517866820010022) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3244315) (lf 7969876236634862157862) (lf 3244315) (lf 3244315))) (node (node (lf 100065692762246) (lf 16107044964) (lf 100065692762246) (lf 100065692762246)) (node (lf 6778626117) (lf 8265123232001670463546) (lf 6778626117) (lf 6778626117)) (node (lf 128108608413863) (lf 5903633718300100444168) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391835) (lf 8191327257303536304202) (lf 3391835) (lf 3391835))) (node (node (lf 11476983971) (lf 9150359772062875484200) (lf 11476983971) (lf 11476983971)) (node (lf 114912724082829) (lf 1080992560946430036) (lf 114912724082829) (lf 114912724082829)) (node (lf 131957436268774) (lf 8781623031379431981064) (lf 131957436268774) (lf 131957436268774)) (lf 10470088732))) (node (node (node (lf 1155205) (lf 1117021359509012586) (lf 1155205) (lf 1155205)) (node (lf 1062946280693907596) (lf 981879282807242796) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 135804653084887) (lf 1130534357749841932) (lf 135804653084887) (lf 135804653084887)) (node (lf 25502318652) (lf 7674755344256643710998) (lf 25502318652) (lf 25502318652))) (node (node (lf 3288473613) (lf 128655343566906) (lf 3288473613) (lf 3288473613)) (node (lf 1531963) (lf 136351522422868) (lf 1531963) (lf 1531963)) (node (lf 1008928926708973774) (lf 1130511270421233712) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3195179) (lf 7674728333653995716650) (lf 3195179) (lf 3195179))) (node (node (lf 120409073885339) (lf 810742501396021276) (lf 120409073885339) (lf 120409073885339)) (node (lf 127008023109831) (lf 1035933474257272896) (lf 127008023109831) (lf 127008023109831)) (node (lf 136904835915945) (lf 7231844327605877866504) (lf 136904835915945) (lf 136904835915945)) (lf 3506533)) (node (node (lf 98967590551684) (lf 918826688598081576) (lf 98967590551684) (lf 98967590551684)) (node (lf 5302214727) (lf 8855446081551400173658) (lf 5302214727) (lf 5302214727)) (node (lf 132507057856721) (lf 8781316788803793485836) (lf 132507057856721) (lf 132507057856721)) (lf 15033491552))) (node (node (node (lf 756683911430455428) (lf 11274977320) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 91882494649641645491191824) (lf 1116987273641754668) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 9076798002144061472918) (lf 1130525562327777302) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3318163) (lf 7453376403172240179226) (lf 3318163) (lf 3318163))) (node (node (lf 14027071633) (lf 13691027532) (lf 14027071633) (lf 14027071633)) (node (lf 12953542839) (lf 1117015864970772576) (lf 12953542839) (lf 12953542839)) (node (lf 123709958062288) (lf 1130517868967493702) (lf 123709958062288) (lf 123709958062288)) (node (lf 3309881) (lf 7969885249331675054128) (lf 3309881) (lf 3309881))) (node (node (lf 86322065875085) (lf 1035926880811532316) (lf 86322065875085) (lf 86322065875085)) (node (lf 1477229061658411016) (lf 981896874993287244) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 131407411962059) (lf 7674611221371986198536) (lf 131407411962059) (lf 131407411962059)) (lf 3375473)) (node (node (lf 26940786663433) (lf 8634085125178692206632) (lf 26940786663433) (lf 26940786663433)) (node (lf 8781650092566125297862) (lf 1053968763756265572) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023669) (lf 7969786150348663422988) (lf 2023669) (lf 2023669)) (lf 774711504212951080)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963870384875814966) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90068884478223274941366282) (lf 1116991675178090540) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1008921229322190992) (lf 1130496974085505032) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2007221) (lf 7453232284685629177876) (lf 2007221) (lf 2007221))) (node (node (lf 112710479126669) (lf 12483723322) (lf 112710479126669) (lf 112710479126669)) (node (lf 12550840499) (lf 1035930180957028410) (lf 12550840499) (lf 12550840499)) (node (lf 52232909905947) (lf 1103492970118201376) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293455) (lf 1044953871543894048) (lf 3293455) (lf 3293455))) (node (node (lf 10182981046450943836164) (lf 14630551642) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 13624713411) (lf 7527136375461634375738) (lf 13624713411) (lf 13624713411)) (node (lf 65428391780423) (lf 5460866824533992112136) (lf 65428391780423) (lf 65428391780423)) (node (lf 3457357) (lf 7674755370644922777670) (lf 3457357) (lf 3457357))) (node (node (lf 123708011454621) (lf 8634058096983858167836) (lf 123708011454621) (lf 123708011454621)) (node (lf 8634058123378647646346) (lf 1080981565829988436) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 62129856897103) (lf 8191246156226359771144) (lf 62129856897103) (lf 62129856897103)) (lf 3416479))) (node (node (node (lf 1089541) (lf 1035947770391609434) (lf 1089541) (lf 1089541)) (node (lf 1351112876781576234) (lf 8043645201829859950636) (lf 1351112876781576234) (lf 1351112876781576234)) (node (lf 12544308436063486623764) (lf 1130488178260787212) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16577650871) (lf 7453250300183650320406) (lf 16577650871) (lf 16577650871))) (node (node (lf 647199) (lf 119858981978166) (lf 647199) (lf 647199)) (node (lf 12282388631) (lf 981896881033134156) (lf 12282388631) (lf 12282388631)) (node (lf 6510338139) (lf 1130534359494672422) (lf 6510338139) (lf 6510338139)) (node (lf 3178785) (lf 7969885243834116915238) (lf 3178785) (lf 3178785))) (node (node (lf 1269787) (lf 136354877866086) (lf 1269787) (lf 1269787)) (node (lf 112163408068740) (lf 8634112156672061128762) (lf 112163408068740) (lf 112163408068740)) (node (lf 135805726941383) (lf 7453160220494521352200) (lf 135805726941383) (lf 135805726941383)) (node (lf 3211615) (lf 8781650096957661364312) (lf 3211615) (lf 3211615))) (node (node (lf 15235113123) (lf 1008905283852566568) (lf 15235113123) (lf 15235113123)) (node (lf 130306155323533) (lf 8634058128869695373398) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407344877774) (lf 5682263784414951669772) (lf 131407344877774) (lf 131407344877774)) (lf 1474567))) (node (node (node (lf 1613957) (lf 100066027552796) (lf 1613957) (lf 1613957)) (node (lf 3154468903) (lf 1080958476085788716) (lf 3154468903) (lf 3154468903)) (node (lf 135804250415255) (lf 1130500273425743892) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986864223) (lf 1044949472826228758) (lf 7986864223) (lf 7986864223))) (node (node (lf 5435957257) (lf 12885590080) (lf 5435957257) (lf 5435957257)) (node (lf 1414163272303001626) (lf 1053959972629332054) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 122610177982670) (lf 1130514568956166192) (lf 122610177982670) (lf 122610177982670)) (node (lf 3391789) (lf 7674737340853250474026) (lf 3391789) (lf 3391789))) (node (node (lf 981886983818403978) (lf 7527046286976412385308) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1035945575865442438) (lf 963875880085143616) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 131957033582760) (lf 1044923083607244808) (lf 131957033582760) (lf 131957033582760)) (lf 3424615)) (node (node (lf 88858040197222780681601030) (lf 92365688307752) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449731143) (lf 1080983764853358682) (lf 7449731143) (lf 7449731143)) (node (lf 1085498367919587536) (lf 7453178237092054122508) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 15436144742))) (node (node (node (lf 92368641532038) (lf 131952670539816) (lf 92368641532038) (lf 92368641532038)) (node (lf 132503030833321) (lf 8855491092258906521644) (lf 132503030833321) (lf 132503030833321)) (node (lf 5973401685) (lf 1130496975293464602) (lf 5973401685) (lf 5973401685)) (node (lf 3514795) (lf 7969903251635556663322) (lf 3514795) (lf 3514795))) (node (node (lf 1543675923) (lf 14362001492) (lf 1543675923) (lf 1543675923)) (node (lf 1573046) (lf 1117019163505655910) (lf 1573046) (lf 1573046)) (node (lf 1859683) (lf 1103496271471706186) (lf 1859683) (lf 1859683)) (node (lf 3350935) (lf 1044946176036126768) (lf 3350935) (lf 3350935))) (node (node (lf 87971467575436) (lf 7084387479601361141788) (lf 87971467575436) (lf 87971467575436)) (node (lf 99740291179273090748661770) (lf 8043744298613848326220) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9224444023324234498250) (lf 7305703361494888349704) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3482023)) (node (node (lf 11342766217) (lf 1116985074618499112) (lf 11342766217) (lf 11342766217)) (node (lf 62127843434573) (lf 1117021358502264932) (lf 62127843434573) (lf 62127843434573)) (node (lf 2007219) (lf 1044942875085275148) (lf 2007219) (lf 2007219)) (lf 918826692289069096)))) (node (node (node (node (lf 1335429) (lf 112159246417996) (lf 1335429) (lf 1335429)) (node (lf 129205167038635) (lf 8633895976193365557292) (lf 129205167038635) (lf 129205167038635)) (node (lf 1728595) (lf 909801899371872264) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 8781442893991406600212) (lf 8121147479) (lf 8121147479))) (node (node (lf 6346382602072256233604) (lf 14362771542) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12282388643) (lf 918839889180065856) (lf 12282388643) (lf 12282388643)) (node (lf 1558297154224209946) (lf 1130534359092019232) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162391) (lf 7453277330577507614758) (lf 3162391) (lf 3162391))) (node (node (lf 98966046916740) (lf 136354072559706) (lf 98966046916740) (lf 98966046916740)) (node (lf 14161600707) (lf 8486367067296275890234) (lf 14161600707) (lf 14161600707)) (node (lf 13208400242012121219110) (lf 6493884492663606050824) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3375445) (lf 8781560015069509140550) (lf 3375445) (lf 3375445))) (node (node (lf 123158188531868) (lf 6862963506918730334248) (lf 123158188531868) (lf 123158188531868)) (node (lf 44535388921869) (lf 1117012562409111636) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449960495) (lf 1044946173351772168) (lf 7449960495) (lf 7449960495)) (lf 3539325))) (node (node (node (lf 1409392645) (lf 126452897726564) (lf 1409392645) (lf 1409392645)) (node (lf 97318390292621) (lf 8633941012189639344172) (lf 97318390292621) (lf 97318390292621)) (node (lf 48934106488855) (lf 1130496974353940492) (lf 48934106488855) (lf 48934106488855)) (node (lf 1121531563521933528) (lf 7453367393773962166294) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1187975) (lf 131953610063926) (lf 1187975) (lf 1187975)) (node (lf 1107986125593821334) (lf 1117004869854494796) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6376087631) (lf 909820591069544490) (lf 6376087631) (lf 6376087631)) (node (lf 3293473) (lf 1044946175365038118) (lf 3293473) (lf 3293473))) (node (node (lf 50031738707987) (lf 6346436651858344083484) (lf 50031738707987) (lf 50031738707987)) (node (lf 1630279) (lf 7896125303430559924288) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394310) (lf 1044917586049024008) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3440993)) (node (node (lf 12148121769) (lf 837761896379007016) (lf 12148121769) (lf 12148121769)) (node (lf 1062963875027697804) (lf 9150593984532266614870) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 202317723713584) (lf 6493920523659648335884) (lf 202317723713584) (lf 202317723713584)) (lf 12214919222))) (node (node (node (lf 581639) (lf 10469802012) (lf 581639) (lf 581639)) (node (lf 35737416605737) (lf 8634040091381441675308) (lf 35737416605737) (lf 35737416605737)) (node (lf 135804653068487) (lf 1130488178931875862) (lf 135804653068487) (lf 135804653068487)) (node (lf 25636487262) (lf 8191075029336124031002) (lf 25636487262) (lf 25636487262))) (node (node (lf 9731940489) (lf 12885721152) (lf 9731940489) (lf 9731940489)) (node (lf 12550758555) (lf 119858847842394) (lf 12550758555) (lf 12550758555)) (node (lf 53332689952801) (lf 138004279984176) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211569) (lf 8191264189316566958122) (lf 3211569) (lf 3211569))) (node (node (lf 18143888236565) (lf 8486276978811053899804) (lf 18143888236565) (lf 18143888236565)) (node (lf 4765294601) (lf 9150566950839874437184) (lf 4765294601) (lf 4765294601)) (node (lf 1925227) (lf 7453232278088559411208) (lf 1925227) (lf 1925227)) (lf 3441003)) (node (node (lf 127005875314855) (lf 8043744278822639026216) (lf 127005875314855) (lf 127005875314855)) (node (lf 14966989007) (lf 9150621008329054142554) (lf 14966989007) (lf 14966989007)) (node (lf 1085497268139327664) (lf 6494001588452941152268) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 16644104312))) (node (node (node (lf 352267) (lf 102266124582956) (lf 352267) (lf 352267)) (node (lf 106114751733905) (lf 100067638411318) (lf 106114751733905) (lf 106114751733905)) (node (lf 8120901719) (lf 909811794976522266) (lf 8120901719) (lf 8120901719)) (node (lf 3227913) (lf 1044953871141240858) (lf 3227913) (lf 3227913))) (node (node (lf 10134659219) (lf 15435874388) (lf 10134659219) (lf 10134659219)) (node (lf 4362575905) (lf 7084387493895012302902) (lf 4362575905) (lf 4362575905)) (node (lf 6913024067) (lf 134705745313866) (lf 6913024067) (lf 6913024067)) (node (lf 3211591) (lf 1071984266475061296) (lf 3211591) (lf 3211591))) (node (node (lf 2214846487) (lf 9150422815860589019164) (lf 2214846487) (lf 2214846487)) (node (lf 120410416455883) (lf 9150593979034708475980) (lf 120410416455883) (lf 120410416455883)) (node (lf 9224444022773874507946) (lf 8191147077034557440008) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3473779)) (node (node (lf 128104447402121) (lf 8855491090059883266088) (lf 128104447402121) (lf 128104447402121)) (node (lf 7583965261) (lf 9150666050922397696102) (lf 7583965261) (lf 7583965261)) (node (lf 2023603) (lf 1044943974596919308) (lf 2023603) (lf 2023603)) (lf 92368305684520))))))
set_option maxRecDepth 524288 in
private def p33219 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x95c0d2805d0556327c805864d0eae032417a82fb060e063407486b7185a198c0f886c103ad1d5e8168ccb01261f947fc81fb057232dc12b805d193e402c81c807f0eae410a3f2c64d0c92020c04281770fd208443f250438c9a0bd406382fb20830f1481fc18d207b02ec815d0030d6d1d5e64f9039019a034c81541fb9ff20aac64f900b2072193430285f918e2016c15f82f505f60c1c3ab81230d3e198c35b9001031a032406680d3189e30b40fd804500e540060ae903b191a40040b080e3189d40ee326864b02af02140ab5001a00205840418c4ea07318142fc806300ca40de15f8ff8a06b03fc097503380ba07bc09181d70d4b1a943b486c6a063048c036902f8d3e1e3c33d469b8f221a6a049c09303d6072404981eb0c0a17c415480530396069c65b81ed03e230b47b38ce08127192c443902d0126332a816c64d0c924066043822681273f8480c902f1a2601fc17d806310ca193417c82ab057232dc02e81a504ae075c36086c50cc619a436e86930126338481682688127024c13f8305193e40c406383c507be02ec06d8d08a063327c0418085189e05dc64681610fc540be03f8fe12032018c049864d1ffa0be415582b9196e01740d2825703ae1b143348693017603248168305193e033406d8c4f1a12020c05980c7191a0f6c24c8d02a05b03240318ce1019e0354815cc4f185a40a60228070a04f0ebc1ca502581ba342280cc64d20320bd23abc0f501f61d5a811cf5d1a11406617d8c710126193417c82ab203a323407d901920413e0e0448f82a043016c091501985f6406280fcfb5018d407602d864d0c9602140ad80f52037048c80cc69f0cc61b9c164501583ae404633786c8a01b0b8c3275009832e13ca7f5c7a50ebb1e5c3ae41d18d9202ec33786968167193432590088127193405980b52016327c80a8c8d030631c40e8900d05f20bd436e82ab05720c143318cb719c21b040eb90110126068c66587ef044507468058c9f202a32340c18c7100c607ac80c81d1025e0ae465b81f1185a014c7f541d183d618142f882a90393072400f81d0a03307ac80bc01d005e072a80ad00b193e02c4055864d0c9602140ab815b02d605740b680f518ba313c01f808f20271a24334869d022940368058c9f016a02ac32682f505f60c141348ce0a0171934325817d02fe323463880852011024e32681eb05ea0bec17c82ab016a02c4055864b0c92097413483070dba1b7c33186670d821a1c80680c3044e402c6658d1307be0f946848d03202232dc15c8c71030632340ab816b02da3174627839f007e024a808c0b50166403e0d281d6a01b192c8068c8d030606146388d1309ae3d7422884611a12343c1b08cf4a01b192c042900d2016134c689500d8c9a192c0ab815b032e041c64f817f18e1402e326864b030e06146388c8d2013041c0ad500784d2401605d86dd20071e3c347500182ba057c0b08c5d189e3ffe026809e9ffb192c32483d507a23fee67a8fa11a053fe632682f89fef01940d381e280eb018403a4ff580ca3fce0d381e49fe31ea43bac5bf0ceb19d43ba4fef81d23fb618382f49e8f186c32d8f470c751d5e7f48c8c8ce71e843d386790ce61dbc3ab85bf03da147a442c47f11093fae073806e9fd319343258fe7810a056a7f2c3e909dd3f8e30285f9057d3f8632682f49fbf194432482810bb2177c1f085b69fbb06c40d9860c8cef19dc3c64fdb8c3a18ea7ecc61b0cb93f5e31d860f0ce21e127e8c6171fa13f5633c8fd38f26193a314c79509c1110e314834308853f4614a82a89f9f18c432147958e7a19c633887950c9d18fe30a863e9f9b3e1c01a4fcb809e072a7e4c6270cb93f1e27087210f2e1cf2321c6150c851df63be85ec9f8b10442ed47238f121c8a7e1c3df0baa031c07783069f8318542a5862d0c813efe38f872d8f461cb231fc54b0c7d3ef60cb84f48e531e8c3944fbb850a031a7dcc02f0062142a7dbc097032a05da7dac193012e05da7d9c6010be619527d8c6590b7a10763d087a30edd105620a80c108393ebe3098477084210d27d6c01d00620cda0d5c1ab03520b827d5c2e11f53021c0d482249f470fa47d14fa788c211640884fa580c2081403a4fa3889a133a7d0c08907c60c741cc4f9f8a4618327cec26d1f371b047ccc78f0db90b8632682e09f2f0fa423084ce9f2b03040ce4f9386c23662381c7031f231da43524f8f86a6148c296860c9f1b030c06280349f1718442888f898c9e1d2c3c487989f0f06ac0d6860c9f0b019c1f183509f070f941cc4f8180c203bc0384f7f81ce066a2ebc5d71efb0fb40634f7b8bf6181c2354f7987be133a7bbc0e703393dd60738f7380c201c27b8c4951eba3d927b7c0ff0239191e30a86469edb13ac7b5c3df08353da62ae85570c5a190a7b3c06101d20804039446f80c20814039446988de17f42344f65984612646144f5981120c5c7ac4f6387ba3d86033831506a53d7e03080eb00e53d7627583df09a53d6e03080eb00e13d661d583db07213d5e1ee83509eab180c2fa86549ea71e8c3c94f518f0a1d263cb8748846f08dc7a7c64f0db21ddc3cd4f4d8b1619527a5c37309413d2629d8f3e9e8f1e0c7a2c7a30f413d0e17582ed148126364c682e912c53d0613185c29e7f06bc0f44f3d896a109c24d4f3b84c608da31dc60f0c75) (ReplayFast.packedGroup 6 0x315c844906098af016c83d4c4d8c960f341ec8cc51eba331a4e2c0f501f63fa463b406f8c9a3fb462b809304b201fc8328ceb205a0194328864d0c920bd417c82ab057201bc61a8c4d20ee176c62485bb20f230340f989ff0422271283bc64b1eba312c1ec818720ea30340248f5ea0eb016c06a81f301761a3c34986630cd219ec3518fc380da000c0914c4d80b60bec12c807f1f8641d462480ef20ee07cc6268c0ca0ef19243f789ab018e15841ed8c46989b3134237c04908dd41d606e83cd20ed09be13780ba9f871944325818718963d742ed8c490b762242037c2fb04b201fc03286510c96192411880cf00de423c3f789ab134641d42c984c1135a31bc2ec8fc30bb5423e032906f20f3039c0248072a0eb19244d587eb0b3a401a037c0cf04620bec03f806500b641d409b8183211e07cc03780ef01ce41e41e68c2480df033c118825900fe192484880c700360224405856100de308a848c0fb0306016c1e2907aa0eb033c0329089211e07cc60880e7009241d2847c2fb0ca219243f789ab0b2616744d680090bb2176c7e1906ca11b023c13486870f221b7a62bc09320ca33ac032864d1882408c17c82ab0572315c632805b04b201fc3258f5d19b203441e6908918f2418c845c0fb20f5422630285f12111315e632825900fe18142f88cdd07b2315c63c90899fd240ec0b5801d005e0aa40e34c57830e016c07d908b0d46422433481630d26315c05d80c901963064023806ea117061c81050898d421a8c33386690d5a1a4c0a180bb093203240688cd719b2421e04483db018d421683f80baa0f741ec05d50838f021a8a840c301192941fe351907d8f021a4a83dc69520e73e44091506b83e630aa832d05b034e013c041905500ca024c32682f505f2031c17d830705560ae41e2905320ca08b4834906b03d60794839907520f632e4632825900b603ec0398c1902461a8c334869300d602ea83dc1eb078a019430085f920f614fc1ee807320de016c0f99078a0f707ac032852f00e641bc0f9805b078a192c32486030bf2307460b907907b60f7c7b88c2308e230a42b08441176d41e612a9067184a41de05d85bb04df1a5c137866f8cde1b8a83ac1eb18f207cc0398c10a0e707ac831807320de060c838c1f3182141be0f98c0ea0d71944326864b0c9241ac830906320da3d741f285db20de060c6368c6b0b76158459d813d17c141be3248c85190616ec2b089ff03f2322a836d06d1912061c62f506d83060614637506b8556406c83483c5034e019430085f90012037406a906b182e33140fb846f07ba14fc0f2506b81aa41ac0fb81f9185541ae06a80650c9619240398c1120ce0f6c7b88c230ac227a2004c2550c96192413490070dba002402d805f0cc6318c63386cd1f42085c2b08c6aa0d301f403f8c76a0cf037406a8c24a0cb069c02786050be23ffc15481cea0c731e40c18c64a0c331dc0c18c62a03731e463280fb20353ffe04181711ffd406e02d901aa0bf1c2c1bb469f8f1e1a7a801c06d0176400c33d505d8ed21ac282dc64d01c23fb282cc64d0422166c4e050578c9226ac2cd89a8a0ab193432481af0455412e15582fb209140962338130996f0f140634c7184a6017432680bb200e1a4c17d866905e61b1415581d698bb403c17d82ab05e5313e0f581e30556048a0a3c1830245024e32682f5189e409464f9053191a3fe41558093048e33848258c2d01aa01641218ccb04a201fc0418147045a0bec81c81f318ba031c33183c50d82401c8078183196e0ae4638505382da40ea62ec1f301aa016433d86dd04d20bec0cd817118ba414601d806ca097313c0278061028e01c2824c2691f36075a822c78f0d8140960c48c4f0126091c811c64d1fd9402e030806e989f024c675904f193e313c116864d05ea0bec805815d02c240ec646500b819a402c03d818d0d72199c343808f006e00e47b38c2c9a1f1e443564ceb8ca21934324824f075f021c0fd4147812619443268649017a0bd413c8147049e07ee0d4822a828f024c32682f504f203841834093a05a332c04981fb209e33841188c4f01c240b466581fb209e33840498231189e020c027809f02da32340ae8093205a332c0fd904f19c208c46278083009e027c0b88c5d0146094403f864b01f240940a38c7100b6060c82481230d4619a434980bb075e3ff46818d13078e408a0a3c093205a332c0fd904f19c208c46278083009e027c051864b028e0ebc68184991a263d746848ceb08a2343c1b0846119e933ae326864b09a2065c17a43af8c9619241d743b18f1e1bf20a3cce10462313c3258649028e340c1d7cfa107620ebc67a8ceb06b63422387c0bb0d5a19ae3c88690828f33841188c4f02e2317407c839b00fe192c32490451a120f1c825870f0cd61ac40a382111235412e03f864d0c960de410888c8a08b0e6c3258f5d076a344c6758ffd030a4112812c1fb209e3384049902d1996192c8128d0301ba34247ae8d130932412a827c64d209b0c1417a504b8ca2192c670823104ca03546278c2d009e11bc2ec891ca04b193417a808903f640e418280c719c20f6c81250498c9a411e15582f8a08b0c340a183750d621da4387501580fe0944180900181b240fa0fdcc9f0c9a07ec8008fec9fdf405434b47578c9a3fba0fdd02d19963fe40fd82b9196e)) (q (ReplayFast.packedGroup 6 0x1524059809300de09540f580e5204e42843b18999195a069440586c30cce1b3c10b85931336428c49a49998c9a192c3248561166e2f6c5f782d102763e2c4cc832f013a2e1a3b1c65104aa07ac326864b0c9216e42ec8551040a24d42b08b3717b62fbc5fe85a5093218443b18fd90cc61e8436e867904d61e4c8064935995a308c40580d51f39085665d899500fe00242fc86010a9202cc03781eb01261944326864b0c92299c5158a71126a08542b0859d0bb603948138cad190604f409d8c7112be036406a90a31ee2326265dc99500fe002483985f90c021524059809300de09540f58ceb204a42748558231019e32ea855c07f187a30dc61d880b01b205f40e8509d8c9619241e283cd07b20f5c8508c4319de33c404483950462134c2068934a04b01bc049864b204a42741e683d907ae33bc7ae8cf0a04b02cc031864b0c0617e406480dd01aa033c6248c0d1eba428c0388f77003a13b4812509d99d6265403f800920e617e430085490166024c037825503d61934325909d01820bd465d81990462134c84d509d99d6265400485f90c021524059806f03d6024c328909d0bb624d41188c43186e31242dd83631336428c60649358c9229c42c98934a13b01fc83980b304aa192c7ae909b046232ea84dc07f187a30dc625909b101532ee12a864d0c9619245338a2b14e2164c7f14995801241cc2fc86010a9202cc049806f04aa07ac32590ab2036328463b8cbd182e0f5c06a90ad187e00e41b1835f198a32ec7ac8cc3132a03bc7ae909d198e126441b4995987e31dc834864b0c9205dc6488161215e26641b98994a15f05f40b080bb01221a3c3c78684a15b42b4855901b182e32f4041836306be331465d80e5076a014405150ada156406c60b8cbd19d6013c1b1835f198a32ec1da833ca03719343248087044e406c67550ab80c6193432490a7010e089c1158ceb003e037c03850a98106011404f50a7840a3322852c64d0c92164c59b499b8c9a192c5ee8b390276266a851c06300e201140238178a04f0f6c81350a187a60f5c676509f8cd204f484b509d816631dc83480630c9a0be406382ab07be076c663909b8d8a061484cc669212f1a4c05d50958f021c027f1c0b30c9a0bd417c82fb055609c436e86630d1e1b0405d81db1fc5424e326864917f62ce4108826ca0e7017402f8ca69fc704f463a480b834a0762037c009012601bc7f180c920e6018c814880a99b7018c038480b9946406c65c81a5016631e406480a90106096c0f5864d0c96306406980d7192633647ae8cdd009e202c33386c3208e336a405c083186a1b3c385880b204e335c2b08499042e0de411690918736028a813c0830c96192481350739fc602ac03780930012328c12d805d03d6319480d8cb9034a424460c80d31926414c1588c7903ae03ec83986c6a12301bc7f1907b819241e60309028a0cb084459c50238c9a18142fc82bf060e0bca80ec30f08820d1a404c64b10113f8e0048ca3012601bc80d8cb9034a020c7f18c3504b601740f5864d0c96192430286010bf20be4155903920b60afc0eb80c701661b1463c86690d2602ec0c28cdd07d20f942a48cd119ae146c2b08b37027a2f6a80dc0830c9a192412182269fc71934324807d00fe31e465c8fe91f0300bc1154cdb80ba193432481d7201e068c1158cb8938b414c649480988c2135a037cff90012024c0378cd9194633ac8168cb9034a096c0f5805d0556075c36286690d261b0c333870b188201ec61a86050bf2202405d80cd1926271415f4c358c9619241e983d714e7335c7d08cd0938b02cc63c806319d640b465c8c4100f6192c7ae80ef19ba0f6405d80cb1832202c063801b1f01202e1ec83db07ba335c6688561061e12641bd48098c963f8c0598c79030a05f466e8f5d192501be6518ceb205a32e40d2825b03d6017415581d70d8a19a43498c4100f603441e680bb1fc602cc63c818502fa33740378c9281670214059406f80f60f3436186670e1601bc1f283e919ae33442b0839f061e0dda037c64b09a6135c274846119b60d84668400981261944326864b0c924194675806f138a002417a82f90572077c1838809188231948318187207633740cb8f5d09a633641f28cd7077e15841cf88f090130c1c17d80ab04b201fc0f580650c96202c118880904d21b7436f86630cce1b343438a731eba03bc83680c7207605ac1ed815d011e001401f82170ac2316a539c6510bb624d42dd81f91a0d24d63248a730b3629da405c3070ca2192c3248c35030e312c7ae85db189216ec49a859b1271002604989c504b201fc03781eb20ca33ac81680650c9a192c81182f505f20bec15582b903be406c0048c3503ee303483a83cd07b231247ae8c4a80130bec325823100120f141e683d91012031c077819909a63412404c6491016166c404501b98ca07ac80e901aa0ef016c01c80cb2005406e0f5901a9fdb011c7ba400980fe08c40678008989b3e8467849c580de4194675902d012632e461f89c5204601ec12a864d189a0be415582b918c641d40fb8c16938b4194675902d187e32e404986510c9a192c17a82f90572408c6319061030e40ec66381971eba134c2ed8cc507ca16ec1df8cc3073e23ca037d06519d640b4049864d00de32e461f825500f6033c81182f905560ae463189c5189a) (ReplayFast.packedGroup 6 0x2ec83f812a93371b7413849958f461bc2343c0ef09da0682333c3170785145e0d2805d0c9a085c36686cf0cc6199c36e86c318ba09a2179c17f030631ca037c06f0012085632686050bf20afc17c406fa03608540598093001241a44ca85170a320bcc656859b00dd09b63c8868684334014136406f801201bc4cd8093196a165410c499b81ba033c65790271879086604980090c92192c7d08ca707ae41cc037825503d619444cd826d0dba198c10c8a6917c233ac81385da933719243258fa1194e08c461e8205204e30541b18cae85e7024c00480b3042a145c28c899520d201bc12a81eb0c9a192c324805d05e63e843b18d0119fa0f640c282051846035405d868f0d26198c33486dd0d8a20e64cd900e85e7024c28d81a500ba01bc12a81eb0c9a33b441c8b33042e1b3436786630cce1b74361900f05560bcc17d826b04d216ec0678cef204e310a599c59b012520e6049851b19e601bc12a81eb0ca208c46218205204e176c6779067079a16ec2cd81a500ba1934325864917c22cec812813d0cc602ec36e869304e219a417d86c505e61cde155900e8a33192c3248c751906146c7d08c7c8a2f265405982150a26002404986510c9619242b0851718ea146c6458c7d0ec632241028c110b2a14642ed8be1097a12dc5e38beb08aa13ba28cc06307ba3d8c1ab8c7b08aa0dac64345178126265410a806f0012146405990690ac21cdc6598763194e145c60385610c9a1924806822f05a228b40df8a988e6f0f4c28982550ca2192c3248185093216545f085db17aa1cdc6538f63194a0cc45cd47378c96192441c830f06860dec38586670d221cdc05d84c50192036406a84d9191e30548518f7684331a3c3668219027a02ec10280d5182914660498995016641a410a806f0a32146c5998b67045e4034604876318151de62f6864f1ea61de2812c68f0d9a02ec09e821aa01b339432e4f718c1e3f64672c64f1ea61e8233cc7470cf21e8432e4cbb9e8a1d1a62dccef0ec634125fdcf7118252d9e0d2805d0ac209540f5864d042e1b3436786630cce1b74361900f05560bcc17d859504d52cce10a80930a2a26542b086510c9a192c3248499166616541688be10bb215445f18bd50c1e26667c4850e8f331e643274995816641a410a809300de09540f580090c9a192c3248ca118ee017428d8cbd1f421d8c4ca8cc3198e0f4c0c2849901761a3c34886930cc6199c33486dd0e161b144cc81d713370aac17982fb0b2a09c24ccc6490c96146c65e8fa119860f4c00a859b06f50996027809e842b02cc049806f04aa07ac004864b0c9208547d0876304ca406c6508cc718ee330c1ec87658102265402e8763198e19340c287650176401c34982fb0cd20bcc36282ab03b5265603180c901aa033c60b9029187d1d963b18cc7030a020402e80b3045a12ec05d80c901aa033c60b8c3f214642a225dc05d0c9a1a4c33486c5208e076a132c2150ec602cc049806f04aa07ac0048265097615844268c750eca32ca426c07f00ba069440582170d8621163c886ce8ecb024c00481eb00de085413284bb0ac2192c324849914d206fc571459987ba031a25dc07f0ec619243258fa10166018c6418cad19fa06140d283d918e2032406a80cf184640a4623426580fe1d8c324864b1f4202cc12a81eb045a08c42cc85b90b76098c13284bb190632b467e818500ba202c1ec81d08d5b41f436244bb83d6192c32483d30ac21d9425d805d0d5a20e225dc1eb07a615843b2807f0c96192484d8083097619a4362880b195e31d407283dd0932013c20d8b5d013e1d9e0cb83068977020c32586490d2602ec0c284bb030213046428bcd18e62d7402780e5032e027a3b2c07f189632cc6828083009e017407280a310160e6c1da86c319d2199c186905e8b331d8c059825503d616641e985610b4a1d9c33486c50eca32cc404c05d10151d960f586510c96192440485d90a9a21143b28bda9013192c324884d17c21d9640586ad893231d22ccc231045a01fc3b186490c963e840598255188e320c6568cfd00ba202c02783d9030a1b0c36286670cd21ab434987670176169406e82110b3233e23b1c3e91011166604186490c963e840598c8304aa03941ee809f1012057467e83d9030a02ec0a080d901f232647ff8c5a842b02cc049806f04aa07ac00486510c0217e42a489951976020c10a822d045e16643b185d90bb6039481387650ac233b402782050146308c1da835f19c91d96850807f20e619242d28bef0eca1d9c33386690e161b144058ca7195a0c3c1bb832f1f151666116807f20e609540f5864b0c9216ec852826304ca08445b38bdb133216640729027133602ec09e84c119122f767ae83069337020c03f90730d221a4c33386690e161b144058ca7195a0c3c1bb804f2121266603f9073195e33bc642880b07ae427c36247638c9a19248328bfa842b32ec4ca807f001241cc2fc86010a9202cc049806f04aa07ac328821518ea069440586c10d86198c33386dd0d9e085c2b08c83204e176c64280dd0b76424a10ac651132a085465d807f001241cc2fc86010a92024c037825503d61d8c2ed89990b7632bc0d2880b0d86199c3678593042d266605982550c9a192c324899b17f62f7459c8095214616748338fe28ec7265410a8cbb00fe002483985f90c02))) (q (q (ReplayFast.packedGroup 6 0x9c23bdc7970ef617b2853c0d52061428e3c086a31915427e06981ef04a640c284ec4df08822caa84dc53b0b6d2cee3258649167540c602c8fc30e721b240eb8011000a40c27e1c0590d061a9c7e14ffd87b23ff2849c6ad03b5423e7ea8c90a113091c839c5d5051540ae26f80bb20560642357d0830d5d41c639c86d4a0cf192432683af19713f560d48fd4a0bf018c2288130a0af1bdc3834fff81061924326823f044d3fce34880ba9fc740ec1794fdf810e41527eac6490c9a021c11e822897ab2f540c64c8b81f6048a25ac427096a12725c0cbd306e62e02629cfe9020205ea379c7970de529c602c80d302fe063409189ada1061aea3ecc7690da517c630280710be226b2038c0710fb231e48388a7118a601c40f590288fb329c4629807103d61f64030804701d201ca3eccff900e207ac60880591fc20bec827903918e607c40698c751916069c15c81e518be0bcc297852b18fa32341eb8ff90556192c32487d912361f6c82a8c7704b202ec34786930f1e1e0435b86a3032204a426c84b71f3310f42688c889ecb0d8c63e4f5f8daa1ce43464c5181c6091c14342658106038c123826494ef413c63c4a71822629c432488a894e317c430282a894bb17342d946778cee1c9a4d5d04f0be218147ce8fe920a60aa4017801d19d6071a4d1c7a50e5f1e5c39747878f121e1a390c69701751bc662f8f9d18a11b363cb872080e301c432488748a2f194432480c70b6616dc072854d0bbd0b663668f9904d101c632682f50de20b644d18c7920be31d4129805d00e233ac041806f0c92193417d903920b60be406382ab07ce0f846418c850102037428b826918ee1b84115878103461b140eb49a38ca2192432680851fd20bd401783070456414c127888e8de30b6430285f90c92193437880b31ff20bd415f82730502077c53b85af134629c2378c2d90c923f841398281205a29dc63b86f103fa322a378c64918ea095c42685130b2a16bc04942d985b21bc23c9c651081a176a378c6490c9a233a16cca5d05b21bc43d1879305ca26aa602c625097219724d5cc050c9d0b6617282d705b20a4c10689aa986f267c18349ab935629746088f3d186e08c41008c789e7b01145fdc0df1ee526ae3268a5d05ea016417d89ab05921bb43b486c7201e07d463a49ab845a31e41188c370be218143248307133e26aa52ec5f10c0a26b63248f9d13570aa445449a38b2a024a4d0c0b30c0a17e4324864d04ba01bc17c82f51fbe0afa4cfc0e11ffd1fb616b87eb9faa1bc23d0c64907c217242d947578f461e847ec44bfa05a09742f8864b0c0a18042fc86510c92193403884bf0126002412a8757133e268c4d587ed0fd6415c2c9859d0a8215244d68fa10bb6268452e89a51f3a0aa44ce4a5d827a086406a80d917f5269663b85611905268626d846e8eaf097425f800900e2268226dc0e70ead12fe03884db097e26860f681f3182a24fe02480748fdf3d94608456388020dcc67c44bfa05a17e4302864d05f2136c15f80b320d2203412e82f5060e0bec03890390c9619244cf89a30fde1fac2b185b70b66031c28985b90192064c0cc8fe3127e134c25f813b1911158e1e283e707c20fb4260900701ba341467c84991909130609e84c11911136e32682f505f201c481c902d05723fcc12e83070b1e17c42fc853b0a5619043888563211e09743888d1120d6180c2fc84710be219042c7864b13420f8426d8a6b097a298226dcd1119e6341c7a3844108e6136c2778a5c9343039c32886490b66031c2ef801b1ebd158e4d7860f0c36196c3d287970e5e1dec2b147118c9619443248f5d07da177c2d945638c9226ac32589a30c9a267c12e83070bf2180c23889a1097a331c2b190891911158e213813b05a624fc2f681970ac63cf44d2426f81f62cca038c64d05f240b482f825d00de40e430285f90c92193415582bf05ea0bec183826f07d616dc294820901ce0124038426f816641a440681eb20e609bc06480af019e0374849909b01860f9c1f083ed20ce32bc6248c851a0a33e4677900f008a028c18784990d920e6c39c871106e9426e30085f90c9216dc2d9854d0a89424e61f8cc5010641f61f080c6901b09441298ca084df41cc059906903d618042fc82690dc21e04362880d214e403c63a826f040a1512137c6490b6e09bc1f6907c901b07ac13486e10f021b14839906904ba1924104880d03b6403c2898c17197a16bc2e4909186c63312406d0730c9231d46538c15101a16e42d983c507da401c83ec185196520361b18caf01de17241f0880d018d41961f684d2a0bf097403786490c9a3f8417c8fdf83be16bc0fc8fdea053011c03a4b3b87aa0f4459d502581be42a27cec1011fd109be32485af0b6e16e41e2826e9017094c02e8649034a31c41e285b70b66144c2dc8f9d1015406e64c817f18d50bce1798c5f02fa31827d2cc9102fa05fc63b80b318c519ae10b80bb0cd61b3a7bbc78f0d9920e60248fa48cd3192c3248cc31f4232f2331c05d04aa02ec34986690d8a1a3c33186dd0c9a20e44054f53810e19343248227045608b40d18c70990f0bec1384c5d834a146c0ee4c0b80ba403c0ed851b1979302605d8c078d5a403a5f5c7810d892f5635d867f8f0219fa5e3c05d03de41425b3c64b0c920f4c1eb8b3b995a3e846534b3380b6) (ReplayFast.packedGroup 6 0x16432680bb0d261e0435181fb19660be415582b9103b322c63741fb84b20f5c03e8059034a253428d8ce903a104fe0fd881d027d33a60f78cdc903b19243258fa119e20d7c1b18ce91eb2341209fc1fb027e034c06a881c966f1524260c51b166d04fe09f81fb1a2633f41e9807d026e016432683af198e09642b084c119660be415582b920da422c85e44c1827e07ec68983af198e096403e81370c9219344a68cdd00de07bc33184c11385253603e80590c9a413c17c8c9d055605f47f7481d99ba413c64e41fb827e253440e81fb01a6035c652800883f704fc40e8009027e3ff403e818503f6253440e809304b2016405d86930f021a8c347878f0d6e19346658d1105f20aac15c8d01991631b240ec94d103a333e06980d501ae3404652cccb209e326a40ec1fb027e024c12c86490c9625347d080891ffa061403e805901761a3c349878f0f021a143628d03194a0d8c66790271eb20f6c1ca83990736009c063881d01de146c8558c8e994b024c6538ca519a1340e09f8ffd00fa06140fd809304b2016405d86930f021b14347878f0d6e1924325894d1f42332c6818d118c92192c7d0864d096e0d8c17a904f05f6064464a4d03999e33ba665c0890c9619246654ccf84b201643268caf034a146c17c82ab03b9332e1ed80f1165b431c1cc41fb8c92192c4a68fa1027e3ff40c2807d0bf21934301809303f63f7c85c82f905ea002466782ab05720bec8278c6308e2324407d844114e22ccc09d859f165907ee665894d011207ea665c6490c9625347d0813f1ffa061403e80591996328412d8ccf21321b1412d864d05f20aac0f88c0a9a03250c8138cd8999f0224324864d0192035406580d7217e08ac01280c707b633647ff8c48929b04fc24c8d03075e330c12c8ffd030a01f402c894d017631c606980d518e232624a6c13f0932340c1d78cc304b2061402c864d0d261e0435186c5129932960f78662929b0be41558ca5129a32b2652c05903e2403a0fdc6490c9a07ea620c67f0da12cae04483e70c9619241cc80270dc71b8c2d9413f96560f8409f86490b6617246884b2b827e34145958c40989707bc1388f9b201d310632485b7027e0d8c67885291a212cae09f8d0507d60d8c678494d8572322c85e494381aa032c620481d80b21b141af8ca5199e06940f781d8827f1264324813f07c216cc2e48d010a2f192c3248942827f192c3288649165604fc0448516827f192459585b70b6604fc6258499030a01f4326894d19f20bd485e80fb2066413c7e184f31932137c40e50338c9a0be415586510bbe335c2958251195a06948194fc3a0723eea595c13f189612640c2807d0bf2193430183c507d60f9c676894d19f20be423890bd01ae0aac07d8441096e2ccc595825109e631c68278cd6989712640c2807d0c92312c2d98c71218a416a638c6490c9a33e466182f501ae0f2c0439055044e32b413d8cd703de3d4a625c6490c9a030c1f381fb1985250e0448399004e1b8e3258649011231c41ca43af8c9219341d7413f827a04ec09f8943189631bc03e86490c9a0be417a82ab05f629c464e8215209e3f7c66e8cc701aa07cc1288fc320ea1ce41e286e30b6616e41384c4b98960f8432586490b664244044839507321044863c027018d424662583e10c9216cc2e484991a01312e32886491896022432583e70a2f0e541cc8317078600840138033018e026407185170395416e8488668989712644a1813f027604f403e864d217a33e417c82f507960aac17d8a71193208548278fdf19ae330c4a3c25120e9250e09d813d00b219243268063128e0be417a82ab05720bec65981f112860f842d985b70b72173428990c719b9250e0f8864d05f20aac17a80590c9619443248d0501ae250c82d8cfc9287341403e83c71286331c12b8c08928734141e3837100fa04dc32886490c9a021c1138f5319ba3ffc827827318960efc0bb839f1285251e32586490932251c86187a11f423402863c0d504a642a24a3c64d00c60bd424c813d00fa192c3288649128e253482dc08907ce0e541cc80c70b660c5c142905b0785253667c83cb218d251e4a68499027604f44a390b90796431467c494d867e2534861c3e10c0217e4324864d0f420be42db82b90a89253609e813b09320cfc1ea90c30ca2192403e813d09320f5486380890c960f9c1ca8399062e0f0c031894ca18f01643268cf901ae0be415582b9195a095c7f7c1a503e23fbc05d50c380c6192c324894707c2430c6618089072a16cc638c411018d251e031864b0ca219244a3808907ce0e541cc83170786253606380e320b5251e03e81370ca219243268cc319f2021c82a822705ea035c1158cad045a068c0f88c7119ae3ffc13d904f04e605dc1df894d09e6251c2008942a18b19340438649045600cc32583e70731430e1f086010bf2192404390550b6616dc2e48544a18319242d9909b19a2173467750bf998e30fc6628499204e330a34cc699017542f6637849918d542ee33483d319953fee32586491ff542e63348499198d323602c8124934b17c44d28c8ca16f15841bd509b8c92426a85ac441166542868508cf5079e340a859c68f017542c68348c77034a0742857ccdf0a523342856c36319b131366268cfca15701f46528c3d007a058404841d183a20762854c1db1f36)) (q (ReplayFast.packedGroup 6 0x96c05d868f0d261e3c3c0867b0d8a302e0f8806d000a075a4a6c25b00fa016405d86930f021b1461e864d05ea0bec605894d075e331a61ec64d05f20aac827805903e2403c8474c0b80fa016412d902a93cb413c64784c1012603040619039027201f402c80bb20861a440b08791187a1c2c7ff90b71941251632682f9055601f402c825b0a3607c453144c18186193417c82ab05ea413c09c807d026e0164325864907da0f845ee89e5195e326c0f884c114c6095c8198cc501160584113817704e62512531d0930175279682783ed07c213cc1f580c30c9a0bd409c864b0c920d8c6788ca7192a137c0f88b2f179a2794139822714c6084465e4bdd830a05f464e4b3784ae403a52ecc9113ff137c0c847c18c9229723d8c3c50c96192468185b31f42173468283d119f11c4607885168983192428984c10b5d198e3c8870a8a2f021c063439581120e5213ec64b0c920f2c1e38c4c827f09f40634139827e04e406480d301aa032c06b8c93193e413c0418c9b07be32c209cc13f0c9219344ff86630272002417a85b70a561c4418341398cc6145c09c864b027e27fc26984d7026e19348278b3701e2424404187c102ee04ec3d84b3799de113427a46638a2e04e4325813f09662cdc5ee86631eba302c3b190229817163c0378ca719a207bc840830710d5198e03e864b0c9232bc66c8cef1a2607bc7d0818319f20f4c3318f5319892f7609c864b027e27fc26b81370c0a17e4326904f0e0e03c417c9039057e031c2308083192a310c0bb81610f612cde28b81390c9604fc4ff84d309ae024c59b8b39195e336412986e49673193417a864b17b92cde3248d03209e11342d985cd09e9145e09c89ff0a2e27ec00489ff027e192c26b84d30272145c4fd8093079a3f7c1f8843d00fa193417c904f05560ae4845826f89ea113465e8c6704b209ba4fdc649213616dc2958cf28a2f0fc409c813f13fe145c049870700de27043b1821493830fc432885db0c0217e43248ca719a215240f785bb13f51c1e32584d309ae18142fc864d209e0be427a8451057d1c0605d907f0249145e1f8813913fe04fc32886490a2e1c042d985b70bbe14a48578253194d1c0609f89ff0a2e0fc409c86e580b21944324864d05ea0be42d985b705f60aac2dc85df0a2614a48578ca703de42a228bc3f10c96134c26b8d03089a413c27a413993fe04e428b8009067e192c09f84d309ae17e432886490c0616cc2db852b0bbe139c861846c8a2f0d8c09c833f13fe04fc03e80590c9618042fc864d0a2e024c2a483d7181642ac38087810d2602ec0be813d192601bc3728f5d191e146c0f789c08dcb17e419f86010a92194465785db0a362ce228bc36302720cfc325813f13fe134c32487070dca0f3c1af8cfb01120e6418b85b30a2e339a383c6010bf219242d985b70a8a1724657825319b11b961b18139067e04fc32589ff09ae10f402c86010bf2192432682f50b6616dc17d85b90a2615142e48b37195e33641a381ef0e0e09c437b86e4966f0c2418790a519f104e619f864b027e27fc26984d700fa01642fc864d0c0604e47cd8363209e1bf404990a11a0e096484580bb20b62cdc67c505b8ac2416a845c1370c9a0bcc15c82f8a0b70c3c032843d00b21a4434987910f021c2c3808377068e0e6c1af851303ea079400f802b00664244078833719cd341e7ef864b09a6135c2fc864d0c06331459bc4e705f20ae423646fd8c9216cc2e684c18b96341a09cc33f13fe04fc03e80591a06024c1eb83632116302c38087810d2602ec0be8139209e329464c4139867e27fc681809307ae01f41b1908b00b204fc60587010f021a4c05d8139027a05f437e878f0d0a04dc32586490c9a0dc4260905b011600e40488373166e25ec7ae81769817192c2698c0b06120c3c67d90a58c96192484cc0890731422e12c825b194232bc04380f1196340e40634c0b87ae192c26b843d09a601641a383650a3632c24ffc13f0c0217e4328864907be0fa41f68093214a42646058cd10bb6002403785bb194e15240f789fb93f6166c4ff4c0b8c9a04fc1f490a505f20aac1f68093078a01f402c904f192a05f46058fdf057232f48458c66981704fc1f490a5209e32540be864d05f20aac1f68093078a01f402c8ca704b607c47ea80bb0d5a302a852c13f07da024c1f483df0c0217e4328864906c6429466c85db001201bc65785490a3607bc4fc859313f54296326813f07be0d8c17c82ab07da024c1e2807d00b2413c64d817d214a3f7c15c8cc518da422e12c908aa14b0d8c09f83df209e326c0be83ed01260f1403e8059195e096c28d81f11faa07440d28cc4967319348528b38a157095412d8ca2a1330f7c1f48ceea12301940634c9f8c9631247ae8c3a89830cfc32586010bf219243268d030a9242447ae8c99193e323c2b084c0a12333e46848561166d324e3258c931eba336282dc64b20663d746488fff187540ce6248fff1989340e30085f90c92340a59bc33f0c0217e4324864d166e32ba7f7c6510c920fc41e68ffb1a2334442d94f9b8112192c3248399062e009c1ca86511996031c07183c29a27316c6364cfb86ca0d8c67d84e719f134462db852b0bbd340e2d985b70b961512658ccb109ce32ba674c64b07d2135c26980c7089a03c407684f483f7344c12c83d700fa) (q (ReplayFast.packedGroup 6 0x7bc25d459d867e0f142ce81fb027201a432586490c9a0bd417c85b70b660bec15585b90cd21a443d08b2b0d9201940ef830701de3d74063869720d61ff2364c0b916721a5c3608b3b19651b0602c8c4a8d2f335c1e88cdc8d2307ec2ce833f0cd219241e285b30b6e02dc09c807d0c9619443268cd90dfa177c657854d03de202c4de821113d119a683383af0dca2cac66183d11672331a2cfc15d0335130661a8ce0867f07ec09c86910b3e024c004806f09820cfc0f984bb80b201a432586010bf2192432689bd13d2166c10885610b26279c49a8fa10a910cfe0fd859f0012130403780930d2204e403e813700b2192c30085f90c920ebc65081ef13d2166c4f38549067e19a43b29061097602ea113c05903de089a2cfc6910b3a07ec09c80690c96192432682f505f21c1c12886970b3e0f843d085b70d8201940ef830720d61ff407780c68d8307ec2ce864d05f21a4438382510d2e167c3d08cb48b3f0aac03e8caf05721bf4636859f103a03ec0c190b48d2f1a4438382510c9a0be415582f505f6167403e80590c9207bc80786c90d821ce43c786970dba02ec13881850b7220742d947078d22167437287a1075e3322372c64d05f20aac17a82fb00b21924662808720aa40b41158caf045a068c0f7825320911a462ce81fb0272192c3248cd90dca3384004806f19461c1c34883af197215840f889e88e0f00246518ce10c9618042fc86510c92193419f851b0a922f6c5989067041615841088cd714ce409c12746e58b3a07ec66c87a119bd16760fd83f10b3a0f1405c83c9079a0f1c7fd8fef0dc91a46325864914e516761f881fb0272192c32887070bb6024c037859d06c607ec3838009012601bc4e084c107e219442ed807d026e016434880bb030a418c3b18cdc8d231a443c8870b20ce19243258fa119ae04e403e856106f20ffc5f0470786c60fc40fd807d026e193417c82ab04de1c1c7ef86fd05720fb41f5906d18ce251c65e470783f609bc38386e5075e2032383c64d05f20aac03e805907da0fac6538cf103de094c0c28f530176301c65e426f99a20fac1d7909b0dca09bc65c46fd8ca21924688459d8b7607cc4f544c1a156024a113c0c30c9219341158227034608b4824426f84ae328a0fdc1390c96192412e84c100ca07ec1e2826f0e0e430404983d30dfa03c4063859d10751c1e13783c5067e0f3c37e8ccb0f82428237ecf9b19f109be1e283c9079a0f1c7fd909b1f3633b20fdc4c10e0e09bc2608fdf00ca097409c807d026e016432586490c9a07ec82782f505f20bec15582b90dfa430404987b104b202ec34987810d4620d40788ccb018e020c41d81770ac21f9c64c8161188d1ec66628c9118c603c407d80c714e2020c0b08c3e8dfb01f402c86fd0f62096405d86930f021a8c41a83dd13fd20d602c8d008f63167c68483dd19e91bf666283dd1979167e1f083eb19dd07ee13784c11fbe04e403e864b0c9a0cfc17c82ab05721ec437e8093106e03ec2cf81fb09ae341c21e825916651ec6260864d05f20ae4155904f04de3f7c09c807d00b21ec404988370b3e07ec1ef83e5198a33e412c88348b3f0cfc2fc8603096611c42cf48378982193417c82b904de3f7c09c807d00b231b46318ccb04b231ac41ac0bb128a198c348459f80fa192c32480fb08822edc2cf8b328f630cfc03e864b0bf2192430183ed07c220742798471198a31b43d880fb08822edc1098b32903b0fb41f08d0484df13041378707a09e422a137c70707e213047ef807d0c96193482782f905560ae41b1883513f6024c40e84d709a610f4137481d80fa0164663881d04b2421241ac3630982193417c82b905560bd417d904f0e0e0fc47ef81390c961924259883709e6024c84d85b3192a3f0c26f88348e0f13047ef807d00b2193482782f505f2422c17d82ab05720d8c4d68093106e1c1c12c80bb0d261e04351881d07d227fe6458c66903b016440e483780fa01644ff825901761a3c349878f0f021adc3518c8b106d27fe02c8a5d18c6428c35d49ad80b20fb41f58cf118ce325426f8c8b129b26b40c84945861e42da0fdc1fb198d20de4ff8c608f63192c3268b2f09722ca2383ccc707d232f2260c6050bf2193417c82bf098209f61e2827d0e0e340c3b187b08e0f024c7fe83d707a6316c66590a10ec633f213ec3c507e20f24383827c898340e409c864b0c9213044a68837195e03c466587c1018e32b40498087107615846504837929a130432690390bf2181417c82bf209e04e43258601128a024c5e7817d17ba326c26b846101e232542a480c70a3620da5e7c139098225146268092928b193417a864b0c9225124a6c4c10c9a0bd482781390c9619241f8870709e625346478cb309be2f3441a8fc30b662f3c2c98092929b413c5ee864d05ea04e43258649129a024c4a2c5b31f860a040f887fc8983413c64984c102fa2f741ef8c9a8983324c260809300fa25146058caf07ba329a605c64d05f20aac62149e580b2302a4a2cc930982024c4a28caf199632b418789e504b23f546504945898225140494c93818640e48278363192605f45ee8ce91929324e1b183f10982024c2fc86050c9a0bd417c82bf05f6413c09c807d00b2192c3248c4d194e323c3b184f31966137c5e681910b3e40f2626c64d05f20aac03e8c4380b2) (ReplayFast.packedGroup 6 0x1c4a038c2f31faa01a460a805d1822413c609817d0c9a0bd481c82ab0102305c12b84c100e2020c071827d018e024c1e2813903f633a403c8c1d01761ab462e4139812601a460a904f0c9618042fc86490fde04e41078c1d0a9212ea09cc0691852304c3258649184a13cc09c4071a09e01a46098c110ca219240bb8c0d00e205843f787e903f630941df839f132113060348c171822304c0be86490982158404180c3185a05dc60685b302c209ec3f287e280e301a460980710c9619240bb8c0d02c2265a2b1c6850a331e3c35544c180d2305460b82570ac209f461643af810a07ea1ccc0e920150bce0248f6684fb020402e80690c9219341d78c2500f20f1c05d86930f021b1413e81dd034606941158c1684fb01a432485130b5e172c615426f834e072a113c0dd079602ea109c6950175083e078859883f703c40adc3df018d01ce10380728273137c5e64123808a3dd2059ccf901b6326203cc0691826036c612406b8096081c03c40698c9a01a403582f505f20bec15582b9024604e482782f301660f9426041398246083c03541238c9a0bd40918139060e056c4d089aa82b701ac09c800902460214032903b0c9a0bd417c83070326031c1f682b900d231940c38cdc8273048c035864d05f20ae415582f505f63f7c82784c102b602cc1f68092824701ac32682f905723f7c034864b05e641b434b904f0df901ae39b81390112048c03480ab016a01ac32586490c9a31d463c81fb18ee0bd417c822b05f60aac0198227073107ee091806b18f231d40f786490c9604e47d08c7d06e217c430085f903f6024c03785490a3241644d48ceb204e1c2a0fdc069015602d4324864d07ce0bd417c85b305f60aac2dc86c082731cdc09c415b80d201ac2f88fa50ac2406a059c64b0c9a02140ad80f520760574059806903f629c40c38c9c83f731840c08c6e8273048c03480ab016a01ac02c86490c9a31d463c81ef0272021c816822b045a0bd417c81a3209504e60358069015602d4324864d0d2e31dc17a82f905f60aac36085b90e0e16ca091c06900d618142fc864d209e048c17c82bf016631cc0c08c890ec61b241f68d0280d301a4667813903f6083e371800883f701a466781390c9a0be415c82ab05ea0bec7ef80890c96413c0fd903b02b61f04260815d01ea0f9c3488259012507ee0348ccb0c92192c7d0806b0dfd04e639b8069024619243258fa100d6016430085f918ea31f463c81ef04a61ec4049806f0a920f5c28d90b110063d4a091c6490c963e8403586050bf2193417c8ccb057e02cc37f406980d617c4325864d04fa3f7c17a82f905f60aac15c80690cd231c43fe80852076056c3b2815d01ea413c1d786910ac2024a034c27d0c9a0be415c82f51fbe01940348123010a40ec0fd8009060e064c063859d041e094409c86e4841f42b413741fb8c961934091808502b603d481d815d1f3a0be415582f505f601ac2f8904f09821a440bd82590426083c04988c910fe0ebc1f6809d04f613cc46188d10ac6232a091c64d05ea01ac2f886490d2e31dc1288213041e31e482783af024616cc7e1827b100d048e6428c7318be17e4326860307da0fac644847109e6427463e406984fa193417a806500b2192c40680852076056c07a87c1060e064c06383c500d202ec03f808103f501a632682f90556016434786930f1e1e0433d86a30246193417c82b900d6016403486f118ca41bc82847c18c961934042815b01ea00bc81d815d1f3a0be415c82ab05ea0bec7ef806500b2413c260869101820f1403f90430176318462a803b0f81203613e864d05f20ae41558fdf00d6320c34b906918be203463c9075078a0f3c84d8c7c901b193417c82ab05ea0bec03580590c96413c1d78c73190a0f1c05d868f0d261e3c3c086b70d46064409484d909be3e6213ec6050bf209f43fe880b816640da3fec0d501a601ac53b8c7284fb18142fc864d04fa0be43fe80b3057d1ff60358c7504a6095c63c8fd518ed09f613e87378166085213ec27d00d631e46418c750e6e0f441e38c891672321239bc1ef00d6320c04080590c9a02ec7a9869318ee1e04362873705f109f603580590c0a17e432682f905560afc0598c8318ea02043fe827d01751ff634786930f1e1e0433d86c513c91bf61f68f5d0df91f9e02c80bb0f83016434786930f1e1e0433d86a3189e01b2371c0650c920f9c37186fc8f6319243258fa100d60f9c8528031062e3fa463d835f18f91e86274846c8ecb034c06a89c512851c2e1b18c848e0f0f841f586ff9eca3212364cfd50d2d1306325864d09811a5e03589a48d23318c5388c908983021481d815b0046040426080c68cd301ac06980cb01ae326c62490531909130607180ed02f504e60358c77010a0fac1b18138875f0f843e0413980d6192c324864d18fa04e465e41fb80d6192c324864d1906330c09ccf8102b501ae3258649027207ec06480d501ae13044a18cd90106409c638859d012601bc1d78cb90ac201ac4f4459d87c232c2260c1fb01ae032c06980af015602b4064813900fa0164326904f194a0be464d8c9918760aac0418fff2072031c64883dd07c2325404989450e1a1e0435186c5187a323c15c8c8b18c112ee28d8bda867f343c37f41fb827207ec19f80b90b3a024c004806f09820f5c5b383af2176))))) (q (q (q (ReplayFast.packedGroup 6 0x85c28986d120e2420c5f5868d03ae0aac53886c11a6e060c07d81250e4210f41a283c51b220d641848315002e01046c24a719a461b144f58d2a94cf1b1c37682c894c721346e849eb807e023a34ec6ab0d3a01344f58bfb1aa527ae0d2807f01c2267c0b8822d05b20bec0cd469d8d3a354c4c6824d192e326432a48c9909a38c234ec6ab02461a74610871b01c2232432a469d9a5603e434e822d13d6297602780e1013e028c610871b032e19541db85831b36100c492469d98421c6c07081a504a2085c368869d14ba057408a80431286361252ec04f18421c6c34849eb98421c6c07088d0928f00bc08482a9039d2136158880b0d4a051a355c6ab109a251a4d5c69f028d213641c8ebe8d1303ec0be86890d0a1a2c84185190d7a40840a0818d05560b3c3cfc2fb05e11aae4268e8101b226ac6af879f01b205f4180804f13ce08b44f5803d1d561aac0ae809f01ca270475d49ff8cf61a0434186fb0d7a19bc4fdc19107f609c2355c30100b203641289015031a0f1435f866f04e216e402789c10d5527ae02c80d904a201fc03686cf0cf61a04341815d0df61af4337809f032209c407283fb1d75279e128807f04d20b6437080050fcd27960be815f00761b3a4e2c3b5014527061b18eb3137b0c5419d46ab9d76039435549ad842e310403649ab909a3a0406c8f3d0f3f378c0b083010462094403f879f000a0b624d4c585049d26860478f5f042d26360ba9024909b21344c6894703d6265e0738076931b378c0678231131a385c0b1803f011e1a2433f85f100da357a4c6cde31fda357c01c80cf0462263417d89a11c6a265c4d2c0531edd268601c88c305560bda4cbc15d1323023c3f38688931b00e4067823104a209a43f386e0928f07cc6af4943928619524a2c31b063218324a1c04f049a0ee40514935849a1952468c6551197013c12688c90146160c447826311c52326027824d0146161c2c18938918701b48178146909b3cf46af81f31e7a357c6568cab109a00ec06a806d0cfa1a6c07c804f195a32ac348815d0229213636a8e16907703bc20b483780923dca41ac69308311b5602686d4903b03540f78cc10d2a01b470d80370da91f9e33f806c8f4701943f3422781ba089a16cc25105b11e7e03d908c83a301740e8479d80ba298a3cdc0671f1d1e5e0238f728f2301ec83b478f810242da3c4c3d1203901ce0338072841f019c107478182fe32323bec17f213d1dde12b884c8edb0db47c9406d80b201b20a0c07d0281075e02e81d6842f01fc10b414380fa050a0a4c07d0291023e03d808e86ef02041bb434780be0d1a0a2c07d0289077602e81dc83b301740ec41db80ba076a095c05b0255049602d8124824f016c093412980b604a21bac08106e90de60408378812301ec048443b8c2610ea21cc613087110de3098436843701fc10d437b81020dea21ac61308691dae7a1898c8ed30ba479d45118c221442286c6110a19143e308850e8e971e243be472b8f121caa3a2c7890e951b5e3cb86d68dd71e04375469d8f021a7237dc78f216519863c786608db71bec36d46b58df61ad23a1c7450e851cd63a287348e4f1d1439347198e8a1c623b0c7770ec11d663bb87588e2f1ddc38b474d8eee1d323adc7a30eb51d4e3d187528def1bdc3b6473b8dee1cea39cc7390ed51bbe39c86ee8ddb1da437646bd8ed21af2332c7910cc9193e3cf864e8eff1e74327466d8f36193a2f6c77f0bd9005e33680168ccb199400b46618cc2005a367c0d300b21b3a406c05902fa03540f7803b02be1b3a405c05d166d051e07d805b028d1ac60be86b0900f037c022900a900713a47d147fd80ce3d5a3f7c0ef1ed90e460448390814f020c05340a38106028a3f4c0651e91078e03281e2872702241c9439781120e5a2bcc6490af107a603281e883cb01940f241e780ca079a115c0870455088e0438222844b021c1124229810e08a2255c64b095515f6324857c895b192c25644af8c9612ba254c64b09510d4e0338352826b018c09a407780c201da050c0830141027e041809e814b020c052413380c604ca098c063026115ee324857a8aff19242bf45778c9215da154c6170551190630a86408c8b18543224155810a05520a9c08502a5056604281588963192c258435580ce0d521abc06706ad0d46033835080e30dc4038463f8c5a18fa3f2c31d1f091f8e075846e8fb3012c7ba47c180ca3cfa3d8c06918591d960348c288ec701a4613473780d2309238dc06918451c4e0348c1c8e1701a460d470780d2306237fc069182d1bf60348c128de301a460746e580d23032371c06918551b660348c028dab05c434842d985b2085a212c4250ef11b3e5ea806c8d93380c22a8dfa8d8b34ac0b18d228d83018c81a46b180fa03e40af81408d5b141c01a46ab876a1062351c5830ca91a5e3bb86d88d2b03545e34693876e1952348c0e1010602847a6809e825f018c097468f8d1e05840af8dc48d1f376c0b18e128b3f085c36786d50f221ce436f868d04d2023c17d859e8cd3137c75e45f180923dd22cec4eb1ef1089e11383cb09be1a3c3c786b70e36064413184048b3313a40ce435980ce0d62260c1ef214d12ee26984d5085212ba13ec7d90d61024e0f680928273060c05dc2b12061024e0f88d7880e318142fc880b0c9a01c417c40798dee) (ReplayFast.packedGroup 6 0x39942f883f71bce16740c283fb1dbd1a3e1f685b489ff0c541a843fb83da35b401c806d0cfa1a6c33d904504a604e471b84ff03ae00441fd8e1b01fe04c482f84611dba0d9476a43fb9ada00e41fd459d80ba094c03e81ed1ada00e4036867b0df60f148228519027238dc27f81d703b60044289868f026200c407f83591c363b540b183c907aa050c76d8edf092a1672347c5131ada1a3c76f83cb07aa3b6c76a8f6308aa3b341b58edc8d1f144c1e284611daa0f241eb8edb1dc63b842cbc5c90b6913fe6b6803900da19f434d82ab025e1b0407a8e1b07f7058c08a43f7802e1aac73285f107ed0fe615e82b70c190fde6b6804f1986330440e86d50d2219f470d815d0d3603e401d811485b30fa41fb424da026023a113c2b1028e1a940ed41238b0215f206fc7e31dc1005e35581a504a6037c11882170da22fac33f80cf011601fc00b81ed05b2202c17d830105560ac472d8e2f0d82383c4f3803f1a922d9c0ae8f7e802f1aac0d2825301be08c410b86d30d7a033c00b817d02c20c040c640df8d56089c0f68dd702460c0406f817f1c5e3cf46a48bcf03da069412988cb1c1d037e06c81ed0602013c0d2807f05b208b464180df1a92093470783f901ca39d427f806d007a0d8c73489bd1cdd093606c825300ba00ec34a86cf0cf61a04341815d0df61af4337809f032209c407283fb1ce9037e0f681a501b201fc18082d9045a020c02e806101be2f548124123844e375c6408c831cb61b541138dd71cb61aac0f681231a92013c0d282531c1e1a5433d90451eee202c10b82ab056208b41268e2e87ef11841ab42278d56005c11381ed14c60c040be818907ee2f3c34743f783da0364180818904a6063435b830714ed089e00b86ab1e7a1c6c2cb81ef02fa03640d2807f07ee01344fd830105b208b41fc80c101ca27fc1b684ff044e01b401e836317b603fc5ee813120be115478d4bdd9e123cbc78c831516752f6e71f89bd1c8d27fe18081ef179e393a1fcc301009a07bc06c825300ba027c051815d202a063436783c50d761afc01e8beb0cde202413883410a260fe44ff83b5076e338c32a49ff9e0e3d8478b49fb83de213227fc0d900fe094c02e89fa87ef07bc0be80d9034a01fc129805d0602213440682d91c1a08b4031804f17b60394712836d1c4e089c71489ff09fd089e0d280d900fe0b64129805d044e137c1fb819097b7020c04f8bd582ba32dc80a459783da0c040be884d1a6e165c0af8d2b179f03fc09782ab14cf299c4054597860207b406c825300ba40540c683c50d761afc5f5866f101209c428985970b7216d46d04bcd8562051a4d0c039019626825e3c3a301212d9e11889a08d57398c3558e98967711841a84b2f81ca095c0d2805d006e00f477383b5014608b410b8777108a144c7f98f6306823baa4f2c03b13ca0bec597483581c220d259cc5cf0ca92cde65b83c900ce3baa597c0d704ae2cbc03649fb8cf61a0434186fb14ee1af433782fb13f52cc617d8b2f94ee19ea27fc0c109fe0d8c711859f862a11341a843f781920174128807f0d6e167c1fb86fa96573e1c0e54b298c2a19524d6c4410255234608c81bb0069167e12886bf0d6e19bc6438a76802f1aac0f6801684d708b405140178d560694128801701aa09ac2cf89ad1bb5167e13580170d56167c07780d5034a094446886c90cf641147bb81d7042e0aac11886c114c51b26036803914c6380407f836d06c61b2409848d1834a09444f3867b208a29dc0eb82ab11a129de0d290451eee29ce0eb821b14e30aac16782f093cf035434a806d007237122cfc26b002e1aac2cf89e6935b08c401c89ac8b3f06942cf8c4501aa01a40298a630d820af415b82ab10164044341806d007a37cc52ec945067527ae22e879a93cf09ac00b86ab034a167c6e289e70556202c80886830d29279e00b826b13cd167e06a825100fe08c401c859e93cf1aac46881790335234606a81a500fe0bec16c822d0462298c097801d128d09ae135801701aa1aac468884d1c6227ac07f804f025e0aac40590110d06279c04b811c93d7213471880ff01aa0944031804f192e020c03481a5025e04c415582bd056e202c3619011108a1a0c10b806d045a00f40518e87076a2514747803506da0d8c7c38e9108923a2a4f3c06d007a0cf4743427d828209f410d48d184d6005c35581a504a2384c465c6950d3b19ec8228f7703ae086c1558693859e0be2135c01704d61aaa346cf87039d10961f58f6084d70384034826b045a267c21290110d061a5427f8c591285109602780e104d608b404f815d133e08bc21244ff81aa1a54036803d1c4110960d2825103ae0ab4404862b0556213402e807f0d1a19ec33e869b049a383463480f90076198408b84ff08491a3634a824d1c1909ae06a81a504a2279c10b82fb0da219fc07088cb033605c4034869518b21952126c947025d005e35580170192033c1268d230092336c531424d802e032412690791aa5093606e80c920f61c6c6108d9b009e0934116869301450936355907b019206941288217108a1b7c610871b11a20bec1358655049a29721a2c3b7014501060648f72802f1aac0d282510d3a005c6ed8231042e1b448388beb0d1a075c1558041109a1b0471840419bb61a3c4f58e12802f069402e825100fe17c469182310eee)) (q (ReplayFast.packedGroup 6 0x3e401d815f00da19f434d811485b3160c2be40fd8122005c07e828f85e6352207ec257034a01fc02e80fd018203a407180ed01e2348c6a98d9b02c205f41478d9f0a323fcc42282d9043514661e683c91b42364429485cb0b690a3e07480f11b3603b46a980c104ae01fc02e82fb050a063435b86fb1b3e0f341e48da11b2214a42da4147a08e202a07ec257034a01fc02e82f30d1634dc03183f31aa605f407e81eb1b3e051c69181610a32063417d8287051e08b42e585d5042e36846cd8845079a3fca28cc07f0d721adc42286890df5051e0418c5104ca031c17d815d208103f617983f31aa605f43458d3700c603f469181610cd503f60be8257034a01fc02e80830a32031c0a380fc8d7f0c143ed865504921604146468b84ae069403f805d03062f3442686a11f2207ac6cf884504261a2610b822d0516172c2ea8da1079a366a342cbcd1c1919ae28c8029025e0aac40586c70d7a063417d86608bdb325c64c82008a33095c03f805d018e0f1410682fb207d0fd60be81831c610fce1828660856f0c1415b82f1025e0424170420d84ae069403f805d212e1c845f5907114e5051e11683c50cd505160f5900a8283018c06340fd82ba409404f8d53009a057c6954091802e398c74c832b1abe051c6f186bf0fd63a041f9809104b23b0407e80c101e23aec1b483631d7e3aac75983150a520d4a07ec2591d8205f40658039195220d433d867d0d02146413686bd011e063c1168233041a0a340a081451fa6173407e872d1d76137c24d4091802e398c74c832b1abe051c6f187eb1d020fcc0be86bf07ea03c475d80cb007217b41b483631c2e3aac75980f900ae0c5440683390d0a0e6c04843f59d32005c731832b1abe051c6f186bf01961fac740817d0072016403e86890cf619f434086fb04da1af41e28091031e0e6c26c83f5082e3aea344c3f302fa1afc065803900b201f4036883503d63b04143822d1342023c00886850d16146437d86bd02860f641eb818f092a3af475984d91f2e1a2471a43f382fa1afc065803900b201f417d86cf031a07ac35c86bd04da343c75f808f012208b41f9821304b2083476086b10b96385c14585ed01e23aea1f9c39b078a0fcc75d80f10baa10623f5c0170656051c3f58de29197174c32a42b7856e0b8417a483580da07ac14785cb1d7d1fae7318d5f060a03b435f80cb00721fac33e826d011e08b414382031d7d207627581a0901b146416c81408fd7032c182803901da32b4655806d03d60a1c12486548d7f05740b08e810d5703b40cd45ed80a60da44e08eaa828f32b4655801701c6051c0f5804f0bd919a62ea841a828f005c07180830656357c7318cad1d3232ac3558e810d7e051c01e89431d55051e069817d00b201f4367806d05f619ec340867f0d3e146435e818f0cd238d407d814714e20502334c063018e0f1484b82591d820fdc7be86691d751afe071815d02be385c026809f049632b465586548d57005c6568cab022f0c14071804f048e045a0cdc3050335198617a82f7053a0b82100c04501d208042f6c2470516037c05143fb8a0215f2195c2f3002d0c462d480c685b30b3c17a4235887a04c208bc0a3051a037e2c38654802f005c7338ecb1d3e095c11a8d790126213471c81171d0a05f406980df1bd6039601c816100da2cc436740df81a605f403e825700ba0b640728ef113ca387407f812f02620aac06f8c0885b3020c069817d00c601f412b805d05b23bac65b86fb0cf601b459783631de10b6604180d302fa01f412b805d05b23bc459783f700da3be433d83fb0df50b66069817d00fa095c02e89e5166e387439080ff2022202c155836d0266115477941179d96213471c81a500fa095c02e8cd3022e032405780d701963bc46f5808307ee3be416c8eeb0a361ddc404822d0d861b2c4cf88450dee387410d85a501f200ec16985b90cca1fbc18983111dea170c32b86750bd90b6604183f71df23b2c12b8cd519ae0f7416c851310121b2c37b85a50b7220d216cc3dd1ec60d5c773845506d63bca08bc1a500fa017416c8deb007201b433d867d208a09b434d880b05561b0470e80f902c6198408b809106120e6c1958ee70d2b015c19b42d980c6069412b805d0106038434a85130d563bd47be82d91df2146c77546ab81c2020c03e8185196e3fcc37d88450cf6085c036822d0076267c70e469584ae1ddc404822d2022267c3418e1d0d2300ec03643fb84ae02dc1ec8b2f1dea01b416c867b0a26411440443f780c641f211ac017046909ae2898352846b012403a82051ded037e1e483cb1dd6118477a40178d56005c0f68e6501be3a0c0be8301046a35b41358de7055b00e40b086ce84d70174129807d03da03640be8301027238dc4068e1b055a3b6c027826a855b03fc1b68edd20be3b7c1e5902a84d7036407282ad02ba063436786bf007a19bc7668269076a09aa156c0e5013e028411683b504d23b34370803d0fcd08d674183011cca05f406c81ed07f605840c686bb0dd60b247328e8301b2094c0f6830107ee2f3471b817d02c2063435c8d0f0d7e19bc134823505560ab47328e8302c205f465f812f01ea05042cec7eb05a90fee79e8de687ef05f406c86a70d3e19bc35b8269031a08b40ae8161204a379a06fc01707ee037406a8edb01be35b21fbc6ab002e) (ReplayFast.packedGroup 6 0x2141704823865a0cc441149e58b7e271633a878a9383387470f85611c31268e4d1849c9343019c234498d81de03846e3494389320dd2464c36d06d2390a426c53b03d120d62c1857881ef03dc07d8db68e03016c380480d80ae00d23f6c5030c6a18323f5c0c10b65026613c858b0132093a3cfc5bb04e11dde226870587d20d5a342c3e30d090bc616f82f08e070b7c11146d38e6a1eac39987610b2615942f286588da3038c05146c98d920c1a367c4031f611b260fd84f48d8b25e41758b188d7f13e428746b989f21654287851f0ea61d1a356c4210d591ade23a86b189723014271c4e30e861eaa356c475180a10dc39187a68d5710a4255469d8202054a34dc5930cb51a262c086548d0b0c741a9433d8a1a1d143af4335866a008419e467f8cda19d42e1467d8e4e1dfa335c62f0c85199e14b82e08ccb1b343a4850d0bd210d232bc64b0ca917b632486548a6f0a5c1544531829e05e228cc63708e1142630b86548943087c170449788e613ba1fac38709510fce36684b9068b1cf42704341829e12aa195c73106431c8c21b431f85020c1a189c6b50c9d06560ca80c685a709ec18342d1843e15e215bc27b0bb50a3e1ef828d8826031a13ec4fb0ad109b62c28654842f108c250420185be0be20cdc05d0e0a42548089097001a07620c7c08301c2031a0a3c3950cce42620a2c0d7019603546f6413981de056a08bc05b08821e24381812a822b14042bb40e5899a02ce21484a88157162c1e040a9818216d428085b28123080c839406b81d201aa047c429098e12a2034c1c903960a6415440518a121ab2020c5310a6e183201dc321063e183200bc017011e032401d832b1ada034c06b80cb1d063b6c6f38cc319820c1477085d5028e0a3201dc08f002e010406980d7019600ec72d8e751bae020c1078e6f06be0d9473d8e691cee17541da84ed082900ee04780410196034c00b803b07e6376a023c1f1101500ee047804101ae034c03480c9002e00ec02680ab192e02cc747403b811e0104048801703e2020c06b80d3034a02a405680c900ba0fcc7098e8f01f200ec46483f7041e3a54745851b10121ddc361822d0cca0c2c7438051138901161ee83528083005c147808f0122005c02280e50082348c06683f31aa50106023804081cb011408a8c210e36013406480ab1aa6036c6cd80b38caa092c1a240ab82e2066a022c1a5015602b402282f31a561b1469180f9019a09f46a982cf209901160d280af015602b40648083008a307c69580f9016603946a9827d01b60b4c1688d9b022e213469b806307ee07ec1078da11b3a364428d88090d861b2c6879057028612f424b8657068e0c4c3bc411783d642246cf40b398421c6c08b4045819201140a280c9015a0fcc04181a5027217b406d80b307ee083c4c6822d042e1ddc36886d317d6417440582ab04020bc416786b1031d08060228273201502ce0598cf70401063e715851b1c4504e602280c92016081c3444115819201347b940e59a56057c6a9408f8122005c12e80e5197e399409c81f107ea04546f3803900da19ec33e869f04da2f340478e37056e3a0c0be82ad05fe08da08ac3f5022a386c0f88e651986330404180e3068205c4741818f00da00f44a18ecc831f05f403e805d0cf61a0433f869f0d7a2f340c78e3700c605041e2909704b63b8c1fb8f7d1db6137c76f43f59cca05741a08de702c21aac741434199863304071804f013e051e1258654822b07c473280f9007601b433e869b022a05740b182651bcd04e6072801705e635b207ec3eb06a50396048801701fa039409c8dd703e200e463f8257034a01b433d90451eee202c10d821705ca0a4c3f6413983e2038c0728c8100d204e40a3867b00da00f44a18e68828f038c0418257208a29dc4058809060a0ac472d8e2f0302050473c83ed07d239f428d8e6e8273038c0418c8100d204e435b811704ca396c0ae818d05f631441018e7a8273095c03f805d208a1bec40583c50562050471740e583e203940be8257034a04e40a38ddb00721a740364147827203940c2806904ae03b41828a770cf601b401c803b14c631147028dc500c61afc0fd86c88273039409c830518a201a408b820319fd04e60718083030a05f41fa8e9300c605040fd83e91d1e0d8c74540e583e2146412b807f00ba19ac34280f101ca04e401c803b1c0237141b680ff1c06417c3648e050cf60f2c37d4139834a095c1a0821b059e01b433d9045028d039612b8a6301ca04e2342c1a504ae0d0410b822d00fe0174342867b208a1bec40583c505561ae40a08029025d1ae612b822d14c604e415682fb050e080c344c84d1ca11a16034806d0072311470382030516174432a466b8a3201a412b80ed060a29dc106867b078a01b401c8a63188a1afc0a045198cd607c404180e304ae017403f86890cf61bec1e28141034a3ddc10b822d04360b3c34086bd208a1a7c40582ab02721ae428c86848d73038c026809f02ba1e7c0c64139827238c2344c1f101c601a40368037007a1a2412380a30516161c345c6550c2e0722344c0e3040601a47858cff128519ae12b83050d1219ec3358a768d130c14034866b00da00ec08b826502e23162335c1eb18a10d0612b807f00ba1b44422867f17d63fcc0368809078a00f401c83410a2637cc7b08dfa8a33))) (q (q (ReplayFast.packedGroup 6 0x354e4b982eb155d35466028ad69a9f0b0c5434d498c962ca269ec47712111e560c587949a7319c469bc78518bd34ae16288949a4b1e1431d4d13835e08aa688c90508fa23da684c8ad1a0f226416188949533120c23a8ada92e32a6417389709a0b25d41738a9c9a07120c45648d1838623424a3c0ff128d32863118ca09a03194436a40bb83e202ea62ac32f18a91e7e06e879e822f061c08b44c184a6130264cc0eb0f2d050e1f8814298ef325464c46d38b261b4a3c7c18518ed024607880908f130f4c3c7405f80be1e2266ac05719a901ce0748072996f149465b4cff9dae3b3c1af8d6e99fb053c2564cfb829e12ac30582e08b3f0fa42cf4cf98802138211ccf4f047133de3af8cf58e8a143a679c7710b2616fa678c4f918c133be2a78c4099db1d14197851099d3182c15f4ce783ea3fda672c2e311311b1636282e305ce260a4c2c2e305ce2612671c33313f52fee24288ac82bf057c5fd8e5c99c324bc66fc8f30666240a649c7310e6a1d143d5850f0bca19720a1c36302852106170823d1f551db64208da70eda36b2420cc93108133765d683331711264601c899099b7144466ccc470b7d335e4ab895d0666256266ac203047a334e0d481ca99a3141401a4ccf862a1ff2665c4831fad332617082f8998f14a407e4cc5832a132c0984cc3835e08924c8c0cb13213306069806c997f0f9425384d2997b160c28383850aed32e60d381e8996f17ec2f986010c0e07f465acfdd03c91abe35781489967012c7b94cb181d2081a657c35b1b4932b6211843499571cf427247958f2a1392654c17f01b21c02178c2ab05e1057e0b2815f1bb1329e0c384410249050e78283691e49010e0218142994b353c6aa835b1aa1328e1ad8d389943165428e4c9f8b2a2cc233bc6770c75327630585ff08e1326e06a81ef04a61bec380867b000601b264ccf0506d63ca264ac35f06ca3c4a649c36506c63cc2641c1a503a1202612b8808909336641ae8d8c9053162432a482380e21c6a1d0cd9b0742349240fc823103e0cbc41448419e4a0db479445478c0e17ec23645438a8e17ec2a14833870e15da416c58b013a0f0a400c0c5004e200207dc18301f520062c3858107251a9601380190676019c0328063105a2104424883306620d0c71e82b11d5107760ee88010c821a946414c8f89f21432400cc8f03ba20043d981f1192520062a88800992707740338065004e00641b1836906763aa2647c1dd00ce0194030802700321f1c40085510a961ecc3eb833b0fa60cc46c18d5b03da146c6ba85cb1b1d321e01380190675320e03380611e560d8c6d848198c5e1902400c7cf08061f723fdc42108691fd63188c888d4b031431784d48cd31ecc64787be83bb321c033806500c601840ee84690cd236ac69e8d651b2e0ac421f8fcf102d19a66438643190e0774031806708d2031405f862d0c62191c33486a50aa2106c64a8c8310311a963fd87f510020d0c6494669818a02fc03281f103e63b143348ea483bb031433584d482570774352812a992f192c32a80c5017e106c2c38416992b144c06280bf00ce019420d85b51d8a3c8c28d8f32990f11cc6434c8380ca018c6414c9380ce01940318e4d05623ae2648c6310c81323e0e987d6991b1f5c1a187ca991709ec0e54c8980ca018c14a82be990f1f3c3e987c7190b31741a24c839d8a0ac472a4207840e01da5e3c25303a1158e22a8130828703440c2816309322f1c2b1814280eb012c03a4c819f1a0d4a63fc52f17b531f62d685010a7d31ee06085b6828703e40b1814298f33f740f14c778932052263ac42b18e70c943064c718c2e3d32637c17702f604047f34c6d87ce15bc192839298d70dc425647338ec21cca634c06503ca00ac063487d90fa023442b4c678c9a1952632c6370c19318e19889fa98c30cbc28646d3896e1b4c2f485e70aca3fac32c46d3896e1b4c6264c5f8c3618ea62ec48118b70cc43324c5982ee05d402680a298ab13e428683a50e331c643a74c518cda1c5c1d444678c6e119a627c593067b13ec19e8564989b12dc24d4c4b8b16027412743fb8112021c1fd4c498aae1902623c7450ee51676309859c988b0ffc2de4c438112021425642ad82fa0ab2620c62d0c8130fe1fe84e0987b12243354c3b9e8a196a614c089010600b400d8583185130d6199850c985b1c9c21a4c2b8afa15fc2c085b48b3b0a4c2ce4c2986760f0260dc083010e09ec60d46b58106021461441678c9e1ad40b34c29832e05da613c4fb0a1d309621184369847020c0428176984300e40364c1f8a42183260ec66d0cea16f260dc589049d1bd63b086f48eeb1dd43364c198cda1d342864c1799ca196a2cec2e50b39304e60982c8982b19b433a85c098271bbc3414c1185e60c1a607c41b077d303625b849c981702240428c07885212ba190c3210f31300e33e843497f7058c6ee4be1835e07924ebc1a703ea07924e7c9d7065e273a2cec2110b3906d60da81b70c192f7630681b705c12f6e0d381f903c92f5627484d481f703ec3804bcf8d5642625b3c08107a21bea11fc0e3047e028a59bc2df02a52cc6311865a965f03b40634a7787d60d5a539c23d0352088a538c0310239298e5318d8103e23a9a531c1ed03e6359a3abc7570f05268603189a093ff10a41a049fb89f614324f3c517018e) (ReplayFast.packedGroup 6 0x32162018c84a0a70fc41de4a37946e412c51d505188063174707504b890239ee19884231cf5147e0a78faa83a7074c28f4f759eea3cfa824cb5b05d22992823c4391c4e27ea821cae3157a3f1c5654abb958e2aec7e38adea083120455b83fd09c21cf43a48ce2a07f108473d503d96863ff45b1503b8c2240ec19989fb0e9e1d343a1866d05d2120481b83fd083e13842598341110d40ee32688eb029e3cfc17081b5083e40da10bc373066632b410b8725026e1d8474182e0a06f12047844fa386663e8a819c64d1e7e0b840179032a06b00ec1ac5033806610cc0da502f8c22396a815c333195a409e7138510a04b184c1998ce30e9e1d34393866d086a108452d5023822611cc21b501d803e00bc808417582ea05dc026811ea037053c575501585d2221a457c2c5115d27164e285c2989b1c9c6264c1584c60ba460a49c984c609844e4439587ca0e52809c42b0c193ebe1ed83949e373c6c3cc4f5d896e108c14b84831e361e9c7ec4f1b8e463132749c37106520eea703c1371f5531362f184368eeb098c3ba4b5582263f42575c2971f552b1625e872d093911ee23d88f687e712041f98fae94b72d541748a5a8bc7044c15443a7874e2bac5628add154e0cb41b986131fa63b9c7498f450eb611cc7ae863f15d90e9e450834587360d1456583730e2e0ff47038f1b0bc60e9c626434589020d12808c11f02f13f1e19683fd09023f1c656500f84c616fa7bac01f005e3dd2803c76f1e8a197a7ffc2e915613e3e2c986270cb13d9e1f283929c6f3d9c54f4717956628247c78aa0868b108c19683fd0e2e32b41b986cd1f260d12626c4b71c6e31327fec42306e6120438bc32d07fa10d41d287170e493fee211849c82f305d40bc80e101453d2e2118f4a9fdf179c6014c0d884630327efcab105d2285a7eac34f1ca13dd608f8f749f87121c2428ac49f7f24a424089049f4b0f9426a4c0f8106022405e80c3181d3e8e2108c029f372e7425a8b969a2300940634bbf977e12046884bbf9f3612145df4f9b971e11fc5d14f99810a00ac79f4bbf88ee2efa7cbc06100ca08227c9c4b715c53e3e1748f5e953f281c1748a9e9547282c1748aa29f0f12e425b8ad09f0b284c1748aac9ebf0dcc7af49b393660ba44ce4f81914611f444f4f7f81c60a2a611c0bd0342308a7bcc14b1e7d242623f890885470a8c15280349eef021404181789607188430f8b029e83100c7a04f7582ea05e407081a09edb0c5c1c94f6786e61b4a7aec3731eb93d962ca85bc9ec30fac1a84f5f9fa61cb425b8c4d0bce40327aec5930aca179432d4f57822606240ba4ca1868632827a9c255200d391e25b8e469ea312dc7e445058c6a14143064f4f897a12dc5df4f49896e3d0e30d8f1895572aac1748a10954f28341748aa69e7f08941704f3d9ea218ea79dc58718cd3cce319860c9a73183c69c4f2f8b0e2ca2795c6150c9a0a74318860c9e372b0c5628f1b15913c8e2438ecc9e3712dc74742b78b120ada73cc32f1cf13c66174900c9d1f3a3c7f58eea9e2f1084784c3311cf530b6616874e9e0f108c222c42117750abe15784449e0b14fc2a4854d03c53be61988c029def0ccc6014ef589023bce19884349de320b418b8dd89d272a9c5068ae905d23a4a775c59b0c461962773c42318053b8e19986649dc3317c3c287490a1d39ee73d872508693b7e1748d389dbb0ba43bf4edb886a39f43924ed78c5e183276ac331090a39d2741c20b04f91c6638c874e8ebf3a0c3af4ecf9d1e1d843d48e669b4313f42cd8da09d9b317c765c7850e92309a762c29d1d8318d415f4c038c26300a75ecaef180a2b6a75dc4831cef39dc6314e2b812e38aa75cc2810bb53ace20684f29d573eec1834ea78c623a42740c6131d013a662cd8af69d2b0a0c0634e8b8c6a3a2a742c6131d0939be7378798874f11cc31f42338a1a08cc1d34c73864631ca749c66d0ec23a3a748c5510c813a3e27e859b0ac9306627d8c189d17152c3204e87866613ec3098c189d0b36c43cc4e838e8a338a740c4851a7139f61998e7b8e9a27ea73cc50d1cef3d4462f47198e4e10ea1d3c719074d39d63328d368a170c942854da587b63692737c74518c131561fe8c549cd30f6c1c94e678b362cc233ec67d0875399619987fa9cc7193414e87ec9cbb053c25585f518cd2ed621184211769396e27d89989cab18b42a44e518c661522727c3db09dd393631284bd2019391e25c8bb49c7f1d144fd4e39832e31ba71bc72f068938d60178fe69c6310ac01a4e2f8c4e196a6a7cd4f155138ae08f81789c530ca44fd4e278e4e1d3a703cac31c0e2b2a712c96f05d62aaa711c5951e8d3886077841a92eb25d41758ab09c3f108c70ecd79086d386e6ed8c5e9c331e1c62f431398ea42620b4c31302d1385e27c8c189c273efc21c4e0f8ee216f2706c4030b79381e56686d31589380e2398fce975f380c5d74e0586621442701c5951751380632086470c5e122a5d5c5930b362eaa6f6c4b709722e326f5c5930b362bd26f3c035054a378e216860c842f108c6f18216950b0b145424de39f7e10d26eec0ff057d1466216812d0a31376e19886650f09376602b833a9ba32fb425b8be29b631d146314da587ce176a6d0c3430a3936761988fae9af31c9c3c68c5e9adb0d442a44d6588e6190a6aac5931e8d)) (q (ReplayFast.packedGroup 6 0x319c183858d0ba2191c23989150dae2de410b8b8e911b08e418184bb05de1934797889115ba2b4c5768a81097a2232448c64d1e5e0c0c25d82ef04722bac09b89150dae2c2c5de86271103164c440865a8daf189421384bd20f51b3e0178f788bc713ec3d287a90e921b5c3ae867513f608ec2b290730b8112ee3088239096b237444482e91cb50c4e0448b2c86071854326814f20d618bc60589ff08522f7425984cd09760a5c15281dd06261854214814f0c5e41a211cc5e304720c0c04882ef0c9a12d436746f989f633d22f1c2390606024445484b50c2208e418180910bc61934336874d11221be47af8c1906622b347978ab29123318c56145e384720bbc3268303012212d42f186cf95be12dc5788a870d9e2bcc7978aba8d9f189c2c986ce8d6f120464245e3896a08e418180910bc61adc8218891113922de097846c9123412c82046b7896e22822f1c4b504720c0c048864d1e5e178c35b8af90cd611cc6428aca8d6f02443268f2f0bc60bbc35b8891116e164c11748b78c9a3cbc8258acc8d6f280c35b8a1491232a0c57286b78c4e22322f1c4b71f262b942c99051158508be6138c47045d12d611c8303012218bc30a814f181627fc21484b3099a12bc5ee81dd054a0c4e80f90110725024631786150c9a0a5c57582a90c82053c0b7811b02d60c1c6338203012217440e5858d051600cc060833b06260ef2181c303114a08e41778aeb026e053c48b8e47161a19743d2872f1ff612d45c8430384720c0c2f186b711520bbc54084b71122072418f85510312191c23984e389c61972448c4b705de2a04455888d8b261964440ccbb184d1ade11c82ef0c2a0a5c57582a9026e05ac0b78c67060e220435b858d0ba23802440c4b711021e943978ffb120122066028fc9161d1ade3268f2f060e097425b86b711021e943978ffb1f3522066028fc916211ade25b86d30b260dc432f90070b821e941f887491c520ef22f1c3030bc63e1c57186b715ca3f045708eeb0e2f1e943a486be8db730147e48b088d6f3e1c2c990790f5219d470645e3860608e430a829715d60aa40b7811302d6319c183825d0d6e178c2c685d10c821864838865d0f4a1d2436d8ce311f11b6e5bb86ad16dd178e3268f2f0bc6247235bcbb70d5a2e6a2f1c4fb0b261adc32f90070f4a17043a4875d07e2178a35bc59320a237b22f1c9fb0aca0ca41b883bc860708e40a78fa515d6181c3058f9905c23cfc012901d1986082c0a78aeb0c9a3ed4797851706fe33f42598f7d07d2395418183a795ae2b2c1a2c6b71eae1ab2181cdeb20de3fac32f4239a0c208e41818345122e23bc1d3861311f90e9e7af892c868b41241a282e9149229b47fe8a50868b40f45a64303847241843088303074e0d142f18f5f1151178e55e8611116e1c5a1a2c345153d0e9e830823906060e9c55b43038606184411c82970bc61b6c25b888111d60dcc7af8e8f05d2223444888830c7e11cc10b48eb9f8e2402440c88111d20ba445bc42309023be236dd0611236418411c861111d6178c36d82e90cda39f447c46db8db6418411c85e30c5e0a5c30a903b149d1b6e2f182970c22418483886db116e18c41548053023204c415f826f146f07e432046db8c4e405480645e38bc6238a33fc05304dd178e2f18239052e235446b8481042d178e83088da860708e483085e3146e0c0c36d888f0c2219fa552c5e7093919fe1748263157a100433f4a37954a238c36dce370df1178e11c90610db641fc2f18a37111d178e14b861105d21be43cc872311e2240421183330bc610e236dcb4b146e238a11cc64d1e5e08e4497823920c2237c48b88fd125a164c36d8a8b85d2222a36dc61319ed08e6830864d1e5e08e448e86db11ca381c44884b70c220ba476e86710e6a1e946068fc9026e3dd414e8a8a9c0f193479789028db71934797823911221934797829720c208e448e86110db63b7439a8903182b381c60646db8c9a3cbc472823984721b6c5098303146f12dc60a46f98c2219c43d2864e8db70c0c11c8a370c220ba433887a50c9e12dc33887a51f923f4c3968901181a04dc7ba829d1179193e25b9076860741844438a3720c2414a11cca3720c241fc11c888f146e418483f84b704721b6c60a8a5484730a5c30882e90ce23f4c37c872d0606062432782391819193e480864f0da541fe8298a4f0db629a2829c61105d223e4336874d18c6246a67bc4b720a528de8308a3711c641845a584b70c22164c67b90538ce21e9432f4cf7a0c22d2c25b8593200e08be27d85bf045e33dc8374c158b26401c7064b4b96ba2d2c36dc59320a1193e1b8826305d2184432786db0476022c3b4866d0e9a27ec2b0832920a6305211cc13705c205dc105808b047141ee24e87350f56197283ccc05176e41de2c9865ea0e7022c194837120a50c0e1318302961b18943138b0c950318943138a80a0e312dc25c8906a0df13ec2b3506d82620afa830c615029e4184835862f13fe10a426684af17ba0e4c14b82a520230084808506b9f4a182c28f5061829e1854830862f085241a65ee9067853a0bda5eec64d17ba3cfa830c14f20c2182c7d54fa5829e0d047d284ae8ea31b6c3a850638d5a282a11cc2e904c608e2830c14f095e0d041bf84d4a0b70cc46564a37947e28dc51a5059988e170a82ac3311dcd) (q (ReplayFast.packedGroup 6 0x53c09b81970c2a0c1c15488cb0ba2044c8048641096618642eb867908460cac24e467992021be43d3865c8baf23e4198891b0cf227ea24dc233032e3e6479f8c59004a030475543a7874e3eac0a78137093624041988cad0e3e1cb42eb89a314bd175e21384bd0939126e5ae8bb714d2204c5cd43a79f56053c09b864d165216343678131074e126c2eb88f7042e2cfc4448a448baf184425e84270ef2109c25e849d0e6a1eac7e487331439126e24d8b8d14b63a1c5bb449b91f2108424d9025148d126e3c1902516810e9e3188641057e152c5ed422f88423b6a04bcf990466126c11781970ef60e9c206858709e6135c06283e507da0fa41dd83bf046610342c385db0502065c2798f3b0bde3ecc04d80970bae0cec2ac803305de3c121d3c93b0ea21b6c1d38f0917310e9e31283a7102b164c49e47518ef62e7c78b8bba845f24ec11788150c9a161c2848adb1fbe2b9c3088e4c84771d4411d48158b0e08cc0a78815004a3cfa117c6110ef6283c1178b6d14f623ac5e5422f8b2608bc31283a6845f08bc5304a0f97ca2eec3128a6b0ebe2d7c2f1c59304c6178c32d4815829e39741708fb70992145a24dc81509362404448c4230662409c21a449b902a19347978e7b112218643168bab074e293424d8b969123125430a9033026e224448149a388460cc4773843505d21c7c5628b5891df12f43bc48eb85d23932444c2e920a9126e24d8b92874f12f44448659026e1e941d382e09123164c444822f1499222631284bd084e268c32c48158c9a3cbc3bd88151235221e06084d6902b221c40a891d1772108457282a902260cc48234815923a2e72409c4210f070ba477c477b9f3208cc0a78f3f1f6e0094063837f099233f23bcc49d0e621c8c82d47618e9a1afa3abcbb116d62e2c1748ef68e67127439a8edd11ad1cae5dd8fa316f91b6e21184271731126e2c8822e8473103c20380c6846708e4490823904660a5c452434583523f2a119c239114a126c1a2829104650d1611c88a5068a08ce11c8233122e3d7447e43458472053c80d8ac7068a2b5224dc2330472126c39582330472133436d8aa90c1e283c7a48ade8db71b6c399860f1e8612dc48b473394a23d7453244cd8c9a053c21482f7099a3cfc17086370c2e06d2395c2330472147c395860f0db6391c7a1888a8e57183c5078aa915aa12e47a146db969a3d745ad449b853a0a5c6a74239893608e414b88a2893708e424d82971151127e2b28733093d1ac6319860d0beb140c66844b58a0a00d211cc239124a12d411c88a2896b08cc11c84b505de22241548fab02d617d4438831f123a249a2fac2c5117112d611c84b48bd7313476e44ad8066072a23ec5eb093908e6119848704710e9e105875d20dd08e611c8233096e0abe3ab8c5e847317d435882390522228213ec74918c508e635882330bea08e47c382ef15c613ec5618ad108421d8430d861115061b6c3d287a70ef61cac1574239846617d40a782e1029e082c11c827d08fa2a64560427d874e317c3c287830eba3d1413e8fd906e212cc25646b18d6217d445084cd8d9e053c21489ff1e7e12bc266801f004a00cc1c98e2b13cd1d8623e848317191ac62fa88a1046617d40a787611416282423e86b11eae418a3b0c14f05c2082c3bc86110ce219b47b887a50ec212cc6a88c6b04f91de61748aa3068a2a82148cf99029e0a4479f45f5846617d47ae851f1d76246a3afcb5f05d229aa3a5c1bb038600d22fac9010bea147c11982ef11f222cc25b82c510de3eac1548c2702d61d1c18f8f451f1e240a327cfab02d60aa22fac51f0466186c307849b17362d4452a84b71e31126e7918233847224c411c823311222bba119c891047208cc50b4291829e00cc4ff8429099a12bc6888fb5072508ce3bc88eb112217d414e85f70522182c11c861115f62a3427d862704662b9c21184b70e961cc43d3849b0c9e0dcc57e8f3b157d08ce11c8afb09f6053c7d28341095e13341b8875f157e0ccc1198e868ebf204c40a901e8beb1de44758891047217d41778239151a2b9c25b8fc90f4a1b34681905a8beb2bec27d814f1e7e3e6480e814f05de2a34170820b1f6a34441bf84af19fa17d42598f3b0ebe2bf23bcc239112623bc11c88eb11222924148829d15f62b9c3088fff084613ec3bc86271519292611c893b047222447ff88ef149e2afc11c88eb112223bc7ff86111fa61cb45248137181a2b9a524c239112223bc3678f9905c23cfc6618a48949f18447af8ae6949313ec3088fff1fa61d6c170820b0ace163c33887a5180a06dc00f8e671c56344452784b7201a186475e8a491d31293e5ef8fd5177529261a7854891df419c448814f1ee9224644888ef05de08e449d823911d60a5c30b8a49096e3eac09b8c0d0e621cd43a287ab19c623047c788f51e7624f2524c2392036247a50fc3330e32338a48ec593045d23be47582391126406c14b82390c2223bc76e8735182a247a48ac42b0fd923be11c88e68ebf164c7c78feb0acd15a61618a1e845f18441178e5a84671d7c119856891d708e448248dd9d9618ea448c23912510c0e61d876e84730c0c11c892086070c0c11c8924860708e445183030472024425ac6110969223630889988977099c66c8c26860708e4451888d060612ec11c8615052e2bac154813702d6) (ReplayFast.packedGroup 6 0x1bfa4f2cc5302ed277e18b8034934710242ed491d87d20d4a484c29518c923e63b1850891df35ec774835f1dd923ae02280fd0bb91b6e218814d0db63d9c25746db895212ac1c9814d1f19111636d8445173d236631a872b0c19224618a8734907b121c484480f857e042c30648018c6e378a3d3c2230af91dee08c80348e6b0a6414d80348e570a7c395473198f6176a22bc45708961832395c2a100691b3e1ef84168cf316dc2ee465f80ba326a2f6c4b91775051e0a388e6888718dc21682a10c19109e21384bd0885178e32f8b3117be12dc5f444ef813a0efa24dc47f113d11ee240847a881f0b1c43343b791ce2304160887885230b0c163886884fb2d7c25b8b608207040c082860c847f12dc7e34195832a031c04a8c6e845f10c425542178b0a17b20a3c80108f22362048c14705de025c0a38091046611cc0cb84f1096613d420683f1109e121445989030c42164c7d84091812e051c10b823f012208bc57d4091812224ea11fc233012e11cc0a3819709e2085c14884f5081a12cc203840f047e08bc24d85f7159e319c13e83b7084605dc0bd813702260cc4709849c893708cc148872b159e04dc13e8423093a36c4398423f8466025c2398147032e13c410b84f5081a12cc1f88091127a164c80385bc842f08cc239819709e213d420384d7029e126c0bb85f7076e319a0a3c09708e608cc17b829d1f321b3c3bd82170b0e103479d84f509de17bc0a3816d05c23cfc6618025198a0afa10bc097047e213c04b82f7042e18dc11f867915f6359404b423f812e08fc41e8888847f08fc04b82f70cf2085c31b8d651fbe3a1211fc09705ee085c31b84730c86241210bc09705ee1dec308823f042e3e1439a4217812e0bdc11f82170bc6282423c8a0a8bc7178c23c891d15b1085e04b82f7047e1dec30882171c063f7c5078e4d14c1085e17b80970f4e085a11fc679110a08fc407477b853a1dea10bc2170cf208fe11f8479123a24423d3c09708e63f3c17b47338f4e240233cc47304663f3c14e8f990cf20aa47d5816b0e65051e1df814706fa3e0a444c4851105213e2428900907b121411f481388fe121447b411f8052047a407c48508fe2e52400c47f16911eae23b889e8e573cfc39582e08f4f11dc48747838c6615023bcc90508ee244a3abce411a660d8c71e4751829e12ba39acae31c9a2b5a399c23909e91cae01285168df318943118bc48cf32144427891d101d19de0b584f08acb0c541aa451f8816104c4f344cd89f61592146c837041105d644384f2812f1334146867702ea147c04b8acb15c60cc433c41758466193424d860b0bee05d432a4677899a0a3428f8233032e025c30b82ef063e3cec80d86770df21cac8158b048e570b1443a46f996260b144f4467785de08cc0cb831f160e0b144ec45eb8cee10da2f1c91d1599126e0a7877b0935170621089de8a3f3b3404b44cd812e133414b829d0bd6178a266c28d012e17ac480851f099a2ab228fc6171e76223c37c861105d2147c2e0891a8df32d14199851f16ba19e66bc8cac8bd7025c73b828d113a235c44182e90c2e3cec27d86110cda1d3463088e88bc72ab41618a88899b133450945d78c3e3f5a146c0971c360a322e0c4231e3513363088ede851b0a34480432b8b26279462f428d847e355452b423f923a240a0bac14f095e200435a819706821324755409782ea025a10bcafd123a285a0bac233052e0a94833819705ba05d208fc01b023e3dda04bc097045e24ec1958e7b047e025c117823305223e64326883d042e1334205828c899b16342848ae6842f025c11f822f04660a44195883d042e065c7cc864d2012133426585091d56163210bc2330522170410b8a4b11122d1a2e0c75f1d0e2df2195c097045e2412148c4c713fd08fe04b822f047e2bec11f832b052208cc56784cd081a39ec177827c899b08cc14881970d9e40242598175026e247c2118778847f0cac148823f176222445f1423f8656185c79d823f04660a4417786171e7609f4211864d0a12065c26683b702f6044c21b87250e9a318a266c4230466065c80484f50966111c2278bdd026e1de213ecbe5162a164c13e83f118c60e9e3a48e0e84fb40242598f8f04fa1e9211fc23f14b10cae2668905065629e45b5888917c50cae26689050656161c326850915ce3f7c82a432b899a24141958fdf20aa1334573432b865639ec535432b874e0fc419582e920aa2f94131859318c6311c2e043a78c220e9c19585d7084617aa2ebc6370c2e1b3c7cc864d107a2f942c984bb13da0aa47d5874b02de31d44a283bc874f0cac174905505d22c545f286270bc50cae73d8b5e847f24745d9422f987a08ca04bc09706560e9c2eb823f045e2f245c58be308420ccc25e84350e3e1cb424e8137093508be47a8217066608bc5dd423f8466025c19583a7032e053c11f45d7812e0cac482449b8466065c11fcf3f05c205dc00f823f060d0e9e1d3851f09361b6c30885d7042e1d5c53c45d794962dec4758b4689371d7c39543a78c222e6452c8b5305d2147c7268b9e86571934594858d074e126c09b814f0656175c33c84230df20cc4656871f0e5a127425e890e8df3085c55a842311dd19e65658ac1097a109c33c849d1c7e1cc233cc32f1565175e5618ae31e2e2b42195c3a704661934594858d0936)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x345a70ac36d1a2d383e15c8db49a9f0d8c6e34d03825e36d25b5cdcd03fe340a589c43d0882353a28ccc33186200bc08685190c1a200431981e88a3303d4018802f010a10f40328c33186214cc0f281e903d60aac7078dbd024e1a9c33780fd1b8614647be868f18f603242dc8b6b1b7e2c4c709cdb91c231f644c64e0f856a06bc16f822b0ae2283c4008fe68f831a7c3e082ab057204a46da47c18f8238362958dcc9c0f15cc701c4af09ad37b605d8dba9bc7157c1154dd38fc637326d8c01103b103a603080e9018d35e61b183651b8e139c6e4471184a6095c6df87111b7935a61f084e709a920364a2880c9acb01946198c3100da00dc0d3803d006a25146e04b1386022c4a586c17f02fa36d46db845116192d26128825304aa36f46dd8dcf035e07fc5a44d59907237326a8c3010321353e0998db482b70f540ad8dca9a2307fc6e647d986c60d6c68b87d91b81340e1b18d1689470f942514d0186b63702025c30d00963702641c07f190533f60c0817f1b9636d41ef84e708a213520c6c6c70d7a02ec0c68db502ba33f403f807d1b7a36dc0838b3699fb1bec0e8867b000a33025cec1db0f3a41140008b9c99ef07bc6e68d1719ea1f8c6e34cf59b9a0d8c41c8d1696830eac5a0415b879e0f246e28dc70112056a10cc3ab1b81068e129805d03a21c8410c81a3034a1ce41168dbd0b4a1c0c111855f05b63cfa260c4c11b6933966198c310ca904d609a812f08a200746e4836106ca371c671cf5b1a2d02a61e483d71b8e373c7be8c6d082202a260fc51b06160f5c1a347a18f4211c2293c527183d336604a817a99a333446c483631e1933461ad835f1b4533167df8b9f890a2e7a32dcfd10bc7014c08e44538cb6186c2f1444988a61124306445f88b2117c7ee4cbb81a6063264dc4650c19321629d8a7698d7339444b4c6599ba2fca025c04b20151e56175879495bb169c56e4c618c1215c46644c53821a054a627c36306b63632091c089010e048a626c40109c92d662108479086d057e0af8b58987716141fd4c2b8bfe182429f4c198cce0be260ac1df041130360618089010e30aa605cd590ac235a2333c087010a199a19fc05f067e1e3a5fdc58916512f96018842f02a612ba5efcf3d13f52f2e1e183bf06520dc4627437f86fe13242544bb38a6e014c1104b15899213ca332cb1517662f7c3328617113a2f7c3a7874d0e4e1e2c31d85e71de5199630b889d1796143433285e51a4918ae2c9862a97bf185c4524bdd870215da5e8c5490aa52f2e30b833111492ef62a4855894ff29fc16289b49777201c179824e977317542ae4bb7890a2272278c19709e12ece30b861517f622725cfc48711f52e7633d806c962b185430b88ac81bb037458a449f86e6127a3c1c55d0f0518ae31382e7182d088610f82210395074e31581d29737152463c82b50c192e5e22687e489470c8c2519098972b19946924b93809a029a540ca8100692e460f98b8fa0b214425c6c32d1ce92df60c1817d030a38ca5bcc18302fa34ba120c24105112dde63184851e792dbe1f685b296d70a0c0f28a478a02291a5b0c101020a12aa5afc5a70229073e1118537039d2a961ee83568cb312dc7a2872d154a19625aec5510c8d2d6e309867096b3372470881611c292d460f786c696970d947164b498a5607925a2c6550766232c078841896830f6c7b64b3f8a6e0be2596c07f00fa374a58ac255200a1e7a4a6c17f129a4082589c25104e12c462c28b28961f06bc0f14b0d820e04c20d0c0e703412c2e0e4826f16130a5402982a8960f003c00a81d089c30f641e684e0960b0e1c2574afd81fe04ca57dc4c91c9e12a257cc503069a1512579c42108f238724ccc6111fae17944cc4af1910a224a3f6c6170fd92bbe324858316512bb62c983a7184d2bae1ff832f15cf16f4623850c95cb0cc42428ae39e7a144256fc59519b21afa56ec5010a8116a66d285a90aed2b6e2d485788f531d643d44ad9871e12a238bc717193d19ce27e85930c3619cc34d4ad78c9614220e3c1c715ab14dc11140478562011a0adc0eb00c2056a0dbd019044606dc2bb49ad830e26b2569c5730b652b4628082d0959b0b0c3df44b989721f3a565c35f1e1d20c63e784b9096e20c2563c30504112b1631b8c88958712cc1574ac180ca018c55fc6090bf60afa2ecc58904f6176255ec63519110b462c282d08d73188c35c46538ca634023cfc2550f3d130615884c0948f160452340ab813a02aa55dc0ff02611b1e363868100da00140ec40fb80fa03ea55bc6110ce12ad613c80c6956701547d6811c955b03c41834aa985360aa254fc0ef20f92a6617386708783020c04483c0951b31dc6d64a89825a151a543c12d08da24742354a83825a0afa540c72b100129e62fe85ff022129b60cb831e94d7121c3e846f98c361be2534c5390c1929960cb817a81cb03940634a618c6a151252fc193060d17b67a785ed17a11b6e60586db0069296e05f80c5082d295e215832694ab18dc809440f915a103c44c4a4f915e21aa3f6c2950fd91aae26386aa949b0dcc76749ed8e0e27b43724a4986a6134c2384a478b4e15e2522c6331bc5287671a822293bf02244ef4a1387be1352117c5430f061f920a6c14d045d283e2148c649417279432a428798f60a1a4ffc0c1050d27b681684bf0462) (ReplayFast.packedGroup 6 0x34c3cd8dc281a700a400680ad1b7633dc6df80e907ed01e615e8cc8801b02b46dd80d3001a14646e1404b99ea371a006c0d303d602b46dd800d027e36f41e280c100ba041c6db807d00d60fa41f183eb1b9637146e7818509321a6403c878900960fde0f88d1681a702b46dd800d027e36f41e2805d020e36dc03e806b01a6370c1f483e307d6372c6e28dcf030a12642b0869900f2104a069c0d31b8e007426b40d3801a04fc6de83c5018202b46dd81071b6e01ac01483dd07ee0f7c6e18dcf1b96146c0c28c82801b02b4083810b01ae13146e383dd07be0f6c6e184b1001a345c06a80d31b7e36e4182868701b30d946e4400d9b6e035c6e383db1b8a0f7c6e5849907ba373c0068db901b236fc29982070a8514ce6dd80d71b8e0f746e1851b1231146667b8dbf03e20f6209fc1071b6e04fc0c2817d1b9636e41f483df01ce370a09fc01d027e0f8c1ed8dc31b8e135e0608518827f041c6db807d00d60f140568dbb00ba084c82e869900f204fc06080f5003a00bc6e284d704560b3c3c78dcb07d20f7c6e18dc70a330d8c70d44d79b8a373c1e2807d00d6017434c80790e421ce42af84130932372c1f483df1b86371c28d830f0b4a0ffc1bb4413878a00c400e837b06f20c341cd83391b8104fe1e280f5005e0fac1f683e71b86372c6e284990f1e0c3c09f41b3986630c42098dcb07aa0f446e18dc51c5206cc64d4413986630c426b8dc30792371c20983cf1b89104e2da8411082631b4306846309a9135e2308e28898b008c01480c901ae031c1f08dc687b30bcc68b42838212041c01883d9079a0f5c6e58dc71b863e9c3fe40ad857202b2120c7d91b7107fe29a853d0c1904fe1bd82cf1bc502b601780859c7e078a035c06b1b9e02b470680ad17b63732035c13f015a00bc2c7825904aa36f46df806b0506021406dce3d03c9021608a81df0b02161412082ef044501ae12a8dbf015a00bc141813f04b236f42ba82551b7e163c0428dc3015a30cc61882a10576183421889d70a7e036c68b820700d6371a06dc35f1b823d646a74085827e02b46198c31010a37140ff80db1b9d07fe018802f109a14ec2b782a103fd036e0148023010a37141f180c7015a00bc12a8dbf01b6078c13f82f681b702146e283e3027e09646de8575006230cc61882a11c55021609f80ad005e0dc406d82a1057202142628dcf04b209546de8dbf044616142bb8cb71b9913166da80310a7638a42168519022107fe4008e28810b0b3c06d82ab015a02d407a82b91b6a07fc68b90210d42343c04283eb07d2373c6e582590f1e36f419fc2df1b6d02160568031005202146e7853b06a507fe06d80ad05720a840188029067e371c0ff83dd1b7a0b7c088842d06a10cfe06d80ad05760a84018833f1b9e14ec07e433f815a09544cd8dbe81b702b401780db03d10a0e71e81e2827f02b409f8dcf04b236f412a8dbf047a330a09fc13f07c20fac6e3825b99ea370a09fc0ad004600a401780c7027e08ac6de82511b7e38342d8828303c904fe0148023015a00c400e8c3318620a8c09f85b7044b14cc534413f80620b3c05680f5021610c4087842d1b6a42646db8dc50b6e144c29d8dc3067e135c6e540ad804600a40178dbb04b6094c12b8dcf1b7e36f405684c5044a04fc2d944c59b76095c6de894d05be00c40148023003a0a8c056825b1b9e00bc6198c310ae213146e586b3085a379c23181108d67381c21884d6898b36ec12b8dbd04b6373c2b98dc50abe253416f8db7059e094c6df8029015a008c5978db90e22371c05c80b501ea00c426f84990f1e1acc03c873b06f61314187843d1ec2370a4a6cdbb04a636fc01480ad0046031c12b8dbd005e088c13c82f4815b008c6dd87111b8e095c6de82531b7e096c6e780ad01ea00bc6198c3107da372c58682f9209a0bd411582ab054236e417d857109be203c15e894d1b692c3612d8dcf07ce37141f58dc3061e0fb46e5802304ae36f41298dbf017203d4018801d00520b3c15182df1b6e12643c786b300f20dec2af88408e23096c6e783e10e2107fe70e82571b7506ce1f3856f179d06c65868c33186206c40d984491b9200cc00f835301820db468b81ff20152c360198354933730cc61883691b8225141b1836d1b8637346e48cb70a5e11241aa445986da3722103c0f1040d01ce28b8dbc809301240108dcd1eb600840398dbf063a371404083151b82371c1e3845906ce372222ccb49001a36e406c8777161a14a42978dcf1b7616ec02e86fb060207b44cd4049923a012407dcdbb01b714bc6e6408584aa3902024c3e906a211846da8459087a24740308c331862374c6e380db01ae373429185290f36373c12d80fb1b6e012404282dd11b20be2720c0e91b7d036e6e98dc7079a373c6638dcc81af035c06d8e409cb706a411e82249c9f144c2da4e4d87aa370c1ec83d11b9e371418e8cc68b9b173420d41b5836a08aa723c0d901aa39066dc800d1a2d38fe0fc8dcc9c7b07f46e64e379b823d8c6e1435786ae370a71ac52f03c938ce1eb8dce9c5720041a844ff89fe3702714c3eb06b1387612882591b7e373c07883e121213406076814088df0d8c6e1412b9b9a07f46df406b80d63402006c00d1b99039e3ec8dc6801b039c237400b801600340954bc780fe06945e381eb03de01dc68b4e1b9ee6)) (q (ReplayFast.packedGroup 6 0x2b60058dcb002a36dc0118029010237141f284a7110e031a02dc05b1a2e00546db810f006200740118029005e30cc6188d1103c6079446c85251b99016e0248dc306c6002c6e5800f002a36dc0248dc3001a36d402d806b01ea00c40118029005e371c09c83df1b72031c0bf80eb1a2e02b421e843f1b92139c2678495094e3714040830f1fe61e8c331803d06ea37041cd8694815b002c6e580151b6e01246e1800d1b6a01ac07a870101020d7c6e28dc1094e3d62007c0230052032406b80c707be371a005c02f001636ec00782ab03c602b4723812a815b00546db800f055608046de807f0159003e0058dbb001a36d40c380491b86110400a8db7021e043403580f5005e30cc61889ad0d52415c06d8b3300fe02040078dbd1b8a0d1c16f85131a2607a42ba82bb0c19036e0178e47022e36fc28980da801704240248dc301d2373c28d800d1b6a061c220806b01ea045c0058b3281d301d426280ad801a36d40c380491b86110403580f50e0101d6017807f010236f46e280750ae608aa054c51b19ee012a03ac015067d012e0cd8b07068d00560248dc3001a36d402d806b00fa060c0568dbb01d236fc09f8e470a26012c6e5844107aa1a6482b8347002a0c2c0e88dc103d607bc03a8d16809700a40748dbf0046012c063813f026a373c0568dbb001a04dc53c80491b8636d4018801d01f60f3c1e4815b1b8a371c4c68d17015236e42a2877d0b920aac569817c81f700a40748dbf0046391c02580c7001a36d40c1807d026e016c03580f5006200747f98d0f02160aac17c82cf05460524088849501f5042e0748dbf1c8e042a074c1351b9e02b46dd800d1b6a060c0358029098a012c07480bb1a2d012e09a8dcf0092370c1f0804a827f00346da80ad1b760ac409f417d85f20a8c664413f9b7e02b46dd80491b8600346da8023005204fc1e283c902b6031c4c68d170efa36e209fcdbf1c8e04d46e7800d1b6a060c03e80491b8601ac07a802300522ccc21e8441087e372c6e483ed1efa1a3c63d8d690b022f5407988390bbd04d60248dc3015a36ec28d800d1b6a04d41588116826b00346da80ad1b760ac40248dc307ae042a08bc0491b8600346da80f5004600a406480d7018e371c1ef83db1b96045c6e240ad805e02b409a8e4701b636fa09ac07d001a36d40c1806b00b604dc056813504263e440248dc301ea00bc0f481e505560a845b58b33135a04446e3843d087e372c2188dc907be139c26741358092370c0068023005200bc1e283d51b9607a406382a1022210c407dc42d110d02b609b80491b8600340118029005e03ec05681e305560a840888431085a042c1e283d5018e221c6e5410b801a36d40c1807d00d603d462b40ad826e00340248e0d03f202b207dc5130092370c0068db501ea008c014802f0192035c72384c5018e371c6df80ad07be0f6c0fe81e31b9637141558116815b29e4615853f0c0e0442024c0ad009203ea084c00d056236d2024c00d1b6a0ac4024410783e236ea056c049055600346da802f03d201e61588dba809301241f48dcb001a36d41e2818707ba371c06b80f500d60f8c6e2808118ad012600e80491b8e338c0568dbf1c8e00c41a9851306a201ac03c8f9116a203ea056c0491b8e00a4107404980620d440568dcb089a37240248e1481a7372c2268458815b035c01883530a260d44216843d001a36d403580f5186630c40c383cb166601f40058db71b7604340ff4079801a36d407a843d024d01061f483e31b9612646e2400d820e36dc018800d026a370c02081851676372a020c0290046003406380791b7226340208dcf1a0236fc2dd83cd01a603240568dbb020e36dc03e8109034501e60208dcf050601e2084c1351b860034018826a80f3041c6db817d001a04d46e1803104d602b46dd805d020e36dc03e806b0052008c00680c70192084c82e81351b8601e46e280d30216042407a8031186630c43ce8c83055636f417c82cf0292125484c85750c1a11946e6852d06b104d60208dcf01a600a4011800d018e03240568dbb00ba041c6db807d00d603d428d83d71c2236e40be8213026a1e740cd81d120ba372c1558015068e12f4349814880f301046e783d30052008c00680c7019202b46dd805d020e36dc03e810900d603d403c8dc3027e04b47d382f91b960b3c0c2870f0f1d04fe03c8dc30082373c1e9837101a600a4011800d018e03240568dbb020e36dc085806b01ea00c41ac851306f6380c6e540798082373c0568dbb0a36104a020c0d30052008c00680c7019202b46dd805d020e36dc03e810b021201ac0188c33186212c42af84d71b8a010403c81b30c1a15c46308dbd055604b40d2880b0d862fac4228663212e086c09e813e80f3003402085b50b7230c461981070212042c25884d71b8a034c0148023018e03246db806b01ea0af403c82f905ee0b3c17d8fbb1b7e09c436f8d0f0f1e372c23186b2808330c461981070212042c25884d71b8a144c02084131b85135e2b7857300f21832258c00d021604246198c310b6e149c6e6441381a600a4011800d018e03240568dbb020e36dc03580f5079e0dec6e5813502fa384a09ac07d0f3a0aac09a437b80ba01f40c2879d04260aac82e82f9059e1e3a09fc55f0a020dec714830f1b85034e006810b021200c46198c311b9a) (ReplayFast.packedGroup 6 0x370c6ac8d1708aa1162008c05b1b7a00540038dc300ce03dc0228dbb04a6356468b8e4700b2004484b80811b8a0f8c28b401180b636f40038dc300ce145c5f58d591a2e016407b8e47002a01146dd8253000e370c1f18dc501023fcc68781ef07d2372c5b386dd001e371c1f58dcf0b7609c417d805b1b7a0bdc17a82ab059e0b7c0eb8db7002201040a4405b801e371c00a80071b8603dc0228dbb04a6356468b81ef1c8e016403f8c830a260da46e083150d0a03f46e28dcf0ac2037417d820c801f016c0038dc31ab2345c07b80451b7607bc723800f0a263d8c6e0803d00be1f9c386405f800e370c1ee800f0a260d4c184805f1b8a373c03385171b7a15846e68015186630c41bb839b16721062007c05f1b8a373c0038dc307ba019c03985171b7a15840228dbb034a005407b82531ab2345c0f7800b10121b0c36588450cc61bdc10d85a5059e16e420c839b06f2125409e800e80e7001c6e183dd002a019c07b80451b76094c6ac8d1703de391c03a8c8300e501d607b80451b76094c723805f1b8a02046ac8d1700b200540038dc303de144c7b18dc1007a400a02fc0071b860c741ee801500ce356468b80f7008a36ec72385171b7a1ff4342851300be2f1c6e0836b1b9211545cb8db5030e372a00ac075002a371a03ac0791b96001c6e18067079a0f1c6e78dc501123df200ac0071b86019c00a8dcf07a601d200ac0791b96001c6e18067002a3df203cc0071b86019c1e583d11b8e01d68438dc4800f002c00380b700e9001e00580070556340c003804500f1001e0228dbb19ea371c0578d591a2e03dc0f7825303b6411433d86cb20ae02a472383651b92002c036800719fa0d1c6dc843d026236d40c38dcb07be2f52054c00b00eb01d411a80a8815f146c07340a981520f3c1ea8dc5015e372a054ccf51b8e03dc0228dbb04a6391c05480e780b6373a057ccf51b8e0f7c6ac8d1706be35e410c841680eb03dc0228dbb1ab201d202fc10b148e2d02022c06501ee356468b80e71b8e421c6e280451b8607cc02f404581ce371c03283dd018e00b46e6852f0089017e0738dc700ca0dc402f8dcb07be145c0638dbd00b6373c2b080af07be356468b8d79083502be02d8dcd0b9e15ec0fc880480bf039c6e380f70016373402d8dcf015e095418783cf0102391c6ac8d1700b2002c84b909501d2017c1a38db505722c4a074c51317b502be05781871a05039e6e6825b01ee356468b800b0a5e02b46e583cb01ce373c0d8825503d20db415580af1b921a146e2808120ea03a2073c52f07d6039a07bc0f71b7d04367a6841882170eac20c41099ab20fda07dcb0b19cd03de07b8dcd186603ec14585d10d1503ee1248ce481ef080c6e640eb8a36373c02d8d4e81d3158c6da40e780ce031c016835281b7002c15c812e81af391c6a840b9801604c2057c1871c1d02b63bb845880d70d941b58e3680bb36f459b8db680b7016c6df8dcd0b920f841f8805d017a02fc4c680eb1b72345c0578dbb00d602e46da80ad1b7a035c06d81811b9611446b440db855607cc18080db1b8200f46098cc081b7094c72382ab035207cc005805713be00d46e283151b860f3c7278b9c81af36fc6dc8d171b7602e46da800b025d02b602d8dbf07e2373402e898d1b7203ac68b83e10b9202bc6dd80b91b6a01ac12981f300b2391c05640b985621df2056c07f0016417c0978dcb055639340c08c0880d701740758dc907c2172468b85b50a5202b202ec05d00d502be29585b4815b0d946e1406b9b921f8c68b836b06ca37046e18315198d01762e483e1083610646df84e709da372c6dc8e4d030201ac6dd805d0a2602b42d88c29018d02b6030806300eb130468b406b8a5607e4634405d8602391c02e825303da2f1c0c68dbd1a2e021c03080c680b737341f08c331862016c10385291a2e370c1af8b451b81016e6e683e10b2d0126024835f1b85012671a8dcc801f3f9c6db400d9a2e02bc05b80b9001e00540fd800c802b002c015801b005a02246e28dcd079e370c2948c80801f01946f6400d9b7e36e468b800f1b760f146198c31002a13540068cbf1b8a0f3c6e1853b089a117c0f481e50b6a37247538cc4801b0f1426a843d015e002c07b8db7001a0b3c3c082f91f220ad415d868103e6359200acd1709ce0a3c347853b0a562d2c6e1400f815e02dc05c80ba801b02dc1e284d520ca10f424a86af0f01002e0148023006201246e180151b6e002c1e283d5079e0f246e58dc51b8e129c1c88239197d002e00a8db7001a36d403580f5004600a40058dcb015a016c6e7807507da031c0078dc7131a0ebc6dc8ca91b7d003e0058dcb00b6373c03a800f015a00346da806b01ea036c6dc817f0e01016e0058dcb002a36dc0248dc3003a008c06b8dbf075e371c02d81eb06c60e6468b40db80921f646e1405b8016372c01180151b6e035c6df83af1b8e01246e1805b1b76146c00780ad001a36d4035804b02fe090206bc0491b86016c6dd851b0016372c00780ad001a36d40358023005233dc06b804a815b002c6e5800f0092370c0068db50016372c0118029015a035e0bf8db90272039a056c00d1b6a016c6dd82b1001a36d421e806b01ea02b46e7807518ad02b602d8dbb0016372c00a8db70092370c03580230a3602b43ce8cf71b7e0ebc6e3836307b1))) (q (q (ReplayFast.packedGroup 6 0xcb41fe848101ce13940b28c5084b73d145984257881a177a0dac5ff0bee06d2128c2e7152506d6302860b0369063630d8bde820f041c0c6424387062f92120c5810b5102be2f980ae807303c401c423b8b162b5a11ac2430689086e67589ec8433192458842138c662be2106c58116bd081e03d8b2c83f70a8440741e38b021e9a0edc62d1ad9076614b864e83af00744a341d58c2e24220e8c64b141d071e409877883670a7c28241b180a63f320d7c2df1fce28740808cd8834b17f4674405f80be33441b2836106ba361a02fc05f034a0dac1b38d92834b3c041b68d8280bf017c78140af8bf6182430080ae83470ccc2418b9483370fc42e1418d82e608ca0c1c27f14bd05f62ca811682f3184c190416782ce36720b9c58b18cd05a630884f91cdd059e713850c82b718b4321414985da1e6209fc4851719017e02f8f20825304a45ff859b180104a62c9859517f900e61f085cc8027032c01c806d0cf61a7c1d8807b00b2061c1ea8ca70882400c009812903aa0d1a09ec0e5071a031a09cc14f02f104d62c983a713f504ae2da8576822f0c0c2de405b8b2a016a088c47b1a7a23ea087c46d01fe22da085c14f1e7d042665a82be81e7165407941078b06319a07bc2c1113103ce80385be81db1e94379872f08fa0b5a075c0eb12aa0b8c4a940eb85d20b944bb40e980ce2242073c6130cf903766c3839f1b09036606c80dd13a500be01d8350803f007c017811c81bb0cb44e740db823604642fa405580aa297206cc331139d035e2a78c90814b038405240d387a2250a064c05903de094c80140bb8666411a05ccf311e260da46d640b7820a38c205ac5670dea0b52058c2950fda12d2050c10102a9013602680a0815f00ec1aa40ad8b0620ca054c5ef0bf23d32042c033044501fe11d850e80f310042de4075864a0e5a039c6490d1101ae2c4827b0bbd017e66883691b29017661c816880b713e4573401180ca0042025c0f11ed501260a582e1048605ca023c21105260b9416a404584223b92020c273060d00de1728a94802b0ba455b400f8b0a087c2be400d870e0b62005c5830b1608ca003c58b09dd00162c583c2800716bc2da83e70af9000600082ab002a01046dd40019ab2000c0008007000a36fc079825501cd001600a8dbb0002001c05f80bd1ab2345c0058c331862275c0068dbd04b2373c67381a703ea14e4002400d802a36ec006800f1b6a356468b8003000e032400581af008a36dc461803703ea08f40e34045966e336438140158006000400582571b7a00546db817b166d00560078db50562000412b8dbd000e094c6df800d1ab2345c06488c3007a370466a8dcc801b356468b800d020d000e000800701da36fc1298dbb0006003602380448007001c4c68d591a2e03b46df846f000209446de82551b9e094c6dd80b5000e032406080bd1ab2345c0058c33186214ec3f482b5057640d421e8d650f8219ea000c00f1b6a001c0648d591a2e000405b800d000601744c6400d80be36fc6ac8d1703de01246dd40038002356402f800701e600346e28db90096370c0078db51a2e016c6dd80030cf61a7c82287e50d0a10f42898db10f0100360078db51ab20f4c1e8800c800736e402d8dbb001e36d46ac8d1700be001c0798dbf0002012c6e180c900da00540018dc11ec6333c289843d16a23e443c0405b8002012c02d8dc280930124000405f800202dc0078db5000e03246ac8d1701e2371c02ecded0096370c6ac8d1707960f346e58dcf0a7602b202dcc7f1b99012e0078db5000e35641e483d707aa371c4c6800d9b9e00346e54049834e07ac0f28dcd18fe14ac7198dc2808f001c0d381eb03ca18d405f80bd1ab2345c0058c331862001615a80468003001c05f80bd1ab2345c0058c33186200046dd800503d6011415a82bb034e011e00880491b8101160f58ff6800b016c0008dbb000a003c6da80070192356468b80592006000c62b82ab008100166198c3100fe01f46de8db7035e0b7c381826d1a250006084800f1b6a001c0648d591a2e016461780451b7e012c17d80010cf61a0434180470d7a19bc6dc826902fe32ec37d82ed00fa059a000c109000e03246ac8d1700da016c0008004808f411434f800f1b6a001c6ac8d170016064c0238bcd00b9012e084804b000a016e003800f1b6a05fc6dc898d030e372c6ac8d1706d237043ec836d1b86167c6e44005808a36fc084800f1b6a001c06480c11ab2345c02c90972006197c5f58005087a07641a1851306ad012e0078db5000e03246ac8d1700fe01f40588dbd1b6e0bc48184045801e36d400380c91ab2345c0768db902fe02ea020c1a7010900566ac8d17007a001c0648d5900da345a008c1a71019003e003800f01e2371c05c8d591a2e0db46e4845508dd003e05c800f1b8611546e48dbf01b636ec1298d591a2e07bc00380c906da371c008806b0d7a144c36340118172003c6e184611b9611546e48dbf000e03bc6dc818109ba035a007cd591a2e36fc06d8dbb017210f40078dcb08a20362007c2531ab2345c0f7800707aa003c0c08e12801f001c0648d591a2e03ac02540078016001c6e18011001e0fa46e581871b6a0054098400f802a003c6e380071b86356468b836909fd0056008800f1b8e001c6e18d591a2e00546da818701a500560078dc7000e) (ReplayFast.packedGroup 6 0x31f41f1811480bb062c046805c850b0a147e2415582aa3eaa15ac27f018d008e01183a1073a0e8c6914155a02e055200cc01905690c8600c83208607006418141878032061a185c019061506c600c81b084d30064134413d803204f2209c0190d910fde00c8e94816f006405b43e7803217d21ecc0190d61036e00c80da81630064058431180320c421ebc019210d0f5600c880c87a300646f343cf80322ad21e6c019153d0f2e00c86da81cb006407243c78032277a1e1c0190e6908e600c8238875f006428f43a780321caa0cac01903290e7e00c8eaa8733006428b43738032279a0c7c019031d0d0600c88d0867b00647dd40c78032031a01ac01900690ce64148073012d05260a485ea85bf122c7e7421d8c2e01ca05ac211016907762c58b28805f185c14a802e83470ccc0d185e50bce30b428641cf9dc634920e6cfcf20463f420abc37306790526089853681bb00640c38ad90069031630680518032014205fc0190e9501fe00c81bb0e96141c1814067812a0af2032c5831eaa0fd2031c01919f60d0410e818680c30b7c0ab40278352073a012c01902361dea011c0dd1a4100660a48065003230f43e540198f7207340a4806700c607742598c8700c218bc23883af083e0aa40898019103e1f1c21b87250e9a14443e9401980fe1ee40118019029207742598339190e01841d782a9023a02fc033862f00c611c421486152072031401380251e9a041c57781cb1fce2f3c10183bd0daa0c1a05fc1492072031405f841b1e5e296a030c14903ba185403380610916017c64b8830867338040a44065874e05243dc87f506721ee41cc81490c820f1c30a9039018a02fc00c8025039604343d9839f00fe052430a9039004600640cb811d0a120f0c2c580650fba0ffc3e243c7829219043fa8203079a2cfa1ccc1490f721fd421e807f004600642ff862d055204740cb83c707320f441ea43ab86be3ab21d3c149097207720e6c4730292185432383a7039a3da21d3c14908e6190c3168b5d0fae1f4c38b87dc873f01fc1838203078d0d5e2e18e190ee505260a484930756031403f839f05020a8c0338061079d05263ef87c702921ee41ab8ac502262cfa0a4c7df0f8e12141d5807f073e0a043ee8149032e097424787cb09ea187c1f889c50c750d5e24283ab00fe0e7c14087dd0292097456287bf0c4218ec3c2878b0d9a19d461285c30f9a0fc4263900882931f7c3dc8149158a1efc31087d315ca1f1a0a4c7b902922af41ab83ab00fe0e7c140885110861c5c425435782922af41d383ab00fe0e7c14083ca82931f7c3d783a706ae1e1c1d5807f073e09cc3da860f02910f56352881a87571ee41d5807f073e06fc1ea8767060e13b427589a10fbe1ed43e987af074e0bb44cc43d58f9e0e7c03f83ab07e2031405f83d5108620bc20d8481063e316c0c48caa87ab3e5c3e7807f07e2031405f841b063e15340c4848709ca1cfc3c3873d0d9a3f6c31d883f1056179c77a439f873e1eca1e9c5830a110f463e987170fad0f3603f802300320f421d5c3cd00fe008c00c83ab07a31d9c08e43cd8756019c03083cd079f321c02f43cd8f7201fc033806305520c1c30585ff0f42123a1d5c06700c2321c1acc49300bd01961ac806500c23a840f88d7a873f1f7c1e687cb073e2b041d587b8879b07ac23f839f0f722af40e683cb8fbe1f7471187d6839b40e400c8025039a0de40e5435786ae18ea1e4ce611d3a377c7508e9f00863a921e3c07f207200640128509060e09240e543c3a072006432a824900d10ebe033806319390eae81c806500c606940ea439f858a1efa1cbc5870a11073600c802503990d66032806103e60e5a19cd03900ce019401380190c2a30f41ac80df06721ecc3e987c5065e0eac2a5839e875701fc0328061003200946458a62873f32343348ea882cf0cc427c816687330c7c03f435980fe02fc03282810aa20a3203fc3990f860e7c03f87b907321f7c6448619157a11cc30b87d71c461f743e9807306b101fe3dc83990f8640e4033806500c6018417b82ab034a2b040ea8abd0fbe0b1c3d687cb0fae32343d9847f1b2a3adc72581bf1e8e0abc3da87d30b46168428a84c305d241d43c8807e874f121423f8826873f2b343ef439985ee018c03281a515823cac17a439783da35821bdc15b0aad0de62c4850886eb02b430383f486c3184470b43598c761e143a488dd0d7e211a1abc61f0c42205a0a1c1431b4e2b2c79243479d3607c46b8434583f22f4219fc32f15c5050e0a18c4f1b310c965df8d0a83ef0bcc4cb8306810307dc49f407b80f602046eb43238cce0bd2190c63708da151c301860b0615099e5fa8bd7174a3d2c5c1425f84be099c53d430f8c22184c5d3430b94aa2a02181c64b0c1a061e218842f006905fe19187ec824304840bf8b7d030e397a178c3c9079a0f1c78f42dd940226bc13189cc85af128442042d5801e0f9c16842cf9b0216ec6d342c196f235040bf8d2c857b087c4d442bb88f2240a15ac0871ef9093616e8c5284633c5476985611e15058e15c81e881f3337c5c140cf94de29ec38b8a74807f00fc067823101f2058c12642a381e2106a14fc3330e3230d2147c5ff0c121502141c623096e1972138c8a309022272135c92f08061e52134c1b9038200d2065c0cb184105965ad873d0c26)) (q (ReplayFast.packedGroup 6 0xcc48138d9c8d270914170468f9f2a3882345cc910c620a5458481cb03f21262341c6130cda1d34198850d0bd2300a2b7c5570c8217fc054853e853f13e414f44cd8e921d744fd8e930999095624184e480f3100403c8c4d19f2170c2708255030240020e9c4fd0b36074a258c2c3090615bc17184b08cdf0284170456f8ade28e2327c2e910f5179e32583788b9f124c45b45b18bfe157e249855e8b5320b400381bd078d15a641683c7000d150e5d48cf116e5133e17182e9144511fe51982e5162d0a162c38284889b17ec23f40639886018a0d1c48303450f4632586a281f709ec07d430f8c920f4a03ec0ef103901ee03e807a85b7183c18741b585b606d2152c64d07a1032606a80c88163185c0584049854a012207dc20301f50e362678936808f04e42b48473008e18d414a81df1fa20afc07f865b07422e7a023c56908e606fc09c804718320e342268889173e0bb417283a1090a25e21c6c1390ad211cc0df8047071a150c1d0883c8ad30e340df80470ad216a473b85b08b53220c17288c48ad3223c17288ce82672bf4554813288c3118417682e512f5150e2a182ed05ca21622a1c85305ce21fa230ca2d05ce25821c6c1bf027218e4333844d08c20e341194461837e0f8a09cc1bf008e118409c447985d20b8c43f446191120ba4220c48511ad04e60df80470272052416184c9184e23743a785e70c421c9c21b8b550a850b0e1618a3505ca2c62161c2e905c6289209cc1bf0272185c3268667052e118416181c31f56052c220446794a20ba45a644618cce193433442c3808e06fc23c84d711ba179c3108f09116504e602381bf027203ac0a4846108ce0b0a230c635052a077c7e882bf023204c2161c4c908c223720a4c149147e0b94590414985d20b8c5164139837e011c2e780470cde06fc09c82c301222a2c5818b4d16ae10840a442c3837e011c23c84d70cde0b0c58188dc8273011c33781bf0c9e025c2b48683160618ec3c286cd0e5e0a5c5a18b4d0b52044c0e18fab027204dc7a590488d0706fc023864f05d2025c445456996c6011c17485688c9f011c337847909ae193c3418b03039e28d417689828d070ba4175895b19ae40fc4ac466f852e18d40ef849885870ba417582c312a1193e327898105da28ca327c2e905d6255a23cc479147e0bb44c5447985d20bac4b044678c72051c17188c508f2231a230c61f0c422c0c1718b0083af26144634047837e011a051c331065e23a2023c0470a9a193c0518fd105020c7c7f68c148147193c14a863503be0afc7f083230cdd011e0238635052a077c15f846703ae196c23083a10d6a028c0cb905f047213ca230cd39052a18d40ef82bf092a11cc535846088cf011c14a863503be0afc24a8683008f119c02382bb1a71119e32782950c6a077c15f81d71a720a5431a81df057e125430d847308c21f6c44087d488c306ec5848fd1016e2c2431a81df08c20f9c1a6846716de3942341c2950c6a077c15f8fe10c2e04b433ec9150cf70bd433380be8cdf1254334c2950c6a077c15f86170cbf04b448a80be8c9f011c4098d38808f193c3078fd3132a34e42428889109e22cc02388c48c9f199c22646199dca299c763403f807e3bf22fbc47309ea2efa2fac7a50d3517be50482e51521178e50482e91541173e31c88850b9b0ba40a345c984662a6c1728a148b6f06fc11945b191160b9446645a996ae2d645a645a5846613222d1c5a312fa0b944b145a385ce0bb451740a3832e1d9c2b1827304fe00c4010858d014614247f481768a7b14f445f44ef89de168612386d08a7b0b1443b42bb8576244228bc53d129e0b944b344c7898e0ba41718a2a8993145c264451f8b3627a226bc4d70a3e261a2cfc59f12be0ba44c4459f85d60bb451e459792820bb44ce4155852e05522b9c281197208222b8c24d0d3a0aa22b7c2e51635159e53e82e51405158e0e181bb0a89157e305829b116d15161e180250551150e2a182e905c628622a1caff05ca286a2a0c87d116114fe15490170bc514f617682e7140914e655782e9142914ce43582c310d1147e1768a3a8a37146c17182e9145d146e52082e51645146650a82ed12e503b64f789c3129603b44f4451785c60ba45144515890a23f2282c327074d13fe081811c89df013c029817a89d710b426e44e794220b941768a97046625ba26ec637150d01ae2ec83cd00d510462088409018d135e17482eb12b9133e47f84791219132651d82e51639131e51e82e5163d13165c08bee8987196c221cfb90885121e1198507061503ae075848705ce0bb451044c1806612f601081ca803b007405141b7836e15ea25ccb0b093112d64d882e5133912c61748a26894f00845384499857e125614a813101fe0aa2243c2eb01d511fe303853508e111f60128fd088df181c22e8a6088db17c418f44658cb6007c0968320871b123c1d0437f899212a41bf900907120e347344463825a02fa230c2951fa2377405f445f83f641b222cc40d1de2001a226c537052e06ec0e181bf0c2e193422680db0a020f8a226c0b71e65066e157878b096619d40cd9008888302fc21fc42b07b110c60cc841384fe0c1a1f1c2970747070c7d585370277040408e40ed85ce3d4425b813b01d9095e2c38256845f2c3c11743a1832e1ad420984f0873b16b4063408d8b5a) (q (ReplayFast.packedGroup 6 0x358a009cd7d1c763bbc77d8def03e2004a000c00101521ccc102836302660dec247815886f738042188836840b02a4102836383ee02a600080a90e6606fc1f1846106f6243c2eb893a80870d8c021437b8152000467789390d3224ca054c0010e6602a41bd86471276243c48088750842187c16285eb16aa22f21dac93b12023b54496437b8aba02a41bd864684b317fc29f40a9815208a606681ef9fa22c2400f81ca81530714247848b03de19046208c910bfe02a41548335023a0404018825906aa050a0f7c48f0c7a155c0f781c50452193414b8537023a04042fa8cc8847b2404496891b205623c2114c48f0c7a155c17c81ef857214ac049823c808f12b419d403f8dc631c2000c0010c72123c0e3803f008e04cc0acc1eb05f6020410281bb037e0f8c11484aa808f24fc01fc0010c72071c24782fb0b3a07bc0f58047026614f42b28057037606fc19a833b07c6090c01882290eda04740ac8ee509560ed47168e7f13ae00fc705453d8c72071c2478f131b5a2a341b48aa51e6113f618a876c83df000431c848f038e1d8c0f78057066a0cec63884ac83df000431c81c7091e16746d687630c2e3c4c27e82ef1fee2a341b48ec71e621ff41ee84c118e2043406c80f103de3bf227ec0010c72123c0e3859d1e2636b43b1853d151a0da479887fd006600840e58c71014613f4670453d9612000429e865b00620cec32d80310b3a000431c81c7091e18041aa8a8c8a7b18e40e3861b0a7a237427ec8bb11fa13f448546018c72071c24787630c2e3f4414a865b057204140ff8a8c8be33abc1af8eb68b3b12f400045918592299c3738d311356350a2b0cde51be615846fc456f8caa08e42c644bd8c72154c023855c8957396476382b10c310cde2f88c108003000419b41338266126614a86a0866f071c19b44059b5a032c70543c9825216bc79c434787ba0a8a19bc62712090ae614a863509310a4e48288d31126167446042798c2e18aa05ac48f038e1d8a000c0b5127e00046208c910c8e19042ff82a900a6380408e803102020d5412c856f066e050a081c1030de509662768307042b210417c410383e20d1c76485611d7d03e636d84ed060d010e0218d60800302d430b84ab0c5a03e40e280010a4214ac08181db8a6e05567e882f882072aec08e8215020503e631686c3019b14fc03ac29705f1000617d80b5095618b40ed823d0c86122c18384ed0c2e01d429b82a90ae2182c3028609036a31c449a8691000101d6316823d0c86122c18384e909da11cc1538abb057e3fe40e2811d00620cec5b082a7047a2aec15f86170a12040c6388935048a05542918075019a1a941d5802301f2034211ec6171fee149400482079fa2040c32d41db816a12ac0ed82070fd60a2a103c52b0a4218b40e28207052e0a5417c42078c2e0aa4350811d057e3fe408141db8c5a024c103828b0a7e03043048299097a076a103c249040e0aa43028508840f0714124862d0126185c08e82070fca148c4118102840f39543008508819b16441494093860a099430b8ff70a4a0ae41558fd10cb62c2c01480f50202040c11e8279018e081c37287b10dfe1bf47f186f1078a09640668c568087356c1ad8d5c8003185c5cd87e5095e200c021800103e607c41e489c0808703441be86f501b210140f68093138235140218d7e8d2331c419a44ab816a155a04fc48b0332027c10d8654875707c41b1c3ab06d20d8c75443ab87563ad2202cd1d03da347a1becc0b1abd0c4e0f48208816b02d464886de816b06fc1f180b5061b3f3c17c42c1858234ea178cd911b2e351c18680d285830d746538daa816b1c0405a84ed04060c1a0a9c2f10d76054a068cd6b1b1e15846c240b58e0210c405a879719de1c0405a84310c7a014c068419186d20d7c724415385820b34373869f0d221bec066819081a306fc30b809f023a0a6c0828fb90406086c30640b5816a1c040df83e30862185c1548fd10c16181414d8c190406070c05f8307013e13a40a98655095616341de837d062500060688000816b1c04101830709da0bec0f582f1016a1a9c37782cc85e31bac16640b58e020bec0df843100ae027c0f580b501a31a0437682cc816b06fc1f1857120321c7419a839b086232cc677856508e613640f5833b006600c418b865b023a07a410180010b5e1bd41788133037e0f8c37d80d1080a164405a470189163f3c36fc1bf0ded05160658e0906d237da036c6df028a032c036803d1be91bee68c8d1d179a346a37bc3e305f11bd66d48d9b0ac235ba379cd9f1ae215846d946df9b4635f43cf8dae8d2334bc6a68bcd1a8100060a280cb0d22000236ecc7710911b6e078828a859f0b3c6d946d19e5a3c742b08ed88d971cdc385835b0e251b262c981168827267c209809e8d8f105402f45bb9e723bf42dd8f308d870a5425c46bd852a18c4359cff509311a2e0dd868a8c573f4432d86350205189e4898f17126117d612285088b23164442e88b5118e189c1738b5b0be9164621084fd1e1222ea27ec4210c263c2442f862b11990a4e47b88fd0c4a220205ac1bf07c622cc462829310b60b9c67781bf11fe220c27e859101691ac6198871918c51abe1088a588d530a8c71083068d4b276c4fa8f1713c11a864d282a88d2714d415f41558a6e0a5c050869302a91a6638b892c8d2b) (ReplayFast.packedGroup 6 0xe845df876300f6015c017855d0aa602bc60c8563037e07a418d8319006200cc30b8cbd055a149c14b808483d312f411982930769061619a807b80020e840e3807b017200bc0e3807b151a05561ee86a880f700040aa81c70ec614242c1802f0aba154c25e80af1832158c03d805f0a5e081449d88c1127a24c4159888080f7154c281855d0d5201ec1ee83e10bfa0d120aac001005e05540cb84f11f7a0f7c556841882ab071c0178415017200bc20a80010aba154c0578c190ac6080c183819300be0d2c063402f805e00040aa848f00ae3f042458335067629b43b38f2f00660c5c41186bd03d1055601781550c8617e4797833482ab00bc0e383350ec60e5a017c001005e05542478fc10e0a2a94804848a82ab00bc30b80730002123c7e0848b14da1d9c35e81e706f63fe428485d1028500be0aa864700d6071c3b1818503e200bc1298281015e29dc2ee42539616130415c8354805f2a941ee8635005d07c6000815500d6185c03983a104660be20c2c1550c8e071c54641558c2e01cc00083a102221d8c1bc8233061a00041d081110ec6185c03983790466055400083a102221d8c28485d1060e185c0398379046640642e28b39023605ac3298abb03e2061417c41f183f207c2117cb3900bd089e2d3820d045e291a050c0a11e7d089672b83691c89009e013892707fe23b20c8c7e504b101ae03582d2830b09bc15c855882a72b6c1c841338b8a2ef2077c389018d032614081bb0c2e0be414b83af03f207a411285dc813f1d5c0c8809e815f077c15c40a98a120ecc3b640a784ca30da04fcca31a6901ee20a86a9075a0f741934045808607b41d58d7711de0d6c6ba403d84f61624169819d01de1cc2013c3fd080623ca009c2490a11000619b8001043a011400081c3037606fc009833506760c5c2c180310a0e06142be40138002011406481c3037e009c009803d00bd009e3f2835514ee02bc018857f023a009a01ec045037e06ec0a980010c92185c247868b051e18f401e82f906aa0a5c01d403d8c2e054c2478307008a06fc0e1809f0002122c0dd828f0c7a13a43458c190862192430b807b0ada00f203dc6490c2e031c1f7856b007b13fc59f40138192054c5528351060e13b400981c70aa62a32009c04506a200040a98307061e10c420c83db078a13b43f781c3037e029c0648aa5026607ac17d86390d16190c65c82f90bfa14dc57d811d014203d403d8013059a1b9c376869f0d0200f405486fb0a820ac469a835d1a6502a61b58365019637c201ec03d1aba0d746ad403d86d6032c6f040138152004c16686e70dda1a7c340803d1b120b046ca403d807a032c6fa40c9808a00040e181bb037e0324280833506760c5c16c8031030b088c08e85368193032402281bf0376070c67781c7091e00040a9805f0fca061412982270411094e28086490c2e14a4296857f09fe2b52113c05f03f214ec78985bb19c1061628082d9077a088c2098536819301140df81bb03860004280864904f2306467781c7091e144c0a9813306a20c3c21880a7066a10641ce83c507be0f6c1ee857f0e0601ec0f58a8d03f202a40098253044e00f46938d3b0562150201ec35f007a39c4793818501910d460a9868f060d054e022813303d60bec13281f50406054c24781c71cb23b1c20282b11825054e02282030386000467786410c8e38042ff830f05520cd408e803106aa054c276814282a701141018e010c8217fc15481c3023a04040008cef061e00c41aa833509b218e40fa8265026607ac17d815304da1182156c335078e0b62147cc9119de0c4a136c35f1d1a39cc1568dfe84b329dc2bf4039882a00e465e406d8c72017c53b82cd0dd61bb4370868100d9089e73582271c8508863248508808b011400082970a6e014c08e810104420b82126c0030af108a66c58caf1b2d057e42f886310ae216c3108ae4814b02942da80030a0e3e32052c5790af602240284045800201140f782f8808b192430b826c80030004022846d127d011602280a504520934000815f05020f8c10482590bba32143b6425981de067420580c705f206d6014865a82bf02940228229049a057c29f8299039600840da876c82bf0294114824d0c8e071c3b180010c2e09642c385c70a7e0cd430585ff052a31e4147815e84b30294114824d0c8e12b2126c001091e19046208c910bfe15cc29f4229814a01140358000836b0d447f28f94814b09340008259036a071c3b180450c2e04cc7d48b39045215340e181f907c615c42b285870b8a02940f8456580020f8c75c8a7702aa0474018833b00bd08a612c8228836b2d740da4259849a00042c48259095b071c47c42598002162412686170c8617e432a424d8002123c2a8854b0d7a033430b858918ce0be20dac2590c85057e5528a8c808b12b400082d3060e14dc1548265036a09342ff85650c82123c0e3815f10c2216402288528acb12b400082a90c0a0c1c29ec5d10a1112b6000831f054e0b4c29f44619d1239b46fb82ad1b1901ae60d806a86f710342e986550c963ebc41141f183d60bec75c8587066a08141bd81f1056223247294205840a358a1bdcd3b056216421b1c0531655081675783691d8507c60f88a6705921bb434080cb1bca0da46f440ed81da26ea0acc15903da07c46be41599ac607cc75140a98be2))))) (q (q (q (ReplayFast.packedGroup 6 0x190400f86a1057e07e40f2852b01260022070c04b000a03fc0aa827b05a633ac070819c82ab01c40f740ff800a01a400286050552014c0df8413043601ee10186e280e318141548053037e104c140821a80d31574371404b9ff2001201ec71b0436339c03840058002185c002862f0c8200f47e88b09052a0aca01ec03d072e0004002862f0c8200f430b804b00d20f4411d86f70aad01a6002803d03ba0004002862f0c82012c2ab8c19000218bc320861705f20a5c29b83e30d42007c0e18203016e13fc18385071f2a2922025c001000a18bc320866b007a185c03d858b047601d41548055003e07146078091021e03fc2818f8300960c1c34780690b3101ee67780cc800b00040028fd1161201ec0df81b3183601ac0aa85588367001403d81bd007a162c0df80010c6e0a545848fd10c2e303c05b81550d4204220aac63702860ab2087c3fb01e501ee03d8005000200f430b83d3098501ee002807b03de03b618f854d03be2b1a03dc005052a2c24000861700f609bc0e5855d1d8211bc0d9407b800206d43344005800a0e5c01e406981c20ef2002c10f007a001460c82090d0a055414785370552182402b83bd009e0f0c12182b90ab6079c5318069046a162c03d857d01d90a3e15c855b00a626f4129420998322cfc000810f069e001402989bd0d5209fc093c61700a60a9c0dd80910a4614d41044005821e00f41a3828f000a0aa4132829b00ae0ef418e80bf04fd001601e810f068e0a3c002868504ca014c093428f8036020c0448127937a0ef2002c10f007a000430b8633069e0a8c093826500a60a9c16c8a5d000909fe2ae8252824f043c13f8000821f00f4000810f0b0e2b5c1478001024e043c01e82d704f60b66153853e85af161c56b800105020a3e0938587051e41944d184d2824f16c415440ed824e03b430d88dd1fae252417389be858308141514127940227744f989f702524142025c26500960ef2087cc19021e049c2a982a900a604742498cc500623ca46d6833b1929049e2d88000821f000409382a900a6007c0874127800218cc2af410f8c6602dc087403d8002185c0938fd116120a5431b803d19220ace27f86a1057e07e42928ff4807b00040938637052a2c247e88617007a00ec159891d092613fc3508f7a856700040938fd1161200f431b8143852a185c27f86a10d2500f615981271fa200f420a855d02850ace093803d0566154c0938fd1007a10540a142b3852a06160ef86a11d81049e01e8001030a18bc32081270566155c000866b0c5e190430b807503210ace0c28127000218bc320861719de080c1838f9506a601d401d4127807a10540938ff705820a4c17c853715660aca166c2b110d10b0617c82970a6e014c08e810105ae405a093c185000218bc3208639007a105421e82fb03d6070c0fc833505260be429b811d01ea010c04f82b105961b9c34f812682872acc0a1427f84fe0d3c0634185807a061420a83350aa6094a0c2c2c1183200f420a8001030a0aa40e1833507860d341ac41859832000430b8053054e06ec05b8493198a0614054410f8926043a160c03d044b124c6628224857306ec074c553062500f6000861701d218bc7e08e91007a0a5432d86a1085a042201ec0e9000218bc748803d04f6033201ec03d167d0ace021809f05620114434403d81d23f04000862f1d220c1c7ca818f0c82185c59c80750c2e14fc029803d0b120adc12784ff04023182156c61709261192147c6c1092611a20f8c63307ce1522074c28f03e2142419a85d104a5015e02b80e883e30a3c30b81f0851f124c183819d017a000430b828f1fa22c2414a8f6f03ff18dc15f81a7064202dc63f803b03fe23aa147c28f05f10a4e3608aa9025d0a3e1838f951076185c14781bf00e60f8a147c297051e162429f428f8a6e014c00086170bbe176c2ac85210c6613fa13cccc50ec5096627e833a84a7124c04241e9919607a480442258aba02a210ac6cb17721b8a102c0c1051507c6465841483d3132c19e41918a46112207fc633023a02dc27f80ff0a4611c20c2c6331f3e043a0bac6dd151903e61128d3e81e7192428080908153105419a80b88123291421f8034810b02e403dc07b06d60d9c6d3407b9b1a0db4787406d80da0ff420189d480db27c41ff89d0805f01cc33c4001866e076c000806d00f60214245811b02321d9c35a802f0c62324410182390b521b0a017c00100da01ec042848b054e1d9c577802f02de0852017c001005e01b403d80850916046c3b38aef054e097435a81970c2e05dc7ce823918e213cc25980a918820be4048892f01e624aa054c63d040629741b184a307790216000808501521d9c0cb84ef14c902a6000807b010a1d9c35a806d005e185c08c811b01f20a5464885a1040602a41f3855681f3000408d811900f601b404283350ece1ad40cb802f0c2e0a9c2d08177141609242c680510152190462085fd04020be40c8814f01f210c41a0837307160c9a07cc0f902ea0a2a054c7670c7a080c3b3819702ee3e74505860d049203e426084f3094a10ca042c48b00d901ee247806d800201ec1d08fcf0c2e01b408382f880db01ec3218647005e056c2ab8203060e17fc154800102e207ac1d0811105f60cd420a806c80f701ec02b8085038e1d8c0c2833b062a02a2042c1850002) (ReplayFast.packedGroup 6 0x1ee1968331170901d6197833116e901c649e89370e2e24c202fc2ed05d2263a02bc4f9126d0156494818b11cd013e32486a2809b13e4446404b8916124c3178e90808f03f434281b6808b000417b40439e0e05e2014ca730149008e311817c803f303418540178c22184c5d24013974a30945eb400981de0392002cec703da3bf2000c3370002185c00280091612004c0cb86b50ece005c3288a0b01c6168406382390996402200bc7670d6a0a5430b865503d209240258563086229540638507099615bc80440138002002431b8005052a2c247e88013004219ac64880170406007c13d80fb0baa011c15f84550d95007e0048005002600846488fd1002e2c24101801f048e413c4f2401f8c96192410284c104de42644114017843605c41834013800a00247e8801306f204640008637052a2c2430b8a5d002e00ac01680bd0186072c74880ed092632041cb841700bd005e00980091fa2000431b82951612185c00b866b1d2209bc1b1844b057d005e00480010c6e004c58482950c2e29747e88493002e007c1378363057e11740ba401f8012000414a8b091fa2185c18f828101da06ec563816303fd005e00080090c6e004c7e882951612185c00b81cb04de0d8c0d682bf08ba04cc2844017800a00242498b09052a000431b861714ba004c2b1803b045d004e0048fd10226000431b8005052a2c2430b8017037e29740098089017a030c055810d04fe19ac64884730aae30ec00f8617052a0644011852503aa107c3e887c90faa40dc3ed40238186022404180870c6e0afc02283ab08a20c140118229194a16cc410882509be1bd200fc7f70ffe201450f87f8802700245848295000218dc0028617002e29740df8fd1023200e448a803b0aae324400940178012000431b829516120aac17d861714ba005c0158087005a020c04480bd0186072c20d81eb077a007c31c8c9103f200a402182cb0dce4114405802719fd007e31b8a5d017a030c20d802d0926017c00f80298c6e07e44f582be802f00245848295000218dc002861714ba3f4408c801706c609bc30382bf08ae11747e78012802f00245848295000218dc002861714ba3f4408c82ab087a158c334830914aa00ec63a85070b6e406400986390cd6324410181f9060e0afc36a819302d619540a084510b1a0f141cd85af03d60bec16586e90dce1bb433183b1208a1a0400b804f06fa03440268028809f032c2b0835f1bfa37ec0698dd4809b307c178402986fa202c6b9401786ee005a009c493002605d2004cff9000a000400487670c2e195401482490097185c35a876703d20e8414580f101c640245328447089e0d8a014c0050012000435a8563086200c421580c7025e132c1a4900908e208e41eb85fb066a295a004cff9001100862498278801300241bc8c19000a000401480090c2e206401c81bf00620084215855700ea0f6201ec9911c1500e60de81c50a8900a600481bf0c2e3d3411240098012001417c821d046500260048c19000a000430b80750552046408d82f9046601440148cc50926004c08380a88053046c30b862f060e18340b581ab016d007e12c80848027185c2ae8553087e158a005caed12010026002800100120a0403a82a90236011c00588190c2e232c129400b8a7a002660c8ce7000a000430b80090552046408d800b0396011c16081ad04fe19ac40c84570892155c0f8858f013e010c15888b9117e22ec82888b280170014154811b0232000417d861703d6158c101843f1032339c66284930152004c5398e5b00160e1401c8cbd077610943b640138d8212aa004c2a71832002414c81cb009e0014182817a80130a6c2ff80050002158c10186410bfe182c66284930b9e0d1c02b834d0aa602e2002c001000a30f400486050552004c0df806904f60b4c0358ceb03321564026818f0b561e4a009c01f001218141548005000230f40aa80a70026086a00fc0090c0a0aa42fc86030002001461e801f037e01a413d82d300d633ac0cc80290ab214a43c9804c80531b043d0401f8012181415480a7043600f400486490c963e8430282a900a600040028c3d002601c40238214802701ec0344009800a00040048fd11612004c1838029003e18dc14a865b0d4214fc018842d057e1e840fc81df11d500a631b82950c2e06fc32d86a1085a1e840a18108803f00240008637052a00140098499057e3f4405382ef060e06641558c3d05f6185c58581eb03f2077c32d8055005200c421684dd018e1e8427683eb003e0b3c6098144803f168c4818e811279004e0048005000218dc14a8b091fa2185c32d84ff0d4200a415f81f513ae11340f784cb079d002630b8009105203340028013060e06640048c190c2e00040df81bb038601d415480b701920a3459c82f907c616041888eb88027002413d8281019900260028001187a002463881bf1fee15740098a6305260cd406c8eb1059a3912009c01300132cfc002801f18320a9c29f8053060e0a4c0008c3d037602dc07486330011007e59f82a70a7e014c00f8a710675007e0028c19060a080c21881eb00a60a9c1328ce7000230f421e82fb0d42047407a8101018e132c00f820f01f2048409286a71f221bbc34082c9028a0ac46b3401f88c2057c1368d291aae05846a54009824e1e82002c0050bf21814154804b01c2)) (q (ReplayFast.packedGroup 6 0xcc29b811303761934000861700860764119810b1262007c1d785f70671010e0198017002a0a5c0df85370226193400080e3003e1604284401f85b6025c00f8af1127a0e341748263046e19b4105874d05c21afc09b8bd90dae2f0200fc01f05d2036200fc2db008619b45d68761174d005e0198045052a3f4408c807f00ba19ac30b8045037e01fc00f8ea70b1a195c0008045052a00cc7e8807f037e046402e8c3d1d4e007c08984730152021404180890c26178400b8ba116e20ff40658116811319c43bf87a50e4e327c009408381922f4a03fc01f008a06fc80c81bb1fa2044c14a80150002185c0238075066a01fc041808f092633140778ed08107011c07a407f866a071c03a848f1da2033407687190105007e01980150c2e192403f8045052a3f4431b80ff023604640dd81f9003e014432087e080ff00cc00a80010c2e01cc02281bf052a3f44089811900ba011c044405d8c6219040fc906c806700cc14b8537037e070c02e813b1f5501760198297008a070c30b866703761934049830b0c6e017403f815105c215d4603409380660a5c0df8093074501ee19a807500f5024e10e80450066070c14b81bf0a6e005400080bd022604ec170820b0125017602e80a1817a0112049c2db00be025c067893d04c608da02ec033052e14dc337820b037606fc0508113002a000430b807305b601d402f80a5021a19b40498a6f0d2e1da2019c045017a06fc01980fb03b62e4c0898015000203ac02e869d0d5503ee00a8001037e03ac0e3848f066a01d40ed8113094e0d5478180e717320d0c5d6403381f601140df81db172600cc31b8617023a196c04081f50436110a08ec045052a1a8415f40fb81f601140198637146e03fa07dc01500ea03ec00081bf023903ee0ed8113000206fc075821d002a0222019c045017a000400a8033037e03ac07a80fb0c2219c437c8755065e2e245c58da116f5047607580f581f6184407a408985b619c433687a50e9a022408686bf18c900ce0228033017b18c414a86a1146e0afa019c1db037e00040758015017a16040198045037e06ec19a8295094e1a84247811d010207e40ba411d8b020afc2fd822302a6078a05ec2db0ce219b405e87a50e9a319435f8088821b1dfc33687270e9a14342f484f908722eb2076c0ed17ed04065e28bad08ea2fa202ec19f00b9029616d80a481eb3e24041405d91ce224c47a886300ba24a2074c2eb05c625fa06cca4b14ea296414f8a6e814b2d940748b52812f2d940a38b69168e0a7c5a94015837e000400a80970a9a04e4022863503be2b7204bc097008a029407a8015021a00be31b82950a6e3eac08086670c2e076411983af09ea13cc82f84cb057e0fdc0fc802e812f03d40228295014a06ec29b8113002a18e4000810d03b208cc08583af0bee025c06c410d808a029407a82950745029600a80a5014f161c0008fe10a1100ee00d803a814b03d402282950002185c0dd81211fa2044c053810d09920b0c25884c702920294047859b066611e40ab88da821b000402280f51fa2044c053810d0a29029e08e80a70991023e0e8850b011d048607a86390002071c30d8d39099218ec3c286cd0e92237435f8bc3170e39945d4411d9fae179430e888d125503fe0e181bb0c920a5400086170c6e007c15f8507025a19ea07ac6170c921a2400a40bf862215e201dc02d06760f0200ac045052a000430b80150c6a077c09c86490a0207ec33e845e802b005402282950c72000430b80ff0b5e03d431b811d0c9a199c22180bf1f52251463a803b0aa6213c118835d0da1047600080150a2a047428d8717098d047607f810da05e223427c893281ff00542398045052a000430b864901fe199c29b81bb038603d400f80b70a0e137402840e38cce038c2b140ff8c92005402282950002185c07a81bb0386007c28380ff0646158a07fc6170002011400a80f5052a19240dd81c3003e141c27b8607000203ac022801501ea18dc2398f71111a12cc3ea846308d503d631c814715e20aec1c68c9f0b2a03d200ac045052a000400a81df1d8204e424a8649064619a200ac045052a03fc0dd8fd102260004086866708fa005404b810b01b3317c3c286cd01b10056071861b0c761e14366801501b3036469c40158e92143c35f85e90d9a10dc00a410d800204342648fd70c3a24aa086c10d0bca1874263888c821b18ec7eb87850e92132435f84c681ff011414a8185000203fc30e859f1a7104261f6812a81ff18ec3c287491fae135c35f859e81fb0fc426640fb97ee2e145f98a4d17b103e62f68f10813f2d4c1748a5880bf017c521805f013d03d620e900e81e312cc2c78374802b294c00a8b4e81d32da45a383331c2d034e17487748173205449d405580aa218a023c0e901a500ce3428047006602e2077c0e7019903b659a821114dd03a617282e91649039647382e311a5038e0a7842f071e12ba070c42b1dad03662338c252091034e51882e3148503466ed8fda819b2ec43578b2681972eac5d740c9898a2fbc5f886d317cd030e3d48c9e817b19c47c587a5011102e628381e281531694053c2c30292287c052c4cf08fd027e175896481271dac7c58bf880f7154c09485af1e2901d603a807b174d02265fc8c9f17e502163088799205e3e2c3a283310a85020e35f89fb17f9) (q (ReplayFast.packedGroup 6 0x194055858b05de028a055c03b00ca01ac45582ef0c36028c0558019115102ae33282168147227424280cc81270cc44ed4065807618e420787bd00ca024c0e0807a8127229c44e848501a101ee0ef8213074e028c13440658c72103c01d806503be126c44e848f06623c4c0e08dd9137a140c530406580f6229c27c849b00ca18e4207803b04ee095c73c889a80cb126c03288a680f718e4207803b11463e0403d863503be024c4558491023a34342018f311e9a1052049cadd0289002609e8009079500ee0748001007500b63b38197005a043428482471f3a05da01dc0e9064618e4055803b01d202d42ac80cb0bce06f414a8617038a024c30d8fd1017a04642a280db069a03c4206856881e30cd40a08a57023e3ebc1ca8496817b0a5430b86a1094e3b0429280bd05e902d607486390c2e032c2c48127016a1952077c635052a185c32d86a1020a3b04295852f0a4a3f845cd40eb8c9216140bf811481d302ac31c840f007603ac06580e905a60664063840b0b560ada066c61b01990376324817f041900ee077800101e218dc0778295037a3f4402986390c2e032c2c480ab0c3603740878cc50926049c08f80c10ec6050401d80a6823f23740e78900821318dc14a86a11fea0afa078c0ef000218e405580cb01de03c42468bbf1fa2186c06e86350182049c3b180a7067e050207ec1190ad103c63338c1b05e903be06580ab0c7203a420782d30312186c44e8fc3039e317c7a3878d0b1e1d0c15b83f10822095455c40eb8c721562074cc1b01dd037631c80ab0ab1032e05586390ab9030614a86170c6a1a8432d8ec1020a149404087630c1902b63628af303ad02ae00a8ed51139028e0968ec081333f0c451889d18ba34da013c415066a028c0138f0c810f2aec760407b914e126c27c8ee080cb02ac4554061821215da016c1970c2e195c1248306801b053406e4007805a0034003876704e60322003c061005a0034064861b04e6312c0438fc300ca237400388a880cb02740bb827301590036016800d019201943b383a114da097423988ab11360ffc1ab4065801a0186451889d0346226a00cc5930d361b2407e87a4801b00b40068197074211cc00c8ac31d650066016800d074211cc3b3825d1156066c62f400d81923f0c00680990c3622a45bb889c801b00b4030819300f6019400c800c80cb00b4030811f115601ec7e181930156030428080648157317c3c586750eb21e143a4861b09f2323c7b2859506b6147203dc8ab1f8635544544061815601ec01680ab1156047c03040ab81560ca44548fc3031902ae055807b005a02ac2c183c1115601867e18f4701e2388c2c780c10a02019441a80611f6903065708ac902be2ba2055c02d0466030418f80aa818300b47e1830704ba03ac69c40ab819629fc30d8ccb096a0b142b340078326031c1c080ab000e0f3465e8dd8815b080462540858b0e3eca032c39d0b0602142bb40198c0e160c1c383f5160a05b43f783be801b02b4006801900c901ee2c18fb3024601ec060839e80f7048c2c180c706222f7200ec0e9003a3f9a016c02d00f604aa0afc4b709060aba095cd07005b04ac0168015176d00b60168015028b186c46e88a88133160c7a3858f050a3ae420483d7073215ea016c2f9028a005404c8bb70059055e0f686b881e33d1c07882ae82ab0dc474140998c92162c61486550be6087c16a8099018d051617b80010289054e29b8083052e19ba0a8c6bf04b61d1a0a2c145113505262a6806a828b186c1978bb715c5050646a82c710d903b619880ec827325ac1738a908267140411340ff8e8a1afa066c60f0c761e140668ee301fd04be27c8ca082570004064cd2b10cd00b662f8785019234e2004c02d0011049e00a893e806300c42754125811e1a32090c5c90a31037662180dc823b18541924061835e0182086c24b18dd042e42a82e7112d03fe4b48a99151d03ee35a837f018d03d62c2821f05a20e7412640798f761edc45580791145032662d80c881df204416387f281db183c33887851fde18ea00ec01d1c7103ae2e4832b115103a60cb8c5881c7135450983ed0bb50386177822a80df09cc03740d9940e0b945474037806e2832067c25112d903364b58a991521032e54289b681932824176896a818b21ec1768854817b18cc15240af858e238c470867311c902a632480c4814f046414a8617037a00941ea817f0155029643982c711bd028663980aa80bb017416e4097830e02c2049c585021d023e00a8617165502261db8291149d017612f8b6d04be0172042c381018d020e00a8bb280ff0b94314403d807a36b203dc07b058e22ba03dc0150a6501c6240868280bb0984521404388461702017cba306662dfa00bcb5305d6264a00ac01719de011401780150fc2005c14a86170002077c7608fe10cbd00be00b80af0089007e074898f05ce2c9200bc0010c2e005c02e8c3d0086308c2b1801f0c9a0a5c07081bf005d017600b8043008a0a547e8811900b9010e0508017802e00540384017814e005a019c187070612bc254816f14260efa00fc00105e9005e30b8033002e193433382970a6e158c0df81bb0386046400f804500ba30f4243402f8a0e08ca00fc033002e070c0dd8297037e199c2b1864d002a185c022801f0616141c017807a803f005400b8297037e) (ReplayFast.packedGroup 6 0x14630a8009005600ec2dc80510c62008e32081c5037a0a542ab80f30045014609381bd1fa20a54318848b08f600c432287630182009e0538026807f165407f877302ae16fa01dc03f007618c4320854b0056229c44e85890c2a319c6358e8502d222a444d86491e5d00fe01586310076190c320854b08e6228c1698189114e188c27184b7007e2282025c68310dd00ee01588a300123f3c239803b11563f3c239889d00930cc462e840300831c245c8836e807721c411689b513721fc401d8682807f192c5fd4037852a3f4408d811904de41b2015c02b006e0024318864309160a5429f82950c6218547e884c10236009413781ad057e3f8422b403780562264327889d04e21a0a018c1e51bba41b2015c00100120722011c87710e200ac43a401d9922155c004c065002a006c01f801d1d4e00244ba8fdf006e162413b88970c9a008c32a8459012e0cd466682fd11cd008e00d8015007e00740048ea712ea3f7c01b8897004624ec14e8277038224a40248af700620102024c0151d4e00dc44b829d1fbe09dc4ba81c10c6a077c762854d013201ec0d08abb009241b2020c4fb0b363bac3d2875d20de082c1708c4b026e053c44d849f123d00c625984b700c6247a011c29d04ee162415e84a1043e025402080be80133a9c00a828105de0c7c0518d05032605240358589032e0704063802303f2026c04e81b91152309c3a38f451152028c2c480c71b4a341401880091d32114a018c0e3015e17b402c40238b120a046d281c102923a9c1888241056e181c042850700a2012c662833b0d9e12a403a803101f1007601f8015003600740118975127a3f7c01b889700ce24ec037859309f62bac44d809d0b1608e45e5406f8036005400e8023007e25d47ef8037112e019c49d893d1252164c8288ace80cf0a74250804101ea09d4033403785c62ac2011c01d007e005401180d700de00dc455406f81ae005461e8615042e2aac2f181671545008e00a8023115500f62cd8150804700fc00e802301ae00de00a803d11320bf44538ff11661008e011801d007e00542c28037053a128410f80d7049a01046a9821f0b0a005412680410e2e3892020c507029609a201bc01d007e00546354023803a00fc00a8539004600540668aa68047035c555401d807e005400d80230082006c01f8023006e005461e82ef003a25c409c80ab019d007630a801c806f005401b8041816a09cc17787671a0900de00a80a105de086428b4023802a006c01b8079115a00546778fcf0b5e0104239806f0312008c57a803d02a1008e0688ae915720ffc01140d1880613943a08675007a16f203cc01500f2032e00d88ac80f3086401bc03f05f600540658fcf08e600dc177851702ba2bbc06c85ef18b61cf43b88078806f00fc0658cef002a0bbc2738121006e033631185950806045a065c015003602d617780a2803b02d400e40a1832e01043248aef014101be03781dc81870a8454140bd8bca13ec6e8865c8137093c0d480e080b31be432e401d987a0bbc3188c9119de18543b3818304e607f465882b51c720074203809b20120f941f488230caa01641dc80bd157e141415f40bd8c2a04c47dc83f8816b192c3b382730ade0c1458a82b4815f12a40a681310349028661e8c910ece060c17781fd003a016407d407189a217b479a40598c621854303860b08bd00fe0578ea700b230f406b8071014223ec01f890280e3248c03888fe80b302bc31880590c8611cc3414059815e3a9c06b88ff11ee016448140af8036005445640ad9252301448940198c4a0062055c42108ee3c2201dc3310075028e50b82e5153900fe201803e81430cc41b040998a9a305204bc331159d0166061812e807f18442ca8c1c8077100c35b8c5d20a21204384873d0ee213841b784e50b86016406a82ff03023d4a015c40315d9006e01d803f0056006c0e5803f00cb00543de403f807e00045db803f05de317c3c2803b00ca316c504406598be1e1469c82e518b62a4201fc03f002a019414a803b0a7d019601f8295002a185c01d8fd10982405c0898053004a334c13781ad00ca025c0e888d711b6110470f40978c72051c8368c5f0c6a1e143a486bf11c1019630d803b0c220b1c437886505d2305c7c5902f0b1e0ccc43a8835028100fe44c803b0c9e227424280ec807b37ac454403b80ca0004032832300ca005401d80ab0b1600fc01e850903ee1b8a01fc1bd1fa2014c14a80150c6e025c35081091d82020401f40978c2e151407e8c990dc62974050403d80ca02ac7e88053052a185c01d8639024e123c0e386e31b5a00f431a80a714ba050c63b403d807601940938639038e123c6d68617012e02ac04c822d0146057404e803d058e07cc4728adf11c1028e03280150c36028c46e80ad015e21d2056c0651fa2014c0898295027612840568998815701940008065037a3f440298295002a185c01d81410c36049c37180ab061613dc287874d0f16317c22082c7027e21ba055c639038e0cfa051c639071a1c5c15d409981be095c17986e2812f019400080970b16161404c409780ca06f400a86170076025c04c850902e61b8c1158bba8133019430d801502822e7c08f409784420192046c64b012d019601d806500d6026445580a30ece0e8435a8473079e355471188a9114e161431a808c8147)))) (q (q (ReplayFast.packedGroup 6 0x7630b80730aaa046c13782890039005e02c8067003e002c00d802302260a5430b80090c2200cc0de80310bf200ec2f380df088a24ec47a8c2701761d3400b866c807724f40948021127612ec01f40338016006c01182950c2e002402f802f00a6405c260902904de334c83685f901be013449d855914c627fc1438393020500be2aa805d0512018200fc0590046007c03685e702a60bd200fc06700b2008c00586170012006c039893d003e008638b89fc803f185c03982890aaa014c137801d824e298a002c023052a001401780470b12071430b81bd003a043c7e880b70016002400f8119004a0f64731822b1776008200fc023052a001401780470b12071430b81bd003a043c7e886370016016400d86a1094e24ec817801f0c9a0a940a184930a8d00760118047037a07147e88005016e18dc02c82950016185c004801b02120464054893b184e1d1c7a2875b003a00ec49489370506247a00ec0e5205d0016005801b0046011c7e881bd000a123414a808701022efc3b1805902260714017804b004a00cc06e88f5003a287c482404b833e030402a8e96803b2ec45e486ad17d900160118047037a07147e88113005e016414a800b0012006c01885fd0bf217ec2468bbf000a00cc47a804b1f4a01c4028801d2056287c5f1405185a2128404185cb02de26a2025c0e500ad00ce01285890c2e03f40198b3900e1001600d80090016008c7e8811300ca2efc2468295038a04ec02584a105c221045f085590009012e00d800b003e0142023c02f0016008c02c82950c2e002400d804b00c63f44260811b004a334c0d681d100de291c1198047156e22343d280bc80df224c02b8047013e1d7c17481ab084609f409b8c930939013602689fc80af015c446404b8016008c30b80090036012c7e8803700a6044c31a81cb00de08cc0d5858102de05ac505406f808e0142032c9f313ba1ab44f1404b8016006c02f8ab70f4a02b2017c05900460a5400586170012006c02580651fa2014c49e802f052a185c7e8811900a618dc01c842b015206f403789151cc619441158bbb00d101be2aa85af025234547a689451e2a1c5c66e402f84de072c66981ad03a20174308806f0f06163c2df8cdb0cc20bd43b8876f026e041c338802f0cb21d7a037c93d0e2e24da032c04b0016008c02c82950c2e002400d80631fa2014c0de810901e621e449e88e7127602e425d4063804600240f7404b80b2008c14a800b0012006c0318fd1023212345df805300ca00e40de804b010e023426885ed00e214ac07580b91e6d019602e8289006e3bf431a855480c701b40118065038a3f4402c82950016002400d819f010e01bc32680ef027612345df84a11d2e239c180884100c501be0408635038a3f4430b801f00de1b8c27f902f0a0224ea037c0ef1fa101862d78060807f00fc5b4406d8012002c00d8879127a00fc49b406580ca18d4004901700460a54836826f00a6019e7e8802280cb016400d800b00be1844336888d0cea13e45b48be917fe3d0453a40638c2e18d42468bbf09fe149477e406182523bfa02cc00100450146308888d0f3217a427c8723175a040421b404b977e12342aa803d0bf601c41e4800d8b0a0e3c030800c8087192405881e48077053c1708155180d008e065800b8016008c000832280471ef4005c6310c2a00240058c3d004600ec14a8043007900ee01d800a809302ac45440438d863f44015811b01b606f418140238c62002c3208643187a0024011854b007a010c0248473066210d438f87291142227c21388a680870024318800b187a1904011854b113a00f614a86b2804718c400586410c8611cc61e80090aae008c021804b052a3f4408990290056086408c906d0a56014401e833108750146000890109f6240c2c98aeb09761ec46388b3c8097002c61e8043113a0124318864308e6086478488a88093108c2108906808718c40048c3d0d8600ee61e889d004f1a5444f40238016002461e80230002009c10c80430076276a021c043039a00f6392874d1c0900ee00489c713b2309c817874905fa33ca015c631000203bc32040278c620a5461e84b88047002c318864308e600240118219114221bc2118f0910e9008e318864308e60024011802710de26cc341402785de1d9c7bf8e3880470024318864308e6165c025400b807a3a2c01e8615007600ac0de81c5052a009c0798fd1001618c432088fb022600240118f68804f00f401d802b024e3f44318848b022219143b180c10c7e009a01ec009007600ac7e881bd001623ec0e28113052a18c430a8031016e042408c86430152008e23986b11249002e004802b00763f440de8001038a0a54318861505be02dc0058c910b12152c321810908e604646a480a9003a049c08986b1123608f425b8509013a03f43b2807d13c9007647f803d1201002e015803b00460b7c318801d0c8218540de81c5052a03cc7e8800902263da4239800b00921ac449c400b9206100c0054023801221c4004803b00563f440de81c502260a54318861500a2016405b802319221624321854b08e604246a48119015221bc03186b113f1018e35f87471e8a0544141851e804700ac01d800900a201643188615004501660938fd1037a000414a8631091611ec01886450ec618fc07789db01262784053806d07e5) (ReplayFast.packedGroup 5 0x1c1c3938423097e27240094011801a001414a86170002245431b80150006002c0078c3d1d16005c02988fd0c2600440de8039006a02440a18a8908e6217c46f826b124100460018005002a002c000800d052a005c47e861300a6003c7458c3d0c6e185c80b8289011e09bc1f38ec108ae11740f890290b1e00440ac8481124100464e589a701a627d2004c4db20150006000864d00160bd2000c011001a18dc00280150c2e000c00b81130002003c61e864311fa11cc00c80090b12195c48b8c250e3e3d144958283124100260068637000a0a5415f844b0012005430b84c1036100660028011002e0de400280150cfd0046005800d0c6e001400a80031892003a006c005001a0044745800b002a000c007401180163f8400686350006001400a800b001e00443218473003200dc10c8fd1023206f4029808d11fa2ed40898b29014e09140bc81cd0e4a1c7c33a872d0cc204dc0b58267122e127425984f307e2170c17e86d716ad00460028019052a00347e880870102046431a8015006e000c005800f0c2e044424586450ec614bc00880a709161b1a00cc003000a0054005800f001a00ac00b400d800a002c00640179fa20012006c01500060034007c0a51261003600a86bc8017000400240098c6e030a002c8a50007006c00587e1000a008c30b8009000600340078fd1002e00e42158e63005a0bd200bcfd101b6046c08c82950c2e1304669826f1d8200047f086350362115c22d86770cc1003e0118063038a3f4414a80010276185c17a82e1048a319a006c0030c6a001401182950016002400d800d001e3f4408c811b006e06f40898087011a0204222893b002e03f4053840d00d1005e00e8904801f0034005801b00b2018c49d8fe10036002c48280231fa2044c00788f5038e287a007c61701be162c49e8019122500360018635000a008c14a861700121924280845f03c200347e88119023600dc012808d02fe03ac00785ad0329003601180030c6a19242808617040d000e011800b0c2e002400d8003000200347e8811b0226005c00f8559007620a437184db00ed007e31b80230016185c004801b005e24ec4828fe1024a037c20f801d817623d200bc023001a3f4408d81190012000c0008637052a002c30b801b00e602a449e8555085602dc0108039034e0a248148a62801b002401181090007002c01186170012006c02c8fd1007a044c2fc8003007620a406f8893127623d44828e870b9a287a001c0090046005c01e85fb0bfa3f4408d811900b2002c30b801b00e624f42aa8021003a161401c81bd001a010c00f82d10106000a00fc5850052298c403899718dd)) (q (ReplayFast.packedGroup 4 0x22b431f848b001608fc450400b87fa0ccc00288ad0c7e11cc308864b08522fec43d8017074a00541b881130ea2002c073401799da1c5200ac3a9074a022c1b885310166225c259807e801b229444e833319e21d3c3938743001a228c1388c55187e32b41b884b301662282006c005187a22b2005c2e5112d002661e88a2800b18e40024003800622ac006800b05de002400a400390ce229419783ff026a22a41ff832f00062e3c2c7826115a221ea00ac8a910ce229400582ef112a309c3a3875303a6229c0e480150b1e164c455854b0bb1005661387471e8a0bbc7178894800f22b4002c0050002001a006c0010019002e00080c91159001600580048023161c00088950022001407b88671d2217e45944011800200444568007800e2292008c5870c2a319c008400b802a002a009c8a500b622aa008c00105f1003e2a8806a80131404004400d912a03dc433400b80020222004c54b044d00160008d0880070cbc6228c470a21000600080030fa900060028011001a18dc14a82a900a6194400080150c2e000c004800b001e30f474586410c8603bc00981bd00720d3400b80fd013a1a1c5054017866a10543654013801a18dc0088003000a0054005800f0c8611cc47e864b00023a2c14a82a900a6002436c81130c9a1324144877f02f2) (q (ReplayFast.packedGroup 3 0xc45583ff0012228c138800b18ba01044334009913a229400288ad001212240134009914a0014456889d000e226c199800311560ffc02d815b114d001e0038009113e22743d588a5066200343a787270ff50036452889d0c2a318c02788a88013001c44e88a50012000c45590510d6e163c2c984b3096e22a41ba88a08007004444e889b114a000c453800d113e36747138cf08017227445588a3073610041998013114e153c19a84151e1d000e44e88a5000a22b42a5863f1136000c244889f19de324409980488007229400288ad0c7e11cc30888a307fa002c42a81650f2a042c0628899001e000a005c8a3000a) (ReplayFast.packedGroup 0 0x180010089000e4528005115a2274003889b0666)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33219 : (runProg 6 (evenMask 217) (s33219,get4 s33219 0) p33219).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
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
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h26 h28 h36 h46 h52 h54 h63 h64 h76 h79 h82 h87 h94 h95 h100 h106 h110 h114 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s33219 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4170,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u82 Z1008 82),Z5190,(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨Z2044,Z5869,Z2044,Z2044⟩,⟨(R u121 Z2958 121),Z7022,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4773 u12 12) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1226,(R Z5318 u26 26),Z1226,Z1226⟩,⟨(R u36 Z2253 36),Z6270,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3355,Z7417,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4864 u12 12) u76 76) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1623 28),Z5422,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R u121 Z2544 121),(R Z6668 u52 52),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3645,Z7798,Z3645,Z3645⟩⟩,⟨⟨(R u7 Z714 7),Z4980,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1900,(R Z5738 u114 114),Z1900,Z1900⟩,⟨(R u126 Z2800 126),(R Z6837 u52 52),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4528,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1067,Z5222,Z1067,Z1067⟩,⟨(R u57 Z2086 57),Z6006,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3022 57),Z7146,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z295,(R (R (R Z4791 u12 12) u26 26) u76 76),Z295,Z295⟩,⟨(R u121 Z1277 121),(R (R Z5342 u26 26) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6404,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3424,Z7583,Z3424,Z3424⟩⟩,⟨⟨Z493,(R (R (R Z4883 u12 12) u76 76) u114 114),Z493,Z493⟩,⟨(R u65 Z1701 65),Z5517,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2640,Z6723,Z2640,Z2640⟩,⟨Z3708,Z7823,Z3708,Z3708⟩⟩,⟨⟨(R (R Z809 u76 76) u79 79),Z5064,(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨Z1931,(R (R Z5768 u106 106) u114 114),Z1931,Z1931⟩,⟨(R u63 Z2842 63),Z6873,(R u63 Z2842 63),(R u63 Z2842 63)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4682 u114 114),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1106,Z5244,Z1106,Z1106⟩,⟨Z2207,Z6060,Z2207,Z2207⟩,⟨(R (R Z3119 u92 92) u128 128),Z7267,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4811 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u28 Z1399 28),(R (R Z5373 u26 26) u106 106),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R u63 Z2417 63),Z6470,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3498,Z7622,Z3498,Z3498⟩⟩,⟨⟨Z620,(R Z4905 u26 26),Z620,Z620⟩,⟨(R u36 Z1771 36),Z5600,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2661,Z6764,Z2661,Z2661⟩,Z3761⟩,⟨⟨(R u82 Z902 82),Z5110,(R u82 Z902 82),(R u82 Z902 82)⟩,⟨(R Z1975 u110 110),(R Z5805 u114 114),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6893,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R (R Z3996 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4747 u12 12) u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1195,Z5283,Z1195,Z1195⟩,⟨Z2233,Z6176,Z2233,Z2233⟩,⟨Z3317,Z7321,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4833 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1498 u94 94),(R Z5392 u26 26),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6532,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3547,(R Z7676 u52 52),Z3547,Z3547⟩⟩,⟨⟨Z654,Z4933,Z654,Z654⟩,⟨(R u36 Z1823 36),Z5636,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2735,Z6813,Z2735,Z2735⟩,Z3806⟩,⟨⟨Z958,Z5162,Z958,Z958⟩,⟨(R u71 Z2013 71),Z5832,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2933 57),Z6963,(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R (R Z4044 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4236,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1021 u92 92),(R (R Z5198 u26 26) u106 106),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z2059,Z5926,Z2059,Z2059⟩,⟨(R u121 Z2962 121),(R Z7029 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4777 u12 12) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1230 u87 87),(R Z5323 u26 26),(R Z1230 u87 87),(R Z1230 u87 87)⟩,⟨Z2274,Z6284,Z2274,Z2274⟩,⟨Z3375,(R Z7466 u52 52),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4869 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1659,Z5473,Z1659,Z1659⟩,⟨(R u121 Z2551 121),Z6688,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3653,Z7804,Z3653,Z3653⟩⟩,⟨⟨Z758,Z4986,Z758,Z758⟩,⟨Z1908,Z5745,Z1908,Z1908⟩,⟨(R u126 Z2813 126),Z6859,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4566 u106 106) u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1074,(R Z5229 u114 114),Z1074,Z1074⟩,⟨(R u121 Z2121 121),Z6020,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3032 57),Z7160,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z302 7),(R (R (R Z4795 u12 12) u26 26) u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5346 u26 26) u114 114),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R Z2342 u110 110),Z6425,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3430,Z7605,Z3430,Z3430⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4887 u12 12) u76 76),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1712,Z5551,Z1712,Z1712⟩,⟨Z2645,(R Z6729 u52 52),Z2645,Z2645⟩,⟨Z3716,(R Z7828 u52 52),Z3716,Z3716⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),Z5068,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5779 u106 106),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2854,Z6877,Z2854,Z2854⟩,Z3884⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4698,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z1115 82),(R Z5262 u114 114),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z2217,Z6084,Z2217,Z2217⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7273,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z334,(R (R Z4818 u12 12) u76 76),Z334,Z334⟩,⟨(R u28 (R (R Z1415 u12 12) u26 26) 28),(R (R Z5377 u26 26) u106 106),(R u28 (R (R Z1415 u12 12) u26 26) 28),(R u28 (R (R Z1415 u12 12) u26 26) 28)⟩,⟨Z2429,(R Z6488 u52 52),Z2429,Z2429⟩,⟨Z3505,(R Z7632 u52 52),Z3505,Z3505⟩⟩,⟨⟨Z625,(R Z4915 u114 114),Z625,Z625⟩,⟨Z1802,(R Z5608 u106 106),Z1802,Z1802⟩,⟨Z2665,Z6773,Z2665,Z2665⟩,Z3776⟩,⟨⟨(R (R u82 Z912 82) u114 114),Z5119,(R (R u82 Z912 82) u114 114),(R (R u82 Z912 82) u114 114)⟩,⟨(R u7 Z1984 7),Z5812,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2910,Z6897,Z2910,Z2910⟩,(R (R (R Z4012 u12 12) u76 76) u106 106)⟩⟩,⟨⟨⟨Z141,(R (R Z4753 u12 12) u76 76),Z141,Z141⟩,⟨Z1203,Z5288,Z1203,Z1203⟩,⟨Z2237,Z6209,Z2237,Z2237⟩,⟨Z3322,Z7371,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4849 u12 12) u76 76) u106 106),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u62 Z1515 62),(R Z5398 u26 26),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2487,Z6620,Z2487,Z2487⟩,⟨Z3582,Z7707,Z3582,Z3582⟩⟩,⟨⟨(R Z678 u46 46),(R Z4941 u26 26),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u36 Z1831 36),Z5645,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6817,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3823⟩,⟨⟨(R Z969 u87 87),Z5168,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u71 Z2021 71),Z5845,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2945 57),Z6977,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4264 u26 26),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1032,(R Z5203 u26 26),Z1032,Z1032⟩,⟨Z2072,Z5968,Z2072,Z2072⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7064,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z269,(R (R Z4781 u12 12) u76 76),Z269,Z269⟩,⟨Z1235,(R (R Z5330 u26 26) u106 106),Z1235,Z1235⟩,⟨(R (R Z2293 u76 76) u100 100),Z6304,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3384,Z7475,Z3384,Z3384⟩⟩,⟨⟨Z436,(R (R Z4873 u12 12) u76 76),Z436,Z436⟩,⟨(R u1 Z1674 1),Z5478,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R (R Z2586 u18 18) u52 52) u54 54),(R Z6704 u52 52),(R (R (R Z2586 u18 18) u52 52) u54 54),(R (R (R Z2586 u18 18) u52 52) u54 54)⟩,⟨Z3668,Z7812,Z3668,Z3668⟩⟩,⟨⟨(R Z783 u12 12),Z5008,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1919,(R (R Z5755 u106 106) u114 114),Z1919,Z1919⟩,⟨Z2826,Z6863,Z2826,Z2826⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4590,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1079,Z5233,Z1079,Z1079⟩,⟨(R u121 Z2128 121),Z6030,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3048 121),Z7196,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4802 u12 12) u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u28 Z1349 28),(R Z5350 u26 26),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2347,Z6436,Z2347,Z2347⟩,⟨Z3446,(R Z7610 u52 52),Z3446,Z3446⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R (R (R Z4892 u12 12) u76 76) u114 114),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R u36 Z1726 36),Z5561,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2651,Z6752,Z2651,Z2651⟩,⟨Z3737,(R Z7844 u52 52),Z3737,Z3737⟩⟩,⟨⟨(R u65 Z851 65),(R Z5074 u26 26),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1957,(R Z5784 u106 106),Z1957,Z1957⟩,⟨(R Z2874 u87 87),(R Z6881 u52 52),(R Z2874 u87 87),(R Z2874 u87 87)⟩,(R (R Z3976 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4722,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1132 7),(R (R Z5271 u106 106) u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2222,Z6104,Z2222,Z2222⟩,⟨(R u126 Z3197 126),(R Z7281 u52 52),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4823 u12 12) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1455,(R Z5382 u26 26),Z1455,Z1455⟩,⟨(R (R Z2450 u79 79) u127 127),Z6508,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3521,Z7663,Z3521,Z3521⟩⟩,⟨⟨Z644,Z4922,Z644,Z644⟩,⟨(R Z1813 u100 100),(R Z5613 u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2710,Z6786,Z2710,Z2710⟩,Z3783⟩,⟨⟨(R (R u82 Z916 82) u114 114),Z5141,(R (R u82 Z916 82) u114 114),(R (R u82 Z916 82) u114 114)⟩,⟨(R u7 Z1992 7),Z5821,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2917,Z6911,Z2917,Z2917⟩,(R (R Z4024 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4761 u12 12) u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1207,Z5303,Z1207,Z1207⟩,⟨Z2241,Z6232,Z2241,Z2241⟩,⟨Z3331,Z7379,Z3331,Z3331⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4855 u12 12) u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u95 (R (R Z1600 u79 79) u87 87) 95),(R (R Z5404 u26 26) u114 114),(R u95 (R (R Z1600 u79 79) u87 87) 95),(R u95 (R (R Z1600 u79 79) u87 87) 95)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6644,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3589,Z7718,Z3589,Z3589⟩⟩,⟨⟨Z689,(R Z4948 u26 26),Z689,Z689⟩,⟨Z1871,(R (R Z5711 u106 106) u114 114),Z1871,Z1871⟩,⟨Z2758,(R Z6827 u52 52),Z2758,Z2758⟩,Z3827⟩,⟨⟨(R u28 Z978 28),Z5175,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2030,(R Z5854 u114 114),Z2030,Z2030⟩,⟨(R u121 Z2950 121),Z7009,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4127 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4350,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1047,Z5208,Z1047,Z1047⟩,⟨(R Z2079 u100 100),Z5988,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3018,Z7107,Z3018,Z3018⟩⟩,⟨⟨Z289,(R (R (R Z4786 u12 12) u26 26) u76 76),Z289,Z289⟩,⟨(R u121 Z1270 121),(R Z5336 u26 26),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2310,Z6328,Z2310,Z2310⟩,⟨Z3390,Z7572,Z3390,Z3390⟩⟩,⟨⟨Z472,(R (R Z4878 u12 12) u76 76),Z472,Z472⟩,⟨(R u65 Z1694 65),(R Z5511 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2631,Z6714,Z2631,Z2631⟩,⟨Z3677,Z7819,Z3677,Z3677⟩⟩,⟨⟨Z804,Z5047,Z804,Z804⟩,⟨Z1923,(R Z5759 u106 106),Z1923,Z1923⟩,⟨(R u63 Z2833 63),(R Z6867 u52 52),(R u63 Z2833 63),(R u63 Z2833 63)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4633,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1100 u54 54),Z5240,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R Z2161 u46 46),Z6041,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3071,Z7242,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4806 u12 12) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u95 Z1384 95),(R Z5366 u26 26),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R u63 Z2407 63),Z6452,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3470,Z7615,Z3470,Z3470⟩⟩,⟨⟨Z603,(R (R Z4898 u12 12) u76 76),Z603,Z603⟩,⟨(R (R Z1761 u100 100) u114 114),Z5578,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2657,Z6759,Z2657,Z2657⟩,⟨Z3756,(R Z7851 u52 52),Z3756,Z3756⟩⟩,⟨⟨(R u82 Z891 82),(R Z5085 u26 26),(R u82 Z891 82),(R u82 Z891 82)⟩,⟨Z1969,Z5793,Z1969,Z1969⟩,⟨Z2878,Z6886,Z2878,Z2878⟩,(R (R (R Z3986 u12 12) u26 26) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4737 u12 12) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5275 u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2226,Z6146,Z2226,Z2226⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7288 u52 52),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4829 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z5387 u26 26),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨Z2454,Z6516,Z2454,Z2454⟩,⟨Z3531,(R Z7671 u52 52),Z3531,Z3531⟩⟩,⟨⟨Z650,(R Z4927 u106 106),Z650,Z650⟩,⟨Z1817,Z5621,Z1817,Z1817⟩,⟨(R (R Z2716 u100 100) u114 114),Z6806,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩,Z3789⟩,⟨⟨Z940,(R Z5153 u106 106),Z940,Z940⟩,⟨(R u7 Z1997 7),(R Z5826 u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2926 u128 128),Z6928,(R Z2926 u128 128),(R Z2926 u128 128)⟩,(R (R Z4035 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z4766 u12 12) u76 76),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1222,Z5308,Z1222,Z1222⟩,⟨Z2245,Z6252,Z2245,Z2245⟩,⟨Z3341,Z7385,Z3341,Z3341⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4860 u12 12) u76 76) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R u95 (R (R Z1605 u79 79) u87 87) 95) u127 127),(R Z5412 u26 26),(R (R u95 (R (R Z1605 u79 79) u87 87) 95) u127 127),(R (R u95 (R (R Z1605 u79 79) u87 87) 95) u127 127)⟩,⟨(R u57 Z2509 57),Z6656,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3615,Z7722,Z3615,Z3615⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4969 u106 106),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1895,Z5718,Z1895,Z1895⟩,⟨Z2767,Z6833,Z2767,Z2767⟩,Z3833⟩,⟨⟨(R u82 Z1000 82),Z5183,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u36 Z2036 36),(R Z5860 u114 114),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u121 Z2954 121),Z7015,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4152 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4171,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u82 Z1009 82),(R Z5193 u26 26),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u36 Z2047 36),Z5874,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u121 Z2959 121),Z7023,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4774 u12 12) u76 76) u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1227,(R Z5319 u26 26),Z1227,Z1227⟩,⟨Z2254,Z6272,Z2254,Z2254⟩,⟨Z3357,Z7428,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4865 u12 12) u76 76) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1630 u31 31) u64 64),Z5434,(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,⟨(R u121 Z2547 121),Z6672,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3647,Z7799,Z3647,Z3647⟩⟩,⟨⟨(R u7 Z716 7),(R Z4981 u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1902,(R Z5740 u114 114),Z1902,Z1902⟩,⟨(R u126 Z2806 126),Z6856,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4530 u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1070 u87 87),Z5224,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u57 Z2089 57),Z6008,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7152,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z296,(R (R (R Z4792 u12 12) u26 26) u76 76),Z296,Z296⟩,⟨(R u121 Z1279 121),(R Z5343 u26 26),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2332,Z6408,Z2332,Z2332⟩,⟨Z3425,Z7584,Z3425,Z3425⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4884 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u65 Z1703 65),Z5518,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2642,Z6725,Z2642,Z2642⟩,⟨Z3710,Z7824,Z3710,Z3710⟩⟩,⟨⟨Z811,Z5065,Z811,Z811⟩,⟨Z1937,(R Z5772 u106 106),Z1937,Z1937⟩,⟨(R u63 Z2843 63),Z6874,(R u63 Z2843 63),(R u63 Z2843 63)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4686 u114 114),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u82 Z1108 82),Z5245,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2210,Z6076,Z2210,Z2210⟩,⟨(R (R Z3120 u92 92) u128 128),Z7268,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4815 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u28 Z1401 28),(R (R Z5374 u26 26) u106 106),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u63 Z2420 63),Z6472,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3500,Z7623,Z3500,Z3500⟩⟩,⟨⟨Z621,Z4910,Z621,Z621⟩,⟨(R u36 Z1773 36),(R Z5602 u114 114),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2662,Z6767,Z2662,Z2662⟩,Z3762⟩,⟨⟨(R u82 Z904 82),Z5111,(R u82 Z904 82),(R u82 Z904 82)⟩,⟨(R Z1976 u110 110),Z5807,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6894,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R (R Z3998 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4749 u12 12) u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1197,Z5285,Z1197,Z1197⟩,⟨Z2234,Z6188,Z2234,Z2234⟩,⟨Z3318,Z7326,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4834 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u62 Z1504 62),(R Z5393 u26 26),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6606,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3550,Z7677,Z3550,Z3550⟩⟩,⟨⟨Z657,Z4934,Z657,Z657⟩,⟨(R u36 Z1825 36),(R Z5639 u114 114),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2738,Z6814,Z2738,Z2738⟩,Z3818⟩,⟨⟨(R Z964 u87 87),Z5163,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u71 Z2016 71),Z5833,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2936 57),Z6965,(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4240,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1023,(R Z5199 u26 26),Z1023,Z1023⟩,⟨Z2064,Z5942,Z2064,Z2064⟩,⟨(R u121 Z2963 121),(R Z7032 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z247,(R (R (R Z4778 u12 12) u76 76) u114 114),Z247,Z247⟩,⟨(R Z1231 u87 87),(R Z5324 u26 26),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),(R Z6288 u52 52),(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,⟨Z3376,Z7468,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4870 u12 12) u76 76) u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u1 Z1663 1),Z5474,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2556 u114 114),(R Z6694 u52 52),(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3663,(R Z7806 u52 52),Z3663,Z3663⟩⟩,⟨⟨Z774,Z4987,Z774,Z774⟩,⟨Z1909,Z5748,Z1909,Z1909⟩,⟨(R u126 Z2818 126),Z6860,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4570 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1075 u87 87),Z5230,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u121 Z2123 121),(R Z6024 u52 52),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3033 57),Z7162,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4796 u12 12) u26 26) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1341,(R Z5347 u26 26),Z1341,Z1341⟩,⟨(R Z2344 u110 110),Z6426,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3441,Z7606,Z3441,Z3441⟩⟩,⟨⟨Z519,(R (R (R Z4889 u12 12) u76 76) u114 114),Z519,Z519⟩,⟨Z1717,Z5552,Z1717,Z1717⟩,⟨Z2646,Z6742,Z2646,Z2646⟩,⟨Z3719,(R Z7830 u52 52),Z3719,Z3719⟩⟩,⟨⟨(R u82 (R u65 Z845 65) 82),Z5069,(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1951,(R Z5780 u106 106),Z1951,Z1951⟩,⟨Z2857,Z6878,Z2857,Z2857⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4702,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1118,Z5266,Z1118,Z1118⟩,⟨Z2219,Z6092,Z2219,Z2219⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7274,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4819 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u28 (R Z1416 u26 26) 28),(R (R Z5378 u26 26) u106 106),(R u28 (R Z1416 u26 26) 28),(R u28 (R Z1416 u26 26) 28)⟩,⟨Z2432,Z6492,Z2432,Z2432⟩,⟨Z3506,Z7637,Z3506,Z3506⟩⟩,⟨⟨Z631,Z4917,Z631,Z631⟩,⟨Z1803,(R Z5609 u106 106),Z1803,Z1803⟩,⟨Z2697,(R Z6777 u52 52),Z2697,Z2697⟩,Z3778⟩,⟨⟨(R (R u82 Z913 82) u114 114),(R Z5121 u114 114),(R (R u82 Z913 82) u114 114),(R (R u82 Z913 82) u114 114)⟩,⟨(R u7 Z1986 7),Z5814,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2911,Z6898,Z2911,Z2911⟩,(R (R Z4014 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z4755 u12 12) u76 76),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1204,Z5290,Z1204,Z1204⟩,⟨Z2238,Z6212,Z2238,Z2238⟩,⟨Z3324,Z7373,Z3324,Z3324⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4851 u12 12) u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u62 Z1516 62),(R Z5399 u26 26),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2489,Z6628,Z2489,Z2489⟩,⟨Z3583,Z7712,Z3583,Z3583⟩⟩,⟨⟨Z679,(R (R Z4942 u26 26) u106 106),Z679,Z679⟩,⟨(R u36 Z1833 36),Z5648,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2746,Z6821,Z2746,Z2746⟩,Z3824⟩,⟨⟨Z970,Z5169,Z970,Z970⟩,⟨(R u71 Z2022 71),Z5847,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2947 57),Z6986,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4306 u26 26),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1038,(R Z5204 u26 26),Z1038,Z1038⟩,⟨Z2076,Z5972,Z2076,Z2076⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7076,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z270,(R (R Z4782 u12 12) u76 76),Z270,Z270⟩,⟨(R u57 Z1248 57),(R Z5331 u26 26),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u106 106),Z6308,(R (R (R Z2294 u76 76) u100 100) u106 106),(R (R (R Z2294 u76 76) u100 100) u106 106)⟩,⟨Z3385,Z7476,Z3385,Z3385⟩⟩,⟨⟨Z440,(R (R Z4874 u12 12) u76 76),Z440,Z440⟩,⟨(R u1 Z1675 1),Z5484,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2613,Z6708,Z2613,Z2613⟩,⟨Z3670,(R Z7813 u52 52),Z3670,Z3670⟩⟩,⟨⟨Z798,(R Z5019 u106 106),Z798,Z798⟩,⟨Z1920,(R Z5756 u106 106),Z1920,Z1920⟩,⟨(R u63 Z2827 63),Z6864,(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4610,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1084,Z5236,Z1084,Z1084⟩,⟨(R Z2131 u106 106),Z6032,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z3058 121),Z7199,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z311 7),(R (R (R Z4803 u12 12) u76 76) u106 106),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u28 Z1350 28),(R (R Z5363 u26 26) u106 106),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2401,Z6440,Z2401,Z2401⟩,⟨Z3449,Z7612,Z3449,Z3449⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4894 u12 12) u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1729,Z5562,Z1729,Z1729⟩,⟨Z2652,Z6756,Z2652,Z2652⟩,⟨Z3738,Z7847,Z3738,Z3738⟩⟩,⟨⟨(R u65 Z853 65),(R Z5075 u26 26),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1962,(R Z5786 u106 106),Z1962,Z1962⟩,⟨(R (R Z2875 u87 87) u127 127),(R Z6883 u52 52),(R (R Z2875 u87 87) u127 127),(R (R Z2875 u87 87) u127 127)⟩,(R (R Z3978 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z4734 u12 12) u76 76),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u7 Z1135 7),(R Z5272 u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2223,Z6108,Z2223,Z2223⟩,⟨(R u126 Z3204 126),Z7283,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4824 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1464,(R Z5383 u26 26),Z1464,Z1464⟩,⟨(R (R Z2451 u79 79) u127 127),Z6509,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3522,(R Z7665 u52 52),Z3522,Z3522⟩⟩,⟨⟨(R Z646 u79 79),Z4923,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R Z1814 u100 100),(R Z5615 u106 106),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2713 u100 100) u114 114),Z6787,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,Z3784⟩,⟨⟨Z926,(R Z5142 u114 114),Z926,Z926⟩,⟨(R u7 Z1993 7),(R Z5823 u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2920,Z6920,Z2920,Z2920⟩,(R (R (R Z4026 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R (R Z4762 u12 12) u76 76) u114 114),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1219,Z5304,Z1219,Z1219⟩,⟨Z2242,Z6236,Z2242,Z2242⟩,⟨Z3333,(R Z7381 u52 52),Z3333,Z3333⟩⟩,⟨⟨Z386,(R (R Z4856 u12 12) u76 76),Z386,Z386⟩,⟨(R (R u95 (R Z1602 u79 79) 95) u127 127),(R (R Z5405 u26 26) u114 114),(R (R u95 (R Z1602 u79 79) 95) u127 127),(R (R u95 (R Z1602 u79 79) 95) u127 127)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z6648 u52 52),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3591,Z7719,Z3591,Z3591⟩⟩,⟨⟨(R Z699 u94 94),(R Z4949 u26 26),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1879,(R Z5713 u106 106),Z1879,Z1879⟩,⟨Z2761,Z6828,Z2761,Z2761⟩,Z3828⟩,⟨⟨(R u28 Z987 28),Z5176,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u36 Z2031 36),(R Z5855 u114 114),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u121 Z2951 121),Z7010,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4128 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4358,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1049,Z5209,Z1049,Z1049⟩,⟨(R Z2081 u100 100),Z6000,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7112,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z291,(R (R (R Z4788 u12 12) u26 26) u76 76),Z291,Z291⟩,⟨(R u121 Z1271 121),(R Z5337 u26 26),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6332,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3413,(R Z7576 u52 52),Z3413,Z3413⟩⟩,⟨⟨Z483,(R (R Z4879 u12 12) u76 76),Z483,Z483⟩,⟨(R u65 Z1695 65),Z5514,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2632,Z6715,Z2632,Z2632⟩,⟨Z3689,Z7820,Z3689,Z3689⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),Z5048,(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨Z1924,(R Z5764 u106 106),Z1924,Z1924⟩,⟨(R u63 Z2836 63),Z6869,(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4636,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1102 u18 18) u54 54),(R Z5241 u114 114),(R (R Z1102 u18 18) u54 54),(R (R Z1102 u18 18) u54 54)⟩,⟨(R Z2162 u46 46),Z6044,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R Z3092 u52 52) u64 64),Z7244,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4807 u12 12) u76 76) u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u95 Z1385 95),(R (R Z5367 u26 26) u114 114),(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨(R u63 Z2411 63),Z6464,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3471,Z7618,Z3471,Z3471⟩⟩,⟨⟨Z609,(R (R Z4899 u12 12) u76 76),Z609,Z609⟩,⟨(R (R (R Z1762 u100 100) u106 106) u114 114),Z5581,(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R (R Z1762 u100 100) u106 106) u114 114)⟩,⟨Z2658,Z6760,Z2658,Z2658⟩,Z3757⟩,⟨⟨(R u82 Z892 82),Z5098,(R u82 Z892 82),(R u82 Z892 82)⟩,⟨(R Z1971 u110 110),Z5794,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2888,Z6888,Z2888,Z2888⟩,(R (R (R Z3987 u12 12) u26 26) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4741 u12 12) u76 76) u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1148 7),Z5277,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2228,Z6148,Z2228,Z2228⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z7301,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4830 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u95 Z1484 95),(R Z5388 u26 26),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨Z2459,Z6520,Z2459,Z2459⟩,⟨Z3534,Z7673,Z3534,Z3534⟩⟩,⟨⟨(R Z651 u79 79),Z4928,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u36 Z1819 36),(R Z5626 u114 114),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2717 u100 100),Z6810,(R Z2717 u100 100),(R Z2717 u100 100)⟩,Z3801⟩,⟨⟨Z942,(R Z5154 u106 106),Z942,Z942⟩,⟨(R u71 Z2007 71),Z5828,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2928 u128 128),Z6940,(R Z2928 u128 128),(R Z2928 u128 128)⟩,(R (R Z4036 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4768 u12 12) u26 26) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1223,Z5310,Z1223,Z1223⟩,⟨(R u36 Z2247 36),Z6264,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3351,(R Z7386 u52 52),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4861 u12 12) u76 76) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1606,(R Z5413 u26 26),Z1606,Z1606⟩,⟨(R u57 Z2512 57),Z6660,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3620,Z7727,Z3620,Z3620⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4975,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1897,Z5723,Z1897,Z1897⟩,⟨Z2769,Z6834,Z2769,Z2769⟩,Z3835⟩,⟨⟨Z1002,Z5184,Z1002,Z1002⟩,⟨Z2038,Z5863,Z2038,Z2038⟩,⟨(R u121 Z2955 121),Z7016,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4154⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4176,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u82 Z1012 82),(R Z5194 u26 26),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2054,Z5890,Z2054,Z2054⟩,⟨(R u121 Z2960 121),Z7024,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4775 u12 12) u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1228,(R Z5320 u26 26),Z1228,Z1228⟩,⟨(R u36 Z2256 36),Z6276,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3372,Z7438,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4866 u12 12) u76 76) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u95 Z1640 95),Z5460,(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R u121 Z2548 121),Z6680,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3649,(R Z7801 u52 52),Z3649,Z3649⟩⟩,⟨⟨(R u7 Z720 7),Z4982,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1903,(R Z5741 u114 114),Z1903,Z1903⟩,⟨(R u126 Z2807 126),Z6857,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4540,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1072 u87 87),(R Z5225 u106 106),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R u57 Z2091 57),Z6012,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7158,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z297,(R (R (R (R Z4793 u12 12) u26 26) u76 76) u114 114),Z297,Z297⟩,⟨(R u121 Z1280 121),(R Z5344 u26 26),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2334,Z6420,Z2334,Z2334⟩,⟨Z3427,Z7585,Z3427,Z3427⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4885 u12 12) u76 76),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u65 Z1704 65),Z5519,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2643,Z6726,Z2643,Z2643⟩,⟨Z3712,(R Z7825 u52 52),Z3712,Z3712⟩⟩,⟨⟨(R u1 Z823 1),Z5066,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5776 u106 106) u114 114),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2848,Z6875,Z2848,Z2848⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4693,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u82 Z1109 82),Z5259,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2212,Z6078,Z2212,Z2212⟩,⟨(R Z3121 u92 92),(R Z7270 u52 52),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4816 u12 12) u76 76) u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u28 Z1403 28),(R (R Z5375 u26 26) u106 106),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2423,Z6476,Z2423,Z2423⟩,⟨Z3501,Z7624,Z3501,Z3501⟩⟩,⟨⟨Z623,Z4913,Z623,Z623⟩,⟨Z1782,Z5604,Z1782,Z1782⟩,⟨Z2663,Z6768,Z2663,Z2663⟩,Z3763⟩,⟨⟨(R u82 Z907 82),Z5112,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1977,Z5809,Z1977,Z1977⟩,⟨Z2905,Z6895,Z2905,Z2905⟩,(R (R Z4006 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4751 u12 12) u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1198,(R Z5286 u114 114),Z1198,Z1198⟩,⟨Z2235,Z6192,Z2235,Z2235⟩,⟨Z3319,Z7337,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4835 u12 12) u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u62 Z1509 62),(R Z5394 u26 26),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6608,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3551,(R Z7683 u52 52),Z3551,Z3551⟩⟩,⟨⟨Z663,Z4935,Z663,Z663⟩,⟨(R u36 Z1827 36),(R Z5641 u114 114),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6815,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3820⟩,⟨⟨(R Z966 u87 87),Z5165,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u71 Z2018 71),Z5835,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2939 57),Z6974,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4244,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1025,(R Z5201 u26 26),Z1025,Z1025⟩,⟨Z2070,Z5956,Z2070,Z2070⟩,⟨(R u121 Z2964 121),Z7047,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z267,(R (R Z4779 u12 12) u76 76),Z267,Z267⟩,⟨(R Z1232 u87 87),(R Z5325 u26 26),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R (R Z2291 u76 76) u106 106),Z6292,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3378,(R Z7472 u52 52),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4871 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u1 Z1666 1),(R Z5475 u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2581 u52 52) u54 54),(R Z6696 u52 52),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3665,Z7808,Z3665,Z3665⟩⟩,⟨⟨(R Z779 u12 12),Z4988,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1911,(R Z5753 u106 106),Z1911,Z1911⟩,⟨(R Z2821 u114 114),(R Z6861 u52 52),(R Z2821 u114 114),(R Z2821 u114 114)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4578 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1076,Z5231,Z1076,Z1076⟩,⟨(R u121 Z2125 121),Z6028,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3046 121),(R Z7168 u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4797 u12 12) u26 26) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u28 Z1343 28),(R Z5348 u26 26),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R Z2345 u110 110),Z6428,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3443,Z7607,Z3443,Z3443⟩⟩,⟨⟨Z535,(R (R (R Z4890 u12 12) u76 76) u114 114),Z535,Z535⟩,⟨(R u36 Z1723 36),Z5555,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2647,Z6748,Z2647,Z2647⟩,⟨Z3733,(R Z7832 u52 52),Z3733,Z3733⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),Z5070,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1953,(R Z5781 u106 106),Z1953,Z1953⟩,⟨Z2863,(R Z6879 u52 52),Z2863,Z2863⟩,(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4709,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u82 Z1121 82),(R Z5268 u106 106),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2220,(R Z6096 u52 52),Z2220,Z2220⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7275,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4820 u12 12) u76 76) u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u28 (R (R Z1420 u12 12) u26 26) 28),(R (R Z5379 u26 26) u106 106),(R u28 (R (R Z1420 u12 12) u26 26) 28),(R u28 (R (R Z1420 u12 12) u26 26) 28)⟩,⟨Z2438,Z6502,Z2438,Z2438⟩,⟨Z3517,Z7661,Z3517,Z3517⟩⟩,⟨⟨Z632,Z4918,Z632,Z632⟩,⟨Z1805,(R (R Z5611 u106 106) u114 114),Z1805,Z1805⟩,⟨Z2699,Z6780,Z2699,Z2699⟩,Z3780⟩,⟨⟨(R (R u82 Z914 82) u114 114),Z5125,(R (R u82 Z914 82) u114 114),(R (R u82 Z914 82) u114 114)⟩,⟨(R u7 Z1987 7),Z5819,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2914,(R Z6899 u52 52),Z2914,Z2914⟩,(R (R Z4018 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4757 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1205,(R Z5299 u114 114),Z1205,Z1205⟩,⟨Z2239,Z6216,Z2239,Z2239⟩,⟨Z3325,(R Z7375 u52 52),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4852 u12 12) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u62 Z1520 62),(R Z5400 u26 26),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2498,Z6632,Z2498,Z2498⟩,⟨Z3585,Z7713,Z3585,Z3585⟩⟩,⟨⟨Z680,(R Z4943 u26 26),Z680,Z680⟩,⟨(R u36 Z1836 36),Z5650,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2751,Z6823,Z2751,Z2751⟩,Z3825⟩,⟨⟨(R u28 Z975 28),Z5170,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u71 Z2023 71),Z5848,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6987,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4308 u26 26),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1041,(R Z5205 u26 26),Z1041,Z1041⟩,⟨(R Z2077 u100 100),Z5980,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7078,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z287,(R (R (R Z4784 u12 12) u26 26) u76 76),Z287,Z287⟩,⟨(R u121 Z1265 121),(R Z5333 u26 26),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2295,Z6324,Z2295,Z2295⟩,⟨Z3386,Z7478,Z3386,Z3386⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z4876 u12 12) u76 76),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u65 Z1689 65),Z5486,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2626,(R Z6712 u52 52),Z2626,Z2626⟩,⟨Z3674,(R Z7817 u52 52),Z3674,Z3674⟩⟩,⟨⟨Z799,Z5031,Z799,Z799⟩,⟨Z1921,(R Z5757 u106 106),Z1921,Z1921⟩,⟨(R u63 Z2830 63),Z6865,(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4624,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1090,(R Z5237 u106 106),Z1090,Z1090⟩,⟨(R Z2157 u46 46),Z6036,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z3059 121),Z7221,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4804 u12 12) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u95 Z1378 95),(R Z5364 u26 26),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨Z2402,(R Z6444 u52 52),Z2402,Z2402⟩,⟨Z3458,Z7613,Z3458,Z3458⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R (R Z4895 u12 12) u76 76),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R (R (R Z1759 u100 100) u106 106) u114 114),(R Z5575 u114 114),(R (R (R Z1759 u100 100) u106 106) u114 114),(R (R (R Z1759 u100 100) u106 106) u114 114)⟩,⟨Z2655,Z6757,Z2655,Z2655⟩,⟨Z3739,(R Z7849 u52 52),Z3739,Z3739⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5078 u26 26) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1963,(R Z5790 u114 114),Z1963,Z1963⟩,⟨(R (R Z2876 u87 87) u127 127),Z6884,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,(R (R Z3982 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4735 u12 12) u26 26) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1139 7),(R Z5273 u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2224,Z6112,Z2224,Z2224⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z7284,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4827 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1469 u31 31) u61 61),(R (R Z5384 u26 26) u114 114),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R (R Z2452 u79 79) u127 127),Z6510,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3524,Z7667,Z3524,Z3524⟩⟩,⟨⟨(R Z647 u79 79),Z4924,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R Z1815 u100 100),Z5617,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2714 u114 114),Z6788,(R Z2714 u114 114),(R Z2714 u114 114)⟩,Z3786⟩,⟨⟨Z935,Z5145,Z935,Z935⟩,⟨(R u7 Z1995 7),(R Z5824 u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2923,Z6925,Z2923,Z2923⟩,(R (R (R Z4028 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4764 u12 12) u76 76),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1220,Z5305,Z1220,Z1220⟩,⟨Z2243,Z6244,Z2243,Z2243⟩,⟨Z3335,Z7383,Z3335,Z3335⟩⟩,⟨⟨Z387,(R (R Z4857 u12 12) u76 76),Z387,Z387⟩,⟨(R (R u95 (R (R Z1603 u79 79) u87 87) 95) u127 127),(R Z5409 u26 26),(R (R u95 (R (R Z1603 u79 79) u87 87) 95) u127 127),(R (R u95 (R (R Z1603 u79 79) u87 87) 95) u127 127)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6652,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3594,Z7720,Z3594,Z3594⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4950 u26 26),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1893,(R Z5715 u106 106),Z1893,Z1893⟩,⟨Z2764,Z6831,Z2764,Z2764⟩,Z3829⟩,⟨⟨(R u82 Z997 82),(R Z5180 u114 114),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z2032,(R Z5857 u114 114),Z2032,Z2032⟩,⟨(R u121 Z2952 121),Z7012,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4396,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1054,(R Z5212 u106 106),Z1054,Z1054⟩,⟨(R Z2082 u100 100),Z6004,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u57 Z3020 57),Z7122,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z293,(R (R (R (R Z4789 u12 12) u26 26) u76 76) u106 106),Z293,Z293⟩,⟨(R u121 Z1274 121),(R Z5338 u26 26),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6340,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3415,Z7580,Z3415,Z3415⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R Z4880 u12 12) u76 76),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R u65 Z1698 65),(R Z5515 u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2634 u52 52),Z6718,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3691,(R Z7821 u52 52),Z3691,Z3691⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R Z5057 u26 26),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨Z1925,(R Z5765 u106 106),Z1925,Z1925⟩,⟨(R u63 Z2839 63),Z6871,(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4642,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u82 Z1103 82),Z5242,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2189,Z6052,Z2189,Z2189⟩,⟨Z3105,Z7265,Z3105,Z3105⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4809 u12 12) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u95 Z1386 95),(R Z5369 u26 26),(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨(R u63 Z2413 63),Z6468,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3472,Z7620,Z3472,Z3472⟩⟩,⟨⟨Z615,(R (R Z4901 u12 12) u76 76),Z615,Z615⟩,⟨(R (R (R Z1764 u100 100) u106 106) u114 114),(R Z5598 u106 106),(R (R (R Z1764 u100 100) u106 106) u114 114),(R (R (R Z1764 u100 100) u106 106) u114 114)⟩,⟨Z2659,Z6761,Z2659,Z2659⟩,Z3759⟩,⟨⟨(R u82 Z895 82),Z5107,(R u82 Z895 82),(R u82 Z895 82)⟩,⟨(R Z1972 u110 110),Z5799,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6889,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R (R (R Z3988 u12 12) u26 26) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4742 u12 12) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1182,Z5278,Z1182,Z1182⟩,⟨Z2230,Z6168,Z2230,Z2230⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),Z7303,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4831 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u95 Z1485 95),(R Z5390 u26 26),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨Z2461,Z6524,Z2461,Z2461⟩,⟨Z3545,Z7674,Z3545,Z3545⟩⟩,⟨⟨Z652,(R Z4931 u114 114),Z652,Z652⟩,⟨(R u36 Z1820 36),Z5628,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R (R Z2718 u100 100) u114 114),Z6811,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,Z3803⟩,⟨⟨Z943,(R Z5155 u106 106),Z943,Z943⟩,⟨(R u71 Z2010 71),Z5829,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2929 u128 128),Z6942,(R Z2929 u128 128),(R Z2929 u128 128)⟩,(R (R Z4038 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4769 u12 12) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1224,(R Z5313 u26 26),Z1224,Z1224⟩,⟨Z2248,Z6268,Z2248,Z2248⟩,⟨Z3352,Z7387,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R (R Z4862 u12 12) u76 76) u106 106) u114 114),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u28 Z1617 28),(R Z5415 u26 26),(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨(R u57 Z2518 57),Z6664,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3642,(R Z7728 u52 52),Z3642,Z3642⟩⟩,⟨⟨(R u7 Z707 7),Z4976,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1898,Z5730,Z1898,Z1898⟩,⟨Z2770,Z6835,Z2770,Z2770⟩,Z3837⟩,⟨⟨Z1003,Z5185,Z1003,Z1003⟩,⟨(R u36 Z2041 36),Z5864,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u121 Z2956 121),Z7019,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4160⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4200,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1015,(R Z5197 u26 26),Z1015,Z1015⟩,⟨Z2058,Z5902,Z2058,Z2058⟩,⟨(R u121 Z2961 121),(R Z7025 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4776 u12 12) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1229 u87 87),(R (R Z5321 u26 26) u114 114),(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨(R u36 Z2259 36),Z6280,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3373,Z7462,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4868 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z5469 u106 106),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u121 Z2550 121),(R Z6684 u52 52),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3651,Z7803,Z3651,Z3651⟩⟩,⟨⟨(R u7 Z723 7),(R Z4985 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1905,Z5743,Z1905,Z1905⟩,⟨(R u126 Z2812 126),Z6858,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4554 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1073 u87 87),Z5228,(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨(R u57 Z2095 57),Z6016,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7159,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z298,(R (R (R Z4794 u12 12) u26 26) u76 76),Z298,Z298⟩,⟨(R u82 Z1322 82),(R Z5345 u26 26),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2336,Z6424,Z2336,Z2336⟩,⟨Z3428,(R Z7586 u52 52),Z3428,Z3428⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4886 u12 12) u76 76),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1706,(R Z5549 u106 106),Z1706,Z1706⟩,⟨Z2644,Z6727,Z2644,Z2644⟩,⟨Z3713,Z7827,Z3713,Z3713⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R Z5067 u114 114),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5777 u106 106) u114 114),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2852,(R Z6876 u52 52),Z2852,Z2852⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4694,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u82 Z1114 82),Z5260,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2216,Z6080,Z2216,Z2216⟩,⟨(R (R Z3123 u92 92) u128 128),Z7272,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),(R (R Z4817 u12 12) u76 76),(R (R (R u71 Z333 71) u79 79) u87 87),(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨(R u28 Z1412 28),(R (R (R Z5376 u26 26) u106 106) u114 114),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2428,Z6484,Z2428,Z2428⟩,⟨Z3503,(R Z7628 u52 52),Z3503,Z3503⟩⟩,⟨⟨Z624,Z4914,Z624,Z624⟩,⟨Z1791,Z5606,Z1791,Z1791⟩,⟨Z2664,Z6772,Z2664,Z2664⟩,Z3775⟩,⟨⟨(R u82 Z911 82),(R Z5117 u106 106),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R u7 Z1981 7),Z5811,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2907,Z6896,Z2907,Z2907⟩,(R (R (R Z4010 u12 12) u76 76) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4752 u12 12) u26 26) u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1200,Z5287,Z1200,Z1200⟩,⟨Z2236,Z6208,Z2236,Z2236⟩,⟨Z3320,Z7347,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4836 u12 12) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u62 Z1510 62),(R Z5395 u26 26),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2485,Z6612,Z2485,Z2485⟩,⟨Z3581,Z7706,Z3581,Z3581⟩⟩,⟨⟨(R Z677 u46 46),(R Z4938 u26 26),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u36 Z1829 36),Z5643,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6816 u52 52),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3821⟩,⟨⟨(R Z968 u87 87),Z5167,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u71 Z2019 71),(R Z5838 u114 114),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2940 57),Z6976,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4246,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1027,(R (R Z5202 u26 26) u114 114),Z1027,Z1027⟩,⟨Z2071,Z5964,Z2071,Z2071⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7062,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z268,(R (R Z4780 u12 12) u76 76),Z268,Z268⟩,⟨(R Z1233 u87 87),(R Z5329 u26 26),(R Z1233 u87 87),(R Z1233 u87 87)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),Z6300,(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,⟨Z3382,Z7474,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4872 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u1 Z1672 1),Z5477,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2582 u18 18) u52 52) u54 54),Z6700,(R (R (R Z2582 u18 18) u52 52) u54 54),(R (R (R Z2582 u18 18) u52 52) u54 54)⟩,⟨Z3666,(R Z7810 u52 52),Z3666,Z3666⟩⟩,⟨⟨(R Z780 u12 12),Z4989,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1914,(R Z5754 u106 106),Z1914,Z1914⟩,⟨Z2825,Z6862,Z2825,Z2825⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4582 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1078,Z5232,Z1078,Z1078⟩,⟨(R u121 Z2126 121),Z6029,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3047 121),Z7182,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4800 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u28 Z1344 28),(R Z5349 u26 26),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R Z2346 u110 110),Z6432,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3445,Z7608,Z3445,Z3445⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R (R (R Z4891 u12 12) u76 76) u114 114),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R u36 Z1724 36),Z5559,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2649,Z6749,Z2649,Z2649⟩,⟨Z3735,Z7837,Z3735,Z3735⟩⟩,⟨⟨(R u65 Z849 65),Z5071,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1954,(R Z5783 u106 106),Z1954,Z1954⟩,⟨(R (R Z2873 u87 87) u127 127),Z6880,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩,(R (R Z3974 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4714,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z1126 u94 94),(R Z5269 u106 106),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2221,Z6100,Z2221,Z2221⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),Z7278,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4822 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1447,(R (R Z5380 u26 26) u106 106),Z1447,Z1447⟩,⟨(R Z2449 u79 79),Z6504,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3519,Z7662,Z3519,Z3519⟩⟩,⟨⟨Z635,(R Z4921 u26 26),Z635,Z635⟩,⟨Z1808,(R Z5612 u106 106),Z1808,Z1808⟩,⟨Z2701,Z6785,Z2701,Z2701⟩,Z3782⟩,⟨⟨(R (R u82 Z915 82) u114 114),(R Z5138 u106 106),(R (R u82 Z915 82) u114 114),(R (R u82 Z915 82) u114 114)⟩,⟨(R u7 Z1990 7),Z5820,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2916,Z6900,Z2916,Z2916⟩,(R (R Z4022 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R (R Z4758 u12 12) u76 76) u106 106),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1206,(R Z5301 u114 114),Z1206,Z1206⟩,⟨Z2240,Z6224,Z2240,Z2240⟩,⟨Z3326,Z7377,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4853 u12 12) u76 76) u114 114),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u95 Z1580 95),(R Z5401 u26 26),(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6636,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3586,Z7714,Z3586,Z3586⟩⟩,⟨⟨Z683,(R Z4947 u26 26),Z683,Z683⟩,⟨(R (R u36 Z1844 36) u52 52),(R Z5709 u106 106),(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨Z2757,Z6824,Z2757,Z2757⟩,Z3826⟩,⟨⟨Z976,Z5174,Z976,Z976⟩,⟨Z2024,(R Z5853 u114 114),Z2024,Z2024⟩,⟨(R u121 Z2949 121),Z6988,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4334,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1046,(R Z5206 u26 26),Z1046,Z1046⟩,⟨(R Z2078 u100 100),Z5984,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7101,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z288,(R (R (R Z4785 u12 12) u26 26) u76 76),Z288,Z288⟩,⟨(R u121 Z1268 121),(R Z5335 u26 26),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2308,Z6326,Z2308,Z2308⟩,⟨Z3388,(R Z7484 u52 52),Z3388,Z3388⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R Z4877 u12 12) u76 76) u114 114),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u65 Z1692 65),Z5510,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2630,Z6713,Z2630,Z2630⟩,⟨Z3675,Z7818,Z3675,Z3675⟩⟩,⟨⟨Z800,Z5032,Z800,Z800⟩,⟨Z1922,(R Z5758 u106 106),Z1922,Z1922⟩,⟨Z2831,Z6866,Z2831,Z2831⟩,Z3875⟩⟩,⟨⟨⟨Z35,Z4632,Z35,Z35⟩,⟨(R (R Z1098 u18 18) u54 54),Z5239,(R (R Z1098 u18 18) u54 54),(R (R Z1098 u18 18) u54 54)⟩,⟨(R Z2159 u46 46),Z6040,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z3060 121),Z7232,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4805 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u95 Z1379 95),(R Z5365 u26 26),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R u63 Z2404 63),Z6448,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3469,Z7614,Z3469,Z3469⟩⟩,⟨⟨Z599,(R (R Z4896 u12 12) u76 76),Z599,Z599⟩,⟨(R (R Z1760 u100 100) u106 106),Z5577,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨Z2656,Z6758,Z2656,Z2656⟩,⟨Z3752,Z7850,Z3752,Z3752⟩⟩,⟨⟨(R u65 Z856 65),(R Z5081 u26 26),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1966,Z5792,Z1966,Z1966⟩,⟨(R (R Z2877 u87 87) u127 127),Z6885,(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩,(R (R (R Z3985 u12 12) u26 26) u76 76)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z4736 u12 12) u76 76),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u7 Z1141 7),(R Z5274 u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2225,Z6128,Z2225,Z2225⟩,⟨(R u63 Z3228 63),(R Z7285 u52 52),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4828 u12 12) u76 76) u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z5386 u26 26),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R (R Z2453 u79 79) u127 127),Z6512,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3528,Z7668,Z3528,Z3528⟩⟩,⟨⟨(R Z649 u79 79),Z4926,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R Z1816 u100 100),(R Z5619 u114 114),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R (R Z2715 u100 100) u114 114),(R Z6791 u52 52),(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,Z3787⟩,⟨⟨Z938,(R (R Z5151 u106 106) u114 114),Z938,Z938⟩,⟨(R u7 Z1996 7),(R Z5825 u114 114),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2925 u128 128),Z6926,(R Z2925 u128 128),(R Z2925 u128 128)⟩,(R (R Z4030 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z4765 u12 12) u76 76),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1221,Z5307,Z1221,Z1221⟩,⟨(R u36 Z2244 36),Z6248,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3337,Z7384,Z3337,Z3337⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4859 u12 12) u76 76) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R u95 (R (R Z1604 u79 79) u87 87) 95) u127 127),(R Z5410 u26 26),(R (R u95 (R (R Z1604 u79 79) u87 87) 95) u127 127),(R (R u95 (R (R Z1604 u79 79) u87 87) 95) u127 127)⟩,⟨Z2507,Z6654,Z2507,Z2507⟩,⟨Z3613,(R Z7721 u52 52),Z3613,Z3613⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4966,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1894,Z5717,Z1894,Z1894⟩,⟨Z2766,Z6832,Z2766,Z2766⟩,Z3830⟩,⟨⟨(R u82 Z999 82),(R Z5181 u114 114),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2033,(R Z5858 u114 114),Z2033,Z2033⟩,⟨(R u121 Z2953 121),(R Z7014 u52 52),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4148⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4514 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1058,Z5218,Z1058,Z1058⟩,⟨Z2083,Z6005,Z2083,Z2083⟩,⟨(R u57 Z3021 57),Z7127,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z294,(R (R (R Z4790 u12 12) u26 26) u76 76),Z294,Z294⟩,⟨(R u121 Z1276 121),(R Z5341 u26 26),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6348,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3422,Z7582,Z3422,Z3422⟩⟩,⟨⟨(R (R Z490 u76 76) u106 106),(R (R Z4881 u12 12) u76 76),(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨(R u65 Z1700 65),Z5516,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2635 u52 52),Z6720,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3707,Z7822,Z3707,Z3707⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),Z5059,(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨Z1928,(R Z5766 u106 106),Z1928,Z1928⟩,⟨(R u63 Z2840 63),(R Z6872 u52 52),(R u63 Z2840 63),(R u63 Z2840 63)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4674 u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1105,Z5243,Z1105,Z1105⟩,⟨Z2198,Z6056,Z2198,Z2198⟩,⟨(R Z3118 u128 128),Z7266,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4810 u12 12) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1391 u92 92),(R Z5371 u26 26),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u63 Z2415 63),Z6469,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3473,(R Z7621 u52 52),Z3473,Z3473⟩⟩,⟨⟨Z618,Z4904,Z618,Z618⟩,⟨Z1765,Z5599,Z1765,Z1765⟩,⟨Z2660,(R Z6762 u52 52),Z2660,Z2660⟩,Z3760⟩,⟨⟨(R u82 Z901 82),(R Z5109 u114 114),(R u82 Z901 82),(R u82 Z901 82)⟩,⟨(R Z1974 u110 110),Z5800,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6890,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R (R Z3990 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4745 u12 12) u76 76) u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1193,Z5281,Z1193,Z1193⟩,⟨Z2232,Z6172,Z2232,Z2232⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),Z7304,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4832 u12 12) u76 76) u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u95 Z1487 95),(R (R Z5391 u26 26) u114 114),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2463,(R Z6528 u52 52),Z2463,Z2463⟩,⟨Z3546,Z7675,Z3546,Z3546⟩⟩,⟨⟨Z653,Z4932,Z653,Z653⟩,⟨(R u36 Z1822 36),Z5630,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2719,Z6812,Z2719,Z2719⟩,Z3805⟩,⟨⟨Z952,Z5157,Z952,Z952⟩,⟨(R u71 Z2012 71),Z5830,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2930 u128 128),Z6960,(R Z2930 u128 128),(R Z2930 u128 128)⟩,(R (R Z4042 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4770 u12 12) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1225,(R (R Z5317 u26 26) u106 106),Z1225,Z1225⟩,⟨(R u36 Z2250 36),Z6269,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3353,(R Z7393 u52 52),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4863 u12 12) u76 76) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 Z1618 28),Z5418,(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨(R u57 Z2521 57),(R Z6666 u52 52),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3644,(R Z7732 u52 52),Z3644,Z3644⟩⟩,⟨⟨(R u7 Z710 7),Z4977,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1899,Z5736,Z1899,Z1899⟩,⟨Z2771,Z6836,Z2771,Z2771⟩,Z3839⟩,⟨⟨Z1006,Z5187,Z1006,Z1006⟩,⟨(R u36 Z2042 36),Z5866,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u121 Z2957 121),(R Z7020 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4168 u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33219 ok33219)
