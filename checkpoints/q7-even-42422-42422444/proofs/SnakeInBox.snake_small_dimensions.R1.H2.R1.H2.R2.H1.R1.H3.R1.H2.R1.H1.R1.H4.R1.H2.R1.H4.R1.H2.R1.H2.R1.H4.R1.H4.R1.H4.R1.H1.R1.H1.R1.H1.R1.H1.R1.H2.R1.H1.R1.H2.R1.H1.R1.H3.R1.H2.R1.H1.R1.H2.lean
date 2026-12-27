import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s36522 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440961) (lf 7453205263087864905748) (lf 90117)) (node (lf 6644129827) (lf 109958276907019) (lf 6644129827) (lf 6644129827)) (node (lf 1035937878814244998) (lf 981890277923356724) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15369789635) (lf 1130500274902138922) (lf 15369789635) (lf 15369789635))) (node (node (lf 95118293082253) (lf 3506539) (lf 8781505945485701529622) (lf 95118293082253)) (node (lf 26941055082509) (lf 837764092583575576) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886871693) (lf 9150593969139103825978) (lf 130305886871693) (lf 130305886871693)) (node (lf 7047258185) (lf 87970996813846) (lf 7047258185) (lf 7047258185))) (node (node (lf 83418980732527781374738436) (lf 119855827861528) (lf 7969930278730879074340) (lf 83418980732527781374738436)) (node (lf 12550824099) (lf 1117015860944044056) (lf 12550824099) (lf 12550824099)) (node (lf 6107586627) (lf 1117004865827668044) (lf 6107586627) (lf 6107586627)) (node (lf 2056371) (lf 108863462883376) (lf 2056371) (lf 2056371))) (node (node (lf 88521223348365) (lf 112155286732807) (lf 972891881070067792) (lf 88521223348365)) (node (lf 106115691421857) (lf 94563637559340) (lf 106115691421857) (lf 106115691421857)) (node (lf 9224371956382669815962) (lf 16845881406) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3449251) (lf 7969687071156861091852) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1204359) (lf 3260747) (lf 6494019607249497178132) (lf 1204359)) (node (lf 6778363941) (lf 126452897726548) (lf 6778363941) (lf 6778363941)) (node (lf 12101532535098593321030) (lf 1008918473160097844) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 130307497681061) (lf 138001461477438) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 1433745) (lf 3252619) (lf 8781388854094412939290) (lf 1433745)) (node (lf 103915460010125) (lf 123151745187864) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465223) (lf 9150503900445091135552) (lf 5436465223) (lf 5436465223)) (node (lf 1630363545429098538) (lf 104463939911706) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 86871553228934) (lf 774704900767711243) (lf 8781587019075087368230) (lf 86871553228934)) (node (lf 16644571321) (lf 900805692213329948) (lf 16644571321) (lf 16644571321)) (node (lf 6375923735) (lf 119853881704532) (lf 6375923735) (lf 6375923735)) (node (lf 206716307144792) (lf 111063425695806) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 2080595991) (lf 7113965579) (lf 8560262135479863541828) (lf 2080595991)) (node (lf 9445602264933595545760) (lf 7379562415175108132908) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 123710025195727) (lf 1130500272888872972) (lf 123710025195727) (lf 123710025195727)) (node (lf 3277077) (lf 828755799320117260) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10000375941) (lf 3408215) (lf 8560226080294565445652) (lf 10000375941)) (node (lf 95668720124038) (lf 1117012563684425818) (lf 95668720124038) (lf 95668720124038)) (node (lf 1044953874766045380) (lf 1026943867054456884) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 13208364209916567371846) (lf 82472767504396) (lf 13208364209916567371846) (lf 13208364209916567371846))) (node (node (lf 3288604689) (lf 3539325) (lf 8560172040397571784730) (lf 3288604689)) (node (lf 7449468967) (lf 1008911876090232856) (lf 7449468967) (lf 7449468967)) (node (lf 14966972615) (lf 9150611986836148224064) (lf 14966972615) (lf 14966972615)) (node (lf 16040902830) (lf 96768029491236) (lf 16040902830) (lf 16040902830))) (node (node (lf 85232590957989897410068490) (lf 1008892087766876188) (lf 855785096081817648) (lf 85232590957989897410068490)) (node (lf 9224227824150619963546) (lf 8486367050803601473564) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 66526963769429) (lf 1026940568922259546) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056379) (lf 130855172161606) (lf 2056379) (lf 2056379))) (node (node (lf 8191210140627843104918) (lf 1026922978950807610) (lf 8781650092559614853200) (lf 8191210140627843104918)) (node (lf 14161633475) (lf 8265060173910305767468) (lf 14161633475) (lf 14161633475)) (node (lf 1585320401054597152) (lf 1130534358420930582) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3211553) (lf 7453340366678639755276) (lf 3211553) (lf 3211553)))) (node (node (node (lf 221195) (lf 3514795) (lf 8560036930209727168534) (lf 221195)) (node (lf 90067113590792198824411146) (lf 1117019160754192486) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1679437) (lf 864793390150582330) (lf 1679437) (lf 1679437)) (node (lf 9076870068535266394310) (lf 84672327663636) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14161191059) (lf 9060122648) (lf 828759099465662500) (lf 14161191059)) (node (lf 4362477613) (lf 112157300195352) (lf 4362477613) (lf 4362477613)) (node (lf 114912724066449) (lf 8265123239698251857992) (lf 114912724066449) (lf 114912724066449)) (node (lf 958547) (lf 108862791794726) (lf 958547) (lf 958547))) (node (node (lf 18143888236565) (lf 981879286095626284) (lf 891817192172601406) (lf 18143888236565)) (node (lf 516127) (lf 8486484144393913319452) (lf 516127) (lf 516127)) (node (lf 1794139) (lf 137999716098084) (lf 1794139) (lf 1794139)) (node (lf 25636487230) (lf 7305577262904345001996) (lf 25636487230) (lf 25636487230))) (node (node (lf 123705863938193) (lf 1026926277217255488) (lf 123705863938193) (lf 123705863938193)) (node (lf 125907840344261) (lf 9150611975841031946284) (lf 125907840344261) (lf 125907840344261)) (node (lf 9445746397716005191888) (lf 1130507970812559392) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3506485) (lf 6493929535256949604372) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 155659) (lf 3547567) (lf 6272631656766815633428) (lf 155659)) (node (lf 15235063971) (lf 1008918476045942860) (lf 15235063971) (lf 15235063971)) (node (lf 44535120453701) (lf 105560230330420) (lf 44535120453701) (lf 44535120453701)) (node (lf 1035953273856082082) (lf 1130525563669954602) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 112710479093893) (lf 3408241) (lf 7969930271034297679894) (lf 112710479093893)) (node (lf 1351104630041640972) (lf 94563637493784) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 121510062301325) (lf 9150620990736868098106) (lf 121510062301325) (lf 121510062301325)) (node (lf 136904835916005) (lf 12349259798) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10470203538) (lf 123151744958475) (lf 6494019617145101828134) (lf 10470203538)) (node (lf 1387172460461703188) (lf 126450951569432) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 119860928987282) (lf 9150566957436944203852) (lf 119860928987282) (lf 119860928987282)) (node (lf 9224480056518695862450) (lf 130853695766576) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 121506572181645) (lf 5637570571) (lf 1071975470918910040) (lf 121506572181645)) (node (lf 106115691323553) (lf 1035922479140732972) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101305037) (lf 16845946950) (lf 15101305037) (lf 15101305037)) (node (lf 3383707) (lf 6272613637970259607564) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335435) (lf 3440973) (lf 855785094202769428) (lf 1335435)) (node (lf 55528357404677) (lf 9329000532) (lf 55528357404677) (lf 55528357404677)) (node (lf 128106595147973) (lf 1117004865827602484) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108474179749) (lf 1130525565012131902) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1695883) (lf 3449251) (lf 8781397861293667696666) (lf 1695883)) (node (lf 8707655931444491223180) (lf 136347495333912) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6375989323) (lf 1035933474257272896) (lf 6375989323) (lf 6375989323)) (node (lf 15906676909) (lf 91270202834976) (lf 15906676909) (lf 15906676909))) (node (node (lf 48930482233365) (lf 85771235524636) (lf 8560289140584953397286) (lf 48930482233365)) (node (lf 32439015923739) (lf 1008892084880834588) (lf 32439015923739) (lf 32439015923739)) (node (lf 1777753) (lf 123152416637012) (lf 1777753) (lf 1777753)) (node (lf 136905775456441) (lf 130854635290686) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6375596055) (lf 136347495333899) (lf 8191264204709729747014) (lf 6375596055)) (node (lf 1597507) (lf 8412580083304722071596) (lf 1597507) (lf 1597507)) (node (lf 123160269373598) (lf 1130485979774369812) (lf 123160269373598) (lf 123160269373598)) (node (lf 3522841) (lf 7674611223571009454092) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13221666949) (lf 3539287) (lf 8191048005539336503318) (lf 13221666949)) (node (lf 1035923583015338118) (lf 123152416636939) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99739700883462732043010058) (lf 1035953265466703924) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 128108608643271) (lf 91268860657676) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 11879456909) (lf 3441023) (lf 8781587012478017601562) (lf 11879456909)) (node (lf 12819243183) (lf 918844280247222296) (lf 12819243183) (lf 12819243183)) (node (lf 1712209) (lf 918844280784126024) (lf 1712209) (lf 1712209)) (node (lf 131407076245678) (lf 108862657576996) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 102814874558611) (lf 85769020735499) (lf 1044936280431722544) (lf 102814874558611)) (node (lf 12685107373) (lf 918820091528314908) (lf 12685107373) (lf 12685107373)) (node (lf 66526426865689) (lf 1117012562409242714) (lf 66526426865689) (lf 66526426865689)) (node (lf 2056413) (lf 127557308317776) (lf 2056413) (lf 2056413))) (node (node (lf 53328528777241) (lf 102261695397899) (lf 53328528777241) (lf 53328528777241)) (node (lf 55531042021443) (lf 1008900880974118956) (lf 55531042021443) (lf 55531042021443)) (node (lf 123710025179345) (lf 765696606900404250) (lf 123710025179345) (lf 123710025179345)) (node (lf 3457321) (lf 8781541968785162420236) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1269899) (lf 3424613) (lf 7305703369191469744150) (lf 1269899)) (node (lf 102816082665643) (lf 837755296490422296) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535388872717) (lf 8486421110491804434490) (lf 44535388872717) (lf 44535388872717)) (node (lf 9076870068535266164902) (lf 96766955749396) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 12013756563) (lf 102258473893899) (lf 7969786163542802956324) (lf 12013756563)) (node (lf 106114751766673) (lf 125351037141016) (lf 106114751766673) (lf 106114751766673)) (node (lf 8265082710607389065360) (lf 1008916274808094792) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1666395640378834994) (lf 122056931524646) (lf 1666395640378834994) (lf 1666395640378834994))) (node (node (lf 10477894764999764770828) (lf 1026915282369413164) (lf 1071961177267748926) (lf 10477894764999764770828)) (node (lf 105565935583406) (lf 8486511165991677591580) (lf 105565935583406) (lf 105565935583406)) (node (lf 1558297154224275482) (lf 10067288086) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 17249018049) (lf 8781316788803793485836) (lf 17249018049) (lf 17249018049))) (node (node (lf 1008894837821505680) (lf 105560230330379) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1026932878649893058) (lf 864793387331960884) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 9445746397715736690848) (lf 1130496975964553252) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3424567) (lf 8191029990041315360788) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 548899) (lf 3211591) (lf 7305649324896429572116) (lf 548899)) (node (lf 12013887651) (lf 1117004867103031372) (lf 12013887651) (lf 12013887651)) (node (lf 57729796874311) (lf 981894675969933364) (lf 57729796874311) (lf 57729796874311)) (node (lf 13134604255219359170596) (lf 1130507971886301232) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 7526974222789667537028) (lf 3506545) (lf 8781695096670051434518) (lf 7526974222789667537028)) (node (lf 130304007577771) (lf 94565113888792) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707854109071898132676) (lf 8486403099391829803072) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136355080093924) (lf 111060741341206) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1237015) (lf 126453166161944) (lf 891813892429758502) (lf 1237015)) (node (lf 4228177943) (lf 774704903452196892) (lf 4228177943) (lf 4228177943)) (node (lf 12544308436063486623764) (lf 8486529206778466173004) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 958517) (lf 13557497930) (lf 958517) (lf 958517))) (node (node (lf 8117414157133615939724) (lf 119856096297012) (lf 7969885257028256448574) (lf 8117414157133615939724)) (node (lf 106115557171361) (lf 7379535393577343860780) (lf 106115557171361) (lf 106115557171361)) (node (lf 1826911) (lf 16846094424) (lf 1826911) (lf 1826911)) (node (lf 3293453) (lf 7969714092754625363980) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597603) (lf 3211601) (lf 7453367392674450538516) (lf 1597603)) (node (lf 125355869642914) (lf 1008926172358901850) (lf 125355869642914) (lf 125355869642914)) (node (lf 119311039013061) (lf 126450682986548) (lf 119311039013061) (lf 119311039013061)) (node (lf 9003056068993060733092) (lf 936859781019861066) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1433759) (lf 3187075) (lf 8191120065332397817882) (lf 1433759)) (node (lf 3288719403) (lf 981886979388424216) (lf 3288719403) (lf 3288719403)) (node (lf 7449862223) (lf 8412697187890150195264) (lf 7449862223) (lf 7449862223)) (node (lf 7449960551) (lf 107762877497376) (lf 7449960551) (lf 7449960551))) (node (node (lf 1261056276323049494) (lf 900805692213133323) (lf 7453277332776530870314) (lf 1261056276323049494)) (node (lf 1414162721943142426) (lf 1116978477548339228) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 5973385241) (lf 1117018059967332436) (lf 5973385241) (lf 5973385241)) (node (lf 141303956054201) (lf 118760409858116) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12819112095) (lf 900822189384204346) (lf 8560289158177139441734) (lf 12819112095)) (node (lf 5033746499) (lf 7527172396562072010796) (lf 5033746499) (lf 5033746499)) (node (lf 1843297) (lf 1130488178931875862) (lf 1843297) (lf 1843297)) (node (lf 3277083) (lf 7453277316283856453644) (lf 3277083) (lf 3277083)))) (node (node (node (lf 188423) (lf 3473755) (lf 6272631657866327261206) (lf 188423)) (node (lf 7046832165) (lf 1117015860944044043) (lf 7046832165) (lf 7046832165)) (node (lf 120410416455883) (lf 1117019159478976564) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407277777063) (lf 104463000387596) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 14027202705) (lf 9059893259) (lf 999900283084193824) (lf 14027202705)) (node (lf 16040452267) (lf 1035937872303685656) (lf 16040452267) (lf 16040452267)) (node (lf 6510223437) (lf 918844282260521032) (lf 6510223437) (lf 6510223437)) (node (lf 7047094321) (lf 122056797306916) (lf 7047094321) (lf 7047094321))) (node (node (lf 120409073901723) (lf 94567328546860) (lf 8191246178216592326704) (lf 120409073901723)) (node (lf 12684992669) (lf 981870486714220572) (lf 12684992669) (lf 12684992669)) (node (lf 66526426767385) (lf 1035951066711900256) (lf 66526426767385) (lf 66526426767385)) (node (lf 2105565) (lf 130856380121176) (lf 2105565) (lf 2105565))) (node (node (lf 53330676293657) (lf 900825487650652224) (lf 53330676293657) (lf 53330676293657)) (node (lf 55531042086981) (lf 8265123224305089069100) (lf 55531042086981) (lf 55531042086981)) (node (lf 141302345490593) (lf 1130512368456482842) (lf 141302345490593) (lf 141302345490593)) (node (lf 3375405) (lf 8560199054298754662412) (lf 3375405) (lf 3375405)))) (node (node (node (lf 42334217707533) (lf 3359079) (lf 891813891356016662) (lf 42334217707533)) (node (lf 783720904639398026) (lf 85767544340504) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1495239061920055308) (lf 102261695610938) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 7047274597) (lf 108861583835156) (lf 7047274597) (lf 7047274597))) (node (node (lf 46730922074131) (lf 105562444922904) (lf 909828290805055524) (lf 46730922074131)) (node (lf 864788446912544912) (lf 1008926169741606936) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1008921229187940496) (lf 1035937872572366920) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2007251) (lf 12349423658) (lf 2007251) (lf 2007251))) (node (node (lf 1279039888305586188) (lf 1116987274648551468) (lf 999906881764573252) (lf 1279039888305586188)) (node (lf 105015844126878) (lf 9150611967044938924060) (lf 105015844126878) (lf 105015844126878)) (node (lf 122610379350171) (lf 16845635616) (lf 122610379350171) (lf 122610379350171)) (node (lf 3187075) (lf 8781325796003048243212) (lf 3187075) (lf 3187075))) (node (node (lf 1008911880453062800) (lf 918844284206678088) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1026932878649892996) (lf 981886979388424244) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7181475939) (lf 1130525563267301412) (lf 7181475939) (lf 7181475939)) (node (lf 3391803) (lf 828747003763834900) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204357) (lf 3424585) (lf 8191093040436098662420) (lf 1204357)) (node (lf 6778298403) (lf 123154362794068) (lf 6778298403) (lf 6778298403)) (node (lf 57730333745221) (lf 109958276907060) (lf 57730333745221) (lf 57730333745221)) (node (lf 130307766132963) (lf 1130517867491098672) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 81605370723245044590002182) (lf 3424627) (lf 7305631313796454940698) (lf 81605370723245044590002182)) (node (lf 103915728511141) (lf 109955995041816) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854107422429315212) (lf 8265060184905422045248) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 61030076801099) (lf 127553416003606) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 86871553228934) (lf 136347495104519) (lf 1071957877524906022) (lf 86871553228934)) (node (lf 1573049) (lf 774704904928591900) (lf 1573049) (lf 1573049)) (node (lf 6376071239) (lf 1117004865827848268) (lf 6376071239) (lf 6376071239)) (node (lf 16645021926) (lf 15570763880) (lf 16645021926) (lf 16645021926))) (node (node (lf 2214846491) (lf 125353654517812) (lf 8781695118660283990078) (lf 2214846491)) (node (lf 141300197695649) (lf 8264979109117012951084) (lf 141300197695649) (lf 141300197695649)) (node (lf 6510338079) (lf 16846225512) (lf 6510338079) (lf 6510338079)) (node (lf 3260687) (lf 7453223273088327909388) (lf 3260687) (lf 3260687)))) (node (node (node (lf 2483134469) (lf 3473749) (lf 8191246162823429537812) (lf 2483134469)) (node (lf 125355869642884) (lf 119853881704459) (lf 125355869642884) (lf 125355869642884)) (node (lf 972891882211819716) (lf 1026940568519524404) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 61029942616135) (lf 1071971068376105040) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1187857) (lf 3416479) (lf 972878684917268506) (lf 1187857)) (node (lf 3154468903) (lf 102261695397912) (lf 3154468903) (lf 3154468903)) (node (lf 16040730831) (lf 8412724209487914467392) (lf 16040730831) (lf 16040730831)) (node (lf 909359) (lf 122056528871456) (lf 909359) (lf 909359))) (node (node (lf 50031738740763) (lf 85767544340491) (lf 1071957877793341482) (lf 50031738740763)) (node (lf 105015911211163) (lf 9150422815860589019164) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120901705) (lf 8412724223781565628506) (lf 8120901705) (lf 8120901705)) (node (lf 9445854497302812229816) (lf 114362497499206) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14966579355) (lf 102263910203450) (lf 8781623067663315697738) (lf 14966579355)) (node (lf 15235326147) (lf 8486403088396713525292) (lf 15235326147) (lf 15235326147)) (node (lf 1585320401457315920) (lf 1130496975025029142) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3473693) (lf 936849886958714892) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1368199) (lf 3375457) (lf 7231871356900223533078) (lf 1368199)) (node (lf 1400875) (lf 1117018059967332363) (lf 1400875) (lf 1400875)) (node (lf 927853687049044106) (lf 8043645209526441345082) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 131407143526567) (lf 114358605185036) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1812127763) (lf 85763786211339) (lf 7305658340891777351716) (lf 1812127763)) (node (lf 8781505959783715651750) (lf 981896874993221656) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912858317001) (lf 1026930672914825288) (lf 114912858317001) (lf 114912858317001)) (node (lf 202317522141232) (lf 96768163708966) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 8043618172539944263818) (lf 864785695783780396) (lf 8191327243009885143088) (lf 8043618172539944263818)) (node (lf 532543) (lf 85769021194268) (lf 532543) (lf 532543)) (node (lf 16644833497) (lf 9150621013826612281444) (lf 16644833497) (lf 16644833497)) (node (lf 1810621) (lf 6124985642184786214924) (lf 1810621) (lf 1810621))) (node (node (lf 106113677910173) (lf 105562445086784) (lf 106113677910173) (lf 106113677910173)) (node (lf 97926681115941660810297348) (lf 8412724198492798189612) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 141302345441489) (lf 1130534358689366042) (lf 141302345441489) (lf 141302345441489)) (node (lf 3375413) (lf 5903633724897170210836) (lf 3375413) (lf 3375413)))) (node (node (node (lf 81000833945388945089052676) (lf 3359083) (lf 1071957876451164182) (lf 81000833945388945089052676)) (node (lf 1417261) (lf 1035913683047514136) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 9150566947541339553850) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121032805) (lf 122055723565076) (lf 8121032805) (lf 8121032805))) (node (node (lf 46732801155093) (lf 112159514787864) (lf 8560145024297365651492) (lf 46732801155093)) (node (lf 434227) (lf 1117012562409111576) (lf 434227) (lf 434227)) (node (lf 5704933443) (lf 1008918473160163404) (lf 5704933443) (lf 5704933443)) (node (lf 2023635) (lf 127554758180906) (lf 2023635) (lf 2023635))) (node (node (lf 121506840682651) (lf 105562176487476) (lf 999907981276201030) (lf 121506840682651)) (node (lf 175926223028256) (lf 837764092583641132) (lf 175926223028256) (lf 175926223028256)) (node (lf 9224371956933029675210) (lf 16845717546) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260675) (lf 828747003226963980) (lf 3260675) (lf 3260675))) (node (node (lf 2886000675) (lf 1008916276754251848) (lf 2886000675) (lf 2886000675)) (node (lf 98531217785703672605851654) (lf 1116994970222805044) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6913024035) (lf 1130507971215212582) (lf 6913024035) (lf 6913024035)) (node (lf 3522875) (lf 6125039689778361270292) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 155653) (lf 3473729) (lf 7969714097152671875092) (lf 155653)) (node (lf 11208532131) (lf 112159514853452) (lf 11208532131) (lf 11208532131)) (node (lf 1035941177416278150) (lf 1008911876090232884) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15369789603) (lf 1130507971483648042) (lf 15369789603) (lf 15369789603))) (node (node (lf 112710479126669) (lf 3539307) (lf 7969876227838769135638) (lf 112710479126669)) (node (lf 11068262641749675245580) (lf 864785690750451736) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 121510062301381) (lf 1026922976736215098) (lf 121510062301381) (lf 121510062301381)) (node (lf 8121032777) (lf 90170020102166) (lf 8121032777) (lf 8121032777))) (node (node (lf 83418980840614172431630340) (lf 119852807421963) (lf 8560226089090658467876) (lf 83418980840614172431630340)) (node (lf 12550824083) (lf 1035953265466703896) (lf 12550824083) (lf 12550824083)) (node (lf 6107586579) (lf 8265123241897275113548) (lf 6107586579) (lf 6107586579)) (node (lf 1859795) (lf 118759067680816) (lf 1859795) (lf 1859795))) (node (node (lf 121506840682645) (lf 112155286732811) (lf 999913478834339920) (lf 121506840682645)) (node (lf 106115691389105) (lf 981879282806980652) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101305051) (lf 16845930564) (lf 15101305051) (lf 15101305051)) (node (lf 3482023) (lf 8191048000041778364428) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335431) (lf 3293515) (lf 828755799856988180) (lf 1335431)) (node (lf 6778429477) (lf 126450682986507) (lf 6778429477) (lf 6778429477)) (node (lf 12101532535098593321028) (lf 1026932871938015284) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 125909316706469) (lf 1130514569895690302) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1695889) (lf 3375481) (lf 6494001596149522546714) (lf 1695889)) (node (lf 130303739076749) (lf 125351036878872) (lf 130303739076749) (lf 130303739076749)) (node (lf 6376005711) (lf 981890277923520576) (lf 6376005711) (lf 6376005711)) (node (lf 1630363545428901930) (lf 108861986488346) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 18143619768341) (lf 774704907143184412) (lf 8191327237512327004198) (lf 18143619768341)) (node (lf 16644571321) (lf 918820090991247388) (lf 16644571321) (lf 16644571321)) (node (lf 1540282755513466950) (lf 1117012562409111636) (lf 1540282755513466950) (lf 1540282755513466950)) (node (lf 141303956300009) (lf 114361960628286) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 4228112411) (lf 9329000500) (lf 8781623064364780814404) (lf 4228112411)) (node (lf 9445602264933595480224) (lf 864785692092792876) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 123710025195679) (lf 1130514566540247052) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326229) (lf 7010528436916257636364) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11074117765) (lf 3424599) (lf 8191327227616722354196) (lf 11074117765)) (node (lf 1035923583015338118) (lf 1026943869403299936) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663051) (lf 1035951066443415604) (lf 1663051) (lf 1663051)) (node (lf 13208364209916567371814) (lf 84671790792716) (lf 13208364209916567371814) (lf 13208364209916567371814))) (node (node (lf 5436088337) (lf 3359103) (lf 8191246166121964421146) (lf 5436088337)) (node (lf 7449600047) (lf 1026926274868150296) (lf 7449600047) (lf 7449600047)) (node (lf 16040714439) (lf 1035933474525855808) (lf 16040714439) (lf 16040714439)) (node (lf 131407076245678) (lf 12349374500) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 87421711769747) (lf 1026906483658555403) (lf 882806693846089776) (lf 87421711769747)) (node (lf 9224218816401005428890) (lf 9150449837458353291292) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332287332377) (lf 9150612001129799385178) (lf 53332287332377) (lf 53332287332377)) (node (lf 3113076) (lf 114362765934666) (lf 3113076) (lf 3113076))) (node (node (lf 1318945) (lf 1035930178205564986) (lf 8781650096957661364312) (lf 1318945)) (node (lf 15235375299) (lf 8486421102795223040044) (lf 15235375299) (lf 15235375299)) (node (lf 123710025212121) (lf 1130491477735243802) (lf 123710025212121) (lf 123710025212121)) (node (lf 3277089) (lf 7453367388276404027404) (lf 3277089) (lf 3277089)))) (node (node (node (lf 352267) (lf 3539297) (lf 828755799991205910) (lf 352267)) (node (lf 90068884478223274941366282) (lf 136347495776267) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388921925) (lf 9150449853951027707962) (lf 44535388921925) (lf 44535388921925)) (node (lf 9076870068535266394278) (lf 87970862596116) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10403111059) (lf 9328558104) (lf 7231916400593078714404) (lf 10403111059)) (node (lf 532529) (lf 1117004865827602456) (lf 532529) (lf 532529)) (node (lf 123709085556881) (lf 981894677043822664) (lf 123709085556881) (lf 123709085556881)) (node (lf 811091) (lf 111061815083046) (lf 811091) (lf 811091))) (node (node (lf 18143888236557) (lf 1008900880973791243) (lf 972881985465417790) (lf 18143888236557)) (node (lf 106115691405487) (lf 981870487788011548) (lf 106115691405487) (lf 106115691405487)) (node (lf 52232909840411) (lf 138001460928574) (lf 52232909840411) (lf 52232909840411)) (node (lf 25636356158) (lf 7453151215494289850380) (lf 25636356158) (lf 25636356158))) (node (node (lf 123708011454621) (lf 1026926274868150283) (lf 123708011454621) (lf 123708011454621)) (node (lf 112713432342661) (lf 1035922479409578028) (lf 112713432342661) (lf 112713432342661)) (node (lf 8302034753247350751392) (lf 1130514567882424352) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3522869) (lf 7305586274501646270484) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 548875) (lf 3178821) (lf 6493992585651732906004) (lf 548875)) (node (lf 11476983971) (lf 112157300195339) (lf 11476983971) (lf 11476983971)) (node (lf 48933166964805) (lf 1116998268757737524) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876069) (lf 1130534359763107882) (lf 1876069) (lf 1876069))) (node (node (lf 112711552835717) (lf 3441009) (lf 8781587010278994346006) (lf 112711552835717)) (node (lf 1351106279510409228) (lf 981879282806915096) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 130306155323533) (lf 7527172407557188288576) (lf 130306155323533) (lf 130306155323533)) (node (lf 128108608659657) (lf 104463671476246) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 10000416900) (lf 123154631229464) (lf 828759099599880230) (lf 10000416900)) (node (lf 11363716796102272647188) (lf 136347495776280) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 46734814781461) (lf 8486511192379956658252) (lf 46734814781461) (lf 46734814781461)) (node (lf 991349) (lf 12752191550) (lf 991349) (lf 991349))) (node (node (lf 6936696433977169445004) (lf 9328820276) (lf 1044957171689521246) (lf 6936696433977169445004)) (node (lf 141300197744817) (lf 94565113954348) (lf 141300197744817) (lf 141300197744817)) (node (lf 15101304989) (lf 16845979722) (lf 15101304989) (lf 15101304989)) (node (lf 3178765) (lf 828750301761896460) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597579) (lf 3457357) (lf 999900282278887444) (lf 1597579)) (node (lf 125905692565667) (lf 136348502523988) (lf 125905692565667) (lf 125905692565667)) (node (lf 119311039013063) (lf 119852807913524) (lf 119311039013063) (lf 119311039013063)) (node (lf 130307497435301) (lf 1130534361105285182) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1302663) (lf 3473785) (lf 828755800259641370) (lf 1302663)) (node (lf 8707709976289488486540) (lf 864793387331960856) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449731147) (lf 105560230494272) (lf 7449731147) (lf 7449731147)) (node (lf 15906480301) (lf 96767761055776) (lf 15906480301) (lf 15906480301))) (node (node (lf 1261025489527685140) (lf 837755301926486044) (lf 8781650069469870669862) (lf 1261025489527685140)) (node (lf 1414164371814629418) (lf 1026906483658752028) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6510288981) (lf 1117015860944044116) (lf 6510288981) (lf 6510288981)) (node (lf 136905775325369) (lf 108864805060676) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 6375858207) (lf 136348770959412) (lf 8781560015069509140550) (lf 6375858207)) (node (lf 4765294659) (lf 8486367059599694495788) (lf 4765294659) (lf 4765294659)) (node (lf 1008928926708908190) (lf 1130488178797658132) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162395) (lf 8191120057635816423436) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13221798021) (lf 3359067) (lf 8559982887014198624278) (lf 13221798021)) (node (lf 3288653861) (lf 123154631311456) (lf 3288653861) (lf 3288653861)) (node (lf 99740291179273090748661770) (lf 125351439925300) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 128108608643239) (lf 93467883945996) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 14026940557) (lf 3473791) (lf 8781650062872800903194) (lf 14026940557)) (node (lf 16040468655) (lf 109956800512024) (lf 16040468655) (lf 16040468655)) (node (lf 5436465225) (lf 8043699260418551283784) (lf 5436465225) (lf 5436465225)) (node (lf 7449944145) (lf 111061680865316) (lf 7449944145) (lf 7449944145))) (node (node (lf 120407060603027) (lf 85771235967004) (lf 1071957878195994672) (lf 120407060603027)) (node (lf 12685107357) (lf 8043699236229295472668) (lf 12685107357) (lf 12685107357)) (node (lf 66526963769417) (lf 8486529217773582450784) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056381) (lf 130855843250256) (lf 2056381) (lf 2056381))) (node (node (lf 35736342732817) (lf 102263910383674) (lf 35736342732817) (lf 35736342732817)) (node (lf 46734412161093) (lf 1026915279752036396) (lf 46734412161093) (lf 46734412161093)) (node (lf 123710025179297) (lf 1130496975293464602) (lf 123710025179297) (lf 123710025179297)) (node (lf 3522857) (lf 7674755338759085572108) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1400971) (lf 3457381) (lf 8191147084731138834454) (lf 1400971)) (node (lf 102815948431523) (lf 864776894657298456) (lf 102815948431523) (lf 102815948431523)) (node (lf 1495239061920104516) (lf 981886979388637242) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 9076870067985174806694) (lf 12349243412) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14161240211) (lf 102263909990424) (lf 855785095276511268) (lf 14161240211)) (node (lf 864788446912544912) (lf 126450682986520) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 941365585509941392) (lf 9150593976835685220424) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2023669) (lf 127554489745446) (lf 2023669) (lf 2023669))) (node (node (lf 10477894764999764770828) (lf 1035922481624170540) (lf 909834889216999492) (lf 10477894764999764770828)) (node (lf 105565935583390) (lf 1008892085552283676) (lf 105565935583390) (lf 105565935583390)) (node (lf 1558297154224209946) (lf 16442900502) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 17248821441) (lf 6124994649384040972300) (lf 17248821441) (lf 17248821441))) (node (node (lf 1008911880453079196) (lf 1116998269764829248) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 918844288368394372) (lf 900822184887795764) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9445746396616225063072) (lf 1130500274499485732) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3473719) (lf 5903651739295679725588) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227975) (lf 7453223277486374420500) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 119852807913483) (lf 15235113123) (lf 15235113123)) (node (lf 57730333745223) (lf 1008916274136809524) (lf 57730333745223) (lf 57730333745223)) (node (lf 107598678058756990325784612) (lf 1130511270421233712) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 7527046280383705464964) (lf 3539313) (lf 6125039693076896153626) (lf 7527046280383705464964)) (node (lf 95119232770189) (lf 1116987273641295896) (lf 95119232770189) (lf 95119232770189)) (node (lf 8117504253868195217548) (lf 900825485704495168) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 128108541542600) (lf 114359276273686) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 2080579607) (lf 9060565016) (lf 972878685722574886) (lf 2080579607)) (node (lf 170428463464486) (lf 8043555121041219354652) (lf 170428463464486) (lf 170428463464486)) (node (lf 102762974708232082422267924) (lf 9150611993433217990732) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2040053) (lf 13960151120) (lf 2040053) (lf 2040053))) (node (node (lf 8117414155484147122316) (lf 123154362794036) (lf 8191246185913173721150) (lf 8117414155484147122316)) (node (lf 106115557105825) (lf 7527109346167288709164) (lf 106115557105825) (lf 106115557105825)) (node (lf 6510338139) (lf 14899126366) (lf 6510338139) (lf 6510338139)) (node (lf 3162383) (lf 8781370831999322030092) (lf 3162383) (lf 3162383)))) (node (node (node (lf 7158066364012550996100) (lf 3375445) (lf 7674728321559367811092) (lf 7158066364012550996100)) (node (lf 1026915284114751620) (lf 1008926169741606923) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107132035269) (lf 7114227764) (lf 128107132035269) (lf 128107132035269)) (node (lf 9003074083391570215076) (lf 1130525565817438282) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1695903) (lf 3219847) (lf 7674638252865355120666) (lf 1695903)) (node (lf 3288719399) (lf 1008908577555300376) (lf 3288719399) (lf 3288719399)) (node (lf 14027448523) (lf 8486484164185122619456) (lf 14027448523) (lf 14027448523)) (node (lf 909419) (lf 108862389141536) (lf 909419) (lf 909419))) (node (node (lf 1261056276323049492) (lf 918820090991050763) (lf 7674638261661448142890) (lf 1261056276323049492)) (node (lf 105016045559963) (lf 837755298235498524) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510288969) (lf 126450951569492) (lf 6510288969) (lf 6510288969)) (node (lf 136904835801273) (lf 122058944790596) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14966595743) (lf 918836583665713163) (lf 8781650087062056714310) (lf 14966595743)) (node (lf 13356277955) (lf 900814489111822380) (lf 13356277955) (lf 13356277955)) (node (lf 53332690018385) (lf 1130491477466808342) (lf 53332690018385) (lf 53332690018385)) (node (lf 3293467) (lf 855785093665898508) (lf 3293467) (lf 3293467)))) (node (node (node (lf 319495) (lf 3490139) (lf 6493992586751244533782) (lf 319495)) (node (lf 1333122667527847972) (lf 1117015862219309152) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 120410282221763) (lf 136347495776308) (lf 120410282221763) (lf 120410282221763)) (node (lf 135805324288199) (lf 107761535320076) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 936845490254913676) (lf 136348770959367) (lf 7674701306558673305632) (lf 936845490254913676)) (node (lf 12819226791) (lf 109958276907032) (lf 12819226791) (lf 12819226791)) (node (lf 6510223433) (lf 9150503904843137646664) (lf 6510223433) (lf 6510223433)) (node (lf 202317522337872) (lf 127554355527716) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 120409073868947) (lf 837764092583575563) (lf 8781541988576371720240) (lf 120409073868947)) (node (lf 1564735) (lf 1008892084881096732) (lf 1564735) (lf 1564735)) (node (lf 136904298930377) (lf 9150621011627589025888) (lf 136904298930377) (lf 136904298930377)) (node (lf 2105533) (lf 127558247841886) (lf 2105533) (lf 2105533))) (node (node (lf 87045020344130017658339344) (lf 918839882200645643) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 55531042021381) (lf 8412697176895033917484) (lf 55531042021381) (lf 55531042021381)) (node (lf 123709890961617) (lf 1130514567479771162) (lf 123709890961617) (lf 123709890961617)) (node (lf 3391789) (lf 8781559983183671934988) (lf 3391789) (lf 3391789)))) (node (node (node (lf 42333143932933) (lf 3408231) (lf 972878684648833046) (lf 42333143932933)) (node (lf 837765199746654346) (lf 981870486713761816) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 114912724082885) (lf 1116994970223018042) (lf 114912724082885) (lf 114912724082885)) (node (lf 8121032807) (lf 111060607123476) (lf 8121032807) (lf 8121032807))) (node (node (lf 46732801122323) (lf 109960223064088) (lf 999900283352629284) (lf 46732801122323)) (node (lf 105564995960976) (lf 1026940568519524376) (lf 105564995960976) (lf 105564995960976)) (node (lf 1728595) (lf 9150620998433449492552) (lf 1728595) (lf 1728595)) (node (lf 2007219) (lf 104465013653546) (lf 2007219) (lf 2007219))) (node (node (lf 88521223397525) (lf 1116987273641295883) (lf 1071964475802632260) (lf 88521223397525)) (node (lf 1581121) (lf 1035913683316555804) (lf 1581121) (lf 1581121)) (node (lf 122610245066907) (lf 16845668388) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195139) (lf 6051225687487578062860) (lf 3195139) (lf 3195139))) (node (node (lf 1335331) (lf 109960223162440) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 1008908577555300404) (lf 1630279) (lf 1630279)) (node (lf 6778806339) (lf 1103509463061299236) (lf 6778806339) (lf 6778806339)) (node (lf 3440955) (lf 7305604288900155785236) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1335429) (lf 3457353) (lf 7453232284685629177876) (lf 1335429)) (node (lf 29140078338083) (lf 123151745449995) (lf 29140078338083) (lf 29140078338083)) (node (lf 57730333810761) (lf 1117002666804314164) (lf 57730333810761) (lf 57730333810761)) (node (lf 128108474425541) (lf 1130525564072607792) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1187979) (lf 3473779) (lf 7969714100451206758426) (lf 1187979)) (node (lf 97318390243469) (lf 112155286732824) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898083468) (lf 8412634137495366893632) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 61030076801067) (lf 87971265249306) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 86871553228934) (lf 136348502523928) (lf 8191246172719034187814) (lf 86871553228934)) (node (lf 16644571321) (lf 9150359765465805717532) (lf 16644571321) (lf 16644571321)) (node (lf 6376071191) (lf 1008926169741606996) (lf 6376071191) (lf 6376071191)) (node (lf 2039929) (lf 15973417070) (lf 2039929) (lf 2039929))) (node (node (lf 2214846487) (lf 126452897726516) (lf 7969930296323065118788) (lf 2214846487)) (node (lf 141300197630113) (lf 8412553061706957799468) (lf 141300197630113) (lf 141300197630113)) (node (lf 778331) (lf 16846274670) (lf 778331) (lf 778331)) (node (lf 3293455) (lf 7010510422517748121612) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4630618117) (lf 3490133) (lf 7674755343157132083220) (lf 4630618117)) (node (lf 1368103) (lf 119856096428122) (lf 1368103) (lf 1368103)) (node (lf 1044949476249747652) (lf 1035947767908483124) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 61029942616103) (lf 1071978764957499486) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 2214731789) (lf 3441021) (lf 999900282681540634) (lf 2214731789)) (node (lf 4228243499) (lf 1116994970222805016) (lf 4228243499) (lf 4228243499)) (node (lf 13893198023) (lf 8486511185782886891584) (lf 13893198023) (lf 13893198023)) (node (lf 7449960551) (lf 127554087092256) (lf 7449960551) (lf 7449960551))) (node (node (lf 50031738707987) (lf 85771235786780) (lf 7453340383171314171946) (lf 50031738707987)) (node (lf 102816351084699) (lf 864776895999770652) (lf 102816351084699) (lf 102816351084699)) (node (lf 5973286937) (lf 8486511200076538052698) (lf 5973286937) (lf 5973286937)) (node (lf 9187586568371679461560) (lf 118760544075846) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12819095703) (lf 981886979388424203) (lf 8560289160376162697290) (lf 12819095703)) (node (lf 13624729795) (lf 900814490588217388) (lf 13624729795) (lf 13624729795)) (node (lf 1585320401457315872) (lf 1130500273559961622) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3490077) (lf 972878683977744396) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1630343) (lf 3408225) (lf 7305658333195195957270) (lf 1630343)) (node (lf 58827831877675) (lf 1117018061242564708) (lf 58827831877675) (lf 58827831877675)) (node (lf 981897982156300426) (lf 8265006138411358617658) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 127008828350631) (lf 118756651761676) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10134659219) (lf 85771235328024) (lf 7969741127546529169444) (lf 10134659219)) (node (lf 1450033) (lf 1008918473160097816) (lf 1450033) (lf 1450033)) (node (lf 123709085573325) (lf 1035937872303784008) (lf 123709085573325) (lf 123709085573325)) (node (lf 1657385142991847472) (lf 12349390886) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 8043618171440365453450) (lf 918828891312324652) (lf 8560262124484747264048) (lf 8043618171440365453450)) (node (lf 4362592303) (lf 1116978477548601372) (lf 4362592303) (lf 4362592303)) (node (lf 16644776136) (lf 1117018059967381604) (lf 16644776136) (lf 16644776136)) (node (lf 9445858999802391134396) (lf 6272559594774731063308) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 123705863954589) (lf 981890277923356683) (lf 123705863954589) (lf 123705863954589)) (node (lf 112713432342723) (lf 8486511174787770613804) (lf 112713432342723) (lf 112713432342723)) (node (lf 123709622460577) (lf 1130493677161185312) (lf 123709622460577) (lf 123709622460577)) (node (lf 3391797) (lf 6051207677487115059220) (lf 3391797) (lf 3391797)))) (node (node (node (lf 81000834017446539126980612) (lf 3391851) (lf 7305766419586253045782) (lf 81000834017446539126980612)) (node (lf 26941055131685) (lf 85769020735512) (lf 26941055131685) (lf 26941055131685)) (node (lf 121509793849541) (lf 8412724206189379584058) (lf 121509793849541) (lf 121509793849541)) (node (lf 7047258185) (lf 127553281785876) (lf 7047258185) (lf 7047258185))) (node (node (lf 46732801187861) (lf 9060384792) (lf 7674728330355460833316) (lf 46732801187861)) (node (lf 3959857203) (lf 1026943867054456856) (lf 3959857203) (lf 3959857203)) (node (lf 5704933395) (lf 1026932871938080844) (lf 5704933395) (lf 5704933395)) (node (lf 2023603) (lf 130853293113386) (lf 2023603) (lf 2023603))) (node (node (lf 86322065875085) (lf 105557411659787) (lf 1044943977549987910) (lf 86322065875085)) (node (lf 1441187619047604256) (lf 864785690750517292) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9224371956933029675162) (lf 16845766704) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3285391) (lf 7010456379322219577356) (lf 3285391) (lf 3285391))) (node (node (lf 3422871587) (lf 1026930675263766600) (lf 3422871587) (lf 3422871587)) (node (lf 127007486173379) (lf 900825483422728244) (lf 127007486173379) (lf 127007486173379)) (node (lf 7181459523) (lf 1130512369261789222) (lf 7181459523) (lf 7181459523)) (node (lf 3350935) (lf 6272613642368306118676) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 286725) (lf 3506497) (lf 8781370836397368541204) (lf 286725)) (node (lf 11476967587) (lf 981896874993221643) (lf 11476967587) (lf 11476967587)) (node (lf 1035941177349128326) (lf 1026926274868150324) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15504007363) (lf 1130512369530224682) (lf 15504007363) (lf 15504007363))) (node (node (lf 112711552868493) (lf 3285391) (lf 7969885235038023893014) (lf 112711552868493)) (node (lf 1351106279510458404) (lf 900814488306286616) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 130306155323589) (lf 9150611983537613340730) (lf 130306155323589) (lf 130306155323589)) (node (lf 991337) (lf 91269531746326) (lf 991337) (lf 991337))) (node (node (lf 85771907383428) (lf 119856096296984) (lf 8191327236412815376420) (lf 85771907383428)) (node (lf 102266595197074) (lf 125351439925272) (lf 102266595197074) (lf 102266595197074)) (node (lf 14698569923) (lf 8486484170782192386124) (lf 14698569923) (lf 14698569923)) (node (lf 1859763) (lf 122057602613296) (lf 1859763) (lf 1859763))) (node (node (lf 103914654638221) (lf 112159514787892) (lf 1044949475108126800) (lf 103914654638221)) (node (lf 106115691389089) (lf 1008900880973856812) (lf 106115691389089) (lf 106115691389089)) (node (lf 14832853197) (lf 13288513606) (lf 14832853197) (lf 14832853197)) (node (lf 3514795) (lf 8781343810401557757964) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597575) (lf 3342667) (lf 7674611227969055965204) (lf 1597575)) (node (lf 29140078338053) (lf 9060565076) (lf 29140078338053) (lf 29140078338053)) (node (lf 114912455614661) (lf 1035940071326974004) (lf 114912455614661) (lf 114912455614661)) (node (lf 130307766132933) (lf 936853183950094398) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1302667) (lf 3408249) (lf 7674593216869081333786) (lf 1302667)) (node (lf 6936768500368374268044) (lf 126450682724376) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449747535) (lf 1008911876090396736) (lf 7449747535) (lf 7449747535)) (node (lf 1630361895557480490) (lf 118757591285786) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 48929945346069) (lf 85770967089180) (lf 8560262118987189125158) (lf 48929945346069)) (node (lf 1531963) (lf 85767544537116) (lf 1531963) (lf 1531963)) (node (lf 1540282755513466902) (lf 1026943867054456916) (lf 1540282755513466902) (lf 1540282755513466902)) (node (lf 141303956299993) (lf 118760007204926) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 6375596059) (lf 136347495333895) (lf 8560289157077627813956) (lf 6375596059)) (node (lf 9445602264933327044768) (lf 8043645201829859950636) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 123160269373646) (lf 936825696159399948) (lf 123160269373646) (lf 123160269373646)) (node (lf 3408153) (lf 7305676342096147333132) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13221601413) (lf 3473751) (lf 8560262109091584475156) (lf 13221601413)) (node (lf 126455045701766) (lf 1035951068658057312) (lf 126455045701766) (lf 126455045701766)) (node (lf 58829979623499) (lf 123152416636980) (lf 58829979623499) (lf 58829979623499)) (node (lf 13208337187768711561254) (lf 87970325725196) (lf 13208337187768711561254) (lf 13208337187768711561254))) (node (node (lf 5436219409) (lf 3383707) (lf 7674755346455666966554) (lf 5436219409)) (node (lf 11879702699) (lf 1035933474257109016) (lf 11879702699) (lf 11879702699)) (node (lf 16040845519) (lf 9150620994035402981440) (lf 16040845519) (lf 16040845519)) (node (lf 16040706222) (lf 104464611000356) (lf 16040706222) (lf 16040706222))) (node (node (lf 102815008792731) (lf 1026906486276390940) (lf 891813893100847152) (lf 102815008792731)) (node (lf 9224227823600260169882) (lf 7527172387765978988572) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66526426865737) (lf 1035947768177016922) (lf 66526426865737) (lf 66526426865737)) (node (lf 2105595) (lf 127556905664586) (lf 2105595) (lf 2105595))) (node (node (lf 53328528793629) (lf 102261695397895) (lf 8781695132953935151192) (lf 53328528793629)) (node (lf 8338874188302428700867) (lf 9150503889449974857772) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025212113) (lf 1130493676758532122) (lf 123710025212113) (lf 123710025212113)) (node (lf 3408169) (lf 7453376395475658784780) (lf 3408169) (lf 3408169)))) (node (node (node (lf 614411) (lf 3375461) (lf 8191120063133374562326) (lf 614411)) (node (lf 90068884532267570048622602) (lf 136348770959466) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535388921869) (lf 7527172404258653405242) (lf 44535388921869) (lf 44535388921869)) (node (lf 8781695141208057757862) (lf 90169885884436) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 12013723795) (lf 102258473893895) (lf 7305703376888051138596) (lf 12013723795)) (node (lf 401425) (lf 119852807913496) (lf 401425) (lf 401425)) (node (lf 123709085524113) (lf 9150566955237920948296) (lf 123709085524113) (lf 123709085524113)) (node (lf 811059) (lf 114360350015526) (lf 811059) (lf 811059))) (node (node (lf 15944730714125) (lf 1008900883859898412) (lf 999903583229689918) (lf 15944730714125)) (node (lf 106115691405471) (lf 9150566931048665137180) (lf 106115691405471) (lf 106115691405471)) (node (lf 50033349713947) (lf 16845471756) (lf 50033349713947) (lf 50033349713947)) (node (lf 210014103650366) (lf 7674512144379207122956) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 123708011454609) (lf 1035933476472012864) (lf 123708011454609) (lf 123708011454609)) (node (lf 125907571875973) (lf 9150620983040286703660) (lf 125907571875973) (lf 125907571875973)) (node (lf 9445746397716005191840) (lf 936836691275677728) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3359031) (lf 7453160227091591118868) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 286739) (lf 3195205) (lf 828752501322055700) (lf 286739)) (node (lf 12013854883) (lf 1117004865827602439) (lf 12013854883) (lf 12013854883)) (node (lf 57729259987013) (lf 918844280247222324) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731139018789) (lf 101166881873968) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 112711552966797) (lf 3457393) (lf 8191327228716233981974) (lf 112711552966797)) (node (lf 97318390292645) (lf 1008900880973791256) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793800333) (lf 900825484228100160) (lf 121509793800333) (lf 121509793800333)) (node (lf 136904835915977) (lf 107762206408726) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 85771907383428) (lf 125353386082328) (lf 7453277330577507614758) (lf 85771907383428)) (node (lf 1387172460461588500) (lf 774704901304713244) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 48933972254741) (lf 1008918473831350348) (lf 48933972254741) (lf 48933972254741)) (node (lf 958565) (lf 13154844740) (lf 958565) (lf 958565))) (node (node (lf 8117288054694580748428) (lf 119855827861556) (lf 1071978769453793374) (lf 8117288054694580748428)) (node (lf 141300197744801) (lf 1116987273641361452) (lf 141300197744801) (lf 141300197744801)) (node (lf 14832738461) (lf 16846028880) (lf 14832738461) (lf 14832738461)) (node (lf 3195149) (lf 7305631306099873546252) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335443) (lf 3490125) (lf 1044936278552674324) (lf 1335443)) (node (lf 125905692565637) (lf 136347495596043) (lf 125905692565637) (lf 125905692565637)) (node (lf 128107132035271) (lf 123151745450036) (lf 128107132035271) (lf 128107132035271)) (node (lf 9003074085041039229124) (lf 936857581996605510) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1433735) (lf 3506553) (lf 7674611231267590848538) (lf 1433735)) (node (lf 8707709974640019669132) (lf 918836583665713176) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6375989319) (lf 1116998268757901376) (lf 6375989319) (lf 6375989319)) (node (lf 130307430383788) (lf 12349341728) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 10330573015638421454868) (lf 864776894657298443) (lf 8781695105466144456742) (lf 10330573015638421454868)) (node (lf 1414164371814629402) (lf 1035913683047710748) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 5973385289) (lf 1035953265466703956) (lf 5973385289) (lf 5973385289)) (node (lf 141303956185305) (lf 111063828348996) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10805829787) (lf 864793387331960843) (lf 7969930297422576746566) (lf 10805829787)) (node (lf 5033730115) (lf 864785693569187884) (lf 5033730115) (lf 5033730115)) (node (lf 123160269275294) (lf 1103472078591655956) (lf 123160269275294) (lf 123160269275294)) (node (lf 3195163) (lf 8781415867995595816972) (lf 3195163) (lf 3195163)))) (node (node (node (lf 882795696851353733) (lf 3391835) (lf 8191075027137100775446) (lf 882795696851353733)) (node (lf 7046750245) (lf 1117015860944044039) (lf 7046750245) (lf 7046750245)) (node (lf 99740291233317385855918090) (lf 1117018059967332404) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 135805726957799) (lf 96766418878476) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 11879587985) (lf 3506559) (lf 7969732118148251156512) (lf 11879587985)) (node (lf 11745452199) (lf 1008916274136809496) (lf 11745452199) (lf 11745452199)) (node (lf 53331750395977) (lf 8265060189303468556360) (lf 53331750395977) (lf 53331750395977)) (node (lf 7449944113) (lf 114360215797796) (lf 7449944113) (lf 7449944113))) (node (node (lf 120409073885339) (lf 1116978477548142603) (lf 7453340386469849055280) (lf 120409073885339)) (node (lf 12953559213) (lf 918820093004709916) (lf 12953559213) (lf 12953559213)) (node (lf 53332287234073) (lf 1026943867457142880) (lf 53332287234073) (lf 53332287234073)) (node (lf 2105589) (lf 122060286967896) (lf 2105589) (lf 2105589))) (node (node (lf 53328528777233) (lf 1116994970222805003) (lf 53328528777233) (lf 53328528777233)) (node (lf 55530505183301) (lf 94565114216492) (lf 55530505183301) (lf 55530505183301)) (node (lf 141302345490641) (lf 1130500273828397082) (lf 141302345490641) (lf 141302345490641)) (node (lf 3195179) (lf 7969903243938975268876) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1663115) (lf 3506533) (lf 8781442895090918227990) (lf 1663115)) (node (lf 102816082649251) (lf 900805692213133336) (lf 102816082649251) (lf 102816082649251)) (node (lf 1495239061920104460) (lf 1026922976333430842) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1908841) (lf 104463537258516) (lf 1908841) (lf 1908841))) (node (node (lf 7748434236364146507923) (lf 105562176487448) (lf 882806693040783396) (lf 7748434236364146507923)) (node (lf 105564995961004) (lf 7114227736) (lf 105564995961004) (lf 105564995961004)) (node (lf 1008921229322190992) (lf 8486529204579442917448) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056437) (lf 130853024677926) (lf 2056437) (lf 2056437))) (node (node (lf 1279039888305635340) (lf 94565113888779) (lf 936856486981271620) (lf 1279039888305635340)) (node (lf 864796144299262110) (lf 9150593952646429409308) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1558295504352788506) (lf 16845553686) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 141303889002688) (lf 6272568601973985820684) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 8265006124671624773776) (lf 1116998268757737483) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1026930679425286276) (lf 918836583665713204) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1859683) (lf 138001058660388) (lf 1859683) (lf 1859683)) (node (lf 3522871) (lf 6125012668180596998164) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1106053) (lf 3342663) (lf 7674584206371291693076) (lf 1106053)) (node (lf 8338730055520019054755) (lf 119856096297044) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933703852101) (lf 1026930672914726964) (lf 48933703852101) (lf 48933703852101)) (node (lf 13134604253569890156580) (lf 1130512369932877872) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 7527046286980976582794) (lf 3359091) (lf 6272613645666841002010) (lf 7527046286980976582794)) (node (lf 130303739125925) (lf 102258474123288) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707800064226900869260) (lf 918839882737614912) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136355080093896) (lf 118757322850326) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 204823) (lf 7113736203) (lf 999900283486847014) (lf 204823)) (node (lf 170428463464470) (lf 8264916049926136627228) (lf 170428463464470) (lf 170428463464470)) (node (lf 12544308434414017740820) (lf 1035940071595622476) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007269) (lf 14497022040) (lf 2007269) (lf 2007269))) (node (node (lf 8117414157133615890572) (lf 123154631229492) (lf 8781587032269226901566) (lf 8117414157133615890572)) (node (lf 106115288670369) (lf 837764094328520748) (lf 106115288670369) (lf 106115288670369)) (node (lf 6510338139) (lf 16846143582) (lf 6510338139) (lf 6510338139)) (node (lf 3211535) (lf 828752500785184780) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1089541) (lf 3391829) (lf 7969876226739257507860) (lf 1089541)) (node (lf 125355399856260) (lf 1008926172627337306) (lf 125355399856260) (lf 125355399856260)) (node (lf 128107668906181) (lf 136347495596084) (lf 128107668906181) (lf 128107668906181)) (node (lf 9003074085041038983332) (lf 1130534361910591562) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1695919) (lf 3375485) (lf 8781442897289941483546) (lf 1695919)) (node (lf 4228259887) (lf 1026922976333217816) (lf 4228259887) (lf 4228259887)) (node (lf 14027448519) (lf 981890278997311552) (lf 14027448519) (lf 14027448519)) (node (lf 909415) (lf 114359947362336) (lf 909415) (lf 909415))) (node (node (lf 1269787) (lf 918820095219302428) (lf 855785095679164458) (lf 1269787)) (node (lf 105015911276715) (lf 8043618171436002656284) (lf 105015911276715) (lf 105015911276715)) (node (lf 8120967257) (lf 1117019159478976596) (lf 8120967257) (lf 8120967257)) (node (lf 9445854497302812360920) (lf 127556503011396) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10671579287) (lf 918836587893719098) (lf 8781695123058330501190) (lf 10671579287)) (node (lf 13624713411) (lf 8043681230626878980140) (lf 13624713411) (lf 13624713411)) (node (lf 53332689952801) (lf 1130493676490096662) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375389) (lf 882806691430170636) (lf 3375389) (lf 3375389)))) (node (node (node (lf 581639) (lf 3539291) (lf 7969732112650693017622) (lf 581639)) (node (lf 162734700544036) (lf 1035953267681312868) (lf 162734700544036) (lf 162734700544036)) (node (lf 120410416439491) (lf 7379562422871689527354) (lf 120410416439491) (lf 120410416439491)) (node (lf 135805324288167) (lf 108861046964236) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1543675923) (lf 85763786211335) (lf 8191327234213792120864) (lf 1543675923)) (node (lf 16040452263) (lf 1117002666804314136) (lf 16040452263) (lf 16040452263)) (node (lf 5436416017) (lf 981894675970031688) (lf 5436416017) (lf 5436416017)) (node (lf 202317522337840) (lf 130852890460196) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 6862900449933387776138) (lf 837764098019508268) (lf 7969930285327948841008) (lf 6862900449933387776138)) (node (lf 4362592315) (lf 1026906483659014172) (lf 4362592315) (lf 4362592315)) (node (lf 136354476007624) (lf 1117015860944126048) (lf 136354476007624) (lf 136354476007624)) (node (lf 1941725) (lf 130857453863016) (lf 1941725) (lf 1941725))) (node (node (lf 87046200935750735069642768) (lf 105562176651328) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 97926090784102505085681668) (lf 981879283881033772) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709890961569) (lf 936833392740794394) (lf 123709890961569) (lf 123709890961569)) (node (lf 3457325) (lf 8781650055176219508748) (lf 3457325) (lf 3457325)))) (node (node (node (lf 42334217805837) (lf 3424615) (lf 999900282413105174) (lf 42334217805837)) (node (lf 837764100167843978) (lf 1008892084880637976) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 121510062301387) (lf 8265123232001670463546) (lf 121510062301387) (lf 121510062301387)) (node (lf 7047274569) (lf 114359142055956) (lf 7047274569) (lf 7047274569))) (node (node (lf 29139004497941) (lf 112159246352408) (lf 1071957877390688292) (lf 29139004497941)) (node (lf 105564995944592) (lf 1035947767908483096) (lf 105564995944592) (lf 105564995944592)) (node (lf 696403) (lf 1117002666804592712) (lf 696403) (lf 696403)) (node (lf 2056439) (lf 108863060230186) (lf 2056439) (lf 2056439))) (node (node (lf 88521223397517) (lf 1116987274916986924) (lf 936857586492899398) (lf 88521223397517)) (node (lf 35738356162593) (lf 9150620974244193681436) (lf 35738356162593) (lf 35738356162593)) (node (lf 122610245001371) (lf 11141029926) (lf 122610245001371) (lf 122610245001371)) (node (lf 3219847) (lf 6125012663782550487052) (lf 3219847) (lf 3219847))) (node (node (lf 2617548835) (lf 109956800512011) (lf 2617548835) (lf 2617548835)) (node (lf 5302198343) (lf 1026922976333217844) (lf 5302198343) (lf 5302198343)) (node (lf 7181492323) (lf 1130500274633703462) (lf 7181492323) (lf 7181492323)) (node (lf 3473723) (lf 7969687075554907602964) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1597573) (lf 3490121) (lf 7969741118750436147220) (lf 1597573)) (node (lf 55528357404707) (lf 123154631229524) (lf 55528357404707) (lf 55528357404707)) (node (lf 99135754527527676485877828) (lf 112155823800372) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 128108474425509) (lf 1044931878425788464) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1187975) (lf 3506547) (lf 6272631660065350516762) (lf 1187975)) (node (lf 130304007577765) (lf 5637570584) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695823) (lf 8486421113790339317824) (lf 1695823) (lf 1695823)) (node (lf 61030076604459) (lf 96767358402586) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10134634630) (lf 136347495104523) (lf 7969930279830390702118) (lf 10134634630)) (node (lf 16644571321) (lf 837755296490618908) (lf 16644571321) (lf 16644571321)) (node (lf 5973270551) (lf 1026940568519524436) (lf 5973270551) (lf 5973270551)) (node (lf 1693419988130267224) (lf 107764890763326) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 4228128799) (lf 7113965575) (lf 8560226106682844512324) (lf 4228128799)) (node (lf 7121298999747529801888) (lf 837764095804915756) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 778319) (lf 1130493675819008012) (lf 778319) (lf 778319)) (node (lf 3326223) (lf 7453232280287582666764) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630683653) (lf 3539285) (lf 8560199058696801173524) (lf 4630683653)) (node (lf 385063) (lf 1117012562409111559) (lf 385063) (lf 385063)) (node (lf 1044953874296258756) (lf 119853881704500) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 57731273252903) (lf 1130534363252768862) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 3288473613) (lf 3473789) (lf 7305766421785276301338) (lf 3288473613)) (node (lf 7449468971) (lf 105558753935384) (lf 7449468971) (lf 7449468971)) (node (lf 14966972619) (lf 1008911876761583680) (lf 14966972619) (lf 14966972619)) (node (lf 7449960495) (lf 91270471270436) (lf 7449960495) (lf 7449960495))) (node (node (lf 85231410240267290920763402) (lf 981870486713761803) (lf 8191210146121038413866) (lf 85231410240267290920763402)) (node (lf 9224227824150620029098) (lf 8043645193033766928412) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8120901657) (lf 1008926170412744794) (lf 8120901657) (lf 8120901657)) (node (lf 9445854496202495295672) (lf 122059079008326) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 14966579351) (lf 981886982677020730) (lf 8560262142076933308496) (lf 14966579351)) (node (lf 14161600707) (lf 918828887621337132) (lf 14161600707) (lf 14161600707)) (node (lf 1585320401457250336) (lf 1130514567211335702) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3522845) (lf 1071957875780075532) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1138699) (lf 3440993) (lf 7674593214670058078230) (lf 1138699)) (node (lf 58827831894059) (lf 126450951569419) (lf 58827831894059) (lf 58827831894059)) (node (lf 981896882577490058) (lf 8412580091001303466042) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 135805726941351) (lf 127552744914956) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 10403094675) (lf 94560952975371) (lf 828755800930730020) (lf 10403094675)) (node (lf 4362477613) (lf 1026932871938015256) (lf 4362477613) (lf 4362477613)) (node (lf 123709085573321) (lf 109958277005384) (lf 123709085573321) (lf 123709085573321)) (node (lf 202317119488048) (lf 104464745218086) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 8043618172539877081226) (lf 94563637493771) (lf 8781623053369664536624) (lf 8043618172539877081226)) (node (lf 516155) (lf 8265123215508996046876) (lf 516155) (lf 516155)) (node (lf 136354476007624) (lf 1117019159479009382) (lf 136354476007624) (lf 136354476007624)) (node (lf 7449862207) (lf 828743704692031500) (lf 7449862207) (lf 7449862207))) (node (node (lf 123708011454623) (lf 1008911878707740736) (lf 123708011454623) (lf 123708011454623)) (node (lf 125907571876035) (lf 1008900881645305900) (lf 125907571876035) (lf 125907571876035)) (node (lf 141302345441441) (lf 1130496975696117792) (lf 141302345441441) (lf 141302345441441)) (node (lf 3424565) (lf 6124994653782087483412) (lf 3424565) (lf 3424565)))) (node (node (node (lf 81000834017453136398098442) (lf 3441003) (lf 7969849206241004863510) (lf 81000834017453136398098442)) (node (lf 26941055131661) (lf 1116978477548142616) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886871749) (lf 8486511182484352008250) (lf 130305886871749) (lf 130305886871749)) (node (lf 860261) (lf 130851816718356) (lf 860261) (lf 860261))) (node (node (lf 46732801122309) (lf 5637341195) (lf 7969876235535350530084) (lf 46732801122309)) (node (lf 483379) (lf 1035951066443415576) (lf 483379) (lf 483379)) (node (lf 745555) (lf 1035940071327039564) (lf 745555) (lf 745555)) (node (lf 2056419) (lf 12349472816) (lf 2056419) (lf 2056419))) (node (node (lf 103914386186381) (lf 105562444922932) (lf 1071965575314260038) (lf 103914386186381)) (node (lf 175926222913568) (lf 900814488306352172) (lf 175926222913568) (lf 175926222913568)) (node (lf 9224371956933029609626) (lf 2007224) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3350935) (lf 7305604284502109274124) (lf 3350935) (lf 3350935))) (node (node (lf 6644097059) (lf 1026930672914726923) (lf 6644097059) (lf 6644097059)) (node (lf 927851487757353094) (lf 918839882200645684) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7181459491) (lf 1071947978631921702) (lf 7181459491) (lf 7181459491)) (node (lf 3375425) (lf 828750302298767380) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 548871) (lf 3522881) (lf 6125057704176870785044) (lf 548871)) (node (lf 12013838499) (lf 1008918473160097803) (lf 12013838499) (lf 12013838499)) (node (lf 1646665) (lf 1035933474257109044) (lf 1646665) (lf 1646665)) (node (lf 15504007331) (lf 1130514568553513002) (lf 15504007331) (lf 15504007331))) (node (node (lf 95118293049477) (lf 3375473) (lf 8781541974282720559126) (lf 95118293049477)) (node (lf 1351106279510458380) (lf 918828887084204056) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 114912724033677) (lf 1035930175990972474) (lf 114912724033677) (lf 114912724033677)) (node (lf 860233) (lf 96767089967126) (lf 860233) (lf 860233))) (node (node (lf 85771907383428) (lf 123154362794008) (lf 8781623046772594769956) (lf 85771907383428)) (node (lf 1387172460461703204) (lf 1117018059967332376) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14698569875) (lf 981896876067078220) (lf 14698569875) (lf 14698569875)) (node (lf 1728691) (lf 127555160834096) (lf 1728691) (lf 1728691))) (node (node (lf 121506840682637) (lf 9060384820) (lf 999917876880851032) (lf 121506840682637)) (node (lf 141300197744825) (lf 1026915279751774252) (lf 141300197744825) (lf 141300197744825)) (node (lf 14832853149) (lf 16443293766) (lf 14832853149) (lf 14832853149)) (node (lf 3547567) (lf 6125039685380314759180) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204363) (lf 3375437) (lf 7969786154746709934100) (lf 1204363)) (node (lf 55528894341157) (lf 7114227723) (lf 55528894341157) (lf 55528894341157)) (node (lf 119310502125765) (lf 112157300195380) (lf 119310502125765) (lf 119310502125765)) (node (lf 130307766132901) (lf 1130517868430622782) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1433739) (lf 3424633) (lf 8191102050933888303130) (lf 1433739)) (node (lf 8707709976289488486564) (lf 7113965592) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5302214727) (lf 1026926274868314176) (lf 5302214727) (lf 5302214727)) (node (lf 15906676941) (lf 90170691190816) (lf 15906676941) (lf 15906676941))) (node (node (lf 48930482233367) (lf 85765396856843) (lf 8781623047872106397734) (lf 48930482233367)) (node (lf 34638576050203) (lf 981870486713958428) (lf 34638576050203) (lf 34638576050203)) (node (lf 1540279456575832086) (lf 1035951066443415636) (lf 1540279456575832086) (lf 1540279456575832086)) (node (lf 136905775456473) (lf 127556100358206) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 4228112407) (lf 136348502523956) (lf 8781695121958818873412) (lf 4228112407)) (node (lf 9445602263833815416992) (lf 8265006130714777223212) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1008928926708908190) (lf 1044912087216488460) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3490073) (lf 7453250294686092181516) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11074183301) (lf 3490135) (lf 828747003898052630) (lf 11074183301)) (node (lf 126455515504774) (lf 123154362876000) (lf 126455515504774) (lf 126455515504774)) (node (lf 58829979607107) (lf 1117015860944044084) (lf 58829979607107) (lf 58829979607107)) (node (lf 13208364209916567142438) (lf 90169349013516) (lf 13208364209916567142438) (lf 13208364209916567142438))) (node (node (lf 10805715085) (lf 3408255) (lf 8560226083593100328986) (lf 10805715085)) (node (lf 11879702695) (lf 1116998268757737496) (lf 11879702695) (lf 11879702695)) (node (lf 8781650092566125297862) (lf 1116998268758081600) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 131407076245678) (lf 107763145932836) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 120407194837147) (lf 1035913685531148316) (lf 999900284157935664) (lf 120407194837147)) (node (lf 12953559227) (lf 900805693018800156) (lf 12953559227) (lf 12953559227)) (node (lf 48933972287513) (lf 9150621008329054142554) (lf 48933972287513) (lf 48933972287513)) (node (lf 2056429) (lf 118761215164496) (lf 2056429) (lf 2056429))) (node (node (lf 35736342732825) (lf 102263641948218) (lf 8781695136252470034526) (lf 35736342732825)) (node (lf 1613893) (lf 981879282807242796) (lf 1613893) (lf 1613893)) (node (lf 123710025212065) (lf 1130494776270176282) (lf 123710025212065) (lf 123710025212065)) (node (lf 3424553) (lf 8191246158425383026700) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1155211) (lf 3391845) (lf 828759098526138390) (lf 1155211)) (node (lf 90068884532267569981440010) (lf 774704900767711256) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 42336231399437) (lf 918836584202731578) (lf 42336231399437) (lf 42336231399437)) (node (lf 9076843046387410583718) (lf 91269397528596) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14161207443) (lf 102263641554968) (lf 7674638258362913259556) (lf 14161207443)) (node (lf 106114751783085) (lf 123151745450008) (lf 106114751783085) (lf 106114751783085)) (node (lf 1008921229322191048) (lf 8486511190180933402696) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 679987) (lf 118758396592166) (lf 679987) (lf 679987))) (node (node (lf 18143888187405) (lf 1026915279751708683) (lf 1044939579503476798) (lf 18143888187405)) (node (lf 864796144299262110) (lf 8412724189696705167388) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1558297154224275530) (lf 16845537300) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 17249018081) (lf 7969660049559096819724) (lf 17249018081) (lf 17249018081))) (node (node (lf 864779649745649808) (lf 1035933476740448320) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 125907840311429) (lf 1116987273641803820) (lf 125907840311429) (lf 125907840311429)) (node (lf 9445746397716005126304) (lf 1130525562998865952) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3408183) (lf 7969669061156398088212) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 548883) (lf 3342661) (lf 7010501419716539875348) (lf 548883)) (node (lf 15235080355) (lf 1117004865827602443) (lf 15235080355) (lf 15235080355)) (node (lf 48933703852103) (lf 109956800512052) (lf 48933703852103) (lf 48933703852103)) (node (lf 13134604255219359170628) (lf 138001058758704) (lf 13134604255219359170628) (lf 13134604255219359170628))) (node (node (lf 6346382602072256233604) (lf 3482023) (lf 8781623039076013375510) (lf 6346382602072256233604)) (node (lf 97318390292621) (lf 1026915279751708696) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886822541) (lf 8265042170506912530496) (lf 130305886822541) (lf 130305886822541)) (node (lf 136904835899593) (lf 108861718052886) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10470203524) (lf 126452897726488) (lf 8781442903887011250214) (lf 10470203524)) (node (lf 3422871575) (lf 7379472334386467536924) (lf 3422871575) (lf 3422871575)) (node (lf 12544308436063486623812) (lf 9150593979034708475980) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 958549) (lf 13289062470) (lf 958549) (lf 958549))) (node (node (lf 8117414157133615939732) (lf 119852807651339) (lf 1071984267011932264) (lf 8117414157133615939732)) (node (lf 106115557171377) (lf 7084387488397454164012) (lf 106115557171377) (lf 106115557171377)) (node (lf 1008927827197264028) (lf 16443441240) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3260685) (lf 7453205258689818394636) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597587) (lf 3178833) (lf 1071957876316946452) (lf 1597587)) (node (lf 94569074278532) (lf 136348770959444) (lf 94569074278532) (lf 94569074278532)) (node (lf 128107668906183) (lf 125351037141044) (lf 128107668906183) (lf 128107668906183)) (node (lf 9003074085041039229092) (lf 1130534361642156102) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1695879) (lf 3539321) (lf 7969759136447480545306) (lf 1695879)) (node (lf 8707709976289488437388) (lf 102260219002904) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449731143) (lf 8265123235300205346880) (lf 7449731143) (lf 7449731143)) (node (lf 1957999) (lf 104464342564896) (lf 1957999) (lf 1957999))) (node (node (lf 1261056275853262868) (lf 900805696441352220) (lf 828759099868315690) (lf 1261056275853262868)) (node (lf 1414164371814563866) (lf 85769020932124) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 8120901717) (lf 125351439925332) (lf 8120901717) (lf 8120901717)) (node (lf 141303956185273) (lf 114362363281476) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10805829783) (lf 864793392365174842) (lf 8781623065464292442182) (lf 10805829783)) (node (lf 6644342851) (lf 9150449846254446313516) (lf 6644342851) (lf 6644342851)) (node (lf 122610177917086) (lf 936830094205911060) (lf 122610177917086) (lf 122610177917086)) (node (lf 3244315) (lf 828759097855049740) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1105927) (lf 3440987) (lf 6125057705276382412822) (lf 1105927)) (node (lf 7046832167) (lf 1117015861950873696) (lf 7046832167) (lf 7046832167)) (node (lf 99740291233317385788735498) (lf 126450951569460) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407277777095) (lf 12349177868) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 14027071633) (lf 3539327) (lf 8560036935707285307424) (lf 14027071633)) (node (lf 12819226795) (lf 1026930672914726936) (lf 12819226795) (lf 12819226795)) (node (lf 5436448841) (lf 8486421118188385828936) (lf 5436448841) (lf 5436448841)) (node (lf 7449747505) (lf 118758262374436) (lf 7449747505) (lf 7449747505))) (node (node (lf 102815008776339) (lf 94561490010123) (lf 7969876242132420296752) (lf 102815008776339)) (node (lf 12953559197) (lf 9150503880653881835548) (lf 12953559197) (lf 12953559197)) (node (lf 66526963769369) (lf 9150612004428334268512) (lf 66526963769369) (lf 66526963769369)) (node (lf 2105581) (lf 127557845188696) (lf 2105581) (lf 2105581))) (node (node (lf 53330676293661) (lf 1116994971498381370) (lf 53330676293661) (lf 53330676293661)) (node (lf 55531042054213) (lf 1116987273641623596) (lf 55531042054213) (lf 55531042054213)) (node (lf 123710025113761) (lf 138001058578458) (lf 123710025113761) (lf 123710025113761)) (node (lf 3309867) (lf 8191264172823892541452) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1155085) (lf 3539301) (lf 855785094336987158) (lf 1155085)) (node (lf 6862972516324592599178) (lf 918820090991050776) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1495237412451287052) (lf 1035930175722389562) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 7047274597) (lf 107762072190996) (lf 7047274597) (lf 7047274597))) (node (node (lf 1220629) (lf 105557411430411) (lf 891813892295540772) (lf 1220629)) (node (lf 97318457409680) (lf 136347495596056) (lf 97318457409680) (lf 97318457409680)) (node (lf 1008921229322158224) (lf 9150611991234194735176) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2007267) (lf 96768432144426) (lf 2007267) (lf 2007267))) (node (node (lf 1279038238836817932) (lf 94567328989228) (lf 972885284000301124) (lf 1279038238836817932)) (node (lf 105565935485086) (lf 1026906484061798428) (lf 105565935485086) (lf 105565935485086)) (node (lf 12765570287405265141786) (lf 16845586458) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3162371) (lf 7453160222693544607756) (lf 3162371) (lf 3162371))) (node (node (lf 1008911880453079184) (lf 1116998270033264704) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1026932878448541828) (lf 102260219002932) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6913040483) (lf 1130514568150859812) (lf 6913040483) (lf 6913040483)) (node (lf 3359035) (lf 6272586620770541846548) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138821) (lf 3408201) (lf 7969732111551181389844) (lf 1138821)) (node (lf 1351717) (lf 123151745449991) (lf 1351717) (lf 1351717)) (node (lf 57729796874309) (lf 1035937872303685684) (lf 57729796874309) (lf 57729796874309)) (node (lf 13134604255219358924836) (lf 1130514568956166192) (lf 13134604255219358924836) (lf 13134604255219358924836))) (node (node (lf 7527046286980775231620) (lf 3391859) (lf 828750302701420570) (lf 7527046286980775231620)) (node (lf 130303739125901) (lf 105557411659800) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854109071898132620) (lf 8043699256020504772672) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136355080077512) (lf 122055857782806) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 188435) (lf 9329000472) (lf 1044936279760633894) (lf 188435)) (node (lf 170427658059798) (lf 8412490002516081475612) (lf 170427658059798) (lf 170427658059798)) (node (lf 12544308436063486509076) (lf 9150621000632472748108) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16712130791) (lf 14899675230) (lf 16712130791) (lf 16712130791))) (node (node (lf 1302559) (lf 125351036878859) (lf 8191327250706466537534) (lf 1302559)) (node (lf 141300197695665) (lf 8043618180232095678508) (lf 141300197695665) (lf 141300197695665)) (node (lf 794719) (lf 15570215016) (lf 794719) (lf 794719)) (node (lf 3244303) (lf 7231862344203410636812) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1409392645) (lf 3424597) (lf 7969885233938512265236) (lf 1409392645)) (node (lf 1026915284114751620) (lf 1026940568519524363) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107668971721) (lf 1008926169741606964) (lf 128107668971721) (lf 128107668971721)) (node (lf 1892455) (lf 999913474338046032) (lf 1892455) (lf 1892455))) (node (node (lf 7600842271574581133446) (lf 3391869) (lf 936849887898239002) (lf 7600842271574581133446)) (node (lf 7449485359) (lf 1035930175722176536) (lf 7449485359) (lf 7449485359)) (node (lf 14966989007) (lf 9150566950839874437184) (lf 14966989007) (lf 14966989007)) (node (lf 909391) (lf 118757993938976) (lf 909391) (lf 909391))) (node (node (lf 50031738724379) (lf 85770967351324) (lf 909828291207708714) (lf 50031738724379)) (node (lf 105015911276699) (lf 837755299711893532) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510288921) (lf 136347495776340) (lf 6510288921) (lf 6510288921)) (node (lf 9445854497302812360888) (lf 111063962566726) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12819095707) (lf 102260219002891) (lf 8191291228506517274698) (lf 12819095707)) (node (lf 14161584323) (lf 8412616112101741101100) (lf 14161584323) (lf 14161584323)) (node (lf 53332287299617) (lf 1130494776001740822) (lf 53332287299617) (lf 53332287299617)) (node (lf 3440925) (lf 909828289194442764) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1237127) (lf 3318163) (lf 8560027923010472411158) (lf 1237127)) (node (lf 162734700625956) (lf 125351439925259) (lf 162734700625956) (lf 162734700625956)) (node (lf 8043708269824413548682) (lf 864793388674187322) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 128108608413863) (lf 111060070252556) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1812111379) (lf 85770966892568) (lf 6272640672762163413028) (lf 1812111379)) (node (lf 16040583343) (lf 112155823800344) (lf 16040583343) (lf 16040583343)) (node (lf 101553310987325458780586000) (lf 1008916274136907848) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1657385142991847472) (lf 93469628776486) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 8043492070650799079562) (lf 864785690750451723) (lf 8781587024572645507120) (lf 8043492070650799079562)) (node (lf 4362592315) (lf 1035913683047972892) (lf 4362592315) (lf 4362592315)) (node (lf 15034163400) (lf 1035953265735155812) (lf 15034163400) (lf 15034163400)) (node (lf 1941693) (lf 5534689831825006821388) (lf 1941693) (lf 1941693))) (node (node (lf 87046201075363972919787536) (lf 105558753935371) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 97926681079912863791333380) (lf 9150566939844758159404) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709890896033) (lf 1130525562596212762) (lf 123709890896033) (lf 123709890896033)) (node (lf 3522861) (lf 5682272796012252938260) (lf 3522861) (lf 3522861)))) (node (node (node (lf 80999653353768227677749252) (lf 3457383) (lf 1044936278686892054) (lf 80999653353768227677749252)) (node (lf 837765199679471754) (lf 1026906483658555416) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 130306155323595) (lf 981886980462428218) (lf 130306155323595) (lf 130306155323595)) (node (lf 860263) (lf 118757188632596) (lf 860263) (lf 860263))) (node (node (lf 46731190542357) (lf 112155286503435) (lf 7969849213937586257956) (lf 46731190542357)) (node (lf 1466419) (lf 119853881704472) (lf 1466419) (lf 1466419)) (node (lf 6107603027) (lf 981896874993287244) (lf 6107603027) (lf 6107603027)) (node (lf 2023651) (lf 118758665027626) (lf 2023651) (lf 2023651))) (node (node (lf 103914654638235) (lf 102263909990452) (lf 972886383511928902) (lf 103914654638235)) (node (lf 175926223028272) (lf 1116978477548781596) (lf 175926223028272) (lf 175926223028272)) (node (lf 120410684874907) (lf 16845684774) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227907) (lf 6272586616372495335436) (lf 3227907) (lf 3227907))) (node (node (lf 2885984291) (lf 109960491597896) (lf 2885984291) (lf 2885984291)) (node (lf 6912811079) (lf 102261695397940) (lf 6912811079) (lf 6912811079)) (node (lf 6913024067) (lf 138001058676774) (lf 6913024067) (lf 6913024067)) (node (lf 3506491) (lf 8781343814799604269076) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138823) (lf 3195211) (lf 8560036929110215540756) (lf 1138823)) (node (lf 3557138469) (lf 125351037141003) (lf 3557138469) (lf 3557138469)) (node (lf 12101532535098123534404) (lf 981896874993221684) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 130307497681093) (lf 1071953476190060592) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 1302673) (lf 3539315) (lf 6493992588950267789338) (lf 1302673)) (node (lf 130304007577741) (lf 119852807651352) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465227) (lf 918839884214009920) (lf 5436465227) (lf 5436465227)) (node (lf 1630363545429098570) (lf 12349292570) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 10604437638) (lf 136348770959384) (lf 8560226090190170095654) (lf 10604437638)) (node (lf 2031801) (lf 864776894657495068) (lf 2031801) (lf 2031801)) (node (lf 6376022039) (lf 1035947767908483156) (lf 6376022039) (lf 6376022039)) (node (lf 206716307144808) (lf 108864402407486) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 6375612447) (lf 9060565044) (lf 8191327254005001420868) (lf 6375612447)) (node (lf 9445602264933595545776) (lf 9150422824656682041388) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 778271) (lf 1130496974353940492) (lf 778271) (lf 778271)) (node (lf 3227925) (lf 8191102043237306908684) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4630814725) (lf 3359063) (lf 7969930269934786052116) (lf 4630814725)) (node (lf 843815) (lf 1117012562409111563) (lf 843815) (lf 843815)) (node (lf 1044953874766045382) (lf 1117012562409111604) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 61029808136231) (lf 81373255860236) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 5435957261) (lf 3506557) (lf 7674701303260138422298) (lf 5435957261)) (node (lf 4228243495) (lf 981890277923356696) (lf 4228243495) (lf 4228243495)) (node (lf 16040714443) (lf 1026926275271098432) (lf 16040714443) (lf 16040714443)) (node (lf 16040902862) (lf 93469494558756) (lf 16040902862) (lf 16040902862))) (node (node (lf 85232590831888008332066826) (lf 1008892084880637963) (lf 8781505956480817807402) (lf 85232590831888008332066826)) (node (lf 9224227824150620029082) (lf 8412580074508629049372) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332287332425) (lf 9150593986731289870426) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056411) (lf 127556637229126) (lf 2056411) (lf 2056411))) (node (node (lf 14966841503) (lf 1008908580441292858) (lf 8781623070961850581072) (lf 14966841503)) (node (lf 15235342531) (lf 8043699245025388494892) (lf 15235342531) (lf 15235342531)) (node (lf 12986944728738332016672) (lf 1130525562327777302) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3178785) (lf 7305766414088694906892) (lf 3178785) (lf 3178785)))) (node (node (node (lf 106507) (lf 3490145) (lf 7969741119849947774998) (lf 106507)) (node (lf 58827831861283) (lf 126453166194790) (lf 58827831861283) (lf 58827831861283)) (node (lf 981897982089117834) (lf 8486367067296275890234) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 131407143297191) (lf 82473304375316) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 12013707411) (lf 94567328481304) (lf 7010528450110397169700) (lf 12013707411)) (node (lf 401453) (lf 1035940071326973976) (lf 401453) (lf 401453)) (node (lf 123709085556937) (lf 1117002666804412488) (lf 123709085556937) (lf 123709085556937)) (node (lf 958563) (lf 107763280150566) (lf 958563) (lf 958563))) (node (node (lf 1286173) (lf 94567328809004) (lf 882809992917844030) (lf 1286173)) (node (lf 516143) (lf 8412697168098940895260) (lf 516143) (lf 516143)) (node (lf 136354476007624) (lf 137998105485324) (lf 136354476007624) (lf 136354476007624)) (node (lf 25636487262) (lf 7231790286609372577804) (lf 25636487262) (lf 25636487262))) (node (node (lf 106113677893777) (lf 1008911876090232843) (lf 106113677893777) (lf 106113677893777)) (node (lf 125907840311491) (lf 9150593961442522431532) (lf 125907840311491) (lf 125907840311491)) (node (lf 141302345375905) (lf 1130500274231050272) (lf 141302345375905) (lf 141302345375905)) (node (lf 3473717) (lf 6272568606372032331796) (lf 3473717) (lf 3473717)))) (node (node (node (lf 112709673787525) (lf 3457387) (lf 8191210135125922136086) (lf 112709673787525)) (node (lf 24741897609229) (lf 94561490010136) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 1008908578226700346) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121032805) (lf 84672461881366) (lf 8121032805) (lf 8121032805))) (node (node (lf 83417800140907063963435012) (lf 9328820248) (lf 7969885242734605287460) (lf 83417800140907063963435012)) (node (lf 417827) (lf 123152416636952) (lf 417827) (lf 417827)) (node (lf 679955) (lf 112157300260940) (lf 679955) (lf 679955)) (node (lf 2056403) (lf 104465416306736) (lf 2056403) (lf 2056403))) (node (node (lf 121506572230797) (lf 109960223064116) (lf 936859785516154954) (lf 121506572230797)) (node (lf 106115691421881) (lf 918828887084269612) (lf 106115691421881) (lf 106115691421881)) (node (lf 9224362949183415074970) (lf 2056376) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3416479) (lf 7453178237092054122508) (lf 3416479) (lf 3416479))) (node (node (lf 3422904355) (lf 1035937874518523976) (lf 3422904355) (lf 3422904355)) (node (lf 8486430125394151096454) (lf 105558753935412) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15504023779) (lf 1130534359494672422) (lf 15504023779) (lf 15504023779)) (node (lf 3408193) (lf 7305631310497920057364) (lf 3408193) (lf 3408193)))))))
set_option maxRecDepth 524288 in
private def p36522 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cfc6c592371b114b4e0038d76a5a3031404c52cf860e49cc19652b1918a1fba956c0bd253620546b252ab818235c26e1c19b0342370a954c8b30f1947c6374874323e2225294fc7890ec5386e8ec88649bf718446f7c6e9255a21926f5c043011d37a645987cc9bbb078c1d34be38d662f8a6edc19902c6371604c80791b431e4c458878a990f1d043598c86902b12cc6d0477d902a02643be879c8f2f1e5c04c481381320fe43cb88a1102536d602980551bf53686033873f25513676016827683e701a494f40079b36001c95892c125560b4c02c874b0e921d0439f92b306e2090405280b3032e06fc0db803103e6080c0c8845f1b6a36746ef8dcd1b4237ac7008e1b1c2e058c2b1827f162536760288ddd1bb6371413d827d1b39376e0288ddb1bdd37763a5874903221cfc6cf8de91b9637747038e090502058c2b18b129b6b06ec05292ab1b6a36e2003c2d300b24a5400352b18e961d143a092b103620e9c1b452cd8d9e3632965c06100c6372a94dc0c51b1937c603381812535001e0038dbd85a6113602c8240800f1d2c3a382d300ce4b2c1538d9b0e7e006c0168031255e4ac404f80b3032e06fc0d88093011e117c230815f000e06ec9664007805a4abc0f9874b0e8e0b4c96582a700c60af46de8051000e376c6e68e1b1c2e036425885630d3a113495e813e8f6322143d84ddb84f6362c6e2c2bd00c61cfc255869d17aa098c3e687750f2a02640608dc30ac6379a003cdeb1b8a376c6f88def01b2030400352b185a64ac26dec74b0e8e0b4c96582a70e820dc46dac02d255e00c439f80b3037e06ec22f8dbb1b6a36c46de8dbf04f61a742b18bd4a59b36e46ee8e011b96382470380c1056e018406c80078962158c00352cb8e82082c13b52c98e820e0c1b452c782ea4ae2962c8b30f594b063a587470e820aac157806b059e4b02961c2af2583081413b4771894201540d280990f261dc4417859309ad20863d6877b91661e52003c13f0f5a1ec43ba877b0f2a208404c800708914afe0d8874105920e241b652bd8f62221441052bb8182074c04c929da53a1efa95cc7410e7e05660348158a56f1d2c3a2874106d24ad61b882c9074d4ace3a081b1070a0db2958c74106e14abe0db928aa55b231444a52ab8e8208e60358238a55311e422d52a7918e21ee45c887aa54b0b2406482eea53f1d0439f929e84730b3c13942318462006c11c52a38e820e141b452a180d24a7e071815ca53b22c43c9529b8082023a717c73f095a12a471792371c694a660508370a52f0164169929584060902446c6d50f071e0c44652938b22179a948c05b07661002947c01d006208ba946c7610f13230c3c488b5916a1d0a945c7410e7e0dae034815c86d30dac05883688fdb152c269868309e11e1e3c387ec8eff0cb43f787f10f121dfc3ec88a30fce0c1c38f824d062549ce93987eea51308341078708a4a30d3c2c69250a50f045411f905e8f0b1e144565285839216ea3edc8b90fb54a0e38784f50a214a061fb8522a4ff02d42d647dd8e8616f43ee88b6a4fb1ff43f2c8c50fc949ee17191fca4f316e493bc8350fbb22e442d47818fba0de43c08800a4eb230c939c8c50fb149c6184921f8e86487c3ee526f89ea493a936c1150629226644c86e8a4d71edc41bc8a9106d49a606783a68f4f1e143d352678a763a52932c83310972314425526383c617aa930c7810fd20c5292fc52324bb20cc41fc8c5107d496e3a0833f06820c0413852598f6e495e45487dca4ab163404181e10321494e10982d104e149460ef80830321493e29b924d822a14928fcc6fd0dde47e2925c34f0eb54926167826ea48f0b3413852458ebe1b4c921c8c3118a221a278c71d0b72229c454885c89cf139c05184f0a4830d64189523f8e1e14b427a850ea47b006401783eaa477081c1029230a4730cfc918806b040a0b3c13852058776481291bc06d09760eec22f5235a46a3d1c2088f3a8e7b1d9c39e5235a4523d242098f38a4670414016823486871d041a48342a4631d041a1522f813e028c2d3522d869a1d6a915c0a3016607a2914c41b081e3cfa913c05b07f904860de8120a44b02a40578032a4471c3430b92218e8621a490fc8a91175082610382090e11487602d84bb07f9486e0368d95097a117a90cc05b0e6a1c5c20252178e66157a90ac4c5016d40e62c484969fd3410c7f4851d2071484e38b873aa42300bc08641f18b12126a0f5c1f1013e07aa907c5530e794836389873ca417173c25b84eea41303341ca82f2a40f0b2c363520580da12ec22b45df8bbe175c3ad45cd8b9a17143ad5203896e13bc04f85aaa403362c2b18d948b8f06cc0f381e90ed6171c3ad45a9896a016c21283b307fd16962d480b30b4947fe0d985cf096e16aa8fec74306ee22dc45c87fe8e43153c39051fb8b1a0d443ad51f9869e47de2c6875aa3eb11142b391f38e86212c8f8c8c5116947be1688272a3db082c13751eb888a1a8a8f4c70b0e3e184445288679172219a8f3c28523cb1d0c3ea888f1179478e37f86f10d5647862c4875aa3bf11142b651dd89ba139405b51db8e3e1d8445191d9918a230a8ebc70b0a7a1c828eac70b0e41474e17086dca3a30bf41aa832a8493082c1668248a39f164c27e8566a39b0b84142471d8e161c728e5c4cf09a6343a8e4c3f70839) (ReplayFast.packedGroup 6 0x2da03dcda100f54d466bb934f862235b29a6c11f1aee35b41888d80a69735c40618d8c8f4322143d0532785920dc2708c4bf2669380670893271c014d260ae802d048136760348d9d02b9224e4498809100e0df29a3c37518b14d1613e8b96a68701642168657080537860d181991bc238a23d6c7ad1b354d0604c881f0f294cfe39f87410b2e31d299ec049020d38a60d181a51c51207e459881ea67701ac16280b688b701b422d5339819202da94ec0cd03d1389e3598d3c9bc31cfc71391ff1bc1358606482669abf1cfc22fc06d08bd1f3635a8c868f5b0adc1608df484cf016416380b6801f1eb43e6881f001d099616a929c84030dd463041ff814602d4177400f864e0aec0d180610e821594007869d0896099c4e5826508c200340fb820103fe09e409e815f00ea47c46af8d610086025a99bc4c5266b0b543625333896e16ba98dc2c526354cc634c91f0a6574cac22f532f8d661ad4643813716e5091e02c8246a65b028c179532b804a02da994c4bf0d8938ae3a0806b05a209dc018873f097e117a705c2d10d891e762ed84ee888f1e7404c40118022380c15e8e2a8283027c05882ee80230aec705400f85760c9c00780110282111c13347938f260262993ce11056a380a6ffc3270b6a316a6fccdff05820b0c6fc4dff9bfe0afc71548979172225c374532587660faa991c0b301621b12702c06300ca14847024e1185760ac4708529d8cbe1b22705c2c31c1538be2588e2e90af026494e81d68ef70b249744773802602643bd87728f9f215c3e7412180ae04825f7c0f701ea2fba990c0db25c5047602b811ca63f06bc08d531d87060bca98dc0670e820a3c1394da19b42026298cc205045d4c5e3ca809890430c9c04c8821027936ae0358daaa62b0324175411982323642130c32704c14c4e27e93118b2615a26b1c0591ac537b60588deca613018c130471f8e161c7a97fc2c9054d4b4e94580dd03294b3e16e837c9c4301a43a587490e7e1d0400c80470086056c0ae81ad0329383e16282769b571d046d54df7918e1fc645c87f09bdb027c1794deb8e660c8a6ebc0cd05e50ff602d84b507660ff26e7c04702151e463e788570f213706064829b05d51fb62ca87ec9b63019c064829b1bd536ae10582cd04ed36a66388aa7186603dc5974c7198e203d407c8b5898e32bb407d8a7a84830b1c1204b378e3e271e3a188a5117222da3e4c7df111e1f2208ccd6d024e35c2089c11906ba044a3bac05701b6047208cc11306b24bfc1a9873f0e8231dc4e387751b5236c459b80db023206bc0de8dd70eba16546ec8dc118fd2cde6d4811306b24bfc39f8dab1b9e375c2d2874118e21d2c3a487411bda063c59b4ded8e82078c59bcb371571373e39f87410b3631da59bc0f7166d37063a587490e8a0e8c2f38dbf85964bc26d4c1f30eea044c6d480dd251602c405981b91b7e1d743628dc09b531d0463881f30eea36a45fb874101f22ae23c2c7851075358e16392948eeb1d0408a8ab8822736043ba874117ee0da46b18dcf036e0dc416982c902264c446fb8e0f049637b2089c7410eea2fdc1b48d631b9e044c55c4dcf8e821d2c3a48dcf1b560e140c78b3701f631c26b1d2e51add1dd6984874105fa1dd410b8e2106d2358c9678c089c431dd49698e2126234c446e781b1257e4abc963802d00324b041175311a56e06dc6e752d38eea1bf437a87411b020e0c988837105a60b5c969823f1ade4abc0168019046a0c7c0898b090d12198a988cd81036e35ba986c29b0329213646387ef917221323bac2fd0eea4c44388832d0fde1fcc3fc88c5115220243ec87e9119e0c1c1898223047e4c4c9868762a6271d8c37686fd0e8e4c54989873f0b36351298ac73f0b363502989c6890c5d4c4698987632622231a989c73f0eff166c61e47758e161dd43bf871f114a4c4645c87f125e94c3e21684ea8eff1bb437e87470cda19fc3178c4a8eeb1c2c17e877e822707cc3a08383036e0dc416b8d6d02261dd46bd530985fa4c22986c73f0b363522985c59b15ed4c2619687ef118a1ff4983c2e306ed229e45488a68f371e6c04c5305a57e4b02981c84710c2233241ac8b910694c0638882fb06114bfe3a0835d18c14bf62cb8762a5f70bec18352f980d21d0413a8273005a02c494552f7835a4b1a0f9c1b503e505ee034873f0e8203740bd815aa5eb0bf41ae832c9be3031c6f852f385ae4bc625c86c49187231446187629b87370c6bf52efa40235ba976c4c50d894bae25c80b6a5d306dc1b852e785ae1b12972c0dd255d370e16d8dc325ca4b4a6f3c7111bcd370e6e192e585ae1d04951c37105ae4a8a971c05703760462951c0b30d89379e17d92ce9b874b840cb92a31bce36cc945802d003208bc96c4db39b8636c40cc8db29bcf4b8495181970e7e1d040f98371016a35bc0d281990b5e379a970c2db0ee94b7e13180990ef61f3296ec0b3016a0dc25f1c1bf0b5d1dd66cd8775095612bc96a47759b364b4c96e80c100a60adc00392df1af2018c04c87950eea1f3497082b705be07e4031873f0dfa1bd4131869d1b164b5491b863f0cd62f8a970c1f900c60adc13c92c104c61a746c5881525994b7e3a0806b059e09cc960829325b1381639f8e07246e381296ed2a31ae14b6e05e8d64a5b3092c6b952d78376047e02b811ea5ab)) (q (ReplayFast.packedGroup 6 0xf8435391f90c594b2e31483eca473211c44d5235805a0432919c0cb090e024a90dc7432433201c1bc43b987720edc384521185ae0dba907c7e50fb1376e3c4875e918b22ec460c85f0b7122fe41688ba917b1ccc34a477180c21dc245cc01d242101ee02f807a916f02ec6ed426180c60982459c713243122c633692349153011c91948a18e8248e244cc047045d223e39f921a910b1c4c90746138e1a184a30ac70d0c2904f6030813c84c7018c131413f80c204fa1fcc05507f101de02f807688970194225444980ca112203cc05f00f101f602f807c90ff1344235430b8e220c2a184c71106110c36388830c8a271c3c28945178e1e145a28ac70f0a2914463878510860f1c44183444f80ca113a287c70f0a1d185e38686168c1f1c3430746118e1a184243ac8a9113121a64548874908722a44214819915220623f4c8a90fd11f1e45487c690c322a44344809917222da3e9c8b90fa51dde45087768f3f22843cf479391621e4a3b7c8b10edd201e40488068ff320243fc47e390121f8a3ebc8090fad1f2e40487ca8f7b20243de47a990121ea242fc86110bd214e4308852908f2184423483b90c220ea416c86110592076430881c8f7721843dd4879911e21fa43bc88f10ed20ae447882a9037223c40d486b911e21aa3bcc8c50ef121c64628878901f231443847fb8ff6203a3e1c8850f852036459880c8e8723043a148bb917e1d0a45bc8b70e85227e45e8742913b22ec3a146e9913e1ba244dc89d0dd1225644d86e88ef3225437440138ef2004a3bbc77700251dbe3b78012a58f011c0824e238332388a95cc4b52685090602c8240a52b1c4497d525380d6494a923c06b248d492603592488e7b1c4c39e52138e26484a905c0cf2415115e0368456812f019c04b409380ce024a317c7150c5d1166036845888bb01b422e424580b20912121c059048509de035827684df01ac137427180d609c2139c06b04e547b603591ec84eb01ac13a433f8e820cfa39ac7130e6915ee39f857a8afb1cfc2be457f8e7e15fa2bcc73f0af10ffe02d83fe8123019c048408f80ce023a04ac0670129046e02b811a8c5b1c5431646358e2a18d2318c7150c6118ce38a86328e6f1c4c39b473b8e261cea39cc7130e710d163a0834486831d041a0433d8e820cf20abc06902ad0556034815482b701a40ad45818e7e1602200c05b0801100e02d8402a43b110c3c64c6180d6318271ac3bb2439092602c82489c671a9c3ad4e2380c2035c0b0813c9c2f121c2754e0f8fbe1f5644787d49c07122c2ef4de387321d6c35382329b6f31c45fb4c83835e047a0c6c057263d062e0c687590315271635582a6904b06cc2e581e8880b016c20247ab8b961e560d985ac874b48ac2d6439d8ea21d641cf4173874a1d4c1ce411382e6044a3c6c00f259235fa0b9c73f265e1ad46a240b98ff6209204cc78b11621eaa007cd7f0172003c4e28d8b1b0201940d692b902e6057c96381f30e7e35ec6b692db1aca359c15a8051034e00dc64180770f1a22cc3ca92d10132363425491ff1b29320e13c827d18eb4be46bc49c58e8a1d2c05c83a3063102e64e28059001e01a439f8741017206b49a440b9938a003c05c8e23026a01646d58e030226090434e802d1b364a2c059933484cb0ab406482f28173003c09a8113138a36ac0078d8b1af202e434e8d9a82bb00bc1f740b99ae2067403282c71b560164034873f0e8209946df80b926ae18dc3648243016600b40ae4c618e82383a4e2cd81138a003a5cbc22323d12e4e02880531b6d27160f993509023016494a400f9ade36044e283271022003c9a68dab0e961cfc3a387411af631845c98c7518b20b745cb82a718ef080c5ce4c75a66e4bba5c9d34d173a006c5c94c619af61cfc6cd935926a92e4e6d58b93018e019c6bd80590e961cfc3a3874105aa2e741018d73054e09ec0478b9703b248549774b9d85aa11325c9cd7b1b161d2c3a4873f0e8e1d041558d65268a09f48ff8b9d172e125c5c949c5a69a36ac6bc4811801e4d3406682c705e61f361ca8d7e81730b1c32886c0801f36043a2874b001e0e8c9a68dab0e8202e470b8de31c0e0dd41938c611c664cdc3598e3481731d143a5800f074602e49a64201813e028c2d740b99b5635ec9a393370401003e6c08d8b25da31d49a68dab2596068c6d58011058e016439f87411b3635e46b884ab0d3a0c9c4e58c77138a003c45987951022026405c934b017636846b281bd1ada4d846c48dab1af20c9c34e82c70f9a195c6cc87410dda1bf43a382ef0cfa0a6c3178c82a6c312ac1d88741138a1cfc35a83f9080e147490185c91b214bb663a934d058e4bb29abcd79269636346c48d990576127c02a83b10822204a63acd8118ea4d5a71ec4a9095638f263ad34d1b5636fc63a42658986099263acd79064e31d28f7c06b23dd4d7e16886c8a6bb4b346bd535b8aca47c29acd1ff25994d4e3598cb4a58701ac3a587470e824b0c13942018e82366c6bc8d710d3a0c9c10052d9a5b235da719c73f0e8231642cd8e32a68b1cfc3a092ef268a35923ccc79901314d1e39f87411af235ec6b892ef064e4d1a968c49f25a12e4e2228b92a69b36049a89353269a06f49abcd9b26ab1d746ca5353a6464d3263ac7450e92179c39f874125de36546c68d710b6a31d26d0c0d1096e) (q (ReplayFast.packedGroup 6 0x19f4308490580ce009c00b806b005201a408581930eaa161c155822f298a2854482896101f2087c7ed90070622403aa62c2f9298a23ac4dc89bf01f20c2484f94c0a98b0be4a629301060e531c07c821f11bd531e10f895ea98b1c4490f54c3888a159aa60c5431fbf13dc2884fd985fa3f62095c12b11c73f7ca6088e301f623faa60c0f701ea262a7efc8db125203e449d4fd9822a3f62095c027002e0414a5b812b11b6045472f4fd99fbe0c52095c027002e04140538029089a52dca6088eb12ee0be418487e10f4e3f640e18385025639b41888e669fb3019c03481151eaf3f5c7ab81631fb13f7e7ef83271fad53060138017020a029c052837106ba39b2485d4bd121552fe27a85310a2152f608a853101ee149492e8510a9770c2484fc7e3107942760338027002e01a4085818a9ee7019c03580691ee6427413e909ea9730d3c033806b00d20a9415683950eaa0642a5bc0a5004e046aa5ac5910ad152ce44f87830da537260358069066237249a854b190f21fd2446c88d113d52be44f886b0c1d3fbe033806b00d23ddc84a81671fdd52b6053809b05e552ae00b8029046952a69ed86a0a94f227c3c186d8a94b04dc51d5261a4c22322a51c4ef092d528617d9270a93f21d4464549d814e026c177549b8f06227a9f8d3f111395266a0f850e9f2305947c85497808a024aa4ac6bb2519524e12d88b525620caa108c21104261c22a48c709042648c23cdc06305621e6aa47d42706a20242a46c5ad2917027c276548981a213b2a43c04101920a3c0495485819a520e0d880b688fb162423e875aa90306cc05b547f8986100aa3ec2c505dd4f16162828d040a09ba400c379278a2002461c8c3114551ee27b8568a8f317c430a4f5f88ca118c7af547785c247f2a3ac6d528e71e0c4555471909a15a2a37c3190e7151b62b184488f2309f403b87912611112e34e844aa8d7068406c813ca8d3217c45d546780d60b3c05b546581d20daaa31c04b0c5208d2a30c0a301421b1204bc6330d4e1aa404b43f9895e18e41fc545f836a038c08d524986724922a2ec6a128b70d4c12c833ca8b3214c46694578d661d7aa2ac29f05eb032404942ed85ea02841765453a4ae200289fc25b0d6644faa28c2a70556061c0ba82a11ade35e41938d80a89f16340468194a89b1a1433e8c4c9b4336841d3544b88c616e2a24c6b5288f134c92253c786a64f1a6d0cda10bd551162f78610a88713d42958510a883190ca1fc80f10c937ee2f78dfaa87b16eca1dc85f1199043e3b4875a8213043c00c8108a8731acc3b0543790f2501252ec2cf06dd288e032806314ba501443c8a23286b1c3c44f5433819613b2a18c7bd02dd50be307886110f950b618586e50c290fc6388889e87d30fa400e83f0a857227ca14c7830db9509e0658092a84b011423f83b507d5508e39a86f70c5d508617c87e3060d507e41d88baa83b20ac237541b8b2a16eaa0cc59b0add505e27a88350a1d50561ab832ea827017c03193e0a82305340c9540f916a21c43515401a8025012a06c76b0bc1502e2c8875ea813227c43c86a4876f1c0c317862d00960edc1f5540790e21f423f9c7f324ae4c02a02c6b30d45500e0f183a0a7fb161c9fe540190e2209a9ffc85b0b714ff60a6857aa7f7180c01953f98d961d7a9fbc5950ad54fd641d88ad23a94fce0308065278213dc42793f1906e14429f7c2cf06d920364068830a7db180c3008032a7d713242dc53e98a82144428780ef078e065424d81c3099217029f3c3490eb54f960f081db016d4f8e26481c30bcd4f861708286a7bf03ec0b753dd8a5e4f3a9edc879113d4f6645a82fb25620cc29ebc9c70e394f5617d8330a7a7019402f93cca787019403193c2a7a3131436153cf938e47529e6c4d108d94f2e030805f039e05b29e4d3c5109d4f1e0e183a0a78b229c8ea53c38be21a929e0c4f70ad94ba6167833925d14efe41587b8a77b019c06380b6a777006411753b98eae1d6424853b78b0a15fa9dac3b3084e489a9b6c643112b21dc44a41d383a64db403b53b3808a02420f8c45b08be0ed40f853b1808e08d29d7c71504694eb62c58194a7570b2c9d4c4b90d8517a635584988bc717a43a885e2a74f0b2417753a580ee4db40ea53a382aa05640758578a7430bbc9cfc0b509d54e76020810aa7371d7436c5399813e0bba45ec43711794e5e06882eea72b15842d35393896e16b2304c6090e114e46164836ea71f02c408d538d8aa60c8a410c3bf077a1c2215dc063057620829c5c2c907064e121c9c39b07261d6a9c4c4b507fd4bb614f92eca70f48ec11a538581a20bca9c1c057037602da9c0c38f0eb54dfe16582eea6fb0344275537b87120b246eb53798362079a9bbc1bf06cd4dd616482f2a6e70d9405b4da1859206fc6d05215837e48529b8c11b005e489a9b7c1d500f24db695487c0a6d71304202521585ae48529b4c4c108054d9e2609226a6cb00b4085536385f60caa9b0c46900f14d6625a9226a6af0c1c3ed87ff06ed0a8e429856685430a8c150875aa6ab0e1c3ad5351a56222d29a6c3b3244d4d26399855aa68f0b5c3635345a47608ba9a1c1bf0b4d1e863d08012a66b0ecc202532f804608ba98fc7790fb14bee25a8404a5db122c04942a9900e1d0a152c2a90eae0a9296dc82f09ad4b460c2808ea3f3) (ReplayFast.packedGroup 6 0x4f4001800d0f2100163d987b10f9e1e3c130800500ed524e047809323ef0d2c8fb479185621e42a17c38507220cf2a16c3c30e114dfe02483ee85cb019434e81f905be098c6f482e5262d4bee9f29066a45b227c43c869ea2eb21e44285137a26e45d453b80f916a945d607a80fb15d144de5518b2b01ee30ba49bc8d711f603ec4704925a26e249407c8936a26f03dc07a8986a023404480b851d1fb544d63a083470eb544363b5922ca21310f497d8440a1e30f3c87885130dc61b9c30a9431061143c641c883d10d61f8ca1650e7879e42ee2f8860ea0cf162c2f350658362519a823c595208e1b8c831c69f20a34a9c3af50499b360b5c36050478b2a51644e04ffb84460c2c3ef87e110d620ec30886e30a21142e371850b0c293f963ab87550322063c02080929faf17fc8244a3b905a21b24fbc89f105611c24e5c6b3138717c4a17869e938316542b348bf917e21fa4dfc6b10bea1a7a4dec3510d56023415549b587ba0f94019415d803205724d8c35906f125ae3889050820f52dc095896b1222029c08380a500d601a408a9063208e0c9c1b8906e92d704ac0538029089a258611f8eda92ab1ac488c494b90c2222a46fc7170daf1da439b410789d20d34095806d00ce01ac4bb8107054a0ab416d86ab0d5226d44e589c10cfa17c4111861121e23e5486e886708ca1a7444486d6820f252c0958955138202a404d802b0ed2041c4df88df0d1e1a244d884ef244e270c26983f722e9237e46f873692ab005c014860b046923fe44e9257060d13a627488ff1297403c4e7492ba0ce442c1889140922f152c9e748ff89d204ac3b4895b020e237c39b88ff1386255405480a7013601b403582ef05be08fc886910913961b0c34e910e91ff26fc4aa80a9014e026c00b80290d1a1a244d882ef09de270411982df0442134c87348df8152029c38b8ffb0b4a270c4fb89cb0d921aec8c648db906620fc2924107a96e01b40338027002e01a4762892b11b626e408388eb09ea03dc08a94bd1fae3f947ab85910ac617542be89bc91b704ac3b494b70152029c39c871713861b244e586bb20f2045447544e9825652dc274876b1d8a23fc46d88df0e72245c4b748df924601b40338027002e01a4083895f11be13d407b8115297a3f5c7f28f570b22158c2ea857d12c1245e05480a7014a1c5c4b586c906e21aec1ae916891b704ac76294b7122e252c12d806b11b604548314917825602a40528069122e158409b85af0b3642ea48bc12b06ba419412d806d00d228ec2c1857d0afe28a42c884f3297a245a832c0a7014a01ac1b891349fb303dca5f48ff91fe02a405380a500d625d41b886c5226e2992274c8ff09d225d45178fd914c94126345862ca04717d48f84fd98e1e0bf41ae94929f430a047d04f738442185a51ac0ef0a21287611f936c9277133c36944e989d224ec2c889f7141301b403485870af9280e15c879293334dfc1cf493b825602a405380a506e216b41ae916489d304ac274893b12b602a405285a7133227de2cb859b14692666a5b89f7133244524fbc06b00d24124832825b1ee5266605380a506220dc48b2495b814e2506014844c927702a405285a700d225944918961026e164c85d44e98ed204ac03680691ff61cdc39c8529141215f42bf859109e62504274896512be256c387890b89a22312274c7690e6e1ce44a080a90136019c035899909d2242c49d8a1d140627dc03a84cd20463ea2485cfd9121526663b48737004e005c014868f0466041c4718999201925060368067128210dc21a8492928302a404d806d00ce00ac00b94d30152026c03680670d4e528a485c90b1281534e27783ed0925282609587590ed2029c052809b03d228227ecc70f283e3f62811c25b14513fee05480a500da01a437c85ad0b013f6647194429b9351a42dd4a0985de0e9a47fcfd911fe04ac5048ffb29a6096c17e8067004e005c0358dc91f4205940839022a9a728a43858809114a47542a48916a99b137c2f5513fa3b21d8289bc35d227d292e077851494133b14036806b299a16342c38a09146a292c12d8445226d534644d94cf9076143aa66c34f2997019c013801700d253260858192a98f20ec44d48ff8b62264447f54c58e164f3a7f8c58d092d3f66a5b8fd89ebb3ff47f881631eb93f664a888df05fa009c00b806b00d2257c08580f906121f643f28fd8a9730c243f188af23a95296033806b05560a9435494aaa8a319e48f4543190d61f7a8edc2f901ea0c22899c2f906113b161a7806700d23b12898c0ef0325437e385835d23b5435ea188742a0a3487c94a4ffb9252087c94a87e3115e401a4ccc21f04422662095c12b063d3fbe2f886109eb701ac7f78f5b02c605947fd4f5b9fde019c0358f5b02c23e22807c70b138e401e342871e9ee752944a54ec58b16078c0c849918e1624162a093ce91ff1c2c47f8a1d138e1c82095d4b7014e01b4033801700d600a43898769089a04ac1a7909d072a0e140f1800f120a25dc7b9822f12a23b1411089991346096c803875b0b1a161c4c28991088a3e9c1409130a00f2654054809b00d61a9c4c284ed09a20b7c8994ec580d63b127b9c385072a0d3c0358f7328a124161a7909d070a078c1ca89049ee7005c01494b90d5208d2762cf73200e0c9c7625007a1be414418890d6942b)))) (q (q (ReplayFast.packedGroup 6 0x1a9c1f54e7389d61a9c34b4e618446264a0fec1fd00b639c26e0c407004a00541f543218a5a23ea130c40729a507f673c930d080e07f42df951d0aba39da0fec0571cbe39ac057804f29c6398c28e8e770b9239d47828dc10942030c399832103fa017c03280611c7e39cc730857504c10c8602c8e67015a027415f82b31cda4c7473441fd83361e643e1819b022a0c841b981d683f707f40fd8778a9c7172c2e78e77081e39d2986c5b10a664c32a6dc40d1e5d4c362df84d3080e02bc04e84ef0aba3d1a965c5ff0c5d4976a7d8eea915b207445648b780c222da885c5ef0c1d19a63ed830c8ccb19a437b8664a13302ac04e81ee9f1b009400a92ca9efb18a4a6c4e9b9d3642640b28f8c9d37059c0b08f7c9c8b1aac046849a9c870d2c1b649fb8fb60c1a473c8e11cc638fc0b18e6091c3238472281651d3523860b381611c8516fe2df89fb11c2239c399910b29b6101c056809d00b2009400a84091db63c341f6862905e65392885c9fb11c2239c92e88f30e6602b404e80590d1a23b417994f305c6442a92ec9fb11ce1ccc47080ab013a008400a81ef021654326e0c05b1cf6104473848e78156238404e88e703de02bc056805900ae008400a925d1d323a5c74285a70216397c127824d124a3a1c741858705d60a646e08194a4bb0454473512980b6015c74c84111d1d413e02d8ebb08223aca473c5bf11ce544ca9948e791c216fc48388e711e5244e1a594f891cf016c264843b11da02b404e912907c22434179867d05c63c1a470c9fb0a5216fc264805b1d72239c399890711c20be448988f3087623ec1e384f50a1e20f43f1904f2253134447a504f91c20f844868223060d244e75c904f0b7d239e75c876912261cdc38b9513121e239c02c95372229255627a928092273ae42df80af015a0164894868d121e497448986c312a9497675c94f2a253413c4794f0580b639c42048e6e9d733ae478289fb0aae1a34a8d95170f66549a782c9fb1d721ccca714eb98ed216fc2648713015e02ac02d952f08760f1c92e8eb92252169c02c8d7700420054085805700463bac7338e8502462494754834f0b0e0e543ad8ed904a23af431582349d7354bc3b4805b0b7e132421d83c724ba54ec127824d00420054085930d1d7239a41c183111cd93ae698680af0156048c75c85ad1e093ae605780ab072a16b475c530d8042005408580af0156015c0118e5f1d2e3a1c74189250b4e0e3c1ca822f0b0e4c32a9dc0572a73045474c525d93f614a439b87172a26239c894925d2a6f18f48c5525d944213d408a925caa6b016c3438f3eaa67016c79e953188223d4aa97c55713f554a611a95198d521d6aa88c3111e4927ee4fd95131e9953861718f02a09f134c4834a5589ea143a4fdc9fb0b7e132402d8a552a3a10fc394951094ab1da439a951d2a32413a4fdc5bf0992016c00a80232a5e27ec21f868f0d1a08d4a938a552a52088c04e80ad05e6016c02b90e50a3a414a9abc2f926ad27eea9785bf015a027402d80150046538411a89fb081e3b2412582f31e0127eea7089d112fe27e44fd85b705f2088c18387db0ffe26c2a70c05b29c248a411f89ff0e2e537aa70c68929c2134ca8b552f8632538aa96c40f1dc154ae98f8306a9c31a2434794e0aa5308fc17189e494ab08fc52a5527847e266aa92c24b1e05548ea229521a8620c1aa8fce87024a39a2a8ac0af013a545286cc05900ae3a1402c81251ccd413e02d805900ae0054011951d0d1e08d4a8f88e1121a088c827851d21b1547e00a8023046a016402b85371326290c08a8223209d54663469518aa3b547429b853b13f15476483853311e5546e11f8a20aa2b1a3c27745bfaa2616fca8a5519a9e614dca8bc23f1489545602d80571e9a3a5c28e8f3caa2702bc05585acaa2302bc05585ad1e2d543e78a81271d1154367568e6b00ae54260918e88a9ab3a4c0918e74a363008400a810aa25702ac04e81ef069e07a2782cf53049e3c122dfc0ab015e16b402b8e97022a16fa894c0591dd1446e8d89129223618e489551b1a9aa46c431d91b2a9ab18f431f91c68b7f02bc05680ab0b7e542431b94d5086e1b1c2d686b5238153562df80ab015e16b439994d4aa1745e431f918caa1316fc39980af01560274487868d09de16b48c155038d8a19a2473c05b22f116fe29480af0156241ca8195090ed21b5c37d85ad0b7e0d4c46045bf920e02ac04e916506ba239c1a3833f074204d40e181e90b7e053442d89010fde4c4aa84c0af015a02ac476836f06b216b48b248c191821d8aa83c6b50ebd540e483872b0a52540ca82c8c10ebd540e02d80590d5e19a435a890e91832304466550186b21d8ca7fc37729fb201c46754fb84963c1aa27c351289d53e62c3814d031d53de3ed8308a9af535c92754f5a9be0fb2a79c23f121d53c63ad858d07d553be754824f1d5553b6056809d05e553ae1a383a2926f249449b54e98b0e1d6a92ec52524ba143aa73c90f07ee23caa72cec304963bf2a71c0591db5538611f89fea9bf016c02c94dd8bfe199aa6dc05b1e1d536600a80230469535e41f8858a9ab460ca69c0af013a13ba7abc0f51ead1ece27a87b324ba493a3d9c0f928851e461a4833e87ff130c1ff478f8166028c0f7426188fe0ed422b400d8ae60daa002d2890899000e193827d000a) (q (ReplayFast.packedGroup 6 0x6a6055809d004a005484c81e9225606a41f583952566538c02c8015004616343ad848f0d5639247268de30f3d0cce03c81010822101ca718177047a54cc1fa92b30bba37041d78e5d0f5e123c0f18332875f538c39983af0c4a1a5a1d7c73325660ebc3ad43f5880e4d248274079820205dc0fe8079047906a61cc909880f300dc2039349080e538c7828025015e01bc1fa8d5f002a0fac23d87c108c202fc02f8411094202b4055809d00b2013c011904f1dd617742e5847d2a620e440d481e702be0d441a5807904de1e2c5018ef88f83101c2af87330e62413c895875a87eb101c7828025002a0fac26480ab013a0fd481c858d0abe07a4399904e87eb009400a83eb1e0a125a0ebc0c30336013c1fa82e303ad1efea3485c08f3f092c72345d98ba617623cdc22f0c6517662ec875a8a3f4c243e7879a87eb1efc1fa879283a702ec0e943678a121c2215dc16702c23e020bbc1770a3a04020bbc10107ea05dc15d88d11d6e0164773823d080e0c4479283670202101c7a3840909a63cc448395332a8a17aa1b3c19b00b23b9c057809d009e4e2c78182b301821e643e184ef015a02ac2d88e1685770aec7a3823d06ce016477380ab06223c94908851f0f3e3c0a28fc51f04791e7e3678f5086cf016477383852a210aee08084071ca9061642f880482ef04040fe8407015602740918eb702ee3cc42048f47030a361c0f741858f3e534a0bbc1fd02463adc6c78d91047a101c055809d004a00540bb81e903de44ac1cc94f1080e3c120bbc40703fa08f40918eb71b1e3644a99817707320e443e04177880e54cc08081fd02463adc72a8f47015602740f381771e0a04046c78d910eb61744461417782be128406a80ad0156013c011818502ee0d441a58e5b1d4a09bc05f81a11dee0aec1b38f249cab534c6c3c5cf118714847a6423d83fa08f44618d87024a3c526c3c0571d11230e02b8e8903fa03bc11e950d0202101c055809d0a423c5c2e581ef1d72157211ec10100ae3a24290823d0202361c78984112a5e3c5c2e584d30b7e293c02b8e8900b23b6c18888c2847b361c78981010942015c74480591db602b4055804f1d5a23440cd80c309a60c44785823d0f321f0c70bc1d706e60dba11ec059047a3b6a6c3c407015e027427780571d12040428e8f150a42172478b4971815e027470b48ada63a538c05780ad013a4e1427584ef05de120c88647af8156027400a81e703d2023c04885d5091e44323cfc1e3126d147e1ca94ec866702ac04e909903ce17542ee8321830a1d6a0bec0ab013a008400a817d29f6023a0fdc015265d07561cb82ea820307f402d80571d1e01647708f0f080e54741908f3903aa3cec09292290a7214b420a8f2b2a6607ec2f5851f02020c4478f41018722016c05680ab06663a8c1b3875700b6015c74780d51b0e362404e8015064a0d24a498e55006e0594a3581010f3e1eba199c0ab004205dc19981548a3f54cc02d8d871b121f020fdc72f1235075602d80571d1e0454294805b06423ce4a8e80571d1e3c3c2038025002a07542e58f3d0352147c25181fb0e661cac79f956707da537c33a890e83f707ec48d43af87220c8a0fdc8d1115a016c79c81fd00ae3a3c06a80591dc2361478780ad009e00f420b871d2412228c78081fb056603143cb8777061e0ebc3bc41d580b60c8479c951d0b623c3c0fe8eb3018607544b848f5899e23d24b8c05b1b0e3624203855b12e21ccc3b385892ace1f06782875a83ab016c02b8e8f0336016477080ad0156549c0ea87c1258a0c4478f837f06ce0c941998e231d45549e02d81671caa02ac04e805b004200540af81612a4e023a9b7c16726dd0c86190953492e323ec203805b004a005447a83eb07963caa190c1fd00b6015c747951d2ad63acc091897106423cea4b8c66d03fa016c2648f0f080e14a4210881b11561c7402d85c91e7a1ccc2ec809d015e13ac2c480571d1e066c02c8ee11b0e36241888f1f27163c0406089712ac21d6c72a80372ac525c605680ab06fe0d9ca9b834912e155ae02d80571d1e173c2ed8f3d0a363ceaa8ec05b2a3a3c3a456c6830e3a22b420f551d80b6101ca8e8f3b0aba1ccca9a55699e1e3c342048f12aacf016cab2d4db1e563ce420b8f3ea9b7536c79a84091e9155862ec95610eb5558e05780ad013a016c027802309d61184355847704e23cdc77a84a9057201ec13e82ef1e015586057809d091613aaaafc0571d1a102474954db8822536aaaec0570a4235b2a39d4730da539ce20380571ada35ac7468409081a3a4c74c85d30bb21ccc3ad80af013a39caaadc5db29a555662ff862c83fb008400a810b03f9555e02b819f03523a02aaac0571cbd4e06a768397872e4e02aa9c7332aa3101c2ad554f8d6a1902aa6c6b52a970d643b055498696055aaa3c7e30619551605680ab0ed60dbaaa1cf0f1d12147478a55418826106479552b3815e02b40128d5f2566003a0fec1fd00b6015c73885211cbd54fe3b5875b07221792a9ecf3b0a363a3aa9dd4310c2d4c76057809d263954de17089ea9187230c38f5533804a00542c483eaaa5f016c7878f15081e3c4aa93cea329f70d240aa54f99e7e102c79a54e584963c02a71c025002a1c541f6531d890a13aa986c03b04fa01ea7a1cf4308ce39620fed1b103f93c16012801507da) (ReplayFast.packedGroup 6 0x8d2375c6eb0eb553c60d683a2a9cf008c0568276a7ab0ba4157410f8e26043a154c2a906f549ce9ea92732529538e1fb8640a9b7081431954d3879e48faa5ec66b0cc61a34913549389be154c2f0548f8d1a198aa46c04b09355216270946987c6126aa20c71127495066a0286b310f240be4658760a0570f9c1168632a05340a4817875d20554f6e385870f18694f0e35a8760a74b227492b9132a7170f9c24d5381842e0c329b7c8a50e3d29d607c80fb14e94d8603c897ea69314fc2a08cf4a6870b8ca15532f858a0bca98ec1c915854bb607d92ec925f01e449752ed8a2e427c18652d18e1a48a2873c67b21cd4af621b92bca58b082c1668276a57b10ac33252b391da14d4577525390f226fa923c5110dce0c22914c5f12811435e38780fb21ad485e29f85411835408e27a9022a3db14d49e7512b8a82150c55451298cde548a001c2b50005426e3a0949283fb19bc0fe5099896e523258bc705162d411e3599046817f02fc9b0504f8592521281cc4f529793c1627e94189cff161c7824e45841a09121eac1b907a938ae2c68e449bb30b2c9044dd38cde51126e8c3590ec5372e06592ec910b1d9c4424dc780c21cfc0328dd3246e37440318dcb1b56371c7158dd90dfa1bd473f4f918e7e1d040ad802f02b202cc22f81b7001d3e36055805b1b121cfc057955d0b5e3652390c70b0e4100360dc800c9f030b348f64f7d89020a5c749ce9301263d4600d801d1e7b09c405a84589e671b8c2b64f05829a15f2775c14d1d7315ec38392309d4b018403193d49d27028405182710062116273fc63f0cd6288a6cbc4c12769280692c83088f0b260c500878493fb05bc07d8a2692db13442dc478593fa0184032896d1b2e1c443aa874f00be4f4c2368a4909921e142f581c303c625243a187bd02d925b64fe8d970e22019402f896d1cfe227c415846f07a2289a4b6ce9313fa1c444b68e97a3ca504a749c9fd13d13a4603291cf1471280641583f0922b0b6c1d14829844e0a223c2c9fd1b2e289c4148a010aa6298c48a8d870f0a475a414c06500be133c1e5846d105220dc91f4e7f8d52295a739c6730e3d39560f1906693fb019403194050e224f6a4fac55313fa0f444fa4e41913e20ac2364d978e2201940318d970d4e282c70bd3db2809378e8f282869b2f365c3888a571b834f6c6c74d979bc637043558d971415378e031805f044e0a243eb87110e8537064b68d97a78617c443e88611429361e07c94be942b088c50a49839b0e365c4c186ab1b81365e70b8de3132e019402f846d104e21c46cb4e179bc6265c6c386cf0e1a0194031940f1341378e6c386a91b830b7c4a74d97a78626826c3c9a10d66361c4a7805f00c6363c44187d7050d363e03280632809361e354899713424f0c33e887b11121b526b5c671044251126b4c2c7048d33b6016801904692c5e19f83450692494a510c0c725a1280e101824492e31c14333492581960252483c4c5268523d61e8947885770aec7c8909a91db3a240938eac91a3034406685e2915b511430885f11a29203633d86750d0635623e1c6b50d6633c23e0cf4924523d3a3d7c6870d0a33ba3cfcd3507a2345a360c66f0cf619e467946bf99de19cc67645dd92961b52006c0eb0019174e05f84a500f5157638483b90c0e00ca209c37106de0d1c91843ff8c9e0ffa1fac20b248d0f5625e85750b550ebe07192e286670ccc5868223162d0cce10f8221165506ee0dd836e84c31afc05a86c0847b1ad43b088c90fd221a418986e50c8507f62f794450d6a51020fdc4a107561054234803b017e14c429b83d5101a135a0ebc5310a6e14f469541778a5e14d450c410185f247c203cc17700f2040402b8d6d080e016474a8e85081e102c2098e931d1a3a644568e871efa07561258e8282fb16340ca417780f2015c6b481770a5208f408082611d26104489484d30e664f5c527417782ee17242ed805700f235b411e810103fa101c6b58e811d2e555c0eb85d902fa0754720417d895a015c04e801512e2523c0be8e8d08c211e473f83ab1d22035c0b0856308924af409f41d580ae01e46b681771ad6040411e81d70bb2176c2e48e972aae3a042e985b103fa00dc05d816703aa09e41a889252749075603c805700b23a146b58d6d047a02b404e81fb1d06092c0ea8e8683af101c3ab931d1ce505de02b80791d2608f4080955f2252101ca9994e300ae35b47828f8d1d0605dc9c08e8682ef015c02c824b1d0901e603c817703fa08f408081d702465544203873329b61324aad83af081a3ac20ebc1770202101c0eb83330ab9075e03c8177047a04040eb891b0e66536c2e485211e6610347a941d782ee101c38d855a80f305dc11e955300f106a627b850e80f301e42038177047a04040fe81d70352009400a83ed07ea537c395855a87eb01641d783f50c7a3b94aad8ea887eb288407c899a875f3d24aad8eba866714842df41d783fa048c0d4c177047a04042038025002a06a439594f529cd06a6203855b02ed01e60fe8079024623d420381fd00f2048c26989072a662344061819b02021044a71805908c20ccc0d48e5d1dd6123c1d781230566075a1d7c1010822365c02c8eeb03fa048c6cc823d1e0e0e5c476831123f90cce01b936e835305dcaa9823c80f3101c0bb823d00f20ccc0d49217209d))) (q (ReplayFast.packedGroup 6 0x4d263f682a3078e1a9c23d83e126924e6c29583c727af13d4a4c539b8e221d045e68b5919ba134c45d880910be222448b8d372ca61c440e782e105524e6c2de53498e2234a4adb8b6a96e7087cae347ed85460ed472086a72bc22dcc1da845f097e48dc38a86a723ee11fc1f0834b0e22110c3f6964b0ed24d24ab093e927ae1a0c671564b876a117c25f92370e2a1a9c8fb847307c2110c3b6955f2a3a592caae551d996a324ca98951cac9711fc1e3871108860b84b2580ef113a22d441b884b0a2e544429f8ce2ac970d2c0be81c30e2255ee40487ff06f91fb666e964b0fda34825b9c2a3076a39043888b729c8311742c38f3d1dd52dce694834b078e110c353847b08fe578469e84f7113a22d441b884b2af61452151c2a30e22110cb288b73169b3904388889d24ae592445d885f169a5906268852b2bb3165c2dc4e41979a33fc5ac84d100ea39025b9d65105465904b2b8711116a476444e88370d4e5764aac8b732885596635a82e10db12dce07d964716e557665bb80fb2bb1595e35387111a6e556445a8d332cab4764b2356539ea232aab28c2a31a522dacb27c711113a593692b964981f644ca9e4c8b51096473a151c2a323db161c7758f3d0d4e5782151c2a323da4f2422d84bf2c91592e38887892c95592691b84430e2222d48ec964b2ac2557cb24564b9a6e557cb1d53c985460d2c38a87410d4e16343ad84432c961da469b93c91a91592e221876d2ab2592638888b523b2212cb1d95111a8a591e2cb9506ac773484b1d8d32a3db0a8c38891ecac831c443538b37279e19ccb2085412ace34ca151c71108860a8c69e455d8e8200cc180855cac8b165c94256438cf247a2b20c66d0d0619cc31685ff19e158fe4278843249d58f61da845cac771654a8356399086213a151c4fd1176166c1515637996a2f546a0935785c2089c9ab51e98e3e47a445286e513f558d61139420ac670d6497e478181ea071c3c05631ab922f5ab17c359196d58b62ca8dd0ac57089cb0b5629826a496ab13c359253d5896918833f059e09c2b11c6fb067d588638593d6ac3f04d4b0ec3530681280617c80f5140205bab0dc0ef226558660e789b0ac2f1c44a10561586b247f2a6dd4db04e1584e37d8666ac231c44404560f844e58361ac9356ac1726fc95395f6ac1321ac6b5560784464d5aa67d0bb299e21b2b02c70f101105fe0bf82aca443488485d555d8e1e2f54aae8bdcac071c3c686955d1a0d58063878d412aba3532affc0f90a21536e30194daa7931c3c9e49560abfb0f44a4c55fb889a199a8fbc74123ed57b642588712bd957e602583ecabef1aec3af55f589ee5262af9c22123d1142e28591f0abe3073c3c055ef8eba47f2af6c9bf1876544462155eba976145aadfc89d24ae56faaf4c5970ebd579e17c8778a7f718d431783e727f55796a18830cabc753fcaa548b190be211c41d84f50b2e22c2af0c34b0b0a56cc228814d1dd615ec381870711420cfc31982cf08fe0f9c13881912992008c83255df8e0a2282aeec807259d576e2ab8734a9331c3ca4c55d38e1e574c45d4a6d81f229b2ae1c74106960534ae154c981065322aecc70f1aaa575e44e95d5906e510aae9c83b1b0d5746a5d8d86ab9f516c3b055cd8d76310aae5c5412b5d572611395c785f20c1a47ac3d10e1e22ec44e9229105a2184237827f11e93bae2c3834b1dd550b61e0942caa8f551c3a155c5a4a6227a7a8c347021d3cf679e8f511d260d2c0a694c8ab8715ec378875aa84350843a155c18fc60c2aadfc22706193cf6016802f1e7956f603a88bb105a11baaddc043012156d6436886f0fc620ecada830a8f030d643c055b985b60aaaadbc0fb1176487c184883b2b6b1b9c28a5005899217827fbc217060d3da67fb900502c63da2ad9c50702a615eaad8c4b308b156be38893ceab5b165c6e455ab877612ec22c5219a432233aad4c2f92b4f13f48f855a58be24884308522d8be248b2ad1c0fb27e54f9e3a093e6ab4312cc277559f839e071c57d559d8b364a7aacdc45f0966126aaccc1c90f7d4c7698e8b3eab2f02cc1b75595805e117aac9c34d021d5646385870d1899274603c89d090030d64400558f858a09daac6c02d005e09dc05a845eaadb02c4059956cab170b3cac4c1b706d906160c2837cab0f1fbc9ff5585805e00740855583995a328cabe90471949560626986870da555fe1f08e2a89c3138405b5577804a55daabec7130ece1d6aabdd3c101de04d40c95579828a0642abbc0af08bd4fa627b858d2a22213c3f7883710b64fa29b7c5f5112e4dbaabac711294155ce41d886caae312fc168956c9e673ccc36f86e10d4a45d42b64f33916a50244258f32aadf084c102862eaadb09dc018845eaaa330acaa88c32a79315049e49510aad715042a28ce8aacf0f847eb51d5a3aa22943ed8835248d558e06784ee8f031e048995561aaba3522aafc6890bfe54caaacc6892ab155768f99510aab721ecaabc8890da5554e26986d2aa6b1a24a9a5551a08e30b2aa2c5f1142954de6e986d50496190aa9ac44d0cc954ce38b8660aa631ad4661552f8d6a34caa93d2570619548e1ac8bfaa4cf0454933551d8b2a134c8e0551189ee2702458c50f0a4610242dc47c191621f02535c0fb01f229aaa29d45306f953ee8ec8dd0972f19fc5cb54f5803a) (q (ReplayFast.packedGroup 6 0x332466a964b19b94c4627b9310abc3180c300966ca4770d2cac386a70c5a18bc1ef923b2cd9554e6169553181d4e2e2c686a701124e2aadfc58d0d4e007404483e72b354c66359958087ab4c64117830106790a8e1ea82a2ab0f1c143019624aaef1aec654427186960cfc1a08555060209c2a86c58d0d4e1c543a087092c520c0c912845f092e019cb3380ab29b702b41b754a3821659daa12c2dd06ed4dbe69f84f71a55485e28a8d2a9c83390460d8533188d390672092170a96303a720cc130a8a30b21c3c34b070e05343298a310b1a1a9c2d680a9015e114426084c5131a4edc1ef83e107ce1be438187070a0e00cc91883f52ade19ac34a4a31814a39024c6c4b711db114424846538d4e578473f464d80ce01b404d80a929450e6603c88f2870f23b41cc83868aab01a400f967287330f9c1a583990aaa58940a4810a8aab0c0c085439987ce4d921c3c6a711da0f7c1f3834b0b1a59941cc855d131a4fa42aa8387067a1c14180822f0c5d1576ab7827087330d2c2c69665131a169447683e707c20f7c9f4861b0c52536c1cc8387031e06549b7814501065094243855d0df61c643268653067a131c51882708abb186c2ae8694a9b71554476455da9b659b401085090ab9536e01685092c514dbe02c83f52567599c19e455587c214e42aa4a318046085413680b68abb1c54b14855d244a016402d80ad0d8a19aa29cc5390a5614d40eb8aee8a7314e42978a309337165c3d9427184e259b229ccd2b0a72335a4c6c76d27d1240603480292c4923b635388ed0f36559c48085590e324acc02d898d1326269c4cd84390b2a1324adf4a318a5a33aa50cc09d2aed24062c686a7069623b4ab3879b2b365a3404485590e324accb14802100b62864085843909920c7c11786330e0a589409a81752a1a240447d852b2b0d28663888a4f143228c45238a4509ee0be4339936ea5671634353959b2d1a019c04496292cd923b647686a70f3523b647693e90eda1634353834b2b36019c044808329b655dcb369667005a0cf408e8387071a59a429592b2acd31a9c2c6959b00ce0224041957729b60d2cb3393e90eda0cf41c385558aaa3c52476c6a70f364fa43b685550b1a1a9c1a5959b00ce022404194db2aee59b4b33802d2d1e0cf408e9669070e0e344768b00aaef02bcabb84ef09215a3e3b68301067a0e1c78a54dba9b602b4136966cad1b0d2c38187070a1218cc0a488a08f3700c400e86010f355a2e4ca89932cd95a2626884d31819580e2c996030b72111442e88432d0d561e98985932b0d5a1e553968109fa493ab42c5f50d621a82b41cb83187a30046088c3b05c2134c3589156ad03164c61e567f897a16b2b3ec6b3248935362228d4c84e302b4138567b8a6a14f45505679869658940c781930036077c04956778696597c19f81b1031d59d63418c18ace70cfc1a0806b2ccd59c6034806b068159be04d80a503de4272b36c34b2cce00ccb35c1492c4959a629e85391599599e1808303006559960348067032549c63889270acc7134c8e95661916a212c989565f831e064c06381eeab37566c24c565d97ba51dc65e565b916a212c8ef56578d665412b29c71112163462b28c3b508b1592e22289c0ac531c543a083010c061c22b0ec445208d580e2c99587239d58062cb9456abbf1a2439d55d783be0e8aadfc6b50ce64912adec135067d56de359844523d650e434f825906a61b8c1a0813523bd3266aa58c98ab0718b4aef8634a8eb51d438f538181de4e02a9ad1d92bed51ce3338663277b130c9135253883611aa720c0b1037e496a151c2a3088647b47208bc7208e2f22720c2a3277a51cc91b834b0e22110c4e086b32aba328c3b493e91c82116c01880b5097e54d444f92531a3d51ce15193bd06961c4422189c11a461accac185ff28e6335434595671c8200c400e83b5045e18c2ab3c6a72acd51ce269868328e61c7aac1cd1f0ce62cda9f4c7150d4e47da9dec34b0e221d0422186b327d21a9c2c693bd021e1c6cac1955d85c25326aa5835929fd4fa63598d1b00da110c22d8cf9016a227c45a887923b2212c34f94390dc60d4cb1491dea77b34ac35987110d4e0be4ae28d272ace335c341871f114a22ac3ed887b0f060c1ca02827b0da94e6e10b95c6938322d4425889f10f216549fb89c1026a1b8c352929f20cb0964b0e4d4d89fa166ca2c856696df166c3af4b6b826a15b23e9c6a72ab10a8e3e982a320ca2dac5b787111a9a2c625b7c2a30fa641945b587112c6a2dba898c7df10d628525b7c71116de353607d95d696d71c445ee8b6b1a9a03ecadf50658e222f34b1a8d2e944b161c0c9818f1d2611449de42898e22227444f92570faa0c2c5128288969b01bc0c94a2580de44c23f6c0ef0386063a3e9c2a30fda1f4c5a68e4107824ff41518443144a58041e89602969b16341a58b4d029a3bacad984510af61c1c19f96250036008ca649065031e4d260779440969b110c15187ed0fa6557438896352c01289615184432aba110cb0082270cfa488a3e9c711179a34bc1138a250b0e3bac3e98f3c944b110c9e48d208fa716345128bcd0696053477584512b6615ec12c8707067e58941a9801b25fa532446394670fa60d948e68caa8fdb0a8c5ee962b1a990a8e3f682a3078e1c442219349169a2f745b595bd1a19) (ReplayFast.packedGroup 6 0x340c12c84fb0ac6385a64cc71109f22f7250dc80f110d285e17c95c706fa0c2410b81c301de18bc3aa818e850f286c3888287101222ec45a88c710a621c450b8ba705fd285e1a586b3193256dc50b4bdb99f256dc68d4a3d870e0d2c33686890d66202445d88b51112231c4298871147a0bfc2c895f719762f6c65ec2dd0da928f635986d505be2f04adb8bd0850f286c1518711070e2f746868cbd10121d0c44e88c70fae20dc1708a3d050e0bfc525c5911ba10a1e5ee8cbd05c234a41a595870e2234f427b8ce904b2479c143821700de18bc3188755078e292c0c94ce98e220d041a9965c947b19b4347942b099e33a250dc3870e220a8c50d8809118e28f43298ba78b22515a526d58313ba0f7c05580ad06de09c251ed5bf070e0a8c3888a1b06961a9c40488c72b0e4d14359863307be09c41a9876094372f745238cbd05c2277433686891012354444486b50da927762c686a70696560c1f083e70c9a48ea48bc2df05c62e9a3eec2dd2a010a8e1c38135029a0a8c3b493e90fba245c09a84fb13230be493880f915e113ee38888bb10a613ea48bc7111176214c48b42a3829a04d438882a31176214c3ee89170e221d0c3f188090fce264465782f906b2571c920824b23f9264638888bb10a6202446384f72782477c4c88c98922f346c67c84fd23bd1f7638888bb10a634a469e84fb89ee13ea151c14d070e4fa415189170d661f744ee4a17aa9632ba4eec6b30e2205341a586a71012231cadf80692a962774af087610c5e0d4c1ea47dd8e2222ec429889d106e202444481350fba13dc9e08443142d1c86359858d0696140417087210bfe2914af04a178b1a1a9c33686d50da6132424883c70a2a03e456082dd1519264634c8100922f16340a695bf026a01a43888d3d17ba291c65e84f72bc20b844048743117622243eb88530ada15a422195ef0e431a9c36c86d5099219b424b862f00de085c14542a38e222f246948ca505460b84359949b0e411f765e88caf05c21a2439782ed04c2452a390c58d0d4e1c822fec5fd110d1c8636c86d5099212441f0868719ad0e1e1c380130b324f6c3908c29186a311c268912b12091c8639080130b324f6c17f859113221f72453c0a30b591f7635e8c328e43166461693db27b916661c3801305fe16442cc87210e221f7440488c728ae14acb2947dd8d7a34da390c7110d7a35522ccc01305fe16441c38599069605342c395cb0e421c4426882f9122e1f72390ccff28ae2324453872115ad16662cc80130e2234a417f85910d79245e3f69270920b202442d814d0b0e0d2c3df85b9038616440c88eb91d2615f2405c36f24b51e8625e84588f2f0f2c91f42ff829a161c8f6857c844b164473f401380264f6c1128c3f27ba30aa112c013044a30d41c38c29188e4f6c27b8c530b2647d2112c38700264f6c11282ff120a307422293c885ff241461940ff85fe1e8407f46bd8d66376a2fed1d90ebd08969ee8c2c843731146108071917622d442991d910e256da01bc0f92981004e1c3803700261c4427c8bd680271c4445d882d00e213dc2fe86bd0026086c22291f50b6611ac286944084371c4444e925716e62f12009c0710bfa1af427b8711113a495c45d885302be0c946878a51149a2f7cae382f9044a086c00992708d7b14ac6aa45fd80e21c4445d88b510e24764429834b0d7a1e5c98896950bf91e5eadb8d0e8d7b57d445d885f1aaa3464ab08595289501c638888bb10a634ac69b8d01088a473a01bc03700e2572c35e47778e9e18d23b7c50119651af638884f9178d01c62cc8d1a806f0e1c01b859900e10f5e3b7880b07ad17ee2ff86308b3314bcad7450388ca1b62280d4950d7617d4a2e44fb8b3615a2038c4fb00e2140c22285008a071c4427c8bcc8a031c441a589c089f71c445de84f9913a495c5b940d78b2a515a038c711080e057c30583251436285c5e48d2919f2111445d889d105a214c92b82f906120c1c112821b00261b8c280850328121dbc13f880b07b211ba009d1f510ea477c0d285fb01ae004a01bc387006e390403884fb1852306c61a8c3f18a613dc22284f88a9713dc1e584cd09f206a422288352d024ffa27dc0371c824f6c9e740719c8230846098c47185a01c461b4037870e00da27cc3cb099a143c235813d905620e2038c3cb027900de1a5854b006e1c441a595cb11761d0c45a882d1076217c3f18871122e33946a48a3d147e2f5c684853f0796133417c94990a2e27dc2dc846b0dc613e427d80fd00e212a42cc8307043609fc3bb86a10d7a1e5a48bc711116a476445d8853262217f448b853f2d25245eb4a8cf48bfb1c4468c89c10b2a0be49ad86990ebd00de1a5854b02be00da09ed3f5035100de3888325117620b441d8853122e343c6758a51149a4dbc69f8d552d1e0be41e591f523e211142379217034a17f42fd803701e6004e09e87b10025245e38888b510e2476445d88532b5e1514ab58ccd2b6e33822a5c71124a6152c66a89171a45152e388854b1a6e592c68052538e2233e46958cd71a3634a422293cf11762cdc416841924a55a5e8f9947aad2b1114a885693879657d2b48cc1d1856554661984452aa15a3e687936f1a7e477c6aa568d831e064c0638092acef13dc8ef56698d661b4ab32c01b00620faab14d587114218ba2a5d3cf0a96))))) (q (q (q (ReplayFast.packedGroup 6 0xf1c138870f0a9630f45c18c111802134c35982e1294d152e27b854b0a7e143c419884b0b2a4c442df813513b9152e387827112fe27742ca81352d2d01c60388271184201c41388c1d00e209c460f870f00e2408c1388bfd0b2a589a038c2710696152c6228c2d186e1c3c038454b91620a1eaa8854b050e3062458cc2b18221c3c29f88b11175408e138834b0ed24fa48118c13184230b461b83cb0a5a31140d48839106621e48ec884b2b6d408e8118c0d183e307461385950a7e134cb2b5023a0464844aa8854b8a7e152a908d61d1831408e6158c111a0f0f2c266853f0b2e49e491f45998aae4832143c4450e1e2702138c34b0b3209c43b493e9050e05342c382ff1a0e5894b3c8d1580364d92683c587029a0d2c38383030afe12f422c801d19a3042cb4643d58796133429f927903510a1e1ea828719a21c4445a883f1a0e285c6904d078e223416404885b2c8133a64278837035133461438ccb8e222efe45a8905a3b258021eac59904e224141ea82868fdb134c66443d58ed24fa41ea8cff1a0e0be42ca84f70e220d2c8f8929f116a17b41a9884b262204d4b1187ec87ab1da49f483d50e2222d48ec86b3177e591c6824bbf8e2222d48ec85950ebd0f56388876927d21d0c3f188b5107e212c2ff871707aa2efc98881350fd924161c382710ed24fa414387110cda1a3c3448ccb05fe1644668890510122224908490589a22414a1582df179933463888cd1101222244639023120a134cafb8cce920b202444489050da614fc3e14cd199a2512468a4ccb8ed24fa434786890cda1c444048889118e332c674921189a259a2674c711113a20dc40488c7111258ec26886d30f8614fc1e595f50a2e03e457b4ccb99d2332c26996689997035c66550238d6656046644ce999a233a468a44fb829a161c1a584fa977f157456b4bb5808a064a50bcaed0abb13f42c9924e87ab2dcc5df42a39012222415183d5176235445e143d585c2474c36a84d30d62333a151c4d1268509c61c3834b04e20f542c3814d05fe561c2c88a310b7e27742808707060615fc25e8459003a0ed4151968c87ab09c41438a170aba0f545da4ff7879652625dac7111012231c4448bb50d66552c5d28c9709a20b7c36c4e41978e328c64ec6b32ab92ed6388879b9012231c06b455d942e0a1c2ae8711116a21c440488c706961e6c64e86bb0bea1d84350835304b20d0409a8bb499eb26d43164c9d99662936359954a8f3727042ca84452bee374464e455d84e20d2c35395bf149a01a40a28cf507c21e6c316855d0e0a5784a6d833c99eb56fc526806914320f7c0a481450d4e39043828cf50c5d390635395bf0aba0d2c19e836f015a4fec67ac2172c2d2866adf858d0d4e2864af0862c976b1c4445d88531012231c5da8cf505f258cc8118cb299eb347c6518c8b86b252525dac9c1262216542228dd11929285e1388287070e33d438888bb10a61d0c3f18809118e1ffc38b85ff06962ed464581350fda32d450b8bd48fdb1c4444e88370e861f8c1a584f70b2a39043a787550e6a14a428887ed1b913906b14862f05ee3fda1eac3870e2e537c2ff834b0d4e1634adf956713ba18bc316864d028a0f7cb3683d5040648443314cf58e223904404874311761ffc44488c70fc6214cb1d834b247633d409a8cb517aa561c50bc2e1142d33d62ca8cf49c831a9cadf8a4d026a01a490b8e40949b1a9c1a58a4ca4774c446838d45196a2f542689658a42f0f8431691f58ede5782720c8091176222446388532c764c446a28cb519c62f5433a8c9899172ed4988963319692ed6690962d19552eb6280870714bb59fc2bf4271870e09c45d686890d1e19b414387111012222435986d309a2134c6458c99176109c61c3868f06961a9c2c6864d04e2053432995871462544c52e93450c660f7cb33850094bb1634044938b24160642280d23114ba0cfa138c5012b7e0e1c9f487230b1a1a3c353864d0696561c9a2863307be09c45da87072cce5454a864bb58b1a0d2c72096248a030a1cadf83870b1a1a3c353864d175a1a24336834b026a14043828301045e18cc1ef96670edf165c2df45018e22140440488bb1112214c3b7931126322ed23b7c7110edd3546358958099330b848e986d509a61f0a3b7c8b510e222ec429880911124c443b786b3197914063888809111214045d186b305c61b52280c8b510e2202444485010d6632f46544bad870e1a243888bad05fe16446a84bad870e1a3c64c84e70d1219b4143871110122eb28f6c01b1c8300b4a514bad918e2eb41308cf50b220d64a8e4c99870e1c4464c86531aab16443448d519012231c67acdd12a621d7a64cc287070e1a249f4872f19321a9c347866d0e220d2cadf8cf5026a561c9a2863307be09c41a98809175b231c6a88bd52c5a2eb26a8c8c711121d84a9896630f85343601680310a1133d638888091176222442993111a8a338c674c6b52b01326613082ed19562f3469982e10d6a452a5edc3e50c61264607c95d089f31c4427c44fb8e0e141cb12801b29450a8e6e78630850f0d2c1c382870ed24fa464c8711101222ec45a88c710a621c435982a32b6e13eca0582fe89f71c4445a88711176214c40488c713222f6a151c34b070e0a8c143876927d2326435987111012231c67c94570ec216441a982ff0682) (ReplayFast.packedGroup 6 0xd2c016966a977f13f42cd93dc944b0be498f4a19822a14ec1fb9084942f01b499544fb8b0e05343898013069613ec3b4913526321ab4383925112020cfc918962506a60d941b18259004602dc2288e7f0b221acc64d48f59012231c3b191f106a623d235ec6bd00260d2c5df8a2514321c446618a171a81330e0098bbf144a332c50cc597143230e25dfc6bd287a50c45df870d0696227492b944b142f202446385950ec60d4c45a884b10821da49898cc3026a01ac92d82c50746070c50b852b1b91512eae48bd4977f1c345df5449918e5802a23c2f910e950f6a1885970e1a202442088c70ebe1accb438c3ca8631af4009834b029a4c64383833f24625894011836506a61c4c3b48587226a053438686ad24a2519c2288e7f283b164494f540b826a063a7fdc67d1ff54f7617c93dca7ff088c9ad51eda4a20bba50ccc4b154613f450c4a258d7a4c6437c87070a0e0d2c0a696250046006c19f836306ca0d4c91885870ed20bfc8f6810b03861ce451285291cfe16449fad43d0ec54f76a4f9456a6b71acc33e875f1c363fba8f6c34b067e58941c2802d05fd326e9b792a70ec91af627d801323da1af464d935b0b2e4f74b1387112c3a312a9eeccbf18454d6e2cb8c39197f1c44b134c9b997e326cb0e8cb0a68722d44258809118e4bf4989935b06a604d447ac2f7067d1e6e22288f48d7b47b427d879b0d7a1654386962699874c4cb0f92fc8d7b13ec8f6879b0e1a330c2cb86bc99871c3466186b32c5630f2661c809193f231caa5479b86961c342cb93430e1a1e6c64f88092cc24a7c42d88c7026a0d4c2dc95070ebe0cfc1a0853319861abc37d870507ea523c64947bf89a21efa9e4c595276f1c3c6ed479b8e1a1e6a9b2c2e30cfa1b528f6d36509f647b409a93b70026165c9898853119a22ec3af87110d66312a9dbc0130b2e350461c86b30e22376a9b2d1ed026a13ec9db93648d7b1af45ea53b78e1a20244639632a6cb1c342cb966126871e24a2b8cb4a4eb374493a95c6a3db004c9a191ed0b1a4d94b3793b701de0bdc9385343869647b4b3783030b1a4f243869342a7930d4c92d80a1016207bc17f53b78696063cb2f80b10362496a8f6c58d23d94dbe2f886a0a6cb30145c385970fb94d0e3c492fca4a7088c9294f3d8e825244b1244fb89f605341a593190e0e48c479e8a310a013cf62c3814d1e7a15f298cc587029a0d2c9fe857f146259fa27dc4fb029a0d2c9db93fd08a228c42d6527989020642929d5c728623fba91dc22723a754847f7489391261b721bbc2e123a62ff41bb52178fb61e92908c5f50d6247d611f8642a3db0d2c8f696248b4f58e429244e1897a169a26cc4d909c145d68ba869e91ff089c47f51cf99d251ea235c44508d543c65dd96351831338e6718af717aa03e411390f0a387088c17c9128a2af0f449eb4e1f89fa387a811c115025d387e2c9963f26253556410840499a31c34ad24c9987a206a4645d5730c2d2eb61e894ce93bb006c0168cd0930f03e4a5d48db899e11aa1c3d41d10a10bfe0c7939d03210a8e16a800484e313d446d40138546004c0a68271070e261c61982ff175a16444ee86b30cda1a243479553186254d444349938a6614dc56542a380260534138870f05460e1c6228993175a4fa44ee87690d12300c6458c428ca714b42988acc85471c3c009814d04e20a8c1c3899f19324fa432989dd0ed2355264fc4d1193d0a8e009814d04e20e1c64c93e90ca61da42c885bf13ba19b439786890e5a1a3c13082a30a7e1acc8c44c9980262eb61a5814d0b0e0bfc5188bad05fe0e1c2c387410696043c3b4814d146216b405480b5014612f492d8fe50afe0e1437c87370e721a3c2ab4bfd8f06200a51ec0e7023925fea6b85b8911b134c7a3421bac72473a038c1230b75004e1388013188a01c44bf801304e230f41388c271866134455385432c05004e1388013186e01c44bf801304e230ac60f86b309a22a7c2cb85432a09004e0388271111a086cadf80130d4e0f84347862d0c061804b45421b911a09c41a58c2d0e1e086a50cd4572606493a446c071111a25fe1f095bf0d4e004c1a5868f2b0618b403491f4916357743a1488d84e25a44387879a8e4312f422d407180e2004a2a5c2df0da91336259845a87ab1a14a3a4287909604d4b3b407184e201c43368689050e1da49f484e72d220f546108c45186e304c22295cd099e57b444386d287ab1334b408c2718320f5461e44cd84c2152c60f8c11170630ec26686b305be08fc8ab8d692241152e3598595288e5874606428780e21a243368271050e4fa4396854b188a300c6168b852b9a1c3c2fec2e11119152e17682610a962ffc5c08c33181e1acc26982e11c3e50aa2a5c2ed04c2152c6088c01187a2e0c29f86b305c245722a5c2ed04c216542a58b8b18323024627853f05c21ad48ae454b84c21acc151853f2386480c26991be85471c3c5be8bfb29363262143c0710d1219b4138834b050e3114616870f14790a1e27382ed04c25a0c1438bfd183a309c38782a280e309c481180710b1a56fc353864d14320f7c2a58c45180630b45c28993186e1c3c4ee9667116a20243a18135109621c444487d72782110c390454ba04609c42a58b811866303c6158bff09a61acc17085950bfa1b622a5d02300e21a9c2c6864d1432)) (q (ReplayFast.packedGroup 6 0x28d600981e30b1634dc5128d2309fa166c9e44a2586060d2c23ec14d05fd0c963b5870d186a314c2f884f50ef2226c432884721ce306c26f8e5515520c762c8924c81330bdc67185a7013202fc2f88be71a92331c2cd87dc817f1c34ad38a2481330c0c37987070026162c1a5815f0e820c940a693fd0afe168c03684530236202c0569667063a0bfc01a80890ba2172c2e78fbb08fa460483990b922de02fc04c946a8b4f2f3c69b8cad146a17c42d34ce38e1a302c61a8c530be21acc27a9470944b13d45124a35979e34dc1448d2293bb1c3461f8c5310eb13f48e7481f903e21d247acbff146a2e0240fc0130ece0d2c2c58303103e23d40f193431cfe04d419b814d28be0e8c1d082db04623dcc4ee8ce309ee4cc41e781a9107220cc3c1884b0ad2164472a84c90cf61b724eecaa713ba30f27b9cbcd18662bb433e8227022a4154399905691eb207c00986fb279e23d45c14cc3996a0d64b1b4b8399562f3461982e12c1d23d627a8b82903f004c2c5830305ee207c0f193431cfe04d40a688f51986088c2f8908499873dcca3d48f5998623d45e3859b27fd330e5c08cc31855207e00982f7289650f48f8881ea79f1d9c2a9946e903f4f3c40f947aa91f28d45fd547b8be21c3460884f51bde439aa25c5f105ee1c34a258e4128f6523c27e8ba3288e1acc464954aa91f1c342f88e41051251ee5ff86b309fa51c6a4f954aa8bb1ac4a7142898be213f4144544b802650f63b3834b0b161d04abe86fb0e0e05349fe857f0902064498cc5cb28dd43c64339556a00b19ec1e9c6b307a52e0e3869499079e43c251ac2e106b254041bb8591200927762cd8a3491ff004c2c5834b13ba5892112cb8310ea0d2c112943d263223faa1ec34b029a5894009858b13b90896386834b044a035c6914225844a34daa18c22117014f761a5814514614f262f8870d27ba30d28dcceb917ad33365cb875e946b13d408a8ccd0a4a04d4420818f106a28d2418c3592432552a40fc6b30ece162ca498e7f036616bc26084c5097a127426f8553080e11842d893c9237246fc8d780c50762135c224881f10614f263b3858b0aa6524c73f81b303c216bc05a84c505e24572953c717254d4cc69988ad2a687004c0f1834b0b160bfa998c59b19994cae27e8ccc97072e0c1a593198e1a035a989c1c32af54a9e3b3855324eb1a3439a4f738d662f562cd84fd28e21d7a5c1cbd512022e0a73fc7670aa653325c1cb8315ee3484ae98c3c970717c4386834b1d722f1c35984f51706511c43e88c92b9e4dba480c34b029a0cfc1b1836512012f5664d870d1cfe3dcc5ea915786b251da7b9cc9b1cfe1c3440488c7149939fe65a8eb9174924061a5890100260534b129255004602dc22885a11cfd326e64d80130b160d2c0a6850103b60bfa144c70d05112f761e78cd2977f0f3c3408f72944b1c34512963091ff455c68448758696004c2c587410d5a55f228fc4e309b602da06bc59b0a3d004e47f80d7002621d427d8d4f0a5e349247fc0d7002621d427d8d4f2b5e310247ac70d11fd147e27e88bb2b3a214c1a995bd0ad1035e5df88f50a3e2f74113964301ad4946113889d24ae2184995451f977e147c06b4bbf91ea311447a8b8501fe23d427d8c46974f04546e88b97a60614924e0c6e70ad103fe2f880fe91eb035c29a931f01ad21d606b86998a6a531228fc5f1172d142ea9094788513089c5df40ff8cfe57ca06bc4fb00260d2c06b8d4f1a62356c38780ff0e0e0bdc40488c70512350c27b89c126624f22144cd5b174e4ff207fc0d709f6004c6a78d310e1e356c1a58809118e03fc6a189c127921a649a140ff8696053419f835325f9035e27d80d717be58ac62340d789f6147c38680ff171a2f9c2f882890e0e4c645eb84f7288e035a144c4fb06960a245eb84f70b2a142c09a9311288e213a285c33f06a60be4a4f876285130d2c0a6931909e6165c47a40ff8a3e03fc17b87070e1a23fc27d870d18a617c498c8c3f09ee21d406bc8c901ad03fe28f84fb0e1a0d2c14480ff1a92165440488b5118e212c9888135067e0d4c3b140ff8be21c3407f82270e86227c3f1886b05f2142c18540ff89f60d2c0af8c3f24a204d407f52518b2a17c4918922984b22692144c70d0696053419f8353044a314c1138288844b0d2c0a6923104b20cfc1a9870d101248a44638443044a1d8a8f8c70d09ee473e2f891f09d731acc33e83d28513161c0a682f906960a2494f82590b223ae24d2c6b328ae4a9c350451f89f6147c61a45a7844e1c34ae482f924ea1f643bc859109e64ff228fd62b179d0f4e3868809116a569444488710daa09ec9b743c983f2045e158851e81ff1c3461f89a9134a314c89584f50b264c4c2f89251239e169c42783c907a6045c41b887501fe510a9e7c4f50be204063868100a65751e4286830ca63f1c349e751f38e1a47ca928c1150b26169a666c1150b4d1af61e886bc8b4f169c2b446bd879e333227dc4fb0d7a004c69284fb0d7a004c9288bd8a27f44fc44352518e1e227492b8b73188144c61ac86b32bc513ee35e84fb188a58ac5ee4dc9a98e14526a0c67d05c617747f74bbf85f254aa27dc4fb0be21c3435e8d411b922efc5c25085a2620c1a6e4c6bd09f63504661c221198535062f88c3705f21c348f884f51a35330e2cd935a9937) (q (ReplayFast.packedGroup 6 0x6ac2ce8219018a045aa90c6b1148d05de0bb8a2b0a56293aa49c58929252e0e0468b829cff162473f4bdd8b0e2f7272ac76b1ca940ae355902a9203161c48054c78d52531a957c7112b2112563a092ae892712543aa8492a8a7514c980551d85d20b9c05b49879b0e0bec4c346058c0a489aa8ad23d1f75544e07d930087d701241f5437b85c20deaa5cc0f52971544615782ad05ce09daa86c5950ec54f5604093d4aa13019c0368498aa0301a4036857ea5033cc49408f4e81db1be437d80ec8aab0d2c05280a706de1552001c0bd0005538e40389b0a9bf048c74352bfa57e003a32ec65d0e11536e1a781e3275951c627b8514a20f43dca389106a99f4fbc0d881b70321533622e800ea98f180c115862ea98355bc13b54bb835a0daaa5ac1950322529e06e8dcea94702cc22d800ea93f00cc0a49672a92b165c4624ce999d25442a48c54f19f10a1612d8284a91f3ab4a848e6a9b87370c6bd547985f651e28b8c75d21d544be034806b246143763a981949f4344bc7d090dca2bf457c8b8875d22e54f6e03693daa8f706fc19f547986ae0cb2a38c75d220951be6bd8dc3001d51ae9c9857c9203052c4805451858a09ca969c75b25a60642a25c5ad0af93ece8a08fb3050243aaa1ec20504e94ffe0db836aa77700b49dd52e59f1a06440ca8069255e03749728049001e4f6e1da8032a7b3117430083b50c654f269e48e76a79f08fc69353c99d2a4dce0918eb6a6af0b3c13b51f3a3e62e32957c031005a1cfc1b592af01664d0e6af800e91ff1c1c38288fea6631c449ed41438286063c0d780eca63f0d5c1bc5281881a3cea912c587244949e68b191870eba4622912c507029648943d0857ea44b161c518857b08b2052c9124147828e15ea8e7c359239d494610f92728ad315a47614253843e094a926c21f252948ce656835718e548a6050809f06d947ce5fc825b18a547c602292328ad315a477e42e585820b928e7c35d18c542162cb9084a39b0d5c3b18df7065d15a61258eda82eb15a40ba51c989fa166c94051b9811a3fc28b7c71127b1439e2cd8a9ea137133c8e450858b36346a802c5970b362bc24c9c52b13253eee024810a9ee70d7462b4e418fd22322671c58b2af9037e06f80e10e11330e18c873699371a2438b866691eb23d477e4b838b1a17a2518c5870af1289611f924093bb0b8ca8049a581020642480c5070af519a6334888891eb093c76d4875837e0dba405c2e318151d361b1937282eb05d465645698a5e15a22e6c50508b102fe04c80bf0026162c294876b03c617949ee85eb09b6138c1a585af029a21d40c886f30112122c84d45a7898210fa144c52f051115a629e8abc8903439c7dd41758a622b1a05fc0bf02ea0262192ca9d0aa2303a0bac1750a5e14f454441758a5e05d42f882898a7a2bb20bac53d153a089ca2840bf813205d4294801306961d0405f82890e9e1d3419285cd19361c1c9fe4289817e004c2c5834b0e820a2464d87070de62f7406bc4770eb502fe48085f10696035c2d382f9017d035e3868c3f13ba0bdc06b43258026162c1a5814d064a140438393fd0ba22892192c013069628c40ed85e2851314a4009858b069617842c893dd051216bc7b980a9016a13f440581350ad10a26009858b06961d040a685010e0e0bdc3798bdd19c61d6c240819301de49c20bac17501320a245e6870d064a14b45dd4831879e4882144c5f10e1a0a244189085170256a45e348318be2004c3b3858b06964f3c73f94930df6076c2c885af016a0dbc914833c8513004c3b3852919361bec39a93cf0cda42148b7417581321c340ba828921ce0c9600987670696162c38993cf29261bec2c88325193604d44189697198520c606b8c3c851305d400987670a52162c144883105ee1bec39a866d247614b4a47483182ea0a241a58c9b0e1a494406b852d18210a2600987670696162c9e78e7f29261bec0ed8591193616bc05a836f067a09642f889a482eb004c3b385290b162e0c0ba82f70df61cd4336923b11e905d60ba8b83193639041449005181d05d65c180130ece0d2c2c5871309be4f3c73f94930df61c5c0e181db064a326c0ba85af016a12f41b78493067a0f1c12c8831044e51e4432886f10e21f5c9b791cd2aed20c65ff86b3106145be9298b80a1cf14c42968ad2a17305142d750858a6214b45424fbb95da14ec66e4f739a4614c457c4d19aa760c1a663c4fd088a166c3cd96390acd2f760a6857e9203331c1ac8900946b028404f836e942f2f941138c5092032f9c6299357198d0c96009858b06961d042808a3103b60c9247fc3c52ccd226e25f8a168ad347cc2b4479b8b361e6a43ac14d120223fa40fc59120cd026698f80988f3713f4926432591360642112c3d117b90266112881f0de60bdc38680130b160d2c3a080990d5a1d6c3b58a3510ea1e6c19284f72bea0f448e78d188f3730a46298b8d0f3630fa51ac0130ed61c1c2c5834b029a4ff42bf85a30b42174403684590322202c00e80a1012521d63868d3710ea348a44dc58b0eb6122c8334325996e2f5cb17935681331bcc17b87070026162c1a587410132078c3b5875b064a28d47b9889b2ba62c2a44dc0130ed6078c386858b069617c48dc84fd0ef2226c41988530a2203bc0be818f091604d4a5a8e549ee70d2c0a692790afd) (ReplayFast.packedGroup 6 0x104a06cc06700d601f6725807d1c8e09ec726407d84fa09fc7604073922201b4033805d00d601a43368b1713ce234c53289ef14be24d4a5b89cf1d460d547508ef31ca23c8477f8e8b04ba096c12f80bd094e0ec40d080d900fa1e643b984450f6201cc09f4935814e01ac0348341126a1d5c7ab4a5f922227bc053806b005201a43368a61048635d452f89cf068a0d044d587050eae18bc6c2c2172841297e75183550c7a3b724f3c911162e19b452f8d850d92279a6c2c0a7005217fc38b95fa9aeb361431e8d7494bf244477a8a5f0d93029c05486c90052090c8098f4094bf029c05486c914be1acc1ac8f289deb02a405386c52abd3a8e03580691dea588c75150138c7a3b5a7abc81125952c5e033806b2c5613a4354834d0555250604d801f014a02a405389410d8a19924c2c349055525c637d8970926b19940358069068a2c5cb0948f9802e009c08280a50236019c034893511f2261408a8f56928b019c034818b00da404c818860d128a3d8a5bfc0671ebe01b4033849300d62dfa80ac5830afd2dfe80a90251eca2dfc8194911aa06587c0528027002e00a476b863d1222046c11a8115049a3a0a771c35d253d3b5e05380a90d8e029c014824300da3b8c0358ed71dda18e452f4ed79dae1a7477655039dde19b438b80a9014e256ca81562d815202942d6562b80d601a4b13562980d601a41a48340ac4f0d1c1a04eef8cfa296a725ce4b1d7e0a047775623864e3c7ab0fc0a70052113477080172c3d3d067a0863b1dc1587e12682351d91583e05480a70d893cde0358ef500da3cdc7a0869d14ca557c52f53fb8d4e4feab01c031005e0c12a73c6a70c5947a615682af29ce4cea33fc67f23d1272e24d8497078e110c4e541538692054c13592b282a700cc0a99672abe711442d08578abdf0ab4af6c0c9012154ae33d952aabc330d41e88c2893f727ec3728612abbb31341108b8caba331041108b8497b3088c10f8bd8947711c451d8616ab9f1b941834d7d8e260c7c6be557788f2032cabb55cd83c61792ae5cdef0c1d57265548227160d56f65ad80f916610cc617d825b06614a760d6929c84a71f2412948958d6222544df45bf85b616faadbc2211fdd56be1358342ab530b4c00251e9844647a2a3dc6a90c5d293e0dc947a883b107452781a8a8bb19d4a2e525da4ba3b4a826c1a103320694826510f8e961d1c153946e85630af415c82b1221d3a3e02880551d1d569e3aa87570321569601880290046006c1a592b2972f2e5c3b1559189ea4bf42cb852b172d055e2c1858b02ad561e3aa8759055553f6021942697372e6c1118b78a4bf4d0c1da800ea12f295427a925ea05f13149734f798e1e1c4454e416782ce425c7bc50038d4e18d27ffc66f0d6a49120b3c1671ef13fe60b381611ee9317e1ae8c5e96ff09fc2338b7e85a30b4413b4ff5a05e21e434f94390dbe1e227f9c4b508053fb6a7e89b09ec33fb47b04f599f163d627b3cf671fea058c8014fed9ffe058c7f94f8b9fda058c7fc4f799f1605847bc509782ca425a4b4c68512d1560e10f8221189925a633e86771ab125164a2896904fe3d6a4a0c941016d560676781271d054ec610493b0aaf70d3c0c8426f842209baabbc4b309d555be7c88d6e857f0afc3c943fd884a0ff2ab5c09f016613aaab0c4b32ca1556e0dc8154aaaf06f408f54dfa9be39a2aa9c06300c23dda5b4c6a90c592d065b48a7903a22d0247fc8ff06794e3e3b385ea859b17fc344862e8417082c166844c81cf398412380e7271d554638b953b848e02c408f54ff89760eec20254f7a7860b8ca7f4bc3896212942dc4bc185aa091a5d8c0f929ed2dfe5bf868517892dfe5d88bc1177a2dfc4cd8a8697632ec43368bc322512ec63438bb097871c5c33b8bc2aa6f1c0c2bd857f07861e82a9ac7a9107954c635990f11fdd54ae26783cd12971b4c4a5860e912b118c3694641912a1902a90c8771195545e1a6839ea8eb4f0c70d8dd2a8671c2c59b45bf8be221ac43c85bf0c214fe6aad869ea613012c9ed526188f250ca92dc85b118e4fe42dc51298ece154c39a40e380ae59cc0718032a1bf18fc31d917a9bd349843b1444986960cfc379834100d647dc355925a864309a40094187830e0c8203ec3b1094e015403281a1088e4c5c05c8de925521124984813700f9421e35582ec9cc34a241224c9b880a00c41224381871a0e043ad4a4f906a205a523d301213e510a515c2232251269e93092fc89ff0534383833e82ef1a3c11a82f30ad1013e0bb8699009d035606a84ff0a491dbe0a6834b067d156617d832c8a4713d42914177809e05dc3b789a682ef29140bb8a2b00ae008400a891b0216156408a80f91fcd29163b7804e9487048c75d477985f61de24fccedb0c7e3c3a098c0c3026122ae35a90868b7f4dbc10b8259054d013e02780af015a1b1207fc5ff00b6016464d404f80f227e40278a4f01fe291433b85bf00f227e407f8a450d6a016c02b88ab14861a3c8488521236922ae03c89f901fe2914a8b8e6103f908662f788c71192232c43388690f0654da07fc05b00b21a34332404f8d0a013c5229007115621dca909517148a190c2fa8a46809f01e44fc805b00b2013c332868b1486291c342871f114647644558783114a21ec43385f10d6650e4a2b80ff1fde51d435086d321be)))) (q (q (ReplayFast.packedGroup 6 0x1314840c5af029a0dc2721c1912af6390a483c5870b16241a801c0f501f22cea374c5ef0dd1346617d8d18938319445e0432d87c2400a0adc8c70fe21fbc4e0832c82ab05540ad81b90af1112e255844a9e5b3cbc2328f2ca0770124ac283eca06701bc13e8fa09d8f00e401d8ec6a04b20849135013803648d2805c02d006259949fd83eca00330341e88c0e926b24d480080f701f62a92800caeb01ea30c27f6c0c701293faea2b8e1b9c3642ea7c3c76b22693d9e254946c9ecb02cca454f63832201040c74f61808e010c0c94f5f8d4252c41954f5d8c5a1804acd4f5b808202427abc0f5025a485c899480d9042100235fc80d0d7d1df62678892828f168c0a343f987f212bc3be4233805a00641194d6b8cfa1ad42ee8d6a9ddb4fb43184ee989a21b4a768c71123f924467aa89111dd923e67ab88f91d4e3b442da8ecc91f323e41268ee90b6a3b927abcf491d7616d47a94f4187a2183a5edc5ff0d162f6a79bc1c701ea514a794d54906792ff6170837b17fa1b52790c0f727e13bd607b80f916513bce7798b5101ea30aa779c0f701f22c9a23cc4b308f2116a777c06d097a520276cc74f0eae0e7a76bc5971a7514d629a8b010a562bba760cf151d12049473545358a6a14bc573454195ae2b6c2a08ae28c8f0fdc3234ebd8ed60d3ca014eab92fa3cea754c6ab09d515ae22294590ad5252e33785ef12953a8e3398c4e9d43543c7564e9d85f252e274dc2831c1e0c1a728c6a90c6539361118bf29c970d440a492310526062a6bac3150a361d8a62fc3c708862e0a62ec3592849143e27a83d10a1d2e3e0ec8179023e03b25bfc1bf0b592c5e3558012961b1aac8dc4793894606ac3c94a6785ae520a532c109291d11fe23f963c94bf0d3c1d14a538ea24372520c479284e0074ad8444b875a112a360c4930d5648dc2c2849a8d7f1b0435f4a2f81920a3ca3e4a1188fe525a4f3c4eb13ce13bc355910c93df082c6b182ac932b0b144ca479d819e12e43ce49e789d6162427749cf81a2273a32ec45f08b216142bd46598cb219724ecc42d26b1273e16592ea9373084413b49af8cae090a3cec4370f39265614682ee85cb12ac17242b5833a0ad43c9498b88e655824c2c7f30ab125f679884091e8d153e2a4854f1a49059e0b38f5c92ef0d641ae8c5c92e30d6462f496f86b20d745c74965995a2d0c07d8c0a92bf257c4b28b1101f22c324b2c0f501ee2e024afca8914ce03ec53f41478b0e051a4adcf5f206525664ac903b08ce3d924acc46908c63d8a1fcc3ab07f1254600d8090928f012c1f74945898610124a0cf191db60934761493594f22d5c07c8b2c92533974726824f1c9123d647a8f18924753bc75d4911849a3b52485cea711f30934754410d8b56043405b48eb9cd223ac73d40e981d20552475c24f1ccd238e92e88eb11c623ac76048f18a5a29c2475d25d04a2093476c48e3849e3af20c2c1d1030a16ea326c34f021113ee1ab91fc86871094316432989a2170215dc0fb24e104fe27b80f70a21036615d8f66803f1a1400f40739fda374200fc01f0c9a01cc0368069145e0364194813f148216142be413f803e28bc1a1801f00e602a40159227027e3bba1a1c01f0c9a294c38784c90a56164c462432994ca02a401584051422294c054809b00da00ac03484ed09a20ca452085810afa489c27987550a5652641e383d11fae296a194c06d088a164c8db40d980e602a401580d908090bc622291750acd04fe036806707c2124a06cc01f145e1934039813f0b22294c38780d92ace2844295890a827f007c777410d8152029403680692895007e03980a90056007c20240d9815200ac913401f815200ac039922700e602a400f806d00ce00ac013801700d600a4034866d01b21da446f825f116604ac918967308564ed40858705070a0e0c249818b11f204fc471822f0c62244206cc0d90c9a0bc4052809b03de005c013810b00ce01a40c588e3021a0d0c17d89951252073c7ad83291fd50d0e4bb89b92ba623aa178c97d11e227644c389ae821b029404d81ef00ce01a400b80270216062c4719271132a262ca21870f283d036638b864d015200ac035806901b2583c08683430e0a256ca5e410d814a026c0368067004e005c034895112b2259427d896f03da0434491895f039e03ec7ad90010d3a3da206cc0730cda01a400b8279014e029400f809b00560bc406c836f2ce5036613c80a90056005c01487570ea622cc9da8fd7046e036248fc27f04fa402a488cb7f1289193603980a90056193491392a70809234e386922c8d931aac8fd464d8c9a0294013866d02361b244698a4112220d4cb15835d139d24464d587112b39234e05480a70052160ca8086c50df21c0c22686628d93299405480a7014a27bc362836f0d660d648408115123d193603980a900561012274c6fb0e0a1982253c2170549097e1a6834709d104fe033801700d600a4152813f04690976353864d07c25422083c1651f0d01ce336894100e65274039806b00d219b412e81072c520d0c1c186c90df61b5c530425da95a01ca0d0ce9b1ec104fe033806b0d522612039c13f00e6244405480a7014a019c03580690cda0dbc20993470d921bec79b8a611dae1b5c1c2909d049e251c7268e9d02c63aaa09fc073014e00a4336844d014e0294035806912e2) (q (ReplayFast.packedGroup 6 0x2fe30580be8007068c00146ef8dde203226ac76b09a9314e9608dc2989f160caf94c4b80ce3582622c4b324c130f625f8e0a8aab00ac2aa4c338ece524a613c05f2aa506d60da92a098331bd437e82610cce130c39f923725ce003a604d28b01ba1d2c7c887491f1a01a40179343209e0654164933897fb1c3ca684bf78696527a5cbc34d2a212e2e38b94bc965f00649124aa78e964b924d1c711288d0b9602982e4934304949b94555802e15524c6c585131901fe03f9484933f165c670499d846208d410295868e171c2c3888c3e92fb06dca3348c1918225f4207840b1e5d23067558f2b082a3ce2406c6f70e0a1bf440648198b121a9c26f83e1092117e61698246894f165c460435586aa144a1bdc13f00250616171818480e7165c039413f8d5647da04cc0991032302204cc099188a17e404c8c450b2e04fc62984a7184e0decb10413f813231142cb813f184e13442dc885d1086267c553413f954e267461e84fd13421e6c2c68841165e30cc41a813e933b16144ce89a1822a1da43898099188a165c5cb924f06ba210c5fb885d226a4a1458b8b2e933f493c4cec4f5186517e629b8aa687af17bc2fc83d692ab1ad4a5948af8b2e3b8a449c11506e120664ee80990b2e311240bc7172abe537463b92ca900f1f5414540d38102034a1bec6cf06f91dfe2209335087d13c634688de894f026462284d10d0a13c21d2c1b307490dc61ae82fd134d01ce0e78072863b17fca6e93370cc10aa60e885430b7502661548b2f01321644553903918650aa63bf900f18a61d9c04c8591100e313c9538c190d0e0c7426484b7102e302440c82db05be0aa45c581bf094e0dc405082cf137a13aa253c0990b22403c62987670efe201c62792a718321a1c18e84c90e2e172439a8689102e302440c82a906a61d8c463886705be2e2c16d834f189612dc2c58713133e268c7c3874d0d5602046138191079a4ba425386169033403c6298807189e4a9c60c871701321644343831d09921d9c2e487350d12205c6048c4b096e1dfc2c587130dba222c44387c723b2095c3b1822106a60d745c58a5f17ee4f9c0688ea8902f3744171942911950c768078c530efe162c9c7831d10825814619431d986613d45538529063a0262403c77f0b16403c62980990b22541c4648843100e13249c785290aa630cc4aa8c18900f02642c886b50cee49123bfd00f18a6078c604877f0e2e0d64a7b8c4e8eff078c8078c530ece4c6404c42198d6a0864a83451385fa49b2265d58508bd108e3b5858b069e368475e43778b16498a078c0ef2815026604c8767201e314a04cc0f1013250cc62940f18a2602662658529154e03c42a98c33183213d421180991fee309a04ccc0909ea1c4c2f98377165e0d5c5fb91f727d21aac04c8c4a86ef30643bf86ab0d4e0dda3bfc4f50be62cbc2c4880718321c4cabe91fb0efe0dde5c58c4b0cf60dda403c70f0e821cfc5fb8c3d06ae56723bfc6a709ea17cc597834b06a22fdc5c5835705c2201c35a877f189e00b400c822f0599201e3b092430db11dfe353899f13461abc35a8c4f0e2e55642ff8689059a0f7c1f38663040600ca2f9c70f1e41108e2658553183230cc29480f10be61a1c44488350f2e309c4458819084610841e383cf07ee312c3e98c4e8be7132c2a98c190d0e30cc29480f10be61b7440b88350f2e309c2c482df17161aac3bf95928be71b4c35786b5189e108c21083cf07e6557c62544cb954e132c60484d5165e30cc08480f70a6239da2cfc1150a623f9a289c68518a513562c595cc89970dcc265866d0d0a314c18c873c8997135407884ca89ab2a9c0e181c70bca162c59744cb85c6224a1bdd6751d4619e4ab38c4a85530b6c16f83a3069a2e2a078c0f1186508a635593e681e32a9c264870f01e217842c58b2f01ee507ca5f421d8bde47d2078caa7295a309c294870f09ea03c47908b2e81e313d426485890bce070c294899d1342078c604880718a61c4c2a98c19099613544578b8b05521a9c62583cf0cf602fc5fb835706f62ff43ff87fd0d72219c41a91d90c2e183c2898763045208742f980f10b3e1dca154c4c90b12179c0f18c0905c21c4c0e1870f23ee2fdc1ab82a8915f1aac8fd877f8e7e1dfc6ca4807a3ae22944578835100e4c7c9678bf717161aac71595c3078e522aa56c529099e30642a994c518a5527638a9518a91706a461e451781f6145a89ccc17245a2fea13ed1391f7a09f48a554838d661ad46ae54818b0a1a9c22983df093151f625c84eea8db17d435d8642a3cb01d48f2828a9ad70b7c6b5513f8c0e09da878c6b321e242ea4c9d13f0da5252e35a894a8ca7264c3298cd70a762b9a96fc06325bd514e06681eea84b580c41054038d6a4f0ca908642a46b08fc08a83169eaf04547ab4bb98416091c169833c976f48d4a0187df10ee21ac5be8bbb2a8a2edca128bb9289719dc9085425859a17ec3539514a46b2df43369425242e48d2a12c66d28061f7c43b8bb924222eeaa01d61b16f94fc6af28a14a5d703d4a20527d8e1e4fc292ed27d062548d6344868d176d48b61ac94f6a42f088c30851fd85fa225a8dcc88b236f21a48fa46118e22227c3a1886b0fc6573c308517581f22f2a1fcc05507f141463599050a1bb14ac2874e4386ae4bf2483c2d7037e241c72181bf05ae) (ReplayFast.packedGroup 6 0xd2ca08409d9e8255cc2874079a3723ba202dc0b9089d016600a8eeb27fa09ac9674057a9760652027c0cd265d008e068826680433cb47294015809e05dc02c8057002a0e6495394f30042008c012c51d1d09008e0bb8015009e0e6495394f3004a0164773402180b601647704015813a01e40bb80150a620bac34689f2802b0054056802102160094027802300ae4f2480381e3126e243204ec025015a05dc3b487350e2e0bac012802300b2008400a85310216401c471402580f205dc0108015115623cc4f99361021603e408a95548047013c011801502ee08bc11a80ff00f202ac7c6805913ca46c449b802513fe243c455868f200e23aa012c1771f1a008c00a8235045e279449b91b10156016c02c802511561a3c81b901d0c7a4112012c0151f1a008c0568177046a08bc4f2809d0ed222942c48091236224dc71f80af004a160c22b80790156085c02c9361125e27cc4f882f9047e145c233901a8157013c05681770a521da43898f8d0156027402c8021002a008c03c822f046a22941a680ff13ca16240ab8105126e024471f909111ae41f447994f312f23e2a848c17701fe4364298951aa11f17d4a2e507d82ee005401182350d1e0e62803c0ad00ae3b041ca93c89bd713d493e4ddd863e27aa522d177222618fc8c449eb8ed60d3c6ee49e19d5a3c5c2da8f12923708fc33b823c914b005401188a5045d05de0bb804e921b016447dce651cce092c73448a5815a0d347c6801500464ebca944177863e05da2fbc0f71fb905de02b8177022a3a220bbc177123614a4a62417782ee401c45191d900b6016402b85f720e6444c8bb83110a421d8a0bbc91b015a005402b8ec1004205dc75045f78a7a14bc47d42ebaa36016402b81151d0905de0f18104815b22940568deb02ed07560ea8e8482ef53b40bb805b00ae0bac1718e870a3a3c02175d4e102ed02b601180150bee016404e80ad05d627aa485c90b1d7517de02c80ad013a0bcc2fb88a502ee015c171890d0646278449191b129bd27867c680ab013a07bc4f281e6921b0164056809d05e6536447145f793c20e64522890d225222941cc89e102ee1ccc34694ed121e0b8c2fb490d914a0e644f092a7121e423c486872920f9423e0278177211e0b8c056809d05e6278407f85f7121d423e452938d073141fe2b08456a0fb02b4055836f0c6e02bc36381770cde1ad41ac9198a0db219c3ed95cf142939ce8c8907e9b870d4404686ab055d27ae11788e293cb0d443548ce293c30c6c45245f7815e02b402d80570d6a1b1c2fb49d18bde52ba4bccf8d00b6009400a843f087a137c2ef862b07dd24ae38b87389157154c02748a5815a027417981770156016402b836f05c624aa2fbd06d22a614748ae417793a222ac056809d00b2005401185f713d605dc442804e8bef17dc4f288ab015a027402c82f31ce615a445282170fb6571c4bc45f78bee22ac056809d00b20bcc47a45f7815a027400a80230d160bcc11a88ab00b215a2080c5ef02010f5e2fb83d6915722ac02749d5a32241f2455c8ab13aa370c4f549d593a202bc056805b00b2015c953855313ca1b1c35a91af211e449c290863d13c24712455c9d1015e02b402d805713aa27ac953909113ca1b1c28c851b1155275629789d4a123274405780ad254e279436386770d6a016c02b89e1236a147484849e18d1e08644f04bb58bde19bc30749a583be2692274c04917690a8e38286fb0e021c1c33382a309d1521626984d118c9511e870873321d150a611d8316a8170f84a7353d5a896286c36a47778d1e1ddc34793c38e6a1bdc318520fa41e0c5a9c7c603040618ba9b9cbd92ba12d762cd8b5ca67b1b2c368915c8007058c00153398b2e166c61b53378b06142298fc0072685434e3eb82848f5f19f43d74f95800e003a6d0c27b1f29145e28b80fb1b410eae20483aa834f066c0d390d29eff017c0328f7e868b0d141b54ff58d663fd229ac34906790eae1d5881283af075c29a51518a3a146c8a851978d9e45628c8d1970a42146c8c85197a32614748cb481380aa12bc409531989fa328a972c51920e14b3e28385050065405680a85aea5834e1405a9262a54317ac0d985e085e317d435882f0a50b4b1c99e86328dd31c4411195c10dd146fe021823484c707e415c82629e531c4407d9546868b3ca41a240e9836e0cdc0744d11999e33f41e78d10a31f027c05984ee8c2717bc1118612a22f0d1c19e50dfa31e437c88b491f923e38fa8aad1bf0d9a4552936c18b032a161c9ff526381a213ba7d2c06300be3e923e4c7c904ad486690c93c2a0f7146428d907aa4c306e425e928b005e357a92ec6fb0e0a198a922c08d0d56566a921c2230cfa3462912d0250cd5184e3388612a44319f490b4379a4ba0de28fdc3cf17f947de3869220a3eb0b8cb03509f8bda427a8ebc68b259544d62ff8e50a13f0f1c7284f21878e085c7284e5f824e397a779c6b3296533d6a638cf4868710b41a14dc38e360c6a5f7cef315ca03ec54f4a9597de370c54a4ee39dc656f407b80f518693b8e5778a7d01f62aa2755c70f0e222ffa751c2fb0446474a6e8c549292101ee05e807a9b87370c59980f914d1370e07d80f5155d368684f830a82ab05542bf4d6186ba4bf2670c35d0ec531de1a795d6965f00b45974aa7869e4f52406c741154d))) (q (ReplayFast.packedGroup 6 0x459483a831122294a8e24d845a83d302840f45299a5ba463c94c84ee83d302c40f44ecb896a498a75fcecb1daa1a7475f4f4585ae4a8a77ccf451df21a747aa54dd896e17929d0c0d1274153666c68d8308123622a69cf131e32105c78649938d66264a8dec4e7118145568aa91c522b61b3c8de54d18a4245f2a62c68911bd02be99180aea3f717c48fd48318e1a20c2a61c0cf09d952f62cb8218a97714ac6975499879e322ca69547da456558a9ccc70f113e21ac1e7860f0dc6526295dc3a707424c9c1649398979b1cfc2c3949c9787052c01943b59b8626f47158b0d040a01ac02583b51f162fdc480958c9633137cabf4215a98e08ac13586550429113e58c80fb17990ca63718514856f1344774832912da1b745e182b7033e4aea0d4cfdf035203bc22753e5a8fa124a98cd4ff0871228e27a93188e3f17c4ae541758d0a531438f88a323b205d298ec2232b8d468e57e84d115bd466e3148e2aa007370c02782ea88fb2cbc23e4cb9855a563c1574a6b94d6400c55e4b3f9c56394c5864a6d844608845bd490d921a29b45904a098bea466a28bc0b10a2d050e08e811f01ca050a0a7cb3f2b3e4c7465c4027804e053a3bcc7110ef1016650480589157163445549a5869a2692803c029200d2dae7bf8b6a86ef1dac1bb40ab8b0e02aa597c02f165d20363a4880c9eff18049f24dcd80c23dfa0c1c183021136ee0cc8dcd033607cc6dd4c618e961d1c1578c6105592e3e0c18b8e99871d9c66148fface223fa40bc689102d086633e82189ebb1a9c7ae4e4b8606392a819c2db2065401e00d9006856b030415a519b8e22579a071d67101c5054eb1481529e5b59c47964b3f967e29dc0e88b66a0fb1be483e514f803a022c024959a8513466c8a786cf234505d638d8289149a05d299ec3cf079a2b5a0bec08302f9075e29485eb03ad455699e9154a973078c2c594db01ba55eaa5bd3a325e1113e1e3844ea9633904a1c53119fbe506c7119310a95f1d3c3a982a685eb0a6c17a54ad9caa10c426a549f823e4b5c0d783a0a9271b348b4525d86b22b0a002c7070df6001492e50938b2e4aca7fcc14900653d6616081f90de71a7496f414f869200bc00c8f2d19de09a40a780b68b0311642c042a38de60a8a083cf591ff2041c8494ed78b363b5aa48c4f72985522ea7f843aa8fb0074047413d827a11baa33c0cb055551760848e3ea867078c009541183ce178a9fdc35129394fb606e95a6a7cb0f7ca7353a784924e9a023c043008e06529edc5ff29ba0ecca3953af8f1257a2925c58b0ed6492a9aac6a922190c762fd831d0862109696587550e9e17ec2f593550bcd0c7696587550e9e17ec2f585e5084a0c7267ac6a919e94e9e12182c7054d4e8e05080b509d94d566cb831c86ff0dfc9aa5269a91249a4276538da8c251f206cd45f01b14d8600f866d136a3d04316533b81420242997d4ff09254c4e5a081c7039e2bf20f6c0a3016607b2984c4452b894bee07d927ca59f160c3ad52b38b3634e2453c09f114d496e3c68c52a477505c4635225906a437290ac45d07c6022cacd51dd8b5a06e42bf51b98b362cd2302c6650cc613043024549854e46fc15545458a92151454c453d8b5e419a297c52f0a7a2a728d8c4b52049313e2d08579189e395422a95b081b7165ca5f883524b5036606d80d8827704ec664415b85b6056a8ccc4d1199d056e1a9916c826f0d74a868595026e056a4cfc59b133d46461a89189811a16340c849a7822a269a6f4c1150b3637a28bfc16125e945b63b581e314bd45ae3598266a2bb231ca1c442383c63b1421184d4889f16342274c5586b20d7462a4211842209d28a9c70d295d3d5e0e485371ead449e08a9076a2272194438936e9e6f0b8c79b50d981424e7a0f3c0a30166079a7dcc04528a93ede10f822118293ed6ac08ea69e874e9c1d0446985f648ea232cfb908d211942318fb488d345ac2348fb6804300847a1846308d2395a7dccfb922fe119c8b650d39e361b3c77e50c1863e3af202bc057032542461b5957a85d70d44175426584ca0a9a841d603204941f6381870724493e3605280b1016606dc0d885171f1a122cad34a6d921a29b2827c08f092540de27a85f29ff70be47fd40958192025280dc3531da1402e08a9082802b00549674cf5802a33d24bec01512f9108e00a84229ddb00547764eef802a3bba803c01520153e3600a92fa9f17005498449cf802a273a533c01514cd054e00a81529e8300549f6410d802a0432796c015256523fe00a88fe9dd70054a8e4bf7802a2fda729c01527b51d3600a874c8a3f005428f44d9802a13626f7c0152ccd33be00a967296d700549fd49b5802a26d24ffc015267527ce00a946693e300548274979802a4f9249bc015242902de00a80b6925f00548ee4033802a00ca487c87b10e5243607d80f7153123ce1e88ac891af227492b95c72266085c0778dc3289e0b6c98948ab845202fa452c5f11bde3fba3b9d3a30af916fe00a8e55139e27aa28bc015016655ac97d450f8cf250ca27fc6ab2b25113e1a8808d1706064c2218b6a873319f49294225844a3fba175c6ab011a0ab2133c7830b7e1b52112d0d310dd04ee2688cd6827304e409d877282ef0d341d34105819613aa07fc563218102e61a584ff17b902be26285ac815b337c1128cee8157) (q (ReplayFast.packedGroup 6 0x5a2a996c0b5265950469b484031fe65042745cf251cda049474541ad832a06b40c95453a8a602c46eb568d91d65a34b4781251d0e093c742568f9dce093c781568d9e9e049474c568b816a3aa2b43c20b1ad20a921f6c01907d94786a168456a1cb0b2429a4ccf8f1e558a5a2c6a723c117dea7290e4804300845a28cc90bee333a7eec23f022a3f72b41c58714b95726ae48a92a20b441489b56818d6a24d2b3fc053057159e634889691b3159d63448736ace713042f3566fa70a26f2b36c68f0e6d0ae60fc82b925bd013e156804f055d59ae3548cb8acd3531c019822d16d5506e3548603045618ca93bc73f0b0a13fa7efcfdf283506b60d694529fbf49dc7ef5667a6d253fc20083bd0af1522e98195069033559c26f881907c2522ab31ccf31a6a1e5c68b493b8cea24eab30c5f52951597e2c89062acbb19dcb2cc6b52cad4ee61e393b8acaf526c2a556538b2e50eab28c70f0e22303a377c6ef252218b2a1dc5b92876541ab25c49505fd59162c686a725a538ce2c68e32a50b1a9c24b92850e92037a92cc70f0e2230ba0b8d25902e133a67158b0d078e110c67454f3844653caa18c22304422df29fcc2232861317e8788c5f27f1444e3599112ac873ba464a529fa88649dcad050218b2e56b49e3929e9713088c5c444998932139a48fce3f123e0a0481056418442088c53f563fa85a1172b1dc74f0eae0e9ab1cc3cf1839274638689d0ac6f166c6ed4e1b8d661d8433d8e1aac6b1ad46ed523ba47657a2b07c6b5275d44ae623912b186934463058d1107a2583a6fdc70d1bf54a8e3598098a20b51d449a510184d6569287ec06900d6019cad382ac9d973b2c36050cda19a440487e91050b6a4a8a668ccd10131151643988c70a8958ce3ed87f101e152362c68089291958c604683510b1a513ca7a8190a8d316340449468ac5f05249185595ab2a0daa95ad2b5074158ae2428487101a492ab14d22726b2130472a54f581ba3eea990d5851f76566a6e8d323139e4ca458648ed816e136447646eb8dea1baa2acc03129e9150638d8dd10a8103c698080f10ab10a8615094b4875f4c841d7818e8a2f06e428b47cfab8e0262131c7cf04c5245648a86d4ac471c34404561f8b2e25b26bad1d90fca35d2b0dc3d10a29584e35a821ca483092c920560f879a336aaa7d3b308711516a8385192a9d0c962a2832491e74cf4479421d8ce20872b03c73f23fe003c95f8c5325ee4bba5f1c7450e921cfc2d285eb09be133400784dd17c5036e29b80da8273018409c5215803a48521fcc40d07f14c4e1b9931299d71d3c67545bf9d8a16fa54ac15f15292fbe0af8bee989f065406e93fe88fb161c23e41479d8a162c6278146abf74ba4ad34a4f949e16b2af9c6b5184924ee35a893aabdf0b7c14555e7847e24d2af2c2d70745575e00d8244aba30d3ca7448d1840223425e6c35117995376a6e85eaab9f539476455cd801e0e0c6bf551d8e2a18bc37e875aa7b34f64007509183c6162ca5c9090886b10d4a8e431d8d160c72ae5c3e507ba2fdaae2d67701e23f7aae1c68b0bf5201e40387de8ba70b042e94b0f961e59245be529389924a4aae0c4d5086e3952adec76b259d56ce2c1857aab4314dcb2253e38b224f8a1b3c6a706cd567e9c2857716194a266869288924b3fb449285eaab3b2be42228ae2a9cb5394770557385c655ca889d1131fdd18261048608ab2f32042958c72ab1f19dc6a94a5f9ad2297a17ac04305e9562669484d119fd287617e8a1cab03343c2958d00aaff1114487557385be2ebaab5c4f509fa2d42487c9bf121e512aab0c92f0bd5555641987e5062d27461e889d0a47348e42ae55538a5a37aa2fbc23f022a17da9b6c5f50d624db2922c58d24894e6633d9398a4d749ac7ec436786ce18ca2d3c5a70efd472e1e58adc815b472c05655499a62510c6a755479a62150c6a7500982463a32223d111088d0ee648f900886cf0ee41b35545ab124ddc2bd5541901e22d29dcc4c927714c6698c8490aa630d64657552f8a6240daa96ceaf024e3a2a0a3c147016d54a605a8242aa4b1acc5854e5b9d8e396a521ca431cf53c7e7938f1d081a3c7a479cacb11e62b3aa8ec4330bd507b60f695628933568424c551b816a565aa8cc6b32a5d53a639f94e8aa2357bc15351cba39654446984f7386b23dcaa88c3cb079e344a8e5c3cd079e3402564d1cb1591543e2c195b2aa0716bc2f152cf8e7e4b3aa80d313158953e69d18438a9ef520c8244a5d94ba15ea959c5971dae19bc95954f3aa622bb235ec6bd19ad4a8e1e683cf19f1497e3a4873f0e8e003c92f92a2a50307fc9314ee59dca3b9a88cc1e31ae240c43a0916d1af63d1497050318332066c6b781f31ad93cc62f585e501a212dc2754acd8f860984488441b80ea0a2a20ccf31159a106420d8f2e9f1b4a04aa094f892b708fc53c44a3895a128c79c495992b2256c8184f31959a3cd420a8f4887db00bc1f64ceb837e3e32669c7c31e352b367988f47082e3d3a564ccd309a233aa521ca431d31111e56484d11599016e02d8446a223134c2678ada92571da44954edf9dc2102c76f46398c7218ec31e917c8c73444431c91189dcb3b9420a8ede820f08fc08354ef848236f41d154ed9dce549476754e18c52230242bc0bb10ad3bee15c82c11df5537ea968ee4a22b) (ReplayFast.packedGroup 6 0x1c3c9d2428b98a20a2c15dcb7505f20aea145cdf3100e0a2c173916d1aa625a46448269137a345c1a68341029a351cb0e8d5c851737cc4b48c89100e0d341308691013e02cc0a281d90516354c8c48d1709da134435f46919be6357486086c30e0e1a446a992df08863f7a361c6911be625a46448807069a298419e833f0ede09ac0a48d4719e6345c22286c30ed64b7a679c6ab09b251a459f46c39be625a4644876f1a8e201c1a6833f026a1a4453084450ad64b7c2c881e3125e419a348cdf312d232246798691016605141458d53231e134c36186bf900e25a46448df3028a589c124828b1aa61e44383948322424654188908b037a4ff48e085951a8d1a466ae8cf3255a201c96f81e30d7e1a44a2752df9be625a46448d53208e351c3b7814d0e0e5a0a35fccf31a2e133c4b48c890e82201c1a6876b0b1652746ac86bf1a2243c2956cdf312d232244038a61088602e46ae8d47088a345c58684c90a3e354c34392598b2a59f26f9c353290637ca7efc9691912201c5308bdd1a8e587468b8f5d89b22c326f9cc510e224a3258cc1c91fbd25a6628871112d105c607a91db039205c230ac71118a10ca618595b50fc2185441d8328942f2dcc10f87df0faa57ba4b4c35d29064a32403cbe509f2314234ac71111390aee15d8d348d23357407781e30ed6162c04686911ab22c649fd8bcd0d2a20347ae469198a217c411193f118a10a2e8b68c5103c61dac2c5834f1ec60644064880705163224348834101260b142244807a2da078c2c5834f031e03bc0c880c900de3d8c16d876b0d222f9404989691ab2089c403830c92d34fa45a28c891ade4c6c1938d788d2345b40f1858b069e06443b5808d05360a7c34893fb179a547400786950e425702348cd5912d21a44b3c82231be6492a145cc5103c6162c1a7818f01de4c043ef87d522da06440648f6305b61dac6c0828b293a02346ac879f24850a2e0378be501260a2c5a28a171ab12dbe3598b6ea31b4634a689078960b59f458242a18e2a18cc3a38708808f33b402382a12c9608d2150c2a1046139ce31483e8804b0094a7649d59ce6275290ecc29043e2f128a5c5972a093ef62038401005e047474a4f958aa630cc26f85a69c5314c42958aa0923f1c3492c43b9923e0ee26ded4df1dcd36ce3429482920f24dc033890698ab15842d248bd939e13142f34813aa0e345a3ced0f522960a047de457183be02da0c6c047045d0046008818c85cb0504a7842d58ae216920c6d58317c1004611195dc800735fc008801d0e7e1d040178031031a0b541308c191e8a0b4499194610c9e36040078d792516226c6c48e531ade0b2c6c194d91af6102cabb8d911aca1e740018d7085ab0634008801d0e7e1bf437a802f00620b943c6921d246e394c96a866b29b2360c20682d485cb06346bb8d9b0582014c0088741006235ec172800f1b160da49ab8385095635e48878d71255607e434e928f206209e496f42e59b361cfc37e86f5003a00bc0188443246e394c96a866b29b2360c36682d58816366445e8d90831b004400e873f005e00c46d582411b7a11346bc8d7b1c02360400780b1016a0b549568443246e394c945845b1b364b54a6c8d831ade118402a84af2aee068c9868d6480231d2c39f87450e820ea401780312c1a06346d58245138209046de844d0cae35e400886371b3635ec7ca8d810162362403186cf255a31549458d8d102653bc6b791ff1c5106363a5873f0e8a1d040178d7705ca3d1499194611b02003c44d8c5505960e8c0c6934e85cb35dc6bf873f0dfa1bd43a0802f0062366c3e1866b07e60eec96a800f0f1a0da49ab93ff070a4b8c6bd8d791b660b92b06c6fd0dea3664b068c191b36198c3e1560d848211346bd82d50d9a366aaffc1bf13e5577e38b95deaa5b09a413595bf0a3e2cfaa39c7172ce939061898e410ec53f7e2a18fdea41f0be411f920f16e520462ff86890e2e51cc40880b505aa489caaf55038f862442a58c7db106a52c2129c67705be08fc1298b729ebf0d747af54b186121b9caff545b847e07f2707c2df1c1d4dd6a3b945b23cd3c9e171960c9e0352c41894e0f843e0a14707924c9dff28d49ba4ba985c62ea2764cecf1d9a103c7644ba985be2ea276ec22d045600ca632cf011e7e093c770465986ba3192328cf271dfe093c76e40c7818e56ea151c2d5048e196432882a2a9cb1874676414f8cfa053a536ca6d180a087c5d453138b06540a5a0cb412626072465d41299e4a04a4736547f8ea61d3c1768ded13fe0ab2a1ec68928f54f265e5821f185d09ce0098272892f019c03684969d3f3c4478b85631d3d4e2620c93891f1946c6009943c9d673ac42068eb2a2b31c443598ff5101222d446392b10eca158ca3c4ff789ea14b47fb5151843e25aa038c52b0b2e13d4af48ccd118e233441a885f00e252fa841ce351fe64a44248507b8ed62d12835d083244d2d1638a8b44a0d32a4c12d8aba8c8b19c42f786449cbf193ca3f45f781be373a104cd0d041111d62fb915881af11d406b4a8385be0b8c54145f7a2a241ac28c9068804b17dc72f824b004a539272fcec90a3a3a0a4d0d3c91cbe26840948e809cbf397c7314e8786b22b022fbc5f70a3a3a1a791d52d1e4939ce83d8e729e3b3c9c79184171e39409681291b12ce55a2e176938501a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bd406786a90c5254240708007055617a424d8dbf246e12cc0688d9b1b1202dc011956f1af20b246bb866b1b0218fc1938c86800f18a439f80cf08c209e46d880c1018620548ff800f1b0655bc6bc8d8b1b2a4bcc00383ad1ece366c6bb88230d3a098a061c0c1010a033c6d886a90e9218a4a8482790922030c0cb873f246e36d4221956f1af235ec6c692d5253635dc6cd84a103f212fc5338d81064e068c08b40c3819e044a060c13f019e36c435480e1010a09e406080c30e7e1d243148491246e110c08981971b6a35ecab78d791b0236349a592d51aee0c9c25083c8832f38446cd41139b624d72061c73f0e9218a424892371b623e446e381131b36001c3d681971c2a38646ef8dbb1c2637d431f80c30755065e9668d9a827f40c46b841138e7e0b5c44d40c19b622054007956f1af235ec6b88d8b25e606640608d9b000e1a74255967f1aed038635487490c5254240678f911b8e1cfc23080b1013e02cc0cb80e1005e566c9a1845f1b6206fc9c181b109224bcc6c18d791af635c46b68d951b16366c98f87ad089603040288e2f2681038635487490c52542411580cf0e9609e476e80e11b6204fc0d981af0746000cab390490d66044a0d9c1970166027c05886fd0dfe20541e2800f1b1635e46bd8d71135e06fc9c192f31c7a03046cd8b931eb235da0d7c6291b6204fc059809f01621d24a848f911b8e1d042488443077606bc0d981e1270655bc6bc8d7b1b0236546c68d7106ea37fa0f0cf9103661d041b481c083671cfc2d241af81621d243a084610b62179c0de937725aa35ec6c08e8f29b236346b8934b09420ad496d413f9f22371c39f8461036206cc0d7800f1c020eec23c813f03d616c46bd8d811b2a3a3ca6c8d8d09464a6c3c992da827f06cc0d8800f088638040ee92d52ade35e46bd8d811b2a53646c6929b064e1dc499f40e1816218a43a58749019e118435482ab0bd2126c6df84431b36359496a8d832ade35e402a84af00760af445b8d71241235fa067c71506a2023400a80cf289e462406e80e1027e1b245e6964527fe125405880b324be09dcb3740e1819e513c1a8918901ba03846e782ea81c303843a280cf289e0d448c480dd00d2023438a81e11dba0f7ca408b83285a0cecab6946483c3033ca2783512312037403480151b860784adf8f411ca20f7c019826b03e107866e182c506a2033c8c480e10e8a005438a814d2b3e26e2070c0cf289e0d448c480dd00d2005437b902b01c207845b58e510e460f7c019826b25d205d48e7831b1e1507c66f6836a83c30384067944f06a2462406e8069011a3b741ef948117060784ab6836a83c3033ca278351231203740348edd1efe1c8c046948101c200540a2952d0ed9038637b902b0df6033ca278351231203740348015011a0bac4de822b1dba37b459f9481270a43941b540cf811a16341a886a90e2a033c0708031005e0074a408b3f0bbe1d0412e40e1819e02341a886a90e2a038426d85df260a4d0a070c08d0d523fc4067938b0b1a125c07084bd016a076c00a932d06de0ed2070c1e103b60d44354871503e253a42e8890100b23b748f440cf802a1e3c067858d011a0d4438a80e10eda0dec3648bcd1abe56fc017825d8216015a070c0150f1e033c1cd8f7f01c1033e58680cf070103862c6825d057600543c780e108bd0e6e00a868f2ac6466c80142bb802a3b7480140e1802a1e3c3ca8900802b02342c68351057600541cd822d045618a45c18e2b096618540ef81d91dd602dc4de82690d22064c070802f021503861a8858d011a0aec1cd822d045600543148b831c5612cc30a81d91dd626f40ef80b704d21a440c981e3006649140708a5c8d235654a408bc28c2b0e6c1a8944f294e462225dc7412ada4a2a1cdc58d011a370c1cd944f06a2462406e808d0b1a1aa4b18932128360534b35439b86a21aa438a83930dfe1bd437e870118c21254150802d1f76064a00ac2bb011a16341a886a9298e3dfcb34801500322e5c31a951d17ee0e34b1842bb80da026c0548ec5070100567bf83512cd20054a2780dd231100562c687150d52076400a89bd05ce0e4c1cd83951dd6374437a86fd1b32366c95f8737097619846d9401583b2077c0468f7f2cd252e411694c70b1a1aa414682bb016a0e0422f801502965a0a1c0cb0d17060f8427742bb8e2a4b0ca60838117ed0a2e14582bb18a10a2e4b48c890d22004c62886151ab21c343488d5312d232241458d170f3e13446ae89f7117e01bc2228d471a6a02ac07784ec8f3f18543cf8d588c2b1a446a988d71a2e134443f89691912004c403826b04b218546ae8a61113a20dc5ba8d470b0e0534a9b8b2f1ca226d4b314b75917620b4222846b213e502246bc96919121a44009828b8c2a0a2c66288d718a121fe62882170c2a5082403c96919121a44009861518a2201c6c282ea900f0a2c628887f198a406c403487f85160b8c66248078d22345c4b48c89002618546ae8d5306960cf41a08c510e0a053445d87431a8e20b43f195c7088a3c8443f46918d223142361c26b017d1a46348828b06b23312348c28b198a1c442c5896919120d2c3488d47029a51dc5f2921b03863d8c02c871128391a463488d171aba1afe2228ff48d231c441458cc528ee2f94388921b1da21d0c0e182db0fc6513c9c08dc289db) (ReplayFast.packedGroup 6 0x17fc3448c7f149a32744638b990fb61c74a3d47a398fa470c5f9471d842e571c5f946838fb64c722aeca6b163d14be359914a8437086c2ae44fb941229e220ecafb2c3e2b72192ca1b0da5087627d83251546143c5548a9d083a2a6c1e8867d0ff64a9c55286b5043913ee54c832510450f5617184fa864b14bc1ea8325100e2aa21eac683152e0b8c38e8aa925460f5238ec68f0f461fea341c7fb0e3a1a0c7bc887f14fe201c95396591549201e341880690ff1aa44428a990d0e21fa442ca9d0e2a1c743b4834d0d524b3c54f84f7083a2a6c95390e7154a0bc404c487f8e3a1074025888515491c768078aa88a5f21fc38e852f100f201c442c41d15362a642678f7912a921fe38e852f0d1e1fec9538553154a1ad48e2823f102f2f04892471d8a5e1a0e3438a990cee1fec9538aa48a5f2aa43429621155110763418aa90a5e107438e8f79138d1a0e3fd881715321a0c411caa3153a14b49cc4683953a1fec40b8a990a5a16243418aa50d6a0fdc41188852cce21fc3998261235d221654f90e72916472243fca992cce2a941fb86b504c245f2411c81715321a0c55283f70cea1ad435386ef04c246d240bc589254e137c6198553154a164410c8aa30d4e0f8498c48078d062a923fdcf7915421eb640488c72c0202623d1c319110915161e885ef0cde2ed404e88670a891a0e54c868315363de454e941f0f2d1e7e951914a8d071a247bf86a710220b32042c689010919e62c48228843b0874a1f910a8ce71b4ca59888b0dbe46da258ca1b2895107634186730cf22a64552956715450a8e2c58f790b06162407d8a6f14e612c42c4858b0eb21d243aa87130a52154c2ec807b07961e5c41c881b0f3e44dc1db8687099e426c8c2841d233a24d439583f30bfe4f6c15195328f3f1a041118c988963162c3b387350e2e166cb408dda8053320c96b83a2802f00a400b94a5045d12a63cf84a9096246aa3cfd1a9095646ca3c6c07b07ee24d23b8d59d16151b4657c8d230a8e339234ec24d1c910a6614c800729391a4630086328cc745c487946398d761e72311c36529d5185631c90de8bef57dca90946c875b59041d641a58d66163435581a48bd313d46e441438eea28f40a1427184e2361a2e9cee328b9136e20b8e6e895f06447b182638196098a251c1bf2101128638a935488bf0d1c13483630681112e07d8b66835313dc0d444298b1255f21ffc9f91e350ace6168d2915ce0acc69382f9279e045418b87eb10ee512a159cd2908be10a41ff8bc90566112c692849f8d52012eaac82cd102e012c992444b985a117c66b868724a50ace22f8cd70d0e112c2148c2d0e2e0ffc5e486ab24a63494aac82cd0d1210a43b483ff1792001c1a6806b056639ea22fc44b085230b417c871107fe2f2422f956724ee349468d867d044613f44528d2888bf34a461683ff1792117c35483991a49117e67c845f089610a4573868d0ed21c5c39a852907fe2f241a6871329d2331c68d4497aab2121e213881688bf2b9c61692eb16a5112e2258d2507fe2f2435484291a5230b43888809113a21cc92b944b2b8e349c10b82cc889732941ac8ca523ea30b2214d00f1a550ffe27c8c2c85af17d435d82d687931ac417193d4878b045490743b5a8be555c51e857a875710a494843238756143c19143ad951e087c551432397520bb41918efc87570bb4ab9823100220c6c870439b8c2233421c0c1752ae5038647185690d1a038216bc25b05fa3d7a168cf091eaa094476a42bb8eae1d3c7a1963a825304a475742b5a89632d2159c7130c4617da150c33926ad098e2458ea9284d09763fd87a2844b47742d241f1896a4c3a0f0d67b225506ce3d2813283634e3c5ce41af95ce073c53841a58be202344e584c918bd066638a8e32832f0b7c110867d0449044e3b4868f23f10386399865329d903161118f268187506ca63868f2cc9030633186670986382a04bc7170ab501ae0038b450d521c543ad80cf00f63dfc03585ff0c5a120c04b93bd0aae1f0204bcda90d66155c7aa86851dc6021638b873480f724345658b4701ea303a035c0cf126a36a43588007168a01ec13095db00d501ee0678007168a36a449a86b104c224d403585990e56194c33b91c480d714e42af8ee30d0a471201dc6a9298e033c965806b00764e9c1309681122100eea3d86f7069a1aa49658703000e1c5401d406b819e042435492cb298e01ac1a693a7159a1a1c73d406b8e2a1aa4003947b25961bdc381803b9cc20c644a0403996825402011c35722b1001e37e80cf0d52001c7bf947b0c5a0f840118db1090e35ec6c686d11b31008e39f86fd0dea36640118443246e11cc22f92d51b1a12fc20886610f86366a011d25b001d001e3a4873f0e82033c23086a904f2001c962802304560a34314829326ae0b442f4849b1bf2110c91b84c925aa36d46c1956f1af635946cd84af0076378403d40238e82001c96280cf1f22371c3a5873f0e021bf437a86ff08c21aa413c82a107c20f7cab78d731aee014c01182af1aca1e3401c84732ae2223c6c68d9b034a174a011c741258a35dc029806b0e7e118423f8085090e0a3c0078d8b1b1a35ec24f80c505661b3c6cd83ff126e36246ca83b11ece06949a040078dfa40ac3a5873f019e1aa400382ad012e271423f878c800f1d2c3a4873f0dfa)) (q (ReplayFast.packedGroup 6 0x129c26989fa8a674bf4463852b0a66584460748178a6652522eec7d306ba4bf4466885f0bb91f4e2cb9605118e3382321c70d115d1776ad08ad68a7f165c29584f50a2245fc2dd430f8a6625a2151c0150a6e13440fe86e1118907f629b897e82ff0d443aa817e81ab3dfc2ac403d843a00f49108ab4807b07f438e803d155a134410e8711054614a4a4a403d81aa033c540803d155e1c3cab389fb03fa1c74a4d886081ab00f45308689155e0a8c2948a690d4e4b2c10b85ff135e539a01ecab703fa1c742cb86b5054614a40fe871d0fa623a44729507118e23244658835108621a43c18ee90a7e2abc387944309ea295406a803d199a0f5c44b830f0c8514fe269943a85472abc53082a315561da40fe871d0fa614fc39a8717156e1ad411f852b102e471229fca1d0bba2ad40fe871d14c21a3c34489fb156e134c29f943a943b07f42cb871c90631c5c93a45dda4420872151c1fd0e3a1f4c2cb85dd054627ec269967d15710a8e530868f05462ad22eec1fd05c61c742cb87d30bba456c2958aae8bbb0dcc6f6932d0b5a3d4a151ca610d1a086455b41fd94c220c49538ab7047e0a8c3478ab5143a07f2151ca61106217749538ab70aa608fc3b387d30e261cd437a821d05f2094c5158a81156a1aa488694c713ca2abc08482450546407a2eeca6110624a9c55b8a7f156a17bc10e8aab0fa61ad450a82e30bb929fe53089a38aa61d9c3478319241920c653087670e26268c55c8a7f10621a9c54795d115562a145e68a80950b1acc5424a8f955e27ec5348a952aa52a167bc87d30bf920c655c8aaf13f61f4c4188ab494ff29fc534821d15622ae44fd8f790fa62abc54a84f70d66227497d94b3106e1054a384a7f93462ae44fd8f790fa62abc4188ab5019e2a043599656934727ec5568f790fa62ae435984cf2965218626987d305be1b723e9c21d15722abc27a870f0cda2984430871d0ece1f4c1e393d70a521cd438b8ab7134622723e9cab9155e13d43878a61113a1f4c4fd92a7156e268e2fa89a28fa719f455a8aaf14c219d47fb8ab70fa62ab2430c8611571299e295923a94c3403c55d4861999608721e4c67707911f1633d87c4901f59044fd867b101e185c1e78a88901f218434a464590ca203c3224a53893e0b324fdcad313f6286c54249fb843a294c38889fb14ba2b44aa0944a94bb127c45b4a53843a0e640d14a1d8446087250dc4f9043928262ff889a93f7403c56a49f986ba1d824fbc867044627ea4e5d137080e0f341e788f3169203d460e4165913a1fa40b29614938f162c9fd49558d1e25524dcc6f7281526be1e392ed043925a626996528e3f3acc75d404f8e9e013c52946f18e1a1c7a303c6f10c0d12ee39f84ba92ab4a9c7ca41b1938206c2486c0f71631235e5019686842b0c0410a48bf81ca047245bc5ff28791d2e3a08f508ddb0d4487e42998dda3e443a3874b0e921d1424a818d05364b4c0db873f1c4208d414c94a286cf1c541b34857a23227aa37fc05f10ad01e633b80788c0f1bfc83e45418a8256022a7c54f2a8d08563038214914b1b9c5d34885a9c620f2414c6890bf5143e39f80032999127e34488111efe127c94740078e8a001a255c34b225e3fe4b12447b8e22227410f95268347305466c95d3159d059617c92412c2d030e2fc8eda802b026400a900f188d00560b2850f18821aa42558769002a068c06187172ab2012c24387348187310c0d1850f1882059400a80c318420acc2558769121e08fc33b8245088a30dc5e6821d02123bd480f41a38a1e310400a8c2105661a3c0d18c1310e60f2c41a923e802b0acc38784ab0a1e31040b29277186e13dc00a866d0d12068c62188730bea1ac411f8a1d10f6225c38e968505ee096488b8353280500560b2850f18821aa4a6380152ab2310c12286b1047e19dc3cd401582ca143c62094c708f6110c25583e118261a1c00a8c43048a1ac411f879b84c244b200ac769000e13fc246848307c2005438a834d0e2e17fc942806b1cf511ee255876902ca143c620800709fe005438a834d0f36243c1f0848308f612346218c130e2e17fc3448687250a01ac81e41a38a1e310434481a28f3705942878c410d5255644878c428a1f143c623867d1052308415984ab02ca49dc61b821d1c522214420879a910b0acc0b2883503523f645944829856617c4714809c895712ac60141a9906a1fbc0d445f38282047a0b2d00f188e4a8c2558c030ed2221438b81650cda1cd4294821d05661c3c27a928d0be60d744148b2891371c5c34493db0c6105969518b8505be0592442cc430cee4a8c04c8b85289621a4445854a89574a8c255482980261c72411c3dd1fad142e46994b308c6454a255c2b308cf581464f41a3a896310a0b2c6d51112581415940bd844e17c417d825b252a49cc28587df0fb200f43ea8879256220a414286a10d4a4d8c05e816508ce0b0c25581a31b89201e7bf96688f934cb49be47a38f924a5238ecbf305f2201a33fc71d18f619fc3d18c808e3b2fcc4428c810e3a208a33fc67f17e5208e63e88231565223e77e87331e0d1f1611182e304ae41b43e247fb879a1a0411192228f471fec3d148858e36403c640487f81f20aca411c23f05f2045418b87e717620aca403c2b313222aca3fdcc7f0d661c7463d8c5b18fe39346a0471d98b6) (q (ReplayFast.packedGroup 6 0x2a640808934953b446c49a8fe882231aac93b8225269216940884a97a51253ba088c34d0ed22a5c04294230d1e194c0888a9b841635a4153411180a253b41ca8f4d200a3b5c4cf89a107ee04447de8f3a953313f45f7956a952f2a6438b8a97226e2a14338893495331da439a866d150a2a5e54b8223212639e254bd019202e4014547c5310a6e0aca542d13724a636a253fd277044a4d2427f85a5000e29fc6b38d73044644da53fcced023a29de6ca8d910a3635b2112d34900a21da4389834f0b1a0dec53b8225289e49dc046839500ae33b46e1422594ee16341a781430e261da41bd9349044a29ec53f8a8192d600f253fca770ed24d242c6871306f60d3c0a1822514f608c407c82b30a6e045482a4a7b843e088c8ba83ac844b08c4523901720223f6c329851b2032130445983bd07760892459c4c126d61a344594a47843e088c5ec8b9b148e2f2a52fca5f075929de4dc81130ca529a60848dcf277633b400386c894bf087c9338bb69457045474a4a2195fa094c5464a1d9eae574c15949c5869e162c0a181e3134126e61a787691b2206624d7c1e9048d263616f8b7c824f3b9c0938e8492ff24d4b408677047e44b24b4c68f13721cd2092c9a1072a04923c5c11d00520064af642bf843a088c56e4053817601dc733878b00a60afa4a1ce691cfa1b3c73a493191f60924122824711ae271400d933a9257092472285f9222d23961ae891a918b24d4a2d91368913032c02195bb011e1224ac948a79d9201ea437c35d16f1189e313869290c32684473895a908f0d7401e432984460f441944125824a53b23e5c23113421f2a3e9c1410c451f2e27389fb22220eb476647c189a646623cec1e31cfd1e2605084a28d731f0494884188d6f17e452f462fab0a44249bf8fbb27da18ba34cc2af2bf60a92095d6710255095611f85ef0446285443787cb04a919a62ac894722110c3e4a3843880a30c3c028892b0ed2258407e82451cd60d3c809463999da373a309c6690a95177629692828acb3b7c773444f8802100c0189528861f0c3c028944088370b7c20d430f861e24ac61843d787a2322cb0d430f8ed224ac39c86f900a20c3c596821d0212045481c85311fce16442cb859b28be0054ad98c3a861f13d40288423002a165ca218833107e493c10e4051925601441878c3107ae108c00a821d254601c21ebc051125624d2187c71100a21da44958713126a108c187837b07ae2bf44578ab687af03e408a82b306e231ba187c05112560c3c67e80f915bd0c3e028892b126a108c1eb8aeb15fa468c2958597061d0f5e07c82b309a2165c29b830fa30242648c3427d95d62bf46838ad080a309f402887690e721bec906892b02be25844e082490bf2280c1228d6901fa445c00d8173069a288418786bb22d21e741cec35d17290c3e04c8db7089e0d747d9427d80a21da4495920d061e25844e082490bf209146b480fd003605cc1a68a2116222d6435d827c861f1da4495834f047b258407ec5f91ad20e7a028c7690e72014410e8531022a2584aa8907280a3014421187690e72483437a892b0e2603ec07c823f1db627042fc8a03048a35a400d81731db20e741cf910d144229ec31c895e818708fc06140f381ee0872028c6b500a20054038821c80a31da4906866d125603ec07980fd01f2014411f823d1db60d4c1ae8249048a569401e405185f219b43b48051047e094c11e8edb162a0d4c6b4951680a31ad427a870f0a56165cb23830f2476594c66688c709a2014444b85ef07ae250c34789308a7f13d4387924f108e22ea299d2770b49129e08a8fe682c313d43d981611845075610e852b0b621da4389823119da15640ea8dcf13f657e46c885972086467c07d83cf079629dc3648adc87633a547a685211e7507562ac82310a560ec434681d514062c0c2cb823f22450ec62ac8231042e087429587690e261cd437a871722120f1c4a38a5525da1b2441c8a7914ee21ac30941d5843a14ac34681d524ee40147a641d589ea14ac4a3810115be165c1e8919e839b000c9a141c58d6645ca0d7c5d50941058e70f821b0aca48e2092c8fb2a3e04940ea416189a207f204ec5ef0139041e581810714ed04dea6a8417201239ba057c1af1579016e457813708c213440b086b90d6e16c42cb80af02c6169484c8561094e07340e2805b16fe0d74712405b897a13047188e2d00ca01541d8805a894f16c40b1813708c24264268815f074a37920b1c5971b2505862cb85b12bd2376c466885f0b7a364c0af9099114e38e426285ad037237540b081631b5e3d6c6d240af8d66376c2539099015e38e2253ce3b296e38da09bc1370e1a165c6ed86b32442026209bc137094e34bca5d84f525f60262253c5970d66247c6ed41378bba1a9c25383e12ace14cc347826128161c0c09b86992c8e231c46687f1106a217cad0853f15da1ad42c285970b62582c3c4960e8d331614347940b0bda1c0cab3826107c21a9c2cb85b10d3257a446388cd10be5684584906310121e262218e3b131a089234cd5670fa6546209bc4a70bba559c2cb8699026e351468f86b3276d1a662d885a50bba129cab382610b2e1ad4b238e3b0f1114ce2ee84a72ace1a641459647118e23343f8883510be14fcab386990516591c4648869289634da253c35d25fa233442f95a10a66) (ReplayFast.packedGroup 6 0x1f4808895f078a24d203eca7b0666045425385191fc501ae118806b118a4042035c115068a38fc2538fe10a620a045c0404d82321da402881590b120894026821d13420e44035808512aa1a9c5a29083022101ae08c8051009a08743b481590b1208944d083851d1607941ca806b01aa049410589c503d24a9c495824510de006c047807c83d307a413d41198232042213dc11524ce263482941198ed205642c4822500d60354026821d069e1e740f181191f6a41ec0f4d2671f6e2df20acc05102b2555c026821d002a14dc03587690e2636440f489a1070a0e541c88e8b051a043c04c86a704620494781820b1dee0e941bd879510de131425e827b1d7d0a363aa858d0b0a48bc2e341e9809a087400a853703d226e408441e98ed21c4c084837b009a00540ac955706cd0566026821d002a14dc3b4871302b216141da81e906f626e4146836780d6013410e836711262de21b3c06b0462013410e853706ce3ed4110811506e22fd21b3c06b00a20e546f894ed041601f2146c05100d6013410e89a1070a0e547818e8b05be21ba0f4c05102b216141da873f009a087400a853700d6042414689a1021e0e140f4922b0d4e1b1411884a7220e0d164af8221226d0a36028821d0a6e0e442cb9043211a048c86a4159809a087400a8537051901ae026821d24ee01ac00a853702b20a3699c8f4c82b314cc035d2770d560d343b48589085208940ac404d8ed201ac2c48225009a49dc27f815982b2137c0888a7700064d9a0acc0510ed250342f592a10b5e0e1425e800e809b1da40358589044a03540ac828d009a4a9c6198e7f09be16440f28333068a53fc9b5801d07b6413a1a2c109087e40443368a84809b0d9c146815900d603543b480510b120894389846902220d142f2953f070a0e541c881dd1c06121423b80250416042402688ff0ee6081423a90110772088c2cd8bd288eb01ec3438a84840b04247f4820508e90d16035846906ce0a340ac80d50ed2162411285912416042419989a1202227ec89b82f90d0e0d12234c367051a056403580d50ed21624112940d0b22042419988a720210cce1118333075a40e49e44367851a01ac2c487691c6a0d9ca0685eb09824d9c0f2934d27c90d9e028828d02b201ac06a87690b1208943898ff326b21c5c45c800310421cd417b866d257204944fd83ad060e1f8441d8345226e17745744345860e1f7c43589fb101e474c5df8aec851b01ac389879d06ee0a34b1480032b0a492c24594da851b1da40358589044a03540ac879d03c613541bb87132c560a3438b87350cda13242c881112496122ca6d8a5f1f6a2c1476788ab101e1204234803c851b1da435b869326d200947c693ab2a0505663b4806b0b120894389808512aa1a9c841811124960562112cc832aae17920acc05100d6035408486a70ed2508c394858912aa02148418713022241eca9f8397072200942f589a1178209147228e6109c6006c016820f06ce15cc047822502b20a32112c9fb090223c435988e11ed103562c487690e2608c49dd808512aa1a9c08e90830222492c06a41119b2235b428e8d8881ab0144963811d01aa18a42c486a70e9625543b480852106280c389907b2a7e0e44aad85eb134212244fd88610ac9035602889550d4e16243b480852106280c38987350dea29a49258397041101ae3b4806b01aa04444b4823082231da406a883100d60894241811100a235a41c183450282047c2e090f721b60c4482a41118ed20354241883100d608949a48345022217065478a212b8e14ac3ef8ae91512582457544838d4e1a3ca114111851a087c4af902704a2092c822901d0d1e24ac52340d580d608949a487690ca60354088848302b2405c49a807b07ee08fc87f844f21b5120e042828d068b0ccc1d68f5717b10a3680b90e9040b0b7c4af4111a692089403580d500a2194c1ca81110cda08143448141023e26841d690170c2244da102d34900d60144329822501aa35a42f9812513f607fc94084031d92056610f895f1ced044602883950ed21cd438b81110be62682088c9fb25021ae206ad28f0ed208c404284010b8101ae11293490ed229fc088820502b21cd406a87170802280c035820998ca1e34475406ba4ee1da439a85a50e2e1bdc02880d50ca60d341ca82092bf2120c03586b9133e410a104c0d529ce4e2467689fb023a26820acc205269229fc088874924ee0d3411280510ed21c4c3948345010a08b4314861d140608241ca838305360a34765815913f62684360ca3d117e1c220acc62929c215948c780d7023e23fc0ac88608413194c3b48029041117063298e770f1a3cea1a2c111040a49dc676811d0ca608262d28f4d1d2a04548024205840a1a340888a7f0e9249dc38980510e5208243478ced28c608d402186c1023a4d2410b834d044a0d142e046c1885a4cba2e0c5a50872132436081c3153240148498ed71ba621b441d885f1b0e0acc29b85c0953312347f446c18b4a1da44d083a3200a0d4c8828fe8868b49dc2d280510d1e33b408e868d072a2684802834508723fa4264848da26e3ffc49a4345885a1b02102d34914fe044493b834d044a01443b4873501aa1bec37b87172816280c88494ab19da0f1c24683e309060474019899d0efe08141ca838301663cb41a289a1007a490c0834101a26e)))) (q (q (ReplayFast.packedGroup 6 0x8fc2b290d9048d014e0288109002e0134029806b118227ec03d89a1072a0e4406389311fd901ae08496652766091406480251ce60822029c0510212005c026876900a648f4b32824500d627ec35c83f71b7a39ccae7895b072a3cc447381270bc501ae028804d134204941ca8e732d19014e03581070212280c029410780a2042403580171182049403d820b1ad2235c1dc8b7d0203574c5d9405380a63f72035c017118227ea029c935047e045482f905b20b23dac0fd905c808b1d3419f401780a201142c581090b061d643a492a7009a1da4389801700d6014caab85c5040226842d3866d0e521a3c54b81012a9e10e40ae8107024f06e40ab410791ce041c5378a790a8a29c2080c21d04020424a7f936b09824cd400e8091150a256415f8e6480a701ac00b80450b06162c3ac87490eaa4a9c02680510bc61374272805307064b5c2fc802503e2238a029c109009a1da41d1920700a607c414696811cda1d7473c40538ed20e8c9038d6902120134029828d024e508c21e968101b2057408e40538ed20e8c90380511ad21324084866d0e521a3c2198053226e24d4b4083252c25014e3b483a3009a1c4c7368e7903560364a2f88bf023e1e2c47391e1028238fc6e682791d8e398c02984ad09510366a9e85210a323f9a035c017008a160c2c58749254e014438985d700d6091472280d5041e343421f87290e1101ae0288c83072a0424471812511f61a3c080821c802f0144022858b02124a9c0268a03002e0e542eb806b088210fc33488eb07ba25144bf407d8cee44b2035c21702121a3c2ac8947087225144628942802f1da4028804d008a01f43ac801700d60e8a03ed2a70b8a169c3478559128e22cc21c406b8b06234417a82db042e162c08487590e921d5495387130bc6132426e8995240e01ac2ac8ced0cd2101408e93370cda1ca44d08a990c12087498582f7150a0c2c3ef87830d661b6a035c5e3254e280c10b81090d1e1cd437d86f7067a0d0c035945f023a0364094812700fa0d748dc41278212446c49a8e7881b3042410e803d252a1f6442580d922362b7c5758b0929222bd206cc11d28be4c2c03e956b09f501f606c8519034101ae08489a11502087200bc051254e280c10b80450b1604243ac87490eaa16c4026837306a60e0c96b80171342087403585e309ba1394244874d268e00f494a8de705f61f6482692b106560964158958704624a3c3478405124631944948a9d1d1e12b437f406b8b064a9c2e281bf0b4e16bc34784c10ab20c3a022d2a7009a1da4389822500d617aca6e85e517c613242728591040a0a040228217046233b4a55834d2b261e8414e83a306a606fc3a69333008e373c3348155220a2684279821d007a0bec33682d116090116140807d0ed201ac2f285eb29ba014411292a7008a19b414a827b004a0e3c1c1812b03d2049c77581b92af60422168c6e923a62c22093c05107060e3c16d8141266604240c8814d05a2049c7da821d0f4600f2093c3ad024e3c8c515823f06ba14c463742d19d4e0eb408a8e8084f71da413d81e8852b1da403585eb09ca4a9c02682950d6e2544122429580a20a0403e876900d617945f18225009a1c4c0128397053e1ab2022c281040a01f403592a7008a442213dc6b7202609120acce5d0d3a391a022c7690bca16442f584c929ba089402683ef26fe006c02289a129b609140ac8025240e09ec14642818ed201ac2f28be309421a3c1028051044a4a9c389910905024eec6e78a030c5626843a5837f072e00f41ae8650850301343b4806b0bd613942f28be309421a3c10292a72212525c39a86f7044a098414682810c5e0422140c9a129b60a02146c9111ad20b42140c21d2d0213b4a8c420580fa081434783dd087908163b4806b0bd6014400e92a70062091403e85e50b2213245f194dd044a1c4c2ac8025072e372c10284352b0a481c4d094db1222056413dd681202209347334205803a1da403585eb00a2089403e92a7006209142ac80250e2617945f183971b9610f4336958503d31da42f285910bd6132411289a129b605660ac848d2021056610e8223160901f63b4806b0bd613942f28be329ba0144953804d0e26056406a81f1005e0074085807d0ab2238c1cb92071b962444a6d96811cf60466733824d1cc901f63b4806b0bd60ff40ac85e517c61284947877680d74a9c0288769072a0e44035868f0e6a1bd4a4e807d02b2035494788e280fb1da4028806b03c60e4434787350dea52743758395070a0894953843f0b9e2754102843d07ba098434791090c561d74168406b83ca078c02883910ed20894953804d00d6044403e957d048a006c04888d70d5901f60288769044a0e54035802500fa08c2035c051023201ac10e81e3072a4a9c1f980d502b2156447d88e3126a44dc336823f04461914a224159a54e1da40ac411983c601441ca8769044a4a9c45c90131152091401288e311662764a06406b8ed20894953806b01aa04640acc8b3080a1374a06411980a2156409240d5848e02d464d406b83ca078c02883950ed20894953804d00d656ec04895d7004901ae953805100d6235c3b48395044a009403ec76900a20e441c2812b03ba0e5411292a7009a15644a381110872564c497829504c20b62035c1e300a20e543b48225254e0134492823100d6) (q (ReplayFast.packedGroup 6 0x239c01780b31e9a1604035405380a2005c01280e107060e543b488310ca60104042804d07d2396c01087170e6a19b42738373024a1f2c223805304f23a5475b8e5902be069c0e9404180421da4012804d002e20c4273808507d2014432980e10706010408e8125013901060288017004a03841ca804d0ed220c4273808507d2194c38980192bda5154ae885a51e9a4ce4849899f04464332010c0170ed200944188653010a013432681091b2218e4010818103124e74020810f005a5154a7794ec804301443b48025010a18e44188775009a005c27383e90ca60084070807d070602764fd8f251d2a0c4477240218ed2009404286391062005c3298d91009a139c1f487170e6a1c4c10580210c96230406f81a31d9e042ca18801b054a0b9c226407d8ed2009441887750053005c3298a2a804b005c026876900520094347865309ce01f404e82b3018e27ec22380d915f9031e6c380f910661f940638ce705f248d2063c0c72b0a0fac082409d8ed2013400b8029004a1a3c03e865309ce02744fd844701b209f456f40d9847e0fdc88e80212359027617c84e7022a223404e823f062e1f9c3f58bb110ee512c66e409d8f82336c84480f90eea40fa03ec65309ce005403e87c11e8d01f6b449652804b014401487290cda005c0268713004a01f404e821d151e364406c8c4901ce308a06cc09d043a013400b80290cda01f406c8c250b2e0a8a06cc09d043a005c547804d005219b403e86930ed208fcb2a8865176a0f1c0938ee6813b02748e1809d009a005c014866d00fa036456e8ae909a214acb2940d9813a01440268017005219b403e80250e521c4c5478d9101b233ec073c115047e134484480e72239036600b804d005219b403e85970a7d02760268017005219b403e809d1a5a2c0c2cb8160813b013400b80290cda01f4012809d15d6468c2958f46813b013400b80290cda01f40128a8f013a33f42688f46813b03e47fd407d802a0acc27a807d1a96342c57e822301f20f5a03ec25515f6361c17c8115047e5552012c0290cda005c02693a3048e3d9408f8025002a0acc27a807d151e2bec57e82f9044637ea03ec07d1b0e20e443592871a96342c11183d10c2d01f657d8adb013a2bf2012c04d002e3d9408f8769004a085c67682311b9e0d3403e948929860e8c4d0835301b242640ea40d995d251d4575407d80fa14dc2958ae9297a2baa03ec4b7009a005c7b2811f00521a4c21683b0804b013400b8f65023e4e8c12380290d2610b40129489096e01f454783b080fb005c02693a3043a091c0148693085a1324336802505b61b74444889110ce20d442f807d0a56107411190dd115901f6a798ae88053005c02680510ed21cd437c807d022204a433488e3071e068401482e702aa132484c9489275212cc25a828d087a0f1c0ae8fbb024a07941008f4f1e9a03649598a312d01079657d894b15f905563b48051009a005c03e8111025219a4471838f00520e5448f843f0b4e11041f983b311f24dfc00a812503c904a632983e909ce10640d1867d23421af4a5e8d10822335a45e08021048e4e8c21f865322a901f63b48017009a055403e8021048e4e8c21f407d809a005c0aa807d034204444718129251e4eec884811d03d216a49d1909918ca4ea410081fa83d3238c947843f0b4e25140f4852b22a906860ff81a0822301f40aa801700a200541598a21130e04a438e83471256004c0148109024901f60aa87690e6a1bdc37a8017009a0d34354947b2b2618b45018029022207c42d493a321324ea41d8820115fa08fc35a807c840314ac5758597223507ee4618e9483e31aa43b487350dea564c37b947b140605541a6802902223de410e862d07ba0f1c00b843f0b4e0fcc4a281e503d214ac2cb909683d32baca8c86770b2e471a0f2c2b315fe2bf427a82f90d6617d433b86408357165c1594029802e01343b4811f005202cc0d0d4890efd044600b8a8f022204242c385a51e9e3d3433b8ed682ab1da439a86f7002e013427386b913f6055450181290d5218b491e8fbb023a04420aac051009a005c27386b913f61da49e1923d2cca3eec08e8245024904a650193bb023a373c0884127804253e4123411180a226841ca968c820b021420091bc80d7165c5ae402181aa1c5c32b8734802f005c02687690042162c0f1837729ba01ac08294da80d7005c010858b0ed2078ca6e8225069e0ddc26a804d0e265614b14811124963cc427584af0f120e8a010c017009a008408f8c832aae027c05984eb0bc5008600b804d0ed2008438b80850e6a0fa4336805300d601ec4e5853b201501ae026801700421da404287170e6a19b40298109024e068c90b859f181d014e1f48109043a27ec029806b0a5a40d499e91ca80d72b5c3fd8ae880a7087489b822329321fec56b4021802e01340298e350806113c94884011fe6028c00e809100d600844fd823f1dc900860849267004101ae084893500d6031c08340538212005c0268053126a01ac08381278a76129a083cc172ba6336a063c53b1ced01ae49a821d13f62b7c57582f9079614b4af54053802e013402980c713f601ac1fb9665048a08fc77040c780a2005c029811102121c4c4d083950722177c063862714060822063c0510212005c02989a103ca0134092939f048d01ae00b804d13f6) (ReplayFast.packedGroup 6 0xa849788f5d1f823f4c90181e4831307540c480ab0252017c031872103e207ec7d5845b0252017c71f806309661e3c7d48f890b6a0acc48480f9002907ee19c818b0f1e116a0f8c12901560754390920500be062471f87410e26116c25f878f031607c419d963f0e2e288c1248181200a421407c933883e3017c0318fad03d33eac3ae8fa283ab04a402f818901560d4403280631f4e373419c8fc103aa1e3c0ca8f8f03d20b547e741e980c2019402f80630eba3f4c25c8fcb0b6a28cc7998a4883ab04a402f80651b9a018c7d383391f82051405581e8831306240ea41e980be01940318fa71c1616ac7e981e58eba3f3a0eac12900ca017c72b41898156561422e40ab82520d442c38189029a06443c7805d029a37340f2805d015605346e687852b0a1e840ea41e58b0e0d440a68191162e11443ca81d58b0e0d440a68191015624042bd8dcf0e0e0abc4f8879083130624067891f1b82074e0308063139245bc04c41898b0e04a41a8806100be018c0f881d503a63ddca678f7b031208120e9c1f103a6075603080630cfe0acca0a870f26a106b61a882ad0556373c0d641a7935a3a944bd4129825202340d38a330b3607920d3c06503aa28148238a0a825304a40468587034e07ec2c38087011a0184032806303d207c41008209218a42b485f82cf27de551405985cc8413018403184d1136650543fc88cf1c850806046820109a208161ab89b284030d44389806100ca018c86290ad052e0a3c61e94e92166432436690b70e5e431a0fdcc451eca51aa0f8c06100c626b48b7897a83d301642c881e913a6031c4f441e980ca018c0f481a1141507a69e994fb104d07960308a07149215ac5194129811a069c09481d303ab019402f93cd018e209c4258e9083a704a40a68188834f019403189df14920686a028879119629320c4c06100ca017c03193cd104e4ac406389c9282a27a2094c06100ca018c4e98a0b280a411c4418a050ff20534a0a89b2813b04a404e413b899a56c428295b2825304a41a8813a83033e7c7ea863f1f8d05c6ab6958d06d504a6032805f00c61d0439f8dc702e2367c0948da282e3371c24a873f0e8202340b882a104ee003c05a845a82e3371c0f9806500c636e47038e0524c2382204ec76700ca017c031809d1b8e4be46cf8e0725ee20549309066813b00dc04e897b129e05544c4416b80ca017c031896713c6295c9f094072809027604e813a820b1f744d6409d869604141a5809c82bb08c410f9446820b04144bd894f02ab1c3c74b410580ca017c031815501f204144a989ad27c21f4443894051391055602f806311de23744748ea5024f1fd43ea93e0813b0184031895d24a226da01bc037013a049c1a7806500c604ec3a0873f1b8e35e46c58129ab1a12ea093c037013a049c00b8529025205840aa8983043a249c4a7959301ee160c9f9898e82ab049c00b85290ed605541a6815c82ab018402f892102aa23720b0cf911b8d05763898785259e057446c95a312050576030805f01f24fcca5f893d107a1ef49ef4155a4d64f7a094c06100be26240aa88fc824f018402f8127131223f40948155940224e2094c27902a9049e13c80170a521c4c093815d1306249c094924a82bb005c294812704f2574c46c8155869e04a409dc78519c504a60318c751b8d049e09387b724ae20dc09480fb248d04a67ec821c824f018402f93df01e605ba04ec127013a2532093ca63024e0d4c03280632831049e4d480370b16018c09389cd0e8204a42508a590cfa088c8898a628253049c4e6803722da0b6c0f1876b00c2019402f806312e6087c1418e9b0fa21b9c17b884b222e1dbc1628a3f272e207c2b741279d4a039e3fa80e190f2018c032940514c503669e08a2c806f0364070803701ce2472088cea51351039e07080d9006e28fc4d48a2d01f2150c9f9403781ce00dc08888fc824b155c00b4037806e0874088c065043500de0328061278221543fc88511056213c41b80170a524fcc3b4871300be00dc07d8ea511d223641bd93cd11ed04163f98ea481cf240c4c795d31425038606c8a511466005c29480610b364cac48440d981b2038448480e10ed21c4c07387852ba22362073c21d11fa018402f80fb020a4f7a070c7690e2603843c295d101ce04444cd89268223018402f81c901ee05ac082d5d50f6d039e030805f002a280449f40e185661da4389805f13121e140b895d11271036603280631352298c06c89cd1d4a50dc3fa40d994c602744a6834f14a2004c0a6806100ca017c03186b3018e50645078353011a02e41a08c3d1f09031e032805f00c650049e6409d935228b4030805f21ad01f6388959880d7023424c8e2a80a70984669405181a2139c3558498809b535475a4033806637bcad740299dd658ea012c74324e21f8c17d830d043e2e7a010c31f002f00943b487170e6a00a4325865700a227041058021009a005c41884e7010a0fa432987131b2223044fd81a30d8226847a38385072a0e4409d8e8b0512014c1e8801b00623cb432c405387d209042268289016202d435e85ad00e2165c8cb4041840646fa014c769004a20c4026801709ce194c01484471e8d00a63b48025010a0104676811d106200a2020c0410042014400b8769004a20c4329804d01c20e540298a3d28be047408f95570316))) (q (ReplayFast.packedGroup 6 0x2e6148b3100ea2e32004c757091e569ca7a81948003403c004803712f600044ab805f142d0026000800b129e002c004800100c2017c46e81c701ea05a43dd88051361002e028800b042e087c11080651306265c1668a23121e0262005c2dd00be018c14187d510063172004c001009200dc490892d02aa24e2000c00b0002013c00482b314660184032805f278221543de93df00290006004806100ca018c02c888110a601740008f330012019403192d1146d0006004804f00a21d9c02c888110a6017441688830ff21ef443c804902c200dc030806300d6276ca0a8001137628141a48b4480d70164440885310e20184032856d0dc222d202cc00900ca018c02c940500bb01840328f05147101664258d8f00d6289a027c04900ca018c027885110f250144a4404f8012012449e806100ca3c12005c009009200dc005892d009e24f2005c00900c2019400593cb0f6a212c9fb898f142603ecaf8400b801200dc030806500be25ec4ed93f710aa1ef49ef89d68013002c02c806500c6501444187f9001200dc0d34059806e002c024806100be018c4a489c913d250543fb87bb13fa0262005c051009205841a4805900ba01fc0048a490b061e14abe400980ca018c0d0400180160024000806100ca017c031846f286a11b41f892d102de05b426781c707b20974081407f8116031c03f89328117252450593cb277e4f4a03fc06500c64f2c3dc87bd10f202aa02ec059069200dc4f489d3006e0124028816100ca017c03194050d66031c44089df105a1d9c2c1846d08de527426484cf13ea278c2f085f12cbd016601b806500c601644f4940510f20fc44bd405980a21614024816106921aacabe80590e06141403f8a490b2e017203fc06500c650144388ff525a222d41a9870f02a640ac50f405980b216440288585009205841a486ab2afa012402ec06500c601fc828940480b301442c2804902c20d24355957d0af215ec0a8805d00b201fe4a48a49039e4f2c3da87bd0f76476443188050ebe0df42de405d8b0a15ec0a8857900a201240b083490d5655f402c859714910166229858506921aac02e806500c65014a0c86b310f621c41a9888902a6022c02c83e300fe126c47684c904d256e436c405980a201240b083490d5655f4045803700be016424d83e7123e22d202cc4c903da4e3436c83751f250146531806500c6385c38889a8809301443ea8049286a28b2028c04900a225cc01b941313d90146024806100be018c04e8051029a298c02c8f771b9a30f43598f8480b3012404e803700a2298c6c78879119627b40438a4b00b101460248a3f00a20384428409d8092273402480e7022101ae38788b480a30124030806501b1012601b809d0091013e1ac806100ca4fdc426950c8093012400980510092019402f806306d201ac027895306b244ec7e082e1229a0b1498a406b80c226b44ef92f50ff2233c6b0405180c201442c8806b135a4bd46fb8ce080d70124028859100d6049c082406b80c2018c094405180c60144035804f135a0da41ac913c809f01240358063029201848e6804e824f0d5c093414980c2018c4ab8129a39a254a093c06100c60cbc3fa87d500be4f82055c6a50dbe1d0a035c0490b2e01aa028c05100921c4c02f92f91f0247bcac5827302e202c40a5857704221c5c08d94ff144602ac0c081270eba3e6c31f8fbe824f3f242908f70815701241398275042602848d8806500c63df4508863302d64b440e94051809201448f7804900a23e04030805f04e646c413a80b50062084c5c58a2329fe02ac0a48127025218fc5208f74829351447c08061215242d412590a0825351447c08061024e18fc85286cf2145049e11c80610eba42f2055d0cb214e18fc86140518092018402f8063184e42c462290ad024e02ac85785b300a1049e024871300d6309c6e3806100c616d484a8785030d02ae03080630e6242aa035c06100be018c028c9df0cfe258c0939414809f49444bd404980d604a40278dcd00be01940318fa7009201447e0922912f90146032804f00be04a40558fd300a20792055c12900be019402780491b9a01ac05581b51ede01447e785210a363f147e693b51f8606240a490930d5255620c4c05f00ca018c9af8fa68293017c03280631f4e197c3278f9d1fa218347cc93c5049e3ec2035c0ab009204a40278dcd00ca017c0318fa7016a02cc6ce404f809202ac03580b5016612fc1b6804f029101ae0288049015604a40358c27031207a44de8ded03a907a6031805f184e06d47b68fab240a14847d241d586d600bc06e8dd7289e115a0c4c0b12b290526024836900be04a40318fad00a207a2035c049015655c403593ef009f05c4028812900c2017c7c1804f1f0901ae02480ab2ad9014605585a4809302ac094818903aa0144270804880a30d440ea858d016605142658192809304a4055818903aa018402f806300923ddc7c18269187a3e141b7804f8eba3dea024c18900920ce49c889bc809344040a48129015606240ea80cf0b1a2c5c02480a106420bac7c58235242a01aa024c149025202ac0c483510e260dec58b80511c562cfca468049009d014602e814919e61d040ea858d0e260dec02f847300a226f419d9245285a1c5c39182491251075658b805d00ca017c0318ff11f4e37341358269028a) (q (ReplayFast.packedGroup 6 0x16441a9868904aa2c84b2b80751c3a02546d342558d4e1d5c3a787470eaa5274a1980130bce4e841d14101ac22093c0d187570e9e1d1c3aa949d0d6622242a5810113f5093e12786b30d5650c47f788671112152c9298b7c849f090400b8529049e1b9c17c8c0d175a303a127c75524a6303412a824f0b2259f42318fea84ab1acc0a489c2849f30342218445182215e427981490de1092e33190f484935a2400a4241a01e090460d41658e220592120ccdf2ba6014211cc19b0ed62f344e3916d05ea054a11bc35d2c664572114c34f0331089e08490ed1396403210dcf61046d084e1a883ed07d23eec04680568423162ca654127824e5592107c4471e2503667d080d91b423eba106c34f189e55ea104c2cb2bc905860b08eea840b087459180f71839080615989870e3907ee6bf92c90a1d06ee2cb8cbe81c706ec07141f191961e0c9b241d58d1e44a20e9c72f0e623d3a0e8c34b2af9001e0ea8c8d03a632a40e88cad0e26001c65385ef03f61d9c0f886b52a5632542c482291ad62e8a003c1d3195208fc0038c9503a632a40ea8c8d1276222c43486b50cea191a0fdc1d3195207540fd8c8c800f074c65480071746094c5ff40078d4e074465681d319520754646800703e20d2421481fb995604a415941f183a632a44728c5683a31c6c0e841d383a607420f4c2270c21074e0f481d283db1c1c28041e983aa32340eb82b309a61a1c65581e58b2e59f20ebc6890e2e330a0eac1d502ea32b40eb876705663aac9d741d782ea32b40ea81d7254e154c654867703ca232c3af85910b36328c2c185e1099219ca0f2c877289632aa0ebc1d502ea32b40e982b30b2e57a446588cd0f06217c0eb852912da16ec55e8c950392224c59d93e918ad075e347873510621bdc654940b0cee590a0eac6b31955074e653922117fd07468078cac836b0d4c07841a98b2607f20d3d2710dce49f20d0c6b31a41066e2c48007094106360f1834f2496063c24a818c83130d745f5400180020ada0c3c0010f25060e00087988303000498b4171a90a1c7202cc71109a201620b6ca03153505ae1218249041a104a0b4c2d3058e05ca0b0d4ab0dd9056e11f85f682ab21342b341538d52001c9ec4151aa362dfa0a4d001079a58e20a3c3c714cd04f610f841a825312c46a841278e6655a2088cf3b0e663cfa082c6770a95040e6a1867d24a63522076c88f1e05039e5d887a5025d038607c94b081b7073c45840d99f4240cc13f90e0818f0eec1e1866a80a7237c78c8017018e154c3438052818f000446f8f19018e0d343b483a705d2527c6b48edb002e25044ca829b1d5a393c74482611df6066c05d8f1b0b321b2c789842b08623c3c1fc8f0c818f237c3b4834d01fa23d478c88df04c20d343b480fd1db6031c31d8f1a818f1da400b86d70dea031c14e8713072617542cc834d0ed21b5c00b82e91e32031c14e86f50e260e4c2ea80d9293e1bdc46f8261071203f400f80db19ea060c5c7929d01d9036e00b85d50ed21c4c1a68183205224d4a7492b32229036638985a529d22092063c34d0ed2237c05ec0fd128102ae07c80da813b08fc6a5408ba31618f48bc407f83a20aca037d2211a3901ae15984d119ed01861a780b106ca0514311818f03221124a43962680bf1acc5bb405d89a214ba028d52500a22c0410e8711275d01664b596112966222412886d880a3014453e821d15de593402c405180be0144563876b0b16078c030805d179a2cbc549821d00a22b1c1a78b0b15de0bfc0278135029a1fe4198803c80bb018402f8ae300ba2c2c0288ac7043a2be43b88aef00d601bc14595c3226a27ec54983cb099e0b7c10f90e3274243ea037c4f703c6162c1a789bf05e221f44408591106e214c26a85292b8901ae57c8aef00be1dc40288ac703c6162c1a78ae3161601aca56859128b25242035c3c713f648f446d82ff050e209a032c1e30b161dacabd85172121018603080ef160e014456381e30b16017c5718b0b15de0f44032806f2af604d40358af928e24994b3b406b80a22b1c0f1858b00ca01bcabd8b0700be2b8c57783d100c203bc58585f1043a1c440a6803d05f617a2032c06100be56149bf8b0715c62bbc1e880ef00ba08740328b2f273a088c7cb406595c62be43b8813d28e101865858b070be20144563805f15c6536c037806115de0f4401e805f15c62bbc10e82fb00a22b1c0f1858b0ed613d45fe877903ae209c264847080c30144563834f0b16078c0c7813529b601bc02f8ae31616244c57c877115de0f441c3967680bf000402e8051158e2c2c10e891900ca01ac549805f160e01fc05f806080bf0144563805d00ca078c1a7876b0e2a066435394e90dfa2be43198aef078e58ac02f95f480ff08740288ac700ba01940358a9316162c1cae480bf061a00f483487df0fb20bec3ea92b1050a056c195406b83c60d3c2c4876b1b861aac8f1808d154e513c17394b9028e4c82032c58900ba0144563876b043a3b8c0358a610e820d1c83d8b0700fe08a4084806480ff01ac530874100a22b1c1a3907b043a29f4ae48f2915dd01ae7719575043901961118dac80c70234a6d4061817a00f202fc52906ed017602e925700b101769cd821c80b31a5410e405185c644c4585404f8e1e1d0a024c1a919d2216c9f540379bc650d4a0787830a05) (ReplayFast.packedGroup 6 0x71c60081c7195e165c0e3822326b632d20f2c1c7020632c400b855315e634e468e899b1871071e0b28103038e30e41b981e5002a075c0b28c2b09ea07a403a821d0a76045461d83f70a4e4c0caa641e582ca08742d881e483d305940e38c39020630ac1ac8373043a0454ac889a3002907961ac81652672269c29b88a4838f059495181f12a9506d633a8074834b1ccc6cc4181843e0b7438893748207403c0814147a5520602081cc3f020635f40e3807b036a35240d28d090d521d040f4924b1a7e13440f28d7d038e01ec0da8d490d661aa43a081e9249634fc33b8687051601d47eb81471a4507a665b8d490d660b8ca6441b59afa31e46a48c3f0e16071c354807b06a2069468488b5113a25ac9589257042e0f5465b86b300b234fc2c5910d03c606d40a941c797ae13e461f41a5834a350c0f483e100ea1a1c6be807b034a350c06786a7038e1d04009924b196e348c3878d490d6617f45eb41c797ae35240e38c7883d33524359807b034a350cadf80cf17ae07a42f687050c02180c2558d2318f21c3c12d94a883d335f40d28d430d4e18b43368d490d6601ec0678bd703d21d04009924b196e32f444391d9149907a663c807b034a350c0678bd71a92071e7078c3e834b19f403d81a517ae07a461f41b386960764abc41a5834a3522088c4cf00e901ee0888a7317de2b940d98abf00f608720bac3cf00e9044680781b304fa044413b8c00822309f40e3811100ea05d413992a70f020d6412e427d84fa09cc589811100ea05d49538b6103662cf435a955c84fb044403a817504e64a9c0d989a304fa2d7c59e8b610e1a1ad413f8b3506ae4a3213fc27304fa06cc0ba811100ea4a9c5b089a316be19bc3b38275169627445a8427d836605d40888075254e09f46008c3b038e0d6490c427d8f0209da139c1b316ca32dc3c08c3e822309cc08881b304fa300461f81c70aa2200213ec27317de044420381b304fa32dc3688d23038e038213ec5511d3a09ce0888b2716ca154413991d516a10446140827d16c206cc13f840702ea14eca0883f722ee19d4088427d83660a0459e827f04fa05d43b380850f8a2d7a140c10904fa03d413f81750ece06cc73b8547000e071c79b89b105c61a1c63587ff0efa1f6c67b830d04ea087c5e3427f84fa09cc0848e6b0d0e1ccc73d427d8366300459381c7185609f4a9a8fd884fb30ac5f785470265097690c8c3a82eb05d412e8015036632bc13e8d392a6247d213ec1b3195e005413e95c716e6085c5e888b71a7a0f2469d427d836632bc3ed87ff2a624c1a12ec175036609743888165244213e46588ba504fa32ccaa082b484fb06cc45b82172b8e32d448287d884bb06cc600933913b905d60d9870b04fa05d465b825d1a7d09f60d98b3d05c644c45b1427b8a52069a13bc1b32c9e001a13acd7d0cf109ce07a80f916a106ce0d98273187e2d9413a81b304e6510461f427581f6348a139c68503661c2c59b41b383661c441398b5115ca487c8ed427389ea005c29481b32ba64bec53941b3964e0874a978c2a81c303840d942558d52005caac848714b9094e1598a750029090620a807483a31acc69b41a382ea473a0c4c31f291d041e3598d5680af373c02b40498a86012207bc0f7253d04062c5810680f70d6417c84f506121f643f08d751076144203ac07b020201d41208a530346488460781d10312160c2c58c111642166c81c89fa8313062427a870f03a201d41208bfb04a6041c5f589fb06aa1f9c3c387f123fa233c8e8954b0d360262129cbfb164227ec0e388851fb1062612081d10ece01d4389874b03122fac4fd82fd0a2637a43f38c11106a574412941858b2e0612024c59500910746120812504aa323c0e881a30b2e1c346ed86b31925074612a8bfb0e22074403a82411b0a0b3212ec8090ffe586212ac1d106b2090403a82e3260e44c43ff87db2c46068c16682170f9d07460e8807b182e01ec67381bb1921094e7ec8b2080f70954129807a84ab18dc89c82f92c221f9c4398a252896324a129c25306a218dc03a816d04aa097448d83591925097635d823f0c6e0984a258dfd2a81095603a863704a60d440b682410e261da4ae882550132304411f8d770d9259449848c0c84ab1c44120871300ea1da4ae8863704a60d440b6823f1aee27ec36495d319ba33249848cd4847b18dc11e4253a45a5944129965d16f9094e12986370cee095438887c32cad09564fd8bb30482005c03a87130aae361c4c3883d17221f8c3a0924b161d094e5fd82531741093e11f89610e66407a0e8c1250481041e3a081d080eb041c04c810700ea2fec3ab87550e9e1d1c12781a3293a32745be424f820e01d4a9186b30e1a4a32083c07502ca48840d187570e9e1d1c3aa949d09f22e8204ac5f10a1501d603a86a9020e068a03ac075012a041c0d18bbb04a60be45b98cf10fb21f944fd8241093e0454a148a08820f488404ac09900eb1acc4fd807513f20d7446487e90a2501d603a80950cee040608389fa812b01d433682410eae1d543a787470cfa068ca4e86a70bfe01ec04a81e3093e226ca7796650bf50256009809480f7090400b852900f637aca208c0e812b2fac27c8b9080eb093c0d186a70eae1d3c3a38755293a1acc120810116fa2fac60682df0a96222c443886923b2512ca2b8761182e))))) (q (q (q (ReplayFast.packedGroup 6 0x2c1a05cc1c11a9e01442a780b881ff321407f9301026e1f820e0c58b03c61dac0e0820100c2356c35990c1189a0be41a98f012872232c3c18ddd0ed6296c16d8eeb07060a7445e86d5049a43d20e0cc851ab60d3c0f18c4d0b1608da0abc91300d504de41d95488173344c268852f1ab501262d8827f0b1a296c024808d00d606cc0a6845f134a464405b838d08a202e2024cd31121a01245b84127989a13e45f0412186b24c1c6ad87fd23b250e207fcb0701f234c2074c6ab0b120752042c64b0caa059a026c127009a1ccc3b381210bce162483384071cbe042404286891cd65a0478d4085880e397c074404d8ece04842f3874901fe559402681372aca101c20093bd010904de152956481ff1c9c39594d2809b101c3b381210bce16243aa9067009a10049de9559010a1ccc074c1091cd636a44e581c4810b1d9c09085e70eaa55642c4906702120ad46d49137139619ec35991a6809b1d9c09085e70b121d643a4875520ce22e41df81d3009a0d4c19a80e9010a0ad43168da9226e272c70d4085805e047445c801d0e66523c04295590ab239ac11395110689021645c801d080e38d420180a30109013601787670242419c45c80310bce160c03585890eaa013405a80b307f6090c0ab80ff0e6639ac4b0893481ff101c37782b52d0203fa026c02f023a1d9c09090671172007401580310bce16243ac8755080e100caac813702ae070415a804d1e3a08741ac8a6b29d63bac11741c18e660e84a479387043a3c2c113822324b904de3aa9559005e047400e8759013e0704048833b026e1ccc32b83a11bda26742b44137aab20074018822f0ab20ab2090c4070ece170c09082c529a6559439593691c6a4d9c26083bd2b0a00c4015801d056a013410e82af05460a8409b82d51e3a0d6453594eb071e08bca778eeb2646181216ac1bf01d24052157cd8d1b32105c6c14121880e048401782ae858b1ccc20382c5024e4da49b386891172523c7358559043a44dc168c2231d8502160488084858b1c9c39985c3080e1d9c0938e3526ce13041de8d7f0546580c09bc34b17ba561485c818e809b290c0268137082e3ac2117c2c5045e20a2162c23102120ad489b83450d023b4a15fcd0d04e10ade1a894b481ff44dc4e58da90cf6270c07f91a4856b39ec26d8e748563154c03a801d055f4d9c093418d9afa0632155cd7d14d10a966be9424808f35f402342a39afa409206bcd7d01ad0a866be906a852b35f4ae842899afa56f2143cd7d0c1100166be8004850b35f41bf42839afa492a140cd7d115509fe6be837a84fb35f47c342779afa279a139cd7d276109be6be826e84e335f4ad4425d9afa1b2212dcd7d1cc108d66be92d281bf35f406f42259afa3552109cd7d1e7908066be93e683e335f42ec41e59afa0e5a0eacd7d2219074e6be8820839b35f41c941c79afa1d6a0b3cd7d0e1104a654a8b3301f22c72081c223279102262c2806a810b059c2328a6e80f7045456f406f9afa492c0f1800880c735f42c581e30ed60d34355827500c61b2404691912b7a453c24a8235197101ae03781c7010a32cc03d8caf00d601d40948cb4810b01ac03a81c700de2afc03d8caf0a9a040c04481cd010a577c34381d2839b01ac2ab807b83aa0734081876700f6162c0e3806f157e022403580750bc20214659936903c907360ea806f038e073465981030ece01ec2c58abf00d601d47f981e5844a28620eac06b00ea01bc0e381cd19662afc29488a3022a0fdc293884510ee423c65a41cd820601bc0eb80899afa01ac03a806f038e32c40818007079e022403d84cf09a6325c6578767115631641ae8e1b1969022603781c7196201bc0e3806b00ea001c1e7808881cf0c647444089838e01bc03580750cf643c465a406f80d601bc092810280df01bc2308103002e14a4035807b00ea162c044821d15ca0be43cb84f5107a1f8c5b98a8b15ee47ec57984a103f6215a044c06b020601ec2c5834f002e050c03a81151d121ccc3438e9880df040c00b852900de022460f8cf701ce2b62044cd7d0206005c03d852900d61da404488ab27d230e468e8af301cf0be407c811501cd02260ea834f03c61da40f292bb039a02220f2c58b09fe1aac04682130006566a0e6cd7d03c6162c1c192dd041a215c1bf8ceb091614f2044cd7d0b1645b40a081ff212207342d78089072e372c72a41d5869e078c3b48199019e215c95d838303fe07320d0d56900e901be08180170aae01ae081807b00de075408980170aa6040c00b852903ca06840f8807100d6452a0f8c103002e14a40f281e98566574c00a41a19c4e040c00b85290b2e06844208843106a21742dc806b1b0e25b460f41a18b2e068435a926f1a3d068635781032abe0fcc29181a083cb2bc456c84d10a5e2bda0eac1c7000e075465781e500e22afa0f2c1c726a507560e3810300de01ec0ea86f513ca2e940e384f9180101be081806f0aa6005c0e38c01254e32cc8e181e480df35f40f2810300f607a400b87690a5201bc00a9339043a30ac449811509ea2fc429288ab1082489460f406f83d207946be82f902061da403d806f200a165c84280f9040222ac1948d0280df040c00b852900de0acc578811504e101be08180170a521da4037899b03e2190c01e41f19afa266c27a807b115657f456c41e983ca) (ReplayFast.packedGroup 6 0xcbe35681270c323be2195c1b905ce0532010c02108450aee1d381c701920a7c15d41b5836a1ebc2ff828a865336241848d8c864f0124111809500210c9629b8184812f156c04b87368643070427c819e806f4a8c01b4317812a455c09f4311880e135a03ac41f00e90c3e21080748617102403a4309882201d217fc40f00e90bee20b807485ef103403a42f589a601d2178c40b00e90bae1fb807485d315842c742e78ac216ba172c5610a110b762b0845c85b315841b5406b8af601aa16ac57d00d50b162bf806a8587115403542c188a601aa15fc5a100d50af62d1806a857315d4035414d829a01aa15bc50500d50ab6283806a852b161c03542898b0601aa12fc73f00d505ae169816a808b0d1c022406183b20182095c25f0255099e1a582ac846b06dc172422f8e1e58da0e2c60b11e50016380800483370f1cafa4095a546066c0248127255e0714100944d01290716951819b0092049c957889f289a1aac469844323ee3bcc9dc82668337066c0e292a3024e0d2410086a9045e08d46a6806a846b049c14481d3046a44c2117c01509a207848a541c5845e1cfc0e29331056e160c2508294856f066c10093310382341400a422f83824cc40cd820100d60714a1a88bb10f2214c117429587aa074a117c12725461afc046832723d5066e9518197033601ac99896368337066c0e9822f26622024444928d1bb60d5c2c881c52a1e201c33682350da9065e0e08015024e5814a244037852a049c0e2933103820b7c0cb80370092080435391e72cae598410b866d25960a2a15ac67b00e909361e680748233242c521811902463a0c1268e84855f1ae403a42ad860658ba153c81700e9052e0a5806a808f403c02341d1a01e0742024d00f0091002e807800a80bf403c02f4051a01e0142012d00f00490a9680785d28517403c1454011a01e0042150d00f10250a66807921c852b403c8f94291a01e563a147d00f2b2d09f68078ac884f3403c7714277a01e520a124d00f12c908e68079582846f403c9194235a01e202a117d00f1355089e8078c62841b403c6804209a01e2f12100d00f185107ee8078ca083f3403c68741f7a01e28320fad00f169d07ce8078b6c83ab403c58d41d3a01e302a0e2d00f17f107068078c34833f403c5e7419da01e2f7a0bdd00f175d05c6807897482c3403c5cf4159a01e31ca0a9d00f1685051e8078b38827f403c5c64139a01e2cc209bd00f16b502fe80780bf27d20122093d00f01320be469b899100a1048680786b317cd045e35383df0d21041e480806a81ff1ad408340d3841609142fc95a481770b7c1718baa815b1f6cae3408d8d6611148ef86e30d3d01de1a58f61268901be14a806a80cb15e4035404d802e01d43aa874703c63b140378ebd13d633ac02682c90a3d018e0ff92dd1db1015e343807480ab0f2c03a403f80ae1d1c1a7803f054e36ac96c8d7a807f015c1a7803f0f9a018a01fc2e700ae00a4046828f1af21f340568d951ae61cfc6b8803f02f607cc6b38d6d0246401201fcd711b2a07dc39f806b0e8235bc977856308b611e423f932908ba4b5424e8d8d2696360c6cd83a900aa16d401f82bd02721c72031c7490e8e1d0465c84950321015e6bf834f00c6003c02b8749069e0e5414d82990321015e39f8d7b00ae133422d8d8d097e1b3c6cd40578e921cfc3a0808d137a563402b406380c61d2439f8741005209e41a78385041a0e0c94b83af027e02041498d7b1aee35e497092ab120e36540fc8b930e7e4b9c60c849d0cda0ae408b90931d464ce2031c217019e018c032800f070a0e0c94b813f1af64b84130868b1831019639f84cd2b5658f421d868f063d018e3a0802909ce363412481710a1e1cfc0358745069e0d4c1c283831bce04fc0698d7b25c208244839329240100a62c5802909421aa4067806304fa3b143b58bcd00ca08e46bf838310ad018e3b58029179a162c25086a9006a018c8eb900f29ee054a031c0290b1612840f182b70536018a023cc732aea30d2014c029008e00d46ee406393d645b40f1876b069e35c48188c531af602049708209120e4bc472a4047805200d403182e7008e1bd437e967900ee02b472a95c108564bc433040ad8e7e1c84ae6407783c62f8c26a40478052162c0ea829f053a00d4031804729b652e47dd8ec301fe3c32023c029063e00d62a980168053018c2c5834f005202b401a829f03f6043a01ac34f0b16078c3b580ad008e00a401a80170e6601dc6bd8d9904a235ca03bd16d015a005c0f1858b069e01d403183e9009a1dac0238029006a1cac399808104ee4b7423e88e3057e53ba01ac58b13d635fc14f81d480531dac0f1834f29b652e4085801b29de018c2c5834f29b6561405680172c523b143b581e30322145ca5c811b1d1e01d41f4804d2b621724023823504f200d44f58ec31c9e00a42df8ead1e2e3c6c76d8291017612740cf82c103ea3bc43798f10806b018c2c5834f29b6561405680172c523b143b581e30322145ca5c811b1d1e01d41f4804d021600d4023827902be1ccc38f88e302b205844e78383017612744888f1f00ee0b0c0ce8146815b018c80783e90f5e1a5c0568f3481ff403c02482232bc102e62968074809301440248b712a5e34c2024c04902423302024c1270172070402480ff189901260e08d4f0092)) (q (ReplayFast.packedGroup 6 0x6447b18107246201146f780a10582024a083c34b1d26495416089f319dd03fe04380c7052a007c1a58707056e48c4450962508b209b4361925512f201240c88a110c65031e3a0828306960a5405982bf03da01aa043c01f002502060ec857080670c8c00fc127012a007c1cc8048803f00cc00f8127019e0d2c35980950d5203fc2228711113a22ec45a925710a621c434f91eb0dc61b9412c91df060e04d410b834125fe0992022c34b10ea0d02019c01f0aaa049c1a58741029a0a54083949d0b221db415e82bf0ba23d8c0c88081016e09a41339231068200cc38386fb205e0b4c1628443018e582c145401f86961d04014801f029a0a54083949d2c5a011425e82c50e0e0adc156833f1dba00cc1c6838b010e1a62022c10700520a540a6845f134a58b41a580b7008a1d343ca81b30e0e1c14181830106823d8c14982c51ca6394200fc02918aa00a40678095024e0d2c00f86fb225e05240a583c702b6085427e81892b9611141a9859b02aa1d8a0adc127051617d4abf871103f2083417c84f70b2a225c46382a08297033c01481490d523f5c38c41498dee049c13e814916d219b40b7814b00aa057a0a4c27d02ee049a00fc01f0052049c067957f03f203062ca867702b5007e0148127019e1aa4145815d045608b40a4827d1fae208c34583c705ba0624222801f0b3646ea00fc68b1fae17fc00f93612b96099c94b80c0831307e410686b314cd052601480cf024e1aa40a48fd702ef0f1c0b7c16f03f21504297416f89fa111423588271096166c2b341498052033c273814882bf4964159415d851600a406786a923ae139c13e8148829749640fc4149863e14e42af9180820f0a540a6834b0232041c035806d0e060f040a44129a6de012435085f505161a8c22185ed0696053414a8129058a1c1c15b82ad225e04ec0a4c6a900663b74274863282770d2c0a6870724620cfc167912f0df2004c45083f5057e25e4362831d0c0d04a608c84430d4504660a6829505a903fe117820c802302e46f5400b8022002c07f81d509f204e207fc3470512078c0a68043032100463b581dd0fa5002e0af834704be0014005907b063e08c4008802182124032005c15f01da002c076815f000a1dac07f8021026a05bc3de93310e8503fe2c8805120720702076c0052881008614482d5054a04ec7f685e6800b0014010803504f10086002802101fe04a44af8279002e1754076810f039a0e4408c40ed800a008407f812912be0b7c13c8057002e176c2948757029241ec6d486b30a96222c3e3814b043e081408880ed1e2637647a5414b85be015c12b4149800a015c01080ff0252257c89b83d31b5104a60028279002e03a40d791371b52015c09490f10222494c102412982ea05240e2824d01ea2d2207fc0051b520014094895f04f203fc1a3805700421dac359854b1112222c443886710d24764adb9211287244dc49a83530d12127c83d871707464e842124129800a09e407f834700ae005c3b58129126a5a0411f891b06a60e8c1d08d690e661e6a094c02101d2001413c80ff068e1dac52e9137029636a402b86b30be245ac09488cb10ce50e444483531229052e02b87551b521acc2f8812910ca219c8ec888928ae4a4c369412980ae28540a4860e81ff001402b8279004203fc074812311ca0d7449a8a5d226e36a44c98ea302220812091c129007903fe00280ff00ae09e400b895f03fe050408f932702960574a62812282bb001413c801701de1ccc5218a1a829709e407783450462052c3998a43108e43e20a5ca65108e43aa091d681240e3c6a08cc2df1df903fe002805704f2005c294876b01fe05cc0bb835325ae257c48d8a6505be24d410e914928e6057207fc00500ae09e400b80ef0ed61ccc07f835325ae246c5218935043a13e44af922114ba44da07fc3a3069a257c16f8f0680430014010800c819709e489b80171afe0ad40d24021806a001413c400d84f2005c6bf805703490016077876b0b16536c0f1834f1d8a00a40c780050bce032c11a800d0e8e4be440a928b001e0064049851f05920634887400d81de0014014876b03c6162c1a794db0bce032c26a82830576122c04994fd0036003401a8733274253bc471400d8ed6162c0f180050bce03bca6d80290506122ca7e80cb01260d3c8f8818f00425704a2f8051148600340248bdb0cee0a2a010c76b0b16078c2f380cb00520a0c2458093003653f48f884c92aee4e84275916d09720d4c92486ad024e0084318866d1325010e1a781e30b161dac18f8ebd256e0aea006c00d02463ac43068ea6801b3a0c3068e8c800b03bc0f1858b069e063ca6d876b000a028405180c9094631da002c0ef03c6162c1a7818f001a0014a2f818900a100860da832e800b0d3c0f194db0b161dac0028d7f0575001601a858b0042078c76289370052536c3b583830e661cac42b82830086238c2fc827105a6001438182a32a65010e11880430d4e024a006c0ef0042078c2c5834f031e06e40148ec50ed63af41d1945f03fe0bbc60482c705960a0c86087330e5600d4302832b05ce00340a580ff051a046402b8206851b188411842078e66172476983ad1e82187c15840ff806a03bc0148ec503c6059c182801b040e401c776828d0232015ca8c80ff043a0eb401e81751a310cc60e0821f033d) (q (ReplayFast.packedGroup 6 0x54a5e8b2c815f002c00b8733006a0054084821d0a5219f427a80af0b22555c927884310ba16ec0e18a42815f002c00b8733006a00542cb8f52815701d4005821d164a005c01a801503921c3429495ac80eb087415a800b0c16005c2ab8589001e01d40ba80aa801f002c084800f09fd02ae9fc839a80eb002c00b8557000a14a404c90bb10ca21b48ec87a7103a1acc09780750a421d7a053c2f52875025643f801480ef002c0018017050a07943a5959300ee155a03fc0571cf501de03b812b021223ac734807f1cf60944732407f940608c49dd8203136a3f5a03bc12312be0bf41ae865104760c4c3f387870fb6233c92692fd0029003689987e11076005c29492828007002c001825f002e154c62a859b1b29000e12f8d99001a00fc00180771b120bdc6c191f11316581c406400d821200346b3400f8196359a001c00b0dea1b5c00783f3000600fc03f92d5096a110c9a192c928dd003e00583f304be005c6cb92d51b2a110c2b1800f2ade4b2401f946e812704349488f0e810f021c7a48f2f05ee3ce2043c08705f60c2479540879e6a0c2c79f407f9b32360c17d8d8c80ef0ca46cc406d88060682034c19500123ee202fc00b022a0be400b85290ed203e45d887a50fce04b49e3831480ab03e407040518cee07a402a853700a206146034051864a014202ac00b0cda015c33e9213009e14a402a8325180901560c280518156001a027c00b0e2e1cdc3a792130bfe55642138667036254ca024cedb148a542c28d92e4808f1d748c640459d1214747874043800e01fc05740378ce225da019c06900d9008e777801f816249fa005c00b003e008c01b813e804b001403b40238016007c09f82df0382010c1008023006602e40498055282e2222011c00b0382010c100801f09ea04fc16f93310046051444e9605004a597410b8239106e2224002828b0a2a024c1e395c28087002c0e08045027a04e2012c00b032d007e04a800b803e002c38887430fc60094159964903e500966658126803f03b4011400b80860094005801f008e0562021c023004a002c014896b064e033c021804781f20142021c2b303a2016410640258046002c014801f2aea04ec023400b8046009404380330016001402b821f061a184c3f1804f03a100960128023000a010c27c816080871c448a888af03390096998802480470124011804302a6074c124870f0e861f8c23d951302f603fc1134023808604a402480a700461c3c18b40238e1e1d0c3fc8809118e593c093814700be07d41ab947900463fd43b281350112110c06340a7824e1acc07f838100921c3c0218809118e222409486d50cda015c06d80a703ea57a4ab388190521029e024870f01fe202444488c701b60e0436c86d500ae19b43ff8129017e07dcaf4930713620d6c0e580a681b703fc19140bf8086206419682171e5202fa024c129024e010c0038137041a1acc0a580ff033e3ae402493310bfa036c336805710320aca094c1270252001c359814b01fe067c1708043026e4cc419891e48297001c11b82e32bc504f6a978050825304a409386b308cd04a60948043044e054c07f817b009e1f5c09e81d28253010c387889d24ae0f540a9951303a5029e3af859d030e20bc1884045814e0112021c14b024e002c0218155024e002c3888c9d024e1acc02280a7069607eca1a8d4d251a21e40a690650251055664e80068297068c0218711251a1acc09340438086074a05fc015266204e40e780be81d703ac1724149869e0a540e34145827e479409c413b851e069a090c6a90e060ab467a83b681370bd49b940818146028404d834f010205f208bc549040652ba086cf1906123c4a083cf0d06163c3a082c2c50f4201aa07fc09501fe059400340ff803e0254b27816502a5031e2c882d481530be41bc407785ea0052021d331116a476452681268067011409380a70016007c9988033026a0534063965b09ee0c82019c0450eaa007c03b804300660bb41c0834b0026084405380a9024e0c6c28090e10e0a0c0c1808331053226d4a1a86312b86450c43c87830cda22541454043803e011400980a70152078c07f80432b4d03fe00f8013000a002c09a814d08f64a8c5ea40c789f20802049c05702221b72022c0450126049c38788b523b22dba05fc01503c256b2036c06d058900ce01980868153027c0ed81451fc900ce01980a7003e1ab2019c741050600ca053c74f003e02fa046d28f022d002e00f800b02f6059409f400b811a021c1bb8529003e1dac05f8209024e0144663800a811b049c00f8171010e162c3b58061099202341a98363125e015c4c9408d8992007c043876b017e082409387410506078c1a583a305b603447f28121026a053436c88890fde21ec04640a589fa06a2049c01f033e0114049828b0d6a041444391d90b36541a049c09300ae007c0cf933103a2595a049c741010e0a0c003801f033e024c1a5832310463f5c1f28def03020702022c14d0089024e3a085550506004a022c741052a0114036809b014a029c054855502320a0c0864045803e0d2c02287030e0a1bdc1094045810e031c3a0834b052a071c0228119058a17443838191067e48c4aff80c9205e007c3a0828306461d04141801f027609dc1c08f08808b021c063874105060d2c14a81c7003e03fc03593dd0ba2) (ReplayFast.packedGroup 6 0x24012c1091cd5008e0058769231e4ad494c834d250205ca004c00b0012078c00b8557001600240f1802509e2008c01f80470b220acc1a7800f0ed2017c2cd8afd052a05342a2806b15f61be4b3640478046002c00481e3056613c41a7800f0e22017cb1a8afc807f002c00481e305661da413f834f001e017c56d4023801613c401287690012078c13f803f03be0d3c00b85290b2e320c0e185bb27ea21641a991d92a0e008c8c1907509a201ea011c02318aa0a540a6833f0e0e0b12012c00b0012078c0e1800f0e22005c29480250d5e011c3df80530e39011e01286af008e00240e1800f0e220154026805300790156007871118ce014e1ae928c809b002c00780170a520152023c00b004a00240ef834f0ed200447a28998804b00fc789800b004a01340328009002e014c3b4834f09e203f40368063190610bc040804726f6434a023c00b00121da40f1834f073e3c2c14e806f18aa011c78b408180161da41a780fd1db60024007856907123c2c168800b0012078c1a78769013a134411e835d18d101b600481df03c60d3c00782310ad20e24177801f00d9018e0058769069e014c27880fd004a002400b8d7f009a0194007858d0022043c11880630ad21eac1c4806d8496088c02f93c880a70094004804d00ca00fc0f18f1300a60044118809b1d850196005834f0ed21a3c6bf819900a7002c01f800903c6070c00780170a523c4c02a82b309a21fb2026c00b004a00fc00481e3069e1da4026868f1afe0664107404d8016003c00481e303861c4400b8529244256b457d4025809a00240f1834f0049013600580530012078c0078711009a01944c388af151a0b5c57f4065869e0194007404d8016237c00481e3069e003c026806580be00f2026c00f0e22261c4578afc807f002c1a7800903c61da40329269002e00fc21b80530dae01340bc86eb2866018a032c00b002e00fc21b8009009a05e436b86f903b2078c9c98003069e1da406b807100c90136005804d0b1a0d3c00481e30ed249a4259829503b24e4c74f404d8016005c01f84370dae00240f184f1069e1da4375804d24d20044089848b0326345410d80bc809b002c00b803f086e1b5c37c800903b2078c9c9806b069e1da437586fb190613c405a806d067e01340c98d150486166c88a406d8016005c01f843709e200240ec937b02d623d2026c00b069e1da496e839f053e018a01fc00b0012078c0924009801600fc00b80090052155a004c00b007e002402683e9069e1da41d393a103fe0e8495280170342155c9139585275901360058769069e0e841d38009007e4a94026923d2a2a4eb4009926c809b002ca62800b069e1da41d381ff001200fc9d0806c807f002c01f804d069e00d4004876907420e9c164814103fe0bbc064957b03160a54ac2939520fe3a7a01fc00b009a0d3c3b4803f01020aecabd4081852a002c01a8c5500e3166c78b404d801613c41a787690742005c0268741029a0cdc19c807100a61c9c347808102fe156407582868103002c00b8071069e1da41d38053086e10bc1d081b7213a3bac01a804d029a31543a084f100120aec1308195098e561416e40718016013401a8012809b002c3b4834f07421dec1d3400980161da41a783a1074e0b241a9800f0b1a0044026803504fe532c0388135036e13640ff82ef18120204041810f01de0374004898505b2124c38e82b913c101c6005834f0ed20e841d382c9002247b2026c00b009a0492037c00b0ed201ba012c00b001e1c4400b85290ed24084159400f811a002c043800f004a087401a8015183a03dc591834f00e2165c27a8981002e14a43998115112607f4927959117da1294420884910860d7c1b088350fde1ea442e813103061ec49888295297e16ec71186cb029a050c825408d8016003c0438c1d004a087401a801500e213c4af94087801602640128035002a005c294805c80f317d4034c6b100f1009600580170aae0014012810900d201d6399807e80d3002c0128109002e155c0028e6a804b002c10e80170aae003c3b4834f0052078c2c5802513d63af46bf957d2742419c0df807503425454034407589824d9c9b89585291d009602b800b002e155c2c5834f02861ccc0f18029043a003c3b48a432b0a34541f588992c5253bc04393a111c5003e0058017001e0d3c2c68025043a155c02687330286015ca9c404d80160d3c6bf804d085100960058035002a003c089891f0f5900460058769007e0972007c00b00ea003c01280110d1e0cb450180990016087401a8015011a2c9461881c90cee045411f90cf19064182046c00b043a00d400a808d165a1ac4038408d8016087400b8529206d0046005821d006a004400a40258016003c10e8035002a01d4ab38011985e03dc595400f8016029c03a800f00221a9c166808d1021004648f8c2f170e015c16f8011004a50aa007c00b014e005c29480ab001e005417a879e81572974005400f8b12003a053c00b00ea005c29480ab185e30c435382eb014e00540028589021202ba053c597014d02ae02b821d015654bc59640ab8016005c2ab8589000a042410e807505d602ac7ec8b2b0d4e02be8418e708157002c1758005002e14a43b48839106620f440d883f0f520c3c29193e3026501d60058075043a005c29480ab015e40dc00584f1006a)))) (q (q (ReplayFast.packedGroup 6 0x1ce4005403380022dea018c72d001500a60008be88047000477f40218002053a00bc0010631004e00081508023045410e400380062c92007c2890bc100367dd903b00161c9c30d80de801300040288f18800b00c46f7826b0a69000e0008007000601cc159400380060004386800706b249ea001c00b0002001c1ac8003185e075c48d8c308007000c0028001000e1e0457440058002002c0eb8001000e0b8ca8c94c88007000406280068003002c00b80090e66000c00680230ed20d3c0cc8005001e004c354803f27f60a5400082b3002233fc0608cfc8023002c00b80090e66000c00680230ed20014007801327f60a54010800105661344052400f8016005c0048733000600340118769069e06640108001000a0acc007801118ce13e42688b9527f6029414a40118016003c000801700121ccc001800d00461da41a7819912d6085c1f8887709f2004467f8bbd289622dc67e40118016000400282b3001e13e4388801700121ccc001800d00461da41a781990e861fe43f1896b042e14a402c87bf0386546401f88b70eaa0e74078400d8016001400b855700160034000800f004200a407a8b49000a008c353801101120be41598009002e1ccc38880348053002c00782f9001a002408480210046000400282b3002e1ccc388802916921a9c0088089006600d6a0585ed02c500a60058021000200141598017001e14a40e491db0fc21e9c099400d801e00340269440801b118401186a9007e00a40058005069a005c004873300061da4011949d05d21aa401f81090002003c6388a291a66048400640298016000400282b309a2008400780170a5201f403c8b568043008c000800f0e2200a4010889d288221a40268aed28961aa401f8aea8043002c000800900522b5c01180170e66000c00787690042085c10f8a8915da4fec45b82952afe2baa010c00b000200a456b80050566005c29480210fc2217c01a896c8043002c007800100522b5c4b5803d00462dcc1868a8901de09540108aeb2afe2bb2014c0230002003c38884f91512361401d40238002008c0298ae88047014c005802300020014159800f0ed2224c50e8c6d04fe2d52011c0010052003c0028cfb0566088c56b80230b2e4d6cac440298016000400282b3002e14a4014805d1a5d00a60058001000a0acc26880170a5200d401485b8806b000400281aa8053003c341885a80470454005867d001e088c00480170e66008c676811d1d31008e00580050012005c399910320ae3d9408f4005801600240238029021200d40028022808f002c01a80470016012c01a80050002003c02a8ad700ae044402d8a89043e184c3598aec80b7002c002801700121ccc001834d00521aa408481f1208101560058005002e003c29491330fc21e9c811404b801600d4002801700121ccc001876900962d14326807e8097002c00b80090e66000c0748035008f00041188057008e040c00740118016005c004873300ed0036005801700121ccc001872b0c6e19dc12d824e8003002c00480170e66003c006800501f603e4008804b069a0004354803f02da01541298a6f12b629e42688677223e139c218862d1b5217b403440558016012c00086a900de003c00680f901de005c294819b00161aa400b80090e66531c1a6800f0c6a18b410b822d0e0a18044b5803d225e3d045fb83851c95000602a800b0022003c00680f9000a03ec00b852906e6094c53788d5226e0f4433e89f710b62224000405580160044007800d01f2001400b852900aa584442d841c8043002c00b80090e66000c3b481490eaa0d34004814d0042063c0c98707052e50ba02ac00b00960044007800d01f2001400b8529044619f44b5803d00aa2b6c64c802109e62eb457f40558016003c00680f9044625ac01e867d00960d3400880ef002e14a402a859726b62b8202ac3d1193213440a68295169a28ea025c011001e003407c8005009a003c025915100a9012e5468a8700960156009803c8097003c02c86b3152100460058009001e003407c80170e66000c3b48011009608a4026c00f09f2257a025c00b000a003c3b483ad12d600f413f804c8023002c0068009001e03e407d80170e66000c00884ff011213dc025804da44244da025c00b001e004417c871104aa36a44ad8a790cee4db201dc00b0012005c3998769065a00ea023c00b002e00243998ed2807f002c025800b092e005a019c00b0012008e03a80168043002c14a80330ed200440a6806108be26941628105058602da004c021001200fc49a800512c2008400489af008d008600594c509e2002402680230042014c02a82f51e250156002800f08960aca029d221001d00860058053298a00240108ced258e39aa010c0090041014e005804d298a003c111805300aa0036005800d001d01560078711294231b2029c00b001e088c02694c5000a014c07d82b300b631b2029c00b0012003c11194c5000a13c43888b6705ea0a9a026c00b298a13c4004800f0e22005c2948769068e0134111803f000a014c07d902116cd014e00580170a520acc17a852f1a5d013601f800b11be19b4a6284f10012003c00b8529000a013415980fb16ce05d46458a54809b002c27882f5001e005c29485970b7202b442d40238046002c00b85db001251f2023c169048d008e0118005007f) (q (ReplayFast.packedGroup 6 0x1544b0889301a600a200fc2f90f66014c4b0823f01a6211c720401180160034009801f00220c94575401f8016003400e8013003e32fc10e401f89ea535c154401d801600342cb80138566004c00a80112ba62bf2009c01500ca01644c3896101a61c72008c23f06b2004c76d400f84620eb406790e0801b002c008800f007e0174084804f001a40b47fe86770071004e2fc8f0a8023004400581091cd6003649a8253047e3b6c123800d0b2e03e2008c00b000a00740188109003e44dc33e8013002241da00fc05d205a00847fe401d80d200f4025801b8016003e2ab80048017002c0848e6b001e01cc052800b001a44dc009801b0439004e062809a801f003c00280770026007c2014013800a002c0098935001e01dc3c680c322c1006e0058a651e1601fc06d401380160092007c00b021239ac006c359013603a407980068017001403b80730026002c006801b012e003c06980bd11e9006e005800500ee01cc31283e904ea0a0404080c71df90036009800500ee006c78981a1001a38d400e85cb00e2046200fc09d1e1500761a5858b00e6419c0ab818f098206e4173401b80260d2c00580050b1601dc2e485db00364d6425a801d2b0a098c0ca401b9d123c5c2908f0e8027018c7858847022a038a007c00500ee01cc04b8092801b00146bf807700e6561400681070802489c03480970cae02d405180610c9201442b4400d800a345403b80732a2a40ec00682ab014a09144a040058036004c03d803f001e247c33684c9000a52ca009c0130cda007c4e08f1b000b008c03c800f0992001435a80bb1c1a50aa00fc0050036004c01f8231004615a2009cf15003601e4007807500761d4c37d802707e6146400f8edb005612dc009939301e2293c0de80488057008c03c8005011602ec8a3401f9e2a009c28c851d00f2091ca9d801f20e9009e01d86fb00ea1d4c3a78079000a009c05d802b048e09142fc80d517822ee400f938f01de464c01b917a8057008c47a4027804601e48a280d511e9006e00d80f680470014023401b8036555c7448f150a3a003c00d85cf2aae3a84002804700f23fcc067914480370014023807900363bf417580ba8037003c03c8ff322f245dc03980350df2146c07a859b20e2175ca2f806a801f01e4789801b004601ec01f802b00e616442cd800e80473c4c0138023007e10fa011c027004600ae0028231008e00ac06390e113ba020a015c005008e086405d90e104422e22013c005008e03540138405251e15a2013c4c30982027406a8005008e009c01f88f4804f3c5400282310496020c9b983590b664592011c00504623c542d993730a3243ba002c0050082008c01380b3016e046c2b488f5007e33b2013c0270046517c0028079023a047c01780e5016210143c886c71e160ffc0444027a5ae008e0208079000a009c04e80231e2a02342028044804f02ac0208079000a550c02f8405005600bc00e809900e601ec01a803f0df615640858ec11e16211c29a856900ce28bc0134099aa8601e402f8405003a00bc99a80051db6026405685ad22be3c5405f810b1d4240a4286823f15d50266aa1807900be10140208005011b23d42b4803f0ab1017eaa180a3016612d42608f1324f2023402f8ea11e2e3c2c2d980ae811b130425a80730bc617842c5809880cf02dc05680a1019a03447508f1300ce01cc989956080cf3c542d68067015d009e05b80ad1afe001476d807913fe009c29a87070df600d43a7875100e603242d6827320520374af340498172022430a8049007e164410c808c817341bc8b0851d22c502ae03c826080cf16dc2d990d0808301e400d8f1301ee01cc02080ad01ae032c13a8f0b00fa02e478a404180f2006c7898ff301b201043498629000a15a2020c07b01ed006e26480ec800b03ec10580fd000a01a40558035008252ba002c0fb00ce09142fc80d5178254ec00d80051e1e3c5407f8f0b0d6a022207fc51d20f103f605680b7189503ee10588d700d202ac01a874f0ea627bc08b40d981b23c5203cc06900f2012c01a807301ed03e600f82d322c903b607682ae81ef194c78a40f58b22166c14480730bc903c600f93d081db03c407683ab1e1d03c678a82411e1903be8be875d22c103b617f8f1481b33c3c1788f0c810f03b406c8087228103b606c80872926459a06fc70f0e22000a028c0df1b9d000600080508087000402140eb8002245a01bc001006d03a6000855c81cf000413240bb800202ea071c00101cd038600080e2801704040054039800200e206ec0010359036e000937881af00043e440cf80022a0a065c00127210326000947e818f00045d440c18002333a05fc00128a502f6000968a816f000499640af80023a1a056c0011bd902aeaef800a814f000496040a5a8e6002a04ec0012a35026e0008a6a813300040f3408d800225da044c00112e1021e000896e8107000453640818002421a03fc001146901f60008f7280f71cf40054079a426002a03bc553001501d6906800a80e71d9c005406f8e4e002a036c725001501a638b800a80cb000465d40078002001a031c00106d1018600082f280bf00040f7405d800207aa02dc001158501660008ac080ab0004603405380022b12026c6890015012e346800a808f0004176403f8d1e002a01ec737001500ee39d800a806b) (ReplayFast.packedGroup 4 0x4d0c0028a3d001e01b40b3865b04761d4c3a88143003200b405880e12aae517c03580730a52037c004880910b65764264843b078e57d4003800300fa010c0544015800204740178019005a047c0588005001e1d4c07080e525ae02cc9a18a3d00da059c0088751028617fc36280130e9e33b465c4013805e0064000802d016203840599343013e28f40a0808f04de08cc0434011800204740178019005a047c0588005001e1d4c070806d25ae02cc9a180e504861b1c112861501123c2a007c001023e047401e8069016200b412180ad11e900360868f0e8017498ca3384ee80130acc00a8009012a059402c4009802a09ec00240018016003400880690002006c025804f007a1d4c3a88009001e23d44a080bf053652d2007c7530e9e082c08b82c71ac6039a004c04704624dcc07590e08003001400585570016004402580091e3200040dd821c80130044006800b003a0024009800505ea015c7898d7f09ce029c78c8031009a097400740138096013c910805a8013004400580090002004a004c011001a002c00282f51e2635fc27380c1003e00c4004401fa91e029412e82ab01063b0a00ec011001a002c002821d0002004c17a8f131afe139c0538f191dfa00c416f825d0065004e025912680230034005801d00260044003801f043a))) (q (ReplayFast.packedGroup 2 0x6404f80b1000a555c51e945f001e1d3c3a8875302860044362865d002a02440018665244e4ed495e84908007000408e802f003200b408f80b1000a003c3a980e101ca4b5c0599343147a01b40b38011227e1d440a185ff0d8a004c039874f0cb6000c005800c80070044000811d01ca00bc96b811f0166) (q (ReplayFast.packedGroup 1 0xb401780e52686000c002808504850016000811f023a4b5c0018005000228f405980e5005e4d0c0378167015a53942b4400380020474017811f0166) (ReplayFast.packedGroup 0 0x5c0008a3d25ae047c08e80b10166)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36522 : (runProg 6 (evenMask 217) (s36522,get4 s36522 0) p36522).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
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
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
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
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 51] [57] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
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
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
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
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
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
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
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
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h20 h27 h28 h30 h43 h46 h54 h56 h63 h64 h68 h76 h84 h90 h91 h106 h107 h117 h120 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s36522 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3616,Z7076,(R u1 Z4 1)⟩,⟨(R u1 Z830 1),(R Z4499 u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1815 u107 107),(R Z5344 u90 90),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u121 Z2541 121),Z6452,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z287,Z3808,Z7264,Z287⟩,⟨Z1088,(R Z4770 u76 76),Z1088,Z1088⟩,⟨Z1960,Z5570,Z1960,Z1960⟩,⟨(R u20 Z2682 20),(R (R Z6749 u4 4) u68 68),(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨Z462,(R Z4018 u76 76),Z7557,Z462⟩,⟨(R u121 Z1279 121),(R Z4887 u76 76),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2100 57),(R Z5715 u106 106),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2960 121),(R (R Z6832 u4 4) u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z689,(R Z4269 u90 90),(R Z7759 u28 28),Z689⟩,⟨Z1635,(R (R Z5198 u90 90) u106 106),Z1635,Z1635⟩,⟨Z2347,(R (R Z5996 u4 4) u68 68),Z2347,Z2347⟩,⟨Z3333,Z6928,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3666,Z7107,(R u65 Z25 65)⟩,⟨(R u20 Z877 20),(R Z4570 u106 106),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1843 u4 4),(R Z5366 u90 90),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2593,(R Z6536 u28 28),Z2593,Z2593⟩⟩,⟨⟨(R u71 Z321 71),Z3854,Z7319,(R u71 Z321 71)⟩,⟨Z1119,(R (R Z4792 u76 76) u90 90),Z1119,Z1119⟩,⟨(R u7 Z1984 7),Z5606,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z6770 u4 4) u68 68),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z4055,Z7626,(R (R Z545 u91 91) u107 107)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R Z4940 u90 90),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R u43 Z2207 43),(R (R Z5764 u106 106) u117 117),(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨(R (R (R Z3094 u28 28) u59 59) u64 64),(R (R Z6850 u4 4) u68 68),(R (R (R Z3094 u28 28) u59 59) u64 64),(R (R (R Z3094 u28 28) u59 59) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4299 u90 90) u117 117),Z7813,(R u7 Z716 7)⟩,⟨Z1655,Z5235,Z1655,Z1655⟩,⟨Z2429,Z6060,Z2429,Z2429⟩,⟨Z3417,(R Z6972 u28 28),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3718,Z7165,(R u65 Z66 65)⟩,⟨(R (R Z964 u84 84) u91 91),Z4644,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R Z1870 u68 68),(R Z5397 u90 90),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R Z2634 u59 59),(R (R Z6714 u4 4) u68 68),(R Z2634 u59 59),(R Z2634 u59 59)⟩⟩,⟨⟨(R u7 Z342 7),Z3879,Z7375,(R u7 Z342 7)⟩,⟨(R u7 Z1148 7),(R Z4831 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2021 71),Z5641,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z6795 u4 4) u68 68),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z625,Z4096,(R Z7688 u28 28),Z625⟩,⟨Z1497,Z4986,Z1497,Z1497⟩,⟨Z2254,(R Z5824 u117 117),Z2254,Z2254⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z6868 u4 4) u68 68),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z754,Z4400,Z7847,Z754⟩,⟨(R u65 Z1703 65),Z5261,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6232,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3470,Z7003,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3763,Z7225,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1044,Z4704,Z1044,Z1044⟩,⟨Z1924,(R Z5517 u117 117),Z1924,Z1924⟩,⟨Z2660,(R (R Z6732 u4 4) u68 68),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z3986 u76 76) u90 90),(R Z7512 u28 28),(R u65 Z422 65)⟩,⟨(R u56 Z1197 56),(R (R Z4855 u76 76) u117 117),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2069,Z5680,Z2069,Z2069⟩,⟨(R u57 Z2936 57),(R (R Z6811 u4 4) u68 68),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z653,Z4224,(R Z7734 u28 28),Z653⟩,⟨(R u63 (R u27 Z1572 27) 63),Z5031,(R u63 (R u27 Z1572 27) 63),(R u63 (R u27 Z1572 27) 63)⟩,⟨Z2295,Z5898,Z2295,Z2295⟩,⟨(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z6894,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨Z799,Z4446,Z799,Z799⟩,⟨Z1750,Z5301,Z1750,Z1750⟩,⟨Z2501,Z6316,Z2501,Z2501⟩,⟨Z3569,Z7042,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3620,Z7083,(R u1 Z12 1)⟩,⟨(R u65 Z847 65),Z4528,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1819,(R (R Z5348 u90 90) u117 117),Z1819,Z1819⟩,⟨(R Z2556 u117 117),Z6484,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨Z291,Z3827,Z7283,Z291⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z4774 u76 76) u106 106),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1965,Z5579,Z1965,Z1965⟩,⟨Z2694,(R (R (R Z6754 u4 4) u28 28) u68 68),Z2694,Z2694⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R Z4023 u76 76),Z7567,(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z4894 u76 76) u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2131 u106 106) u107 107),Z5730,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u121 Z2964 121),(R (R Z6838 u4 4) u68 68),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z696,(R (R Z4275 u90 90) u106 106),(R Z7765 u28 28),Z696⟩,⟨Z1640,(R Z5203 u90 90),Z1640,Z1640⟩,⟨(R u126 Z2388 126),(R (R Z6004 u4 4) u68 68),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3341,Z6934,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3674,(R Z7128 u28 28),(R u65 Z29 65)⟩,⟨Z883,(R (R Z4576 u106 106) u117 117),Z883,Z883⟩,⟨Z1847,(R Z5371 u90 90),Z1847,Z1847⟩,⟨Z2602,Z6592,Z2602,Z2602⟩⟩,⟨⟨(R u71 Z326 71),Z3861,Z7331,(R u71 Z326 71)⟩,⟨Z1125,(R (R Z4797 u76 76) u90 90),Z1125,Z1125⟩,⟨(R u7 Z1992 7),(R Z5612 u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2816 126),(R (R Z6780 u4 4) u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z559,(R Z4060 u90 90),Z7630,Z559⟩,⟨Z1464,(R Z4945 u90 90),Z1464,Z1464⟩,⟨Z2242,(R (R Z5770 u106 106) u117 117),Z2242,Z2242⟩,⟨Z3106,(R (R Z6855 u4 4) u68 68),Z3106,Z3106⟩⟩,⟨⟨(R u7 Z723 7),(R Z4307 u90 90),Z7820,(R u7 Z723 7)⟩,⟨Z1659,Z5241,Z1659,Z1659⟩,⟨(R (R Z2450 u107 107) u127 127),Z6104,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3439,Z6977,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3724,Z7185,(R u65 Z70 65)⟩,⟨(R Z969 u91 91),(R Z4659 u117 117),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1893,(R Z5403 u90 90),Z1893,Z1893⟩,⟨Z2642,(R (R Z6718 u4 4) u68 68),Z2642,Z2642⟩⟩,⟨⟨(R u71 Z363 71),Z3883,Z7391,(R u71 Z363 71)⟩,⟨(R u71 Z1163 71),(R Z4838 u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2030,(R Z5653 u106 106),Z2030,Z2030⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z6799 u4 4) u68 68),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z631,(R Z4107 u117 117),(R Z7695 u28 28),Z631⟩,⟨(R u126 Z1535 126),(R Z5002 u106 106),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2258,(R Z5833 u117 117),Z2258,Z2258⟩,⟨(R u126 Z3198 126),(R (R Z6876 u4 4) u68 68),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z771,(R Z4407 u117 117),Z771,Z771⟩,⟨Z1720,(R Z5270 u106 106),Z1720,Z1720⟩,⟨Z2485,Z6245,Z2485,Z2485⟩,⟨Z3512,Z7021,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3778,Z7241,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1051,(R Z4737 u76 76),Z1051,Z1051⟩,⟨Z1937,Z5537,Z1937,Z1937⟩,⟨Z2664,(R (R Z6737 u4 4) u68 68),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z430 65),(R Z3995 u76 76),Z7518,(R u65 Z430 65)⟩,⟨Z1222,(R (R Z4862 u76 76) u106 106),Z1222,Z1222⟩,⟨Z2078,(R Z5689 u117 117),Z2078,Z2078⟩,⟨(R (R (R u57 Z2948 57) u59 59) u61 61),(R (R Z6815 u4 4) u68 68),(R (R (R u57 Z2948 57) u59 59) u61 61),(R (R (R u57 Z2948 57) u59 59) u61 61)⟩⟩,⟨⟨(R Z673 u30 30),Z4232,(R Z7740 u28 28),(R Z673 u30 30)⟩,⟨(R (R Z1601 u91 91) u127 127),Z5037,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z5961 u4 4) u68 68),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u126 Z3303 126),Z6900,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z806 u76 76),(R Z4455 u117 117),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1759 u106 106),(R Z5327 u90 90),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2505,Z6356,Z2505,Z2505⟩,⟨Z3575,Z7050,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3644,Z7088,(R u1 Z17 1)⟩,⟨(R u65 Z854 65),Z4548,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1824,(R Z5355 u90 90),Z1824,Z1824⟩,⟨(R Z2582 u54 54),Z6500,(R Z2582 u54 54),(R Z2582 u54 54)⟩⟩,⟨⟨Z295,Z3831,Z7292,Z295⟩,⟨Z1106,(R (R Z4780 u76 76) u117 117),Z1106,Z1106⟩,⟨Z1971,Z5593,Z1971,Z1971⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z6758 u4 4) u68 68),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z493,(R Z4032 u76 76),(R Z7590 u28 28),Z493⟩,⟨(R u27 Z1358 27),(R Z4927 u106 106),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R Z2159 u46 46),Z5738,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R (R Z6842 u4 4) u28 28) u68 68),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z702,(R Z4284 u90 90),Z7778,Z702⟩,⟨Z1644,Z5223,Z1644,Z1644⟩,⟨Z2401,(R (R Z6016 u4 4) u68 68),Z2401,Z2401⟩,⟨Z3378,Z6942,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3690,Z7146,(R u65 Z33 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z4622,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1855,(R (R Z5377 u90 90) u106 106),Z1855,Z1855⟩,⟨Z2610,Z6653,Z2610,Z2610⟩⟩,⟨⟨(R u71 Z330 71),Z3866,Z7340,(R u71 Z330 71)⟩,⟨(R u7 Z1132 7),(R Z4818 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1997 7),Z5626,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u56 Z2826 56),(R (R Z6785 u4 4) u68 68),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R (R Z571 u4 4) u28 28),Z4075,Z7637,(R (R Z571 u4 4) u28 28)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z4950 u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u43 Z2246 43),(R Z5777 u106 106),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3116,(R (R Z6859 u4 4) u68 68),Z3116,Z3116⟩⟩,⟨⟨(R u71 Z739 71),Z4376,Z7830,(R u71 Z739 71)⟩,⟨(R u1 Z1672 1),Z5247,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2454,Z6172,Z2454,Z2454⟩,⟨Z3446,Z6986,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3738,Z7203,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z983 20),Z4667,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1899,(R Z5410 u90 90),Z1899,Z1899⟩,⟨Z2646,(R (R Z6722 u4 4) u68 68),Z2646,Z2646⟩⟩,⟨⟨(R u71 Z370 71),(R Z3895 u76 76),(R Z7450 u28 28),(R u71 Z370 71)⟩,⟨(R u71 Z1171 71),(R Z4844 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u56 Z2044 56),(R Z5659 u117 117),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 Z2897 56),(R (R Z6803 u4 4) u68 68),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨Z641,(R Z4192 u90 90),Z7715,Z641⟩,⟨(R u126 Z1546 126),(R Z5013 u106 106),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2262,(R Z5843 u117 117),Z2262,Z2262⟩,⟨(R u126 Z3202 126),(R (R Z6880 u4 4) u68 68),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z777,Z4422,Z777,Z777⟩,⟨Z1729,Z5285,Z1729,Z1729⟩,⟨Z2490,Z6268,Z2490,Z2490⟩,⟨Z3527,Z7025,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z263,Z3784,(R Z7250 u28 28),Z263⟩,⟨(R Z1072 u117 117),(R (R Z4741 u76 76) u106 106),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5547 u106 106) u117 117),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u20 Z2670 20),(R (R Z6741 u4 4) u68 68),(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨Z444,(R Z4000 u76 76),(R Z7525 u28 28),Z444⟩,⟨(R Z1232 u120 120),(R Z4876 u76 76),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2082 u120 120),(R Z5698 u117 117),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2952 121),(R (R (R Z6819 u4 4) u28 28) u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4246,(R Z7745 u28 28),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1605 u91 91) u127 127),Z5045,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2325,(R (R Z5972 u4 4) u68 68),Z2325,Z2325⟩,⟨Z3318,Z6916,Z3318,Z3318⟩⟩,⟨⟨(R Z810 u76 76),Z4470,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1764 u106 106),(R Z5332 u90 90),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u57 Z2512 57),Z6392,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3591,(R Z7058 u28 28),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3654,Z7092,(R u65 Z21 65)⟩,⟨(R u20 Z868 20),(R Z4562 u106 106),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1832,(R (R Z5359 u90 90) u117 117),Z1832,Z1832⟩,⟨Z2587,Z6516,Z2587,Z2587⟩⟩,⟨⟨(R u7 Z317 7),Z3837,Z7300,(R u7 Z317 7)⟩,⟨Z1113,(R (R Z4787 u76 76) u90 90),Z1113,Z1113⟩,⟨Z1975,Z5601,Z1975,Z1975⟩,⟨Z2731,(R (R Z6762 u4 4) u68 68),Z2731,Z2731⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4041 u76 76),(R Z7596 u28 28),(R (R Z540 u76 76) u91 91)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R Z4933 u117 117),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u43 Z2194 43),(R Z5748 u117 117),(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z6846 u4 4) u28 28) u68 68),(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4292 u90 90),Z7796,(R u7 Z707 7)⟩,⟨Z1651,Z5228,Z1651,Z1651⟩,⟨(R u63 Z2411 63),(R (R Z6024 u4 4) u68 68),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3386,Z6953,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3712,Z7155,(R u1 Z41 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4635 u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1866 u68 68),(R Z5391 u90 90),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2619,Z6685,Z2619,Z2619⟩⟩,⟨⟨Z334,Z3875,(R Z7358 u28 28),Z334⟩,⟨(R u7 Z1141 7),(R (R Z4822 u76 76) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2013 71),Z5632,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u63 (R u56 Z2834 56) 63),(R (R Z6790 u4 4) u68 68),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨Z615,(R Z4083 u106 106),(R Z7651 u28 28),Z615⟩,⟨Z1487,Z4977,Z1487,Z1487⟩,⟨(R u43 Z2250 43),Z5817,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3120,(R (R Z6864 u4 4) u68 68),Z3120,Z3120⟩⟩,⟨⟨(R u71 Z746 71),(R Z4384 u106 106),Z7839,(R u71 Z746 71)⟩,⟨(R u65 Z1695 65),Z5253,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6188,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3455,(R Z6996 u28 28),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3758,Z7219,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1023,Z4687,Z1023,Z1023⟩,⟨(R Z1920 u117 117),Z5513,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2652,(R (R Z6726 u4 4) u68 68),Z2652,Z2652⟩⟩,⟨⟨(R u1 Z398 1),(R Z3975 u76 76),Z7494,(R u1 Z398 1)⟩,⟨Z1177,(R Z4851 u76 76),Z1177,Z1177⟩,⟨Z2057,(R Z5666 u106 106),Z2057,Z2057⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R Z6807 u4 4) u68 68),(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨Z649,Z4204,Z7727,Z649⟩,⟨(R u63 (R u27 Z1560 27) 63),(R (R Z5017 u106 106) u117 117),(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z5855,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨(R u126 Z3209 126),Z6888,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z787,(R Z4432 u106 106),Z787,Z787⟩,⟨Z1736,Z5292,Z1736,Z1736⟩,⟨Z2497,Z6292,Z2497,Z2497⟩,⟨Z3563,Z7038,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z269,Z3801,(R Z7256 u28 28),Z269⟩,⟨Z1076,(R Z4746 u76 76),Z1076,Z1076⟩,⟨Z1954,Z5564,Z1954,Z1954⟩,⟨(R u56 Z2677 56),(R (R Z6745 u4 4) u68 68),(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨Z456,(R Z4008 u76 76),Z7537,Z456⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z4881 u76 76),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u57 Z2091 57),(R Z5710 u106 106),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2956 121),(R (R Z6827 u4 4) u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z682,(R Z4262 u90 90),(R Z7751 u28 28),Z682⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5194 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2342,(R (R Z5984 u4 4) u68 68),Z2342,Z2342⟩,⟨Z3323,(R Z6922 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u1 Z823 1),Z4486,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1788,(R Z5338 u90 90),Z1788,Z1788⟩,⟨(R u57 Z2522 57),Z6416,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3596,Z7069,Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3617,Z7078,(R u1 Z5 1)⟩,⟨(R u65 Z840 65),(R Z4516 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1816 u107 107),(R Z5345 u90 90),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z2542 121),Z6460,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z288,Z3809,Z7268,Z288⟩,⟨(R Z1097 u30 30),(R Z4771 u76 76),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1961,(R Z5573 u117 117),Z1961,Z1961⟩,⟨(R u56 Z2683 56),(R (R Z6750 u4 4) u68 68),(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨Z464,(R Z4019 u76 76),Z7559,Z464⟩,⟨(R u121 Z1280 121),(R Z4889 u76 76),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2102 57),Z5725,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2961 121),(R (R Z6835 u4 4) u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z691,(R Z4271 u90 90),(R Z7760 u28 28),Z691⟩,⟨Z1637,(R Z5200 u90 90),Z1637,Z1637⟩,⟨(R u126 Z2377 126),(R (R Z6000 u4 4) u68 68),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3335,Z6929,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3668,(R Z7108 u28 28),(R u65 Z26 65)⟩,⟨(R u20 Z879 20),(R Z4571 u106 106),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R Z1844 u4 4),(R Z5367 u90 90),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨Z2596,Z6580,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z322 71),Z3858,Z7321,(R u71 Z322 71)⟩,⟨Z1121,(R (R Z4793 u76 76) u90 90),Z1121,Z1121⟩,⟨(R u7 Z1986 7),(R Z5609 u106 106),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z6772 u4 4) u68 68),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z547,Z4056,Z7627,Z547⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z4941 u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R u43 Z2210 43) u59 59),(R Z5766 u106 106),(R (R u43 Z2210 43) u59 59),(R (R u43 Z2210 43) u59 59)⟩,⟨Z3102,(R (R Z6851 u4 4) u68 68),Z3102,Z3102⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4300 u90 90) u117 117),Z7814,(R u7 Z719 7)⟩,⟨Z1656,(R Z5237 u106 106),Z1656,Z1656⟩,⟨Z2431,Z6080,Z2431,Z2431⟩,⟨Z3420,Z6973,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3719,Z7167,(R u65 Z67 65)⟩,⟨(R Z966 u84 84),Z4650,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1871,(R Z5398 u90 90),Z1871,Z1871⟩,⟨(R Z2635 u59 59),(R (R Z6715 u4 4) u68 68),(R Z2635 u59 59),(R Z2635 u59 59)⟩⟩,⟨⟨(R u7 Z343 7),Z3880,Z7380,(R u7 Z343 7)⟩,⟨(R u7 Z1149 7),(R Z4832 u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2022 71),(R Z5643 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2874 u117 117) u120 120),(R (R (R Z6796 u4 4) u28 28) u68 68),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z626,Z4099,(R Z7689 u28 28),Z626⟩,⟨Z1498,Z4989,Z1498,Z1498⟩,⟨Z2255,Z5826,Z2255,Z2255⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R Z6869 u4 4) u68 68),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z758,Z4404,Z7850,Z758⟩,⟨(R u65 Z1704 65),Z5263,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2481,Z6236,Z2481,Z2481⟩,⟨Z3472,Z7010,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3764,(R Z7228 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1046,(R Z4715 u117 117),Z1046,Z1046⟩,⟨Z1925,Z5519,Z1925,Z1925⟩,⟨Z2661,(R (R Z6733 u4 4) u68 68),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z3988 u76 76) u90 90),Z7514,(R u65 Z424 65)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z4857 u76 76),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2071,(R Z5683 u117 117),Z2071,Z2071⟩,⟨(R u57 Z2945 57),(R (R Z6812 u4 4) u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z654,Z4227,(R Z7737 u28 28),Z654⟩,⟨Z1581,(R Z5032 u117 117),Z1581,Z1581⟩,⟨Z2310,Z5918,Z2310,Z2310⟩,⟨(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z6895,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨Z800,Z4447,Z800,Z800⟩,⟨Z1751,(R Z5303 u117 117),Z1751,Z1751⟩,⟨Z2502,Z6328,Z2502,Z2502⟩,⟨Z3570,Z7046,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3632,Z7084,(R u1 Z14 1)⟩,⟨(R u65 Z849 65),(R Z4539 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1820,(R Z5350 u90 90),Z1820,Z1820⟩,⟨Z2560,Z6492,Z2560,Z2560⟩⟩,⟨⟨Z292,Z3828,Z7286,Z292⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4776 u76 76),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1966,Z5587,Z1966,Z1966⟩,⟨Z2695,(R (R Z6755 u4 4) u68 68),Z2695,Z2695⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z4024 u76 76),(R Z7578 u28 28),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R Z1312 u28 28),(R (R Z4899 u76 76) u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2145,Z5733,Z2145,Z2145⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R (R Z6839 u4 4) u28 28) u68 68),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z699,(R (R Z4276 u90 90) u106 106),(R Z7766 u28 28),Z699⟩,⟨Z1641,(R (R Z5204 u90 90) u117 117),Z1641,Z1641⟩,⟨(R u126 Z2390 126),(R (R Z6008 u4 4) u68 68),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3372,(R Z6936 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3675,(R Z7134 u28 28),(R u65 Z30 65)⟩,⟨Z897,(R Z4582 u106 106),Z897,Z897⟩,⟨Z1849,(R (R Z5374 u90 90) u106 106),Z1849,Z1849⟩,⟨Z2605,Z6600,Z2605,Z2605⟩⟩,⟨⟨(R u71 Z327 71),Z3862,(R Z7333 u28 28),(R u71 Z327 71)⟩,⟨Z1126,(R Z4813 u76 76),Z1126,Z1126⟩,⟨(R u7 Z1993 7),(R (R Z5613 u106 106) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2818 126),(R (R Z6782 u4 4) u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R (R Z567 u4 4) u28 28),Z4068,Z7631,(R (R Z567 u4 4) u28 28)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z4946 u90 90),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u43 Z2243 43),(R Z5772 u106 106),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3107,(R (R Z6856 u4 4) u68 68),Z3107,Z3107⟩⟩,⟨⟨(R u7 Z725 7),(R Z4308 u90 90),Z7822,(R u7 Z725 7)⟩,⟨(R u1 Z1663 1),Z5242,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2451 u127 127),Z6108,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3441,Z6979,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3733,Z7186,(R u65 Z71 65)⟩,⟨(R u20 Z971 20),(R Z4660 u117 117),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1894,(R (R Z5404 u90 90) u117 117),Z1894,Z1894⟩,⟨Z2643,(R (R Z6719 u4 4) u68 68),Z2643,Z2643⟩⟩,⟨⟨(R u71 Z364 71),Z3884,Z7396,(R u71 Z364 71)⟩,⟨(R u71 Z1165 71),(R (R Z4839 u76 76) u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u56 Z2036 56),Z5655,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u56 Z2884 56),(R (R Z6800 u4 4) u68 68),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z632,(R Z4108 u117 117),(R Z7696 u28 28),Z632⟩,⟨(R u126 Z1536 126),Z5004,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2259,Z5838,Z2259,Z2259⟩,⟨(R u126 Z3199 126),(R (R Z6877 u4 4) u68 68),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z772,(R Z4408 u117 117),Z772,Z772⟩,⟨Z1723,(R Z5271 u106 106),Z1723,Z1723⟩,⟨Z2487,Z6248,Z2487,Z2487⟩,⟨Z3515,Z7022,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3780,Z7245,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1054,(R Z4738 u76 76),Z1054,Z1054⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5543 u106 106),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2665,(R (R (R Z6738 u4 4) u28 28) u68 68),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z431 65),(R Z3996 u76 76),(R Z7522 u28 28),(R u65 Z431 65)⟩,⟨(R Z1229 u84 84),(R (R Z4863 u76 76) u106 106),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2079 u120 120),Z5691,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2949 121),(R (R Z6816 u4 4) u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z674 u46 46),Z4236,(R Z7742 u28 28),(R Z674 u46 46)⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z5038 u117 117),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z5962 u4 4) u68 68),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R u126 Z3306 126),Z6904,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z807 u76 76),Z4462,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1760 u106 106),(R Z5328 u90 90),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2506,Z6360,Z2506,Z2506⟩,⟨Z3577,Z7053,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3645,Z7089,(R u1 Z18 1)⟩,⟨(R u65 Z856 65),(R Z4559 u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1826,(R Z5356 u90 90),Z1826,Z1826⟩,⟨Z2584,Z6504,Z2584,Z2584⟩⟩,⟨⟨Z296,Z3832,Z7294,Z296⟩,⟨Z1108,(R Z4782 u76 76),Z1108,Z1108⟩,⟨Z1972,(R Z5594 u117 117),Z1972,Z1972⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R Z6759 u4 4) u68 68),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u27 Z499 27),(R (R Z4034 u76 76) u117 117),(R Z7593 u28 28),(R u27 Z499 27)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),Z4929,(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩,⟨Z2160,Z5741,Z2160,Z2160⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R (R Z6843 u4 4) u28 28) u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z703,(R Z4286 u90 90),Z7779,Z703⟩,⟨Z1646,Z5224,Z1646,Z1646⟩,⟨(R u43 Z2402 43),(R (R Z6017 u4 4) u68 68),(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3382,Z6945,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3707,Z7147,(R u65 Z34 65)⟩,⟨(R Z913 u84 84),Z4623,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1856,(R (R (R Z5378 u90 90) u106 106) u117 117),Z1856,Z1856⟩,⟨Z2611,Z6664,Z2611,Z2611⟩⟩,⟨⟨(R u71 Z331 71),Z3868,Z7348,(R u71 Z331 71)⟩,⟨(R u7 Z1135 7),(R Z4819 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2007 71),Z5627,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u63 (R u56 Z2827 56) 63),(R (R Z6786 u4 4) u68 68),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩⟩,⟨⟨(R (R Z572 u4 4) u28 28),Z4079,Z7638,(R (R Z572 u4 4) u28 28)⟩,⟨Z1476,(R Z4969 u106 106),Z1476,Z1476⟩,⟨(R u43 Z2247 43),(R (R Z5779 u106 106) u117 117),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3117,(R (R Z6860 u4 4) u68 68),Z3117,Z3117⟩⟩,⟨⟨(R u71 Z740 71),Z4379,Z7831,(R u71 Z740 71)⟩,⟨(R u65 Z1689 65),(R Z5248 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2459,Z6176,Z2459,Z2459⟩,⟨Z3447,(R Z6992 u28 28),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3739,Z7204,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u20 Z992 20) u28 28),Z4668,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1902,(R (R Z5413 u90 90) u117 117),Z1902,Z1902⟩,⟨Z2647,(R (R Z6723 u4 4) u68 68),Z2647,Z2647⟩⟩,⟨⟨(R Z386 u68 68),Z3966,Z7456,(R Z386 u68 68)⟩,⟨(R u71 Z1172 71),(R (R Z4845 u76 76) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u56 Z2047 56),Z5661,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R Z6804 u4 4) u68 68),(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩⟩,⟨⟨Z644,Z4199,Z7717,Z644⟩,⟨Z1553,(R Z5014 u106 106),Z1553,Z1553⟩,⟨Z2285,Z5845,Z2285,Z2285⟩,⟨(R u126 Z3203 126),(R (R Z6881 u4 4) u68 68),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z779,Z4427,Z779,Z779⟩,⟨Z1732,Z5286,Z1732,Z1732⟩,⟨Z2491,Z6272,Z2491,Z2491⟩,⟨Z3528,Z7026,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z265,Z3786,(R Z7253 u28 28),Z265⟩,⟨(R Z1073 u117 117),(R Z4743 u76 76),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1951,(R Z5549 u106 106),Z1951,Z1951⟩,⟨(R u56 Z2671 56),(R (R Z6742 u4 4) u68 68),(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨Z450,(R Z4002 u76 76),(R Z7528 u28 28),Z450⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z4877 u76 76),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2083,Z5700,Z2083,Z2083⟩,⟨(R u121 Z2953 121),(R (R Z6820 u4 4) u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z679,Z4247,(R Z7747 u28 28),Z679⟩,⟨Z1606,(R Z5047 u117 117),Z1606,Z1606⟩,⟨Z2334,(R (R Z5976 u4 4) u68 68),Z2334,Z2334⟩,⟨Z3319,Z6918,Z3319,Z3319⟩⟩,⟨⟨Z811,(R Z4474 u106 106),Z811,Z811⟩,⟨Z1765,(R Z5333 u90 90),Z1765,Z1765⟩,⟨(R u57 Z2515 57),Z6394,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3593,Z7061,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3656,Z7101,(R u65 Z22 65)⟩,⟨Z869,(R Z4563 u106 106),Z869,Z869⟩,⟨Z1835,(R Z5361 u90 90),Z1835,Z1835⟩,⟨Z2589,Z6524,Z2589,Z2589⟩⟩,⟨⟨(R u71 Z318 71),Z3839,Z7303,(R u71 Z318 71)⟩,⟨Z1114,(R (R Z4788 u76 76) u90 90),Z1114,Z1114⟩,⟨Z1976,Z5602,Z1976,Z1976⟩,⟨Z2732,(R (R Z6764 u4 4) u68 68),Z2732,Z2732⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4042 u76 76),Z7615,(R (R Z541 u76 76) u107 107)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z4935,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u43 Z2196 43),(R Z5761 u106 106),(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3071,(R (R (R Z6847 u4 4) u28 28) u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z710 7),(R Z4294 u90 90),Z7808,(R u7 Z710 7)⟩,⟨Z1652,Z5229,Z1652,Z1652⟩,⟨(R u63 (R u43 Z2413 43) 63),(R (R Z6028 u4 4) u68 68),(R u63 (R u43 Z2413 43) 63),(R u63 (R u43 Z2413 43) 63)⟩,⟨Z3388,Z6962,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3713,Z7158,(R u1 Z42 1)⟩,⟨Z917,(R Z4636 u117 117),Z917,Z917⟩,⟨(R Z1867 u68 68),(R Z5392 u90 90),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2620,Z6705,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z336 7),Z3876,(R Z7359 u28 28),(R u7 Z336 7)⟩,⟨(R u7 Z1143 7),(R Z4824 u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2016 71),Z5633,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u63 Z2836 63),(R (R Z6791 u4 4) u68 68),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z618,(R Z4084 u106 106),Z7654,Z618⟩,⟨Z1490,(R Z4981 u106 106),Z1490,Z1490⟩,⟨(R u43 Z2251 43),Z5818,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3121,(R (R Z6865 u4 4) u68 68),Z3121,Z3121⟩⟩,⟨⟨(R u71 Z748 71),Z4391,Z7840,(R u71 Z748 71)⟩,⟨(R u65 Z1698 65),(R Z5254 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6192,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3456,(R Z6997 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3759,Z7220,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1032,Z4688,Z1032,Z1032⟩,⟨(R Z1921 u117 117),Z5514,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2655,(R (R Z6727 u4 4) u68 68),Z2655,Z2655⟩⟩,⟨⟨(R u65 Z415 65),(R Z3976 u76 76),Z7497,(R u65 Z415 65)⟩,⟨Z1182,(R Z4852 u76 76),Z1182,Z1182⟩,⟨Z2058,(R Z5667 u106 106),Z2058,Z2058⟩,⟨(R (R u56 Z2903 56) u64 64),(R (R (R Z6808 u4 4) u28 28) u68 68),(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨Z650,Z4212,Z7728,Z650⟩,⟨(R u63 Z1562 63),(R Z5019 u106 106),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R Z5858 u117 117),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨(R u126 Z3210 126),Z6889,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z788,Z4439,Z788,Z788⟩,⟨Z1739,Z5293,Z1739,Z1739⟩,⟨Z2498,Z6296,Z2498,Z2498⟩,⟨Z3564,Z7039,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z270,Z3803,Z7258,Z270⟩,⟨Z1077,(R (R Z4747 u76 76) u117 117),Z1077,Z1077⟩,⟨Z1955,Z5566,Z1955,Z1955⟩,⟨(R u56 Z2678 56),(R (R Z6746 u4 4) u68 68),(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨Z459,(R (R Z4010 u76 76) u106 106),Z7541,Z459⟩,⟨(R u57 Z1242 57),(R Z4883 u76 76),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2093 57),(R Z5711 u106 106),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2957 121),(R (R Z6828 u4 4) u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z683,(R Z4263 u90 90),(R Z7752 u28 28),Z683⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5195 u90 90),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2344,(R (R Z5988 u4 4) u68 68),Z2344,Z2344⟩,⟨Z3324,Z6923,Z3324,Z3324⟩⟩,⟨⟨(R u1 Z825 1),Z4490,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1803,(R Z5340 u90 90),Z1803,Z1803⟩,⟨(R u57 Z2524 57),Z6424,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3613,Z7070,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3618,Z7081,(R u1 Z6 1)⟩,⟨(R u65 Z843 65),Z4523,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1817 u107 107),(R Z5346 u90 90),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2547 121),Z6468,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z289,Z3823,Z7274,Z289⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4772 u76 76),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1962,Z5575,Z1962,Z1962⟩,⟨(R u56 (R u20 Z2684 20) 56),(R (R Z6751 u4 4) u68 68),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4020 u76 76),Z7561,(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z4890 u76 76) u117 117),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u121 Z2126 121),Z5727,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2962 121),(R (R Z6836 u4 4) u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z692,(R Z4272 u90 90),(R Z7761 u28 28),Z692⟩,⟨Z1638,(R Z5201 u90 90),Z1638,Z1638⟩,⟨(R u126 Z2382 126),(R (R Z6001 u4 4) u68 68),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3337,Z6931,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3670,Z7113,(R u65 Z27 65)⟩,⟨Z881,(R (R Z4574 u106 106) u117 117),Z881,Z881⟩,⟨Z1845,(R Z5368 u90 90),Z1845,Z1845⟩,⟨Z2598,Z6581,Z2598,Z2598⟩⟩,⟨⟨(R u71 Z324 71),Z3859,Z7327,(R u71 Z324 71)⟩,⟨Z1123,(R (R Z4794 u76 76) u90 90),Z1123,Z1123⟩,⟨(R u7 Z1987 7),(R Z5610 u106 106),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z6775 u4 4) u68 68),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z550,(R Z4058 u90 90),Z7628,Z550⟩,⟨Z1447,(R (R Z4942 u90 90) u106 106),Z1447,Z1447⟩,⟨(R (R u43 Z2212 43) u59 59),(R Z5768 u106 106),(R (R u43 Z2212 43) u59 59),(R (R u43 Z2212 43) u59 59)⟩,⟨Z3103,(R (R Z6852 u4 4) u68 68),Z3103,Z3103⟩⟩,⟨⟨(R u7 Z720 7),(R Z4305 u90 90),Z7815,(R u7 Z720 7)⟩,⟨Z1657,Z5239,Z1657,Z1657⟩,⟨(R (R Z2448 u107 107) u127 127),Z6081,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3433,Z6975,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3721,Z7168,(R u65 Z68 65)⟩,⟨(R (R Z967 u84 84) u91 91),Z4654,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1879,(R (R Z5399 u90 90) u117 117),Z1879,Z1879⟩,⟨(R Z2637 u59 59),(R (R Z6716 u4 4) u68 68),(R Z2637 u59 59),(R Z2637 u59 59)⟩⟩,⟨⟨(R u7 Z344 7),Z3881,Z7383,(R u7 Z344 7)⟩,⟨(R u71 Z1158 71),(R Z4833 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2023 71),Z5645,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z6797 u4 4) u68 68),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z628,Z4100,(R Z7690 u28 28),Z628⟩,⟨Z1499,Z4991,Z1499,Z1499⟩,⟨Z2256,(R Z5828 u117 117),Z2256,Z2256⟩,⟨(R u126 Z3195 126),(R (R Z6872 u4 4) u68 68),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z762,(R Z4405 u117 117),Z7851,Z762⟩,⟨Z1706,Z5266,Z1706,Z1706⟩,⟨Z2482,Z6240,Z2482,Z2482⟩,⟨Z3509,Z7016,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3775,Z7235,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1047,(R Z4716 u117 117),Z1047,Z1047⟩,⟨Z1928,Z5521,Z1928,Z1928⟩,⟨Z2662,(R (R Z6734 u4 4) u68 68),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z427 65),(R Z3993 u76 76),Z7515,(R u65 Z427 65)⟩,⟨(R u56 (R u20 Z1201 20) 56),(R (R Z4860 u76 76) u106 106),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨Z2074,Z5685,Z2074,Z2074⟩,⟨(R u57 Z2946 57),(R (R Z6813 u4 4) u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z657,Z4228,(R Z7738 u28 28),Z657⟩,⟨Z1582,Z5034,Z1582,Z1582⟩,⟨Z2313,(R (R Z5956 u4 4) u68 68),Z2313,Z2313⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6896,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z804,Z4450,Z804,Z804⟩,⟨Z1754,Z5305,Z1754,Z1754⟩,⟨Z2503,Z6329,Z2503,Z2503⟩,⟨Z3572,Z7047,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3633,(R Z7085 u28 28),(R u1 Z15 1)⟩,⟨(R u65 Z851 65),Z4545,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1821,(R Z5352 u90 90),Z1821,Z1821⟩,⟨Z2576,(R Z6493 u28 28),Z2576,Z2576⟩⟩,⟨⟨Z293,Z3829,Z7287,Z293⟩,⟨Z1103,(R Z4777 u76 76),Z1103,Z1103⟩,⟨Z1968,(R Z5588 u106 106),Z1968,Z1968⟩,⟨Z2700,(R (R Z6756 u4 4) u68 68),Z2700,Z2700⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4026 u76 76),Z7582,(R (R Z491 u90 90) u106 106)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z4921 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2151,(R Z5734 u117 117),Z2151,Z2151⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R (R Z6840 u4 4) u28 28) u68 68),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z700,(R Z4282 u90 90),(R Z7767 u28 28),Z700⟩,⟨Z1642,(R Z5206 u90 90),Z1642,Z1642⟩,⟨(R u126 Z2394 126),(R (R Z6012 u4 4) u68 68),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3373,Z6939,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3677,(R Z7135 u28 28),(R u65 Z31 65)⟩,⟨Z909,(R Z4583 u106 106),Z909,Z909⟩,⟨Z1850,(R (R Z5375 u90 90) u106 106),Z1850,Z1850⟩,⟨Z2607,Z6633,Z2607,Z2607⟩⟩,⟨⟨(R u71 Z328 71),Z3863,Z7338,(R u71 Z328 71)⟩,⟨Z1127,(R Z4815 u76 76),Z1127,Z1127⟩,⟨(R u7 Z1995 7),(R Z5615 u106 106),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2821 u117 117) u120 120),(R (R (R Z6783 u4 4) u28 28) u68 68),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R Z569 u28 28),Z4071,Z7632,(R Z569 u28 28)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z4947 u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u43 Z2244 43),(R Z5774 u106 106),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3114,(R (R Z6857 u4 4) u68 68),Z3114,Z3114⟩⟩,⟨⟨(R u71 Z733 71),Z4371,Z7823,(R u71 Z733 71)⟩,⟨(R u1 Z1666 1),(R Z5243 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6114,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3443,Z6981,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3735,Z7199,(R Z87 u68 68)⟩,⟨(R u20 Z974 20),Z4665,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1895,(R Z5406 u90 90),Z1895,Z1895⟩,⟨Z2644,(R (R Z6720 u4 4) u68 68),Z2644,Z2644⟩⟩,⟨⟨(R u71 Z368 71),Z3885,Z7407,(R u71 Z368 71)⟩,⟨(R u71 Z1167 71),(R Z4842 u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2041,Z5656,Z2041,Z2041⟩,⟨(R u56 Z2885 56),(R (R Z6801 u4 4) u68 68),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z635,Z4115,Z7699,Z635⟩,⟨(R u126 Z1541 126),(R Z5008 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2260,(R Z5839 u117 117),Z2260,Z2260⟩,⟨(R u126 Z3200 126),(R (R Z6878 u4 4) u68 68),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z773,Z4415,Z773,Z773⟩,⟨Z1724,(R (R Z5273 u106 106) u117 117),Z1724,Z1724⟩,⟨Z2488,Z6252,Z2488,Z2488⟩,⟨Z3519,Z7023,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3782,Z7247,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1060,(R Z4739 u76 76),Z1060,Z1060⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5545 u106 106),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2666,(R (R Z6739 u4 4) u68 68),Z2666,Z2666⟩⟩,⟨⟨Z436,(R Z3998 u76 76),(R Z7523 u28 28),Z436⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z4864 u76 76) u106 106) u117 117),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2080 u120 120),Z5693,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2950 121),(R (R Z6817 u4 4) u68 68),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4239 u117 117),(R Z7743 u28 28),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1603 u127 127),Z5040,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z5964 u4 4) u68 68),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6905,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z808,Z4463,Z808,Z808⟩,⟨(R Z1762 u106 106),(R Z5329 u90 90),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2507,(R Z6364 u28 28),Z2507,Z2507⟩,⟨Z3579,Z7055,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3651,Z7090,(R u65 Z19 65)⟩,⟨Z859,(R Z4560 u106 106),Z859,Z859⟩,⟨Z1829,(R Z5357 u90 90),Z1829,Z1829⟩,⟨(R Z2585 u54 54),Z6508,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨Z297,Z3833,Z7295,Z297⟩,⟨Z1109,(R (R Z4785 u76 76) u90 90),Z1109,Z1109⟩,⟨Z1973,(R Z5598 u106 106),Z1973,Z1973⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z6760 u4 4) u68 68),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u43 (R u27 Z503 27) 43),(R (R Z4035 u76 76) u117 117),(R Z7594 u28 28),(R u43 (R u27 Z503 27) 43)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),Z4930,(R (R (R u27 Z1364 27) u28 28) u59 59),(R (R (R u27 Z1364 27) u28 28) u59 59)⟩,⟨(R Z2161 u46 46),(R Z5743 u117 117),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R (R Z6844 u4 4) u28 28) u68 68),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z704,(R Z4288 u90 90),Z7790,Z704⟩,⟨Z1649,(R Z5225 u106 106),Z1649,Z1649⟩,⟨(R u63 Z2404 63),(R (R Z6020 u4 4) u68 68),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3384,(R Z6949 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z35,Z3708,Z7148,Z35⟩,⟨(R (R Z914 u84 84) u90 90),Z4624,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1858,(R (R Z5380 u90 90) u106 106),Z1858,Z1858⟩,⟨Z2612,Z6672,Z2612,Z2612⟩⟩,⟨⟨(R u71 Z332 71),Z3873,Z7352,(R u71 Z332 71)⟩,⟨(R u7 Z1137 7),(R Z4820 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2010 71),(R Z5628 u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u63 (R u56 Z2830 56) 63),(R (R Z6788 u4 4) u68 68),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨Z599,Z4080,(R Z7643 u28 28),Z599⟩,⟨Z1484,Z4971,Z1484,Z1484⟩,⟨(R u43 Z2248 43),(R Z5781 u106 106),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3118,(R (R Z6861 u4 4) u68 68),Z3118,Z3118⟩⟩,⟨⟨(R u71 Z742 71),Z4380,Z7832,(R u71 Z742 71)⟩,⟨(R u65 Z1692 65),Z5250,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2463,Z6180,Z2463,Z2463⟩,⟨Z3451,(R Z6993 u28 28),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3741,Z7211,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u20 (R Z994 u4 4) 20) u28 28),Z4674,(R (R u20 (R Z994 u4 4) 20) u28 28),(R (R u20 (R Z994 u4 4) 20) u28 28)⟩,⟨Z1908,Z5509,Z1908,Z1908⟩,⟨Z2648,(R (R Z6724 u4 4) u68 68),Z2648,Z2648⟩⟩,⟨⟨(R u1 Z389 1),(R Z3973 u76 76),Z7483,(R u1 Z389 1)⟩,⟨(R u71 Z1174 71),(R Z4847 u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u56 Z2049 56),(R Z5664 u106 106),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R Z6805 u4 4) u68 68),(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩⟩,⟨⟨Z646,Z4200,Z7723,Z646⟩,⟨(R u27 Z1554 27),(R Z5015 u106 106),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2289 u106 106) u107 107),(R Z5848 u117 117),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨(R u126 Z3207 126),(R (R Z6883 u4 4) u68 68),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z780,(R Z4430 u106 106),Z780,Z780⟩,⟨Z1734,(R Z5288 u117 117),Z1734,Z1734⟩,⟨Z2493,Z6273,Z2493,Z2493⟩,⟨Z3531,Z7035,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z267,Z3787,(R Z7254 u28 28),Z267⟩,⟨(R Z1074 u117 117),(R Z4744 u76 76),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1952,Z5559,Z1952,Z1952⟩,⟨(R u56 Z2672 56),(R (R Z6743 u4 4) u68 68),(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨Z452,(R Z4006 u76 76),(R Z7530 u28 28),Z452⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z4878 u76 76),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z5703 u117 117),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R u121 Z2954 121),(R (R Z6822 u4 4) u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z680,Z4248,(R Z7749 u28 28),Z680⟩,⟨Z1614,Z5049,Z1614,Z1614⟩,⟨Z2336,(R (R Z5977 u4 4) u68 68),Z2336,Z2336⟩,⟨Z3320,Z6919,Z3320,Z3320⟩⟩,⟨⟨(R u1 Z814 1),(R Z4475 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u43 Z1770 43),(R Z5334 u90 90),(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨(R u57 Z2518 57),Z6408,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3594,Z7064,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3658,Z7103,(R u65 Z23 65)⟩,⟨Z871,(R Z4564 u106 106),Z871,Z871⟩,⟨Z1839,(R (R Z5363 u90 90) u106 106),Z1839,Z1839⟩,⟨Z2590,Z6525,Z2590,Z2590⟩⟩,⟨⟨(R u71 Z319 71),Z3840,Z7308,(R u71 Z319 71)⟩,⟨Z1115,(R (R (R Z4789 u76 76) u90 90) u106 106),Z1115,Z1115⟩,⟨Z1977,Z5603,Z1977,Z1977⟩,⟨Z2735,(R (R Z6768 u4 4) u68 68),Z2735,Z2735⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z4043 u76 76),Z7623,(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R Z4938 u90 90),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R u43 Z2198 43),(R Z5762 u106 106),(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨(R (R Z3092 u59 59) u64 64),(R (R Z6848 u4 4) u68 68),(R (R Z3092 u59 59) u64 64),(R (R Z3092 u59 59) u64 64)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4297 u90 90) u117 117),Z7810,(R u7 Z713 7)⟩,⟨Z1653,(R Z5231 u117 117),Z1653,Z1653⟩,⟨(R u63 (R u43 Z2418 43) 63),Z6048,(R u63 (R u43 Z2418 43) 63),(R u63 (R u43 Z2418 43) 63)⟩,⟨Z3390,Z6965,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3715,Z7161,(R u1 Z44 1)⟩,⟨(R u27 (R u20 Z922 20) 27),Z4641,(R u27 (R u20 Z922 20) 27),(R u27 (R u20 Z922 20) 27)⟩,⟨(R Z1868 u68 68),(R (R Z5393 u90 90) u117 117),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2623,Z6708,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z337 7),Z3877,Z7363,(R u7 Z337 7)⟩,⟨(R u7 Z1145 7),(R (R Z4828 u76 76) u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2018 71),(R Z5634 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u63 Z2840 63),(R (R Z6793 u4 4) u68 68),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z620,Z4091,Z7657,Z620⟩,⟨Z1495,Z4983,Z1495,Z1495⟩,⟨(R u43 Z2252 43),(R Z5819 u117 117),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3123,(R (R Z6866 u4 4) u68 68),Z3123,Z3123⟩⟩,⟨⟨(R u71 Z749 71),Z4392,Z7844,(R u71 Z749 71)⟩,⟨(R u65 Z1700 65),(R Z5258 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6212,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3458,(R Z7000 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z194,Z3760,Z7222,Z194⟩,⟨Z1038,(R Z4695 u117 117),Z1038,Z1038⟩,⟨(R Z1922 u117 117),Z5515,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2657,(R (R Z6729 u4 4) u68 68),Z2657,Z2657⟩⟩,⟨⟨(R u65 Z418 65),(R Z3983 u76 76),(R Z7502 u28 28),(R u65 Z418 65)⟩,⟨(R u20 Z1193 20),(R Z4853 u76 76),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2061,(R (R Z5668 u106 106) u117 117),Z2061,Z2061⟩,⟨(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R Z6809 u4 4) u68 68),(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R u56 (R Z2904 u54 54) 56) u64 64)⟩⟩,⟨⟨Z651,(R Z4215 u106 106),Z7729,Z651⟩,⟨(R u63 (R u27 Z1566 27) 63),Z5029,(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z5864 u117 117),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨(R u63 Z3231 63),(R Z6891 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z794,Z4442,Z794,Z794⟩,⟨Z1741,(R Z5294 u117 117),Z1741,Z1741⟩,⟨Z2499,Z6304,Z2499,Z2499⟩,⟨Z3566,Z7040,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z271,Z3805,Z7261,Z271⟩,⟨Z1079,(R Z4749 u76 76),Z1079,Z1079⟩,⟨Z1956,Z5567,Z1956,Z1956⟩,⟨(R u56 (R u20 Z2679 20) 56),(R (R Z6747 u4 4) u68 68),(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩⟩,⟨⟨Z460,(R (R Z4011 u76 76) u106 106),Z7542,Z460⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z4884 u76 76),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z5712 u106 106),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R u121 Z2958 121),(R (R (R Z6829 u4 4) u28 28) u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z686,(R Z4264 u90 90),(R Z7753 u28 28),Z686⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5196 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2345,(R (R (R Z5990 u4 4) u28 28) u68 68),Z2345,Z2345⟩,⟨Z3328,Z6925,Z3328,Z3328⟩⟩,⟨⟨(R u1 Z827 1),Z4491,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1813 u107 107),(R Z5341 u90 90),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u57 Z2525 57),Z6445,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3614,(R Z7072 u28 28),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3619,Z7082,(R u1 Z11 1)⟩,⟨(R u65 Z845 65),Z4527,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1818,(R Z5347 u90 90),Z1818,Z1818⟩,⟨(R u121 Z2548 121),Z6472,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z290,Z3826,Z7277,Z290⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4773 u76 76),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1963,(R Z5577 u117 117),Z1963,Z1963⟩,⟨(R u56 (R u20 Z2685 20) 56),(R (R Z6753 u4 4) u68 68),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4022 u76 76),Z7563,(R (R Z488 u76 76) u106 106)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z4892 u76 76),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u121 Z2128 121),(R Z5728 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2963 121),(R (R Z6837 u4 4) u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z693,(R (R Z4274 u90 90) u106 106),(R Z7763 u28 28),Z693⟩,⟨Z1639,(R Z5202 u90 90),Z1639,Z1639⟩,⟨(R u126 Z2384 126),(R (R Z6002 u4 4) u68 68),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3339,Z6933,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3671,Z7124,(R u65 Z28 65)⟩,⟨Z882,(R (R Z4575 u106 106) u117 117),Z882,Z882⟩,⟨Z1846,(R (R Z5369 u90 90) u117 117),Z1846,Z1846⟩,⟨Z2599,Z6584,Z2599,Z2599⟩⟩,⟨⟨(R u71 Z325 71),Z3860,Z7329,(R u71 Z325 71)⟩,⟨Z1124,(R (R (R Z4795 u76 76) u90 90) u117 117),Z1124,Z1124⟩,⟨(R u7 Z1990 7),(R Z5611 u106 106),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2815 126),(R (R Z6779 u4 4) u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z553,(R Z4059 u90 90),Z7629,Z553⟩,⟨Z1461,(R Z4944 u90 90),Z1461,Z1461⟩,⟨(R (R u43 Z2213 43) u59 59),(R Z5769 u106 106),(R (R u43 Z2213 43) u59 59),(R (R u43 Z2213 43) u59 59)⟩,⟨Z3105,(R (R Z6854 u4 4) u68 68),Z3105,Z3105⟩⟩,⟨⟨(R u7 Z722 7),(R Z4306 u90 90),Z7817,(R u7 Z722 7)⟩,⟨Z1658,Z5240,Z1658,Z1658⟩,⟨(R Z2449 u107 107),Z6093,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3437,Z6976,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3722,(R Z7178 u28 28),(R u65 Z69 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z4658 u117 117),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1888,(R Z5401 u90 90),Z1888,Z1888⟩,⟨(R Z2638 u59 59),(R (R Z6717 u4 4) u68 68),(R Z2638 u59 59),(R Z2638 u59 59)⟩⟩,⟨⟨(R u71 Z362 71),Z3882,Z7390,(R u71 Z362 71)⟩,⟨(R u71 Z1161 71),(R Z4836 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2024,(R Z5648 u117 117),Z2024,Z2024⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R Z6798 u4 4) u68 68),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z629,Z4104,(R Z7694 u28 28),Z629⟩,⟨(R u126 Z1530 126),(R Z4992 u106 106),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2257,Z5830,Z2257,Z2257⟩,⟨(R u126 Z3197 126),(R (R Z6874 u4 4) u68 68),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z770,(R Z4406 u117 117),Z7852,Z770⟩,⟨Z1712,(R Z5269 u106 106),Z1712,Z1712⟩,⟨Z2484,Z6244,Z2484,Z2484⟩,⟨Z3510,Z7019,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3776,(R Z7238 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1049,(R Z4734 u76 76),Z1049,Z1049⟩,⟨Z1931,(R Z5532 u106 106),Z1931,Z1931⟩,⟨Z2663,(R (R Z6735 u4 4) u68 68),Z2663,Z2663⟩⟩,⟨⟨(R u65 Z428 65),(R Z3994 u76 76),Z7517,(R u65 Z428 65)⟩,⟨Z1210,(R (R Z4861 u76 76) u106 106),Z1210,Z1210⟩,⟨(R Z2077 u120 120),Z5688,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z2947 57),(R (R Z6814 u4 4) u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z663,Z4231,(R Z7739 u28 28),Z663⟩,⟨(R Z1600 u91 91),Z5036,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5960 u4 4) u68 68),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u126 Z3302 126),Z6897,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z805 u76 76),Z4452,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1757,(R Z5308 u117 117),Z1757,Z1757⟩,⟨Z2504,Z6340,Z2504,Z2504⟩,⟨Z3574,Z7049,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3641,Z7086,(R u1 Z16 1)⟩,⟨(R u65 Z853 65),Z4547,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1823,(R (R Z5353 u90 90) u106 106),Z1823,Z1823⟩,⟨(R Z2581 u54 54),(R Z6496 u28 28),(R Z2581 u54 54),(R Z2581 u54 54)⟩⟩,⟨⟨Z294,Z3830,Z7289,Z294⟩,⟨Z1105,(R Z4778 u76 76),Z1105,Z1105⟩,⟨Z1969,Z5591,Z1969,Z1969⟩,⟨Z2706,(R (R Z6757 u4 4) u68 68),Z2706,Z2706⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R Z4030 u76 76),Z7587,(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R u27 Z1355 27),Z4925,(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨(R Z2157 u46 46),Z5736,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R (R Z6841 u4 4) u28 28) u68 68),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z701,(R Z4283 u90 90),(R Z7768 u28 28),Z701⟩,⟨Z1643,Z5222,Z1643,Z1643⟩,⟨(R Z2396 u106 106),(R (R Z6014 u4 4) u68 68),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3376,Z6940,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3689,(R Z7136 u28 28),(R u65 Z32 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4584 u106 106),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1852,(R (R Z5376 u90 90) u106 106),Z1852,Z1852⟩,⟨Z2608,Z6652,Z2608,Z2608⟩⟩,⟨⟨(R u71 Z329 71),Z3864,Z7339,(R u71 Z329 71)⟩,⟨Z1128,(R (R Z4816 u76 76) u106 106),Z1128,Z1128⟩,⟨(R u7 Z1996 7),Z5625,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2825,(R (R Z6784 u4 4) u68 68),Z2825,Z2825⟩⟩,⟨⟨(R (R Z570 u4 4) u28 28),Z4074,(R Z7633 u28 28),(R (R Z570 u4 4) u28 28)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z4948 u90 90) u117 117),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u43 Z2245 43),(R (R Z5775 u106 106) u117 117),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3115,(R (R Z6858 u4 4) u68 68),Z3115,Z3115⟩⟩,⟨⟨(R u71 Z736 71),Z4372,Z7829,(R u71 Z736 71)⟩,⟨(R u1 Z1669 1),Z5245,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6149,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3445,(R Z6982 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z88,Z3737,Z7202,Z88⟩,⟨(R u20 Z977 20),Z4666,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1897,(R (R Z5408 u90 90) u117 117),Z1897,Z1897⟩,⟨Z2645,(R (R (R Z6721 u4 4) u28 28) u68 68),Z2645,Z2645⟩⟩,⟨⟨(R u71 Z369 71),Z3886,Z7421,(R u71 Z369 71)⟩,⟨(R u71 Z1169 71),(R Z4843 u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u56 Z2042 56),Z5658,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u56 Z2888 56),(R (R Z6802 u4 4) u68 68),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z637,(R Z4191 u90 90),Z7708,Z637⟩,⟨(R u126 Z1542 126),Z5010,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2261,Z5841,Z2261,Z2261⟩,⟨(R u126 Z3201 126),(R (R Z6879 u4 4) u68 68),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z774,Z4416,Z774,Z774⟩,⟨Z1726,(R Z5275 u106 106),Z1726,Z1726⟩,⟨Z2489,(R Z6256 u28 28),Z2489,Z2489⟩,⟨Z3524,Z7024,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z247,Z3783,(R Z7248 u28 28),Z247⟩,⟨Z1070,(R Z4740 u76 76),Z1070,Z1070⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5546 u106 106),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u56 Z2667 56),(R (R Z6740 u4 4) u68 68),(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨Z440,(R Z3999 u76 76),(R Z7524 u28 28),Z440⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z4866 u76 76) u106 106),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2081 u120 120),Z5696,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2951 121),(R (R Z6818 u4 4) u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4240 u117 117),(R Z7744 u28 28),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5043 u117 117),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R Z2321 u61 61),(R (R Z5968 u4 4) u68 68),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3317,Z6911,Z3317,Z3317⟩⟩,⟨⟨(R Z809 u76 76),Z4464,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1763 u106 106),(R (R Z5330 u90 90) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u57 Z2509 57),Z6380,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3589,Z7056,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3653,Z7091,(R u65 Z20 65)⟩,⟨Z864,(R Z4561 u106 106),Z864,Z864⟩,⟨Z1830,(R Z5358 u90 90),Z1830,Z1830⟩,⟨(R Z2586 u54 54),Z6512,(R Z2586 u54 54),(R Z2586 u54 54)⟩⟩,⟨⟨Z298,Z3835,(R Z7297 u28 28),Z298⟩,⟨Z1112,(R (R Z4786 u76 76) u90 90),Z1112,Z1112⟩,⟨Z1974,Z5600,Z1974,Z1974⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z6761 u4 4) u68 68),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u43 (R u27 Z509 27) 43),(R (R Z4036 u76 76) u117 117),(R Z7595 u28 28),(R u43 (R u27 Z509 27) 43)⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),Z4931,(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R (R u27 Z1365 27) u28 28) u59 59)⟩,⟨(R Z2162 u46 46),Z5745,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z3046 121),(R (R (R Z6845 u4 4) u28 28) u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z705,(R Z4291 u90 90),Z7791,Z705⟩,⟨Z1650,Z5227,Z1650,Z1650⟩,⟨(R u63 (R u43 Z2407 43) 63),(R (R Z6021 u4 4) u68 68),(R u63 (R u43 Z2407 43) 63),(R u63 (R u43 Z2407 43) 63)⟩,⟨Z3385,Z6951,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3710,Z7154,(R u1 Z40 1)⟩,⟨(R Z915 u90 90),Z4627,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1861,(R Z5390 u90 90),Z1861,Z1861⟩,⟨Z2613,Z6677,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z333 71),Z3874,(R Z7357 u28 28),(R u71 Z333 71)⟩,⟨(R u7 Z1139 7),(R Z4821 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2012 71),Z5630,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u63 (R u56 Z2833 56) 63),(R (R Z6789 u4 4) u68 68),(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨Z609,(R Z4082 u106 106),(R Z7646 u28 28),Z609⟩,⟨Z1485,(R Z4975 u117 117),Z1485,Z1485⟩,⟨(R u43 Z2249 43),(R (R Z5784 u106 106) u117 117),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3119,(R (R Z6863 u4 4) u68 68),Z3119,Z3119⟩⟩,⟨⟨(R u71 Z745 71),(R Z4383 u106 106),Z7834,(R u71 Z745 71)⟩,⟨(R u65 Z1694 65),Z5252,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2472,Z6184,Z2472,Z2472⟩,⟨Z3454,(R Z6995 u28 28),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3756,Z7213,(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u20 (R Z996 u4 4) 20) u28 28),(R Z4679 u117 117),(R (R u20 (R Z996 u4 4) 20) u28 28),(R (R u20 (R Z996 u4 4) 20) u28 28)⟩,⟨Z1919,(R Z5511 u106 106),Z1919,Z1919⟩,⟨Z2649,(R (R Z6725 u4 4) u68 68),Z2649,Z2649⟩⟩,⟨⟨(R u1 Z392 1),(R Z3974 u76 76),Z7489,(R u1 Z392 1)⟩,⟨(R u71 Z1175 71),(R (R Z4849 u76 76) u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2052,(R Z5665 u106 106),Z2052,Z2052⟩,⟨(R u56 (R Z2901 u54 54) 56),(R (R Z6806 u4 4) u68 68),(R u56 (R Z2901 u54 54) 56),(R u56 (R Z2901 u54 54) 56)⟩⟩,⟨⟨Z647,Z4203,Z7726,Z647⟩,⟨(R u63 Z1557 63),(R Z5016 u106 106),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R Z5853 u117 117),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨(R u126 Z3208 126),Z6884,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z783,(R Z4431 u106 106),Z783,Z783⟩,⟨Z1735,Z5290,Z1735,Z1735⟩,⟨Z2495,Z6284,Z2495,Z2495⟩,⟨Z3534,Z7037,Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z268,Z3789,(R Z7255 u28 28),Z268⟩,⟨(R Z1075 u117 117),(R Z4745 u76 76),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1953,(R Z5562 u117 117),Z1953,Z1953⟩,⟨(R u56 (R u20 Z2673 20) 56),(R (R Z6744 u4 4) u68 68),(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩⟩,⟨⟨Z453,(R Z4007 u76 76),Z7535,Z453⟩,⟨Z1235,(R (R Z4879 u76 76) u117 117),Z1235,Z1235⟩,⟨(R u57 Z2089 57),(R Z5709 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2955 121),(R (R Z6825 u4 4) u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z681,(R Z4260 u90 90),(R Z7750 u28 28),Z681⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5052 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2339,(R (R Z5980 u4 4) u68 68),Z2339,Z2339⟩,⟨Z3321,Z6920,Z3321,Z3321⟩⟩,⟨⟨(R u1 Z817 1),(R Z4476 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u43 Z1773 43),(R (R Z5336 u90 90) u117 117),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R u57 Z2521 57),(R Z6412 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3595,Z7067,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3663,Z7105,(R u65 Z24 65)⟩,⟨(R u20 Z875 20),(R Z4567 u106 106),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z1842 u4 4),(R Z5365 u90 90),(R Z1842 u4 4),(R Z1842 u4 4)⟩,⟨Z2592,Z6529,Z2592,Z2592⟩⟩,⟨⟨(R u71 Z320 71),Z3841,Z7309,(R u71 Z320 71)⟩,⟨Z1118,(R (R Z4791 u76 76) u90 90),Z1118,Z1118⟩,⟨(R u7 Z1981 7),(R Z5604 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R (R Z6769 u4 4) u28 28) u68 68),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z4044 u76 76),Z7625,(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R Z4939 u90 90),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u43 Z2202 43),(R Z5763 u106 106),(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨(R (R (R Z3093 u28 28) u59 59) u64 64),(R (R Z6849 u4 4) u68 68),(R (R (R Z3093 u28 28) u59 59) u64 64),(R (R (R Z3093 u28 28) u59 59) u64 64)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4298 u90 90) u117 117),Z7812,(R u7 Z714 7)⟩,⟨Z1654,Z5233,Z1654,Z1654⟩,⟨(R u63 (R u43 Z2420 43) 63),Z6056,(R u63 (R u43 Z2420 43) 63),(R u63 (R u43 Z2420 43) 63)⟩,⟨Z3415,Z6968,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3716,Z7163,(R u1 Z45 1)⟩,⟨(R u27 (R u20 Z926 20) 27),Z4643,(R u27 (R u20 Z926 20) 27),(R u27 (R u20 Z926 20) 27)⟩,⟨(R Z1869 u68 68),(R Z5395 u90 90),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2632,(R (R Z6713 u4 4) u68 68),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z338 7),Z3878,Z7365,(R u7 Z338 7)⟩,⟨(R u7 Z1146 7),(R Z4830 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2019 71),(R Z5639 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z6794 u4 4) u68 68),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z621,Z4095,Z7659,Z621⟩,⟨Z1496,Z4985,Z1496,Z1496⟩,⟨Z2253,Z5821,Z2253,Z2253⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z6867 u4 4) u68 68),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z751 71),Z4396,Z7845,(R u71 Z751 71)⟩,⟨(R u65 Z1701 65),Z5260,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2479 u64 64),Z6224,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3469,Z7002,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3762,Z7223,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1041,(R Z4696 u117 117),Z1041,Z1041⟩,⟨(R Z1923 u117 117),Z5516,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2658,(R (R Z6731 u4 4) u68 68),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z421 65),(R Z3984 u76 76),Z7503,(R u65 Z421 65)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z4854 u76 76),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2067,(R Z5670 u106 106),Z2067,Z2067⟩,⟨(R u57 Z2935 57),(R (R Z6810 u4 4) u68 68),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z652,(R Z4216 u106 106),(R Z7733 u28 28),Z652⟩,⟨(R u63 (R u27 Z1571 27) 63),Z5030,(R u63 (R u27 Z1571 27) 63),(R u63 (R u27 Z1571 27) 63)⟩,⟨(R (R Z2294 u76 76) u106 106),Z5878,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z6893,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨Z798,Z4443,Z798,Z798⟩,⟨Z1744,Z5296,Z1744,Z1744⟩,⟨Z2500,Z6308,Z2500,Z2500⟩,⟨Z3568,Z7041,Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z286,Z3806,Z7262,Z286⟩,⟨Z1082,(R (R Z4768 u76 76) u90 90),Z1082,Z1082⟩,⟨Z1957,(R Z5568 u117 117),Z1957,Z1957⟩,⟨(R u20 Z2681 20),(R (R Z6748 u4 4) u68 68),(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨Z461,(R (R Z4012 u76 76) u106 106),Z7548,Z461⟩,⟨(R u57 (R u27 Z1250 27) 57),(R (R Z4885 u76 76) u117 117),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨(R u57 (R u43 Z2099 43) 57),(R (R Z5713 u106 106) u117 117),(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,⟨(R u121 Z2959 121),(R (R Z6830 u4 4) u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z687,(R Z4266 u90 90),(R Z7754 u28 28),Z687⟩,⟨Z1633,(R Z5197 u90 90),Z1633,Z1633⟩,⟨Z2346,(R (R (R Z5992 u4 4) u28 28) u68 68),Z2346,Z2346⟩,⟨Z3331,Z6926,Z3331,Z3331⟩⟩,⟨⟨(R u1 Z828 1),Z4494,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1814,(R (R Z5342 u90 90) u106 106),Z1814,Z1814⟩,⟨(R u121 Z2535 121),Z6448,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3615,Z7075,Z3615,Z3615⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36522 ok36522)
