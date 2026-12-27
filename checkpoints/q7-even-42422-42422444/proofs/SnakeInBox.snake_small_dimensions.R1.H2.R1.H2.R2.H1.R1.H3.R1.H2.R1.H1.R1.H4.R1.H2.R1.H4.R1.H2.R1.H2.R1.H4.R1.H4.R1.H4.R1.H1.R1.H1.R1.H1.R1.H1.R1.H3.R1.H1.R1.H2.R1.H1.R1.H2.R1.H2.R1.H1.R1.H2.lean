import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s35469 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 10470121500) (lf 1071957877390688292) (lf 90117)) (node (lf 102266125508746) (lf 94563771711528) (lf 102266125508746) (lf 102266125508746)) (node (lf 6375989323) (lf 1008911876761583680) (lf 6375989323) (lf 6375989323)) (node (lf 16712130743) (lf 138004682702958) (lf 16712130743) (lf 16712130743))) (node (node (lf 24740957921293) (lf 1138794) (lf 101166881685552) (lf 24740957921293)) (node (lf 12550824099) (lf 139649520484396) (lf 12550824099) (lf 12550824099)) (node (lf 66526426865689) (lf 1026943867054456922) (lf 66526426865689) (lf 66526426865689)) (node (lf 3326217) (lf 675616915288408076) (lf 3326217) (lf 3326217))) (node (node (lf 30238650343447) (lf 1144037459715145824) (lf 972886377472131142) (lf 30238650343447)) (node (lf 1564735) (lf 12885639232) (lf 1564735) (lf 1564735)) (node (lf 6913024067) (lf 1130507970007253012) (lf 6913024067) (lf 6913024067)) (node (lf 3309887) (lf 6494001592850987663380) (lf 3309887) (lf 3309887))) (node (node (lf 15033958544) (lf 6040502296) (lf 15033958544) (lf 15033958544)) (node (lf 954873085387358340) (lf 8486457137089800208438) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 893029) (lf 137999715909668) (lf 893029) (lf 893029)) (node (lf 3285391) (lf 891813891356016662) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1138823) (lf 116553870016523) (lf 7453277330577507614758) (lf 1138823)) (node (lf 103915728511147) (lf 868392) (lf 103915728511147) (lf 103915728511147)) (node (lf 6107619411) (lf 1117002666804428872) (lf 6107619411) (lf 6107619411)) (node (lf 1007707) (lf 138001863393348) (lf 1007707) (lf 1007707))) (node (node (lf 1187979) (lf 102263641817146) (lf 972874282844225584) (lf 1187979)) (node (lf 135802505339063) (lf 900814489246040108) (lf 135802505339063) (lf 135802505339063)) (node (lf 52233044189259) (lf 9371972933313251541088) (lf 52233044189259) (lf 52233044189259)) (node (lf 3211543) (lf 828753600296828940) (lf 3211543) (lf 3211543))) (node (node (lf 50029859676187) (lf 5771690008) (lf 50029859676187) (lf 50029859676187)) (node (lf 1144019871287689398) (lf 14227783764) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 15906676933) (lf 1103486372377247766) (lf 15906676933) (lf 15906676933)) (node (lf 3457353) (lf 972878684514615316) (lf 3457353) (lf 3457353))) (node (node (lf 12013887651) (lf 774704903854850076) (lf 12013887651) (lf 12013887651)) (node (lf 12027736550504854511682) (lf 9371972910223507357750) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1958065) (lf 1103500667102363686) (lf 1958065) (lf 1958065)) (node (lf 3506553) (lf 909809593470238742) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1409392645) (lf 94564040146955) (lf 7453376409769309945894) (lf 1409392645)) (node (lf 8707655931444491223180) (lf 116554004594728) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 9003002018649834406084) (lf 1144024264971468872) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1126034063100707004) (lf 1130534361910591562) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 1204243) (lf 1117002667811340360) (lf 972886383511928902) (lf 1204243)) (node (lf 12886417590) (lf 9150593961442522431532) (lf 12886417590) (lf 12886417590)) (node (lf 794717) (lf 138001863581764) (lf 794717) (lf 794717)) (node (lf 3162407) (lf 101164465651724) (lf 3162407) (lf 3162407))) (node (node (lf 1286173) (lf 15301640216) (lf 1286173) (lf 1286173)) (node (lf 12953526449) (lf 15301640282) (lf 12953526449) (lf 12953526449)) (node (lf 16040911047) (lf 1130494776270176282) (lf 16040911047) (lf 16040911047)) (node (lf 3424599) (lf 81370169344020) (lf 3424599) (lf 3424599))) (node (node (lf 56627600613411) (lf 7379535384781250838556) (lf 56627600613411) (lf 56627600613411)) (node (lf 12101460473106039095364) (lf 1008908577555562554) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 2007251) (lf 1130522265135022122) (lf 2007251) (lf 2007251)) (node (lf 3506559) (lf 101165405175834) (lf 3506559) (lf 3506559)))) (node (node (node (lf 4899282961) (lf 14227767307) (lf 972878685991010346) (lf 4899282961)) (node (lf 35737416605737) (lf 1144040757645852712) (lf 35737416605737) (lf 35737416605737)) (node (lf 1777753) (lf 9372062998708729348180) (lf 1777753) (lf 1777753)) (node (lf 3195139) (lf 828743704692031500) (lf 3195139) (lf 3195139))) (node (node (lf 1220629) (lf 9329000534) (lf 7453376426261984362564) (lf 1220629)) (node (lf 105016045559963) (lf 12214681654) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825364451359) (lf 1130512367516958732) (lf 69825364451359) (lf 69825364451359)) (node (lf 3178801) (lf 6051207677487115059220) (lf 3178801) (lf 3178801))) (node (node (lf 14832345229) (lf 954868679756480536) (lf 14832345229) (lf 14832345229)) (node (lf 15235342531) (lf 139653412798566) (lf 15235342531) (lf 15235342531)) (node (lf 136354878750920) (lf 1103475378200330276) (lf 136354878750920) (lf 136354878750920)) (node (lf 3375461) (lf 7231871356900223533078) (lf 3375461) (lf 3375461))) (node (node (lf 26940786663461) (lf 954848890023739420) (lf 26940786663461) (lf 26940786663461)) (node (lf 7315529803) (lf 8265042170506912530496) (lf 7315529803) (lf 7315529803)) (node (lf 2040053) (lf 134702926594110) (lf 2040053) (lf 2040053)) (node (lf 109960223064088) (lf 7010528450110397169700) (lf 109960223064088) (lf 109960223064088))))) (node (node (node (node (lf 155659) (lf 85771235835932) (lf 891802891542118436) (lf 155659)) (node (lf 26941055131685) (lf 1116987273641295912) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449862223) (lf 9371972915721065496640) (lf 7449862223) (lf 7449862223)) (node (lf 2039929) (lf 1103492972131467326) (lf 2039929) (lf 2039929))) (node (node (lf 6346382602072256233604) (lf 17046757502) (lf 7453367408067613327408) (lf 6346382602072256233604)) (node (lf 34638307680295) (lf 7379535393577343860780) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526426767385) (lf 1144037459110920282) (lf 66526426767385) (lf 66526426767385)) (node (lf 3293453) (lf 6493947545257412608012) (lf 3293453) (lf 3293453))) (node (node (lf 10256777044239291965458) (lf 1144040757645852683) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 34638576148527) (lf 12885770304) (lf 34638576148527) (lf 34638576148527)) (node (lf 15504007363) (lf 137998642053140) (lf 15504007363) (lf 15504007363)) (node (lf 3440961) (lf 7969741118750436147220) (lf 3440961) (lf 3440961))) (node (node (lf 2886000675) (lf 136347495612440) (lf 2886000675) (lf 2886000675)) (node (lf 1026937276696404100) (lf 1026920777310191670) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1941677) (lf 1130500274633703462) (lf 1941677) (lf 1941677)) (node (lf 3359091) (lf 101165136855062) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1204363) (lf 126452897726504) (lf 891813892429758502) (lf 1204363)) (node (lf 95119232770189) (lf 864791188308672552) (lf 95119232770189) (lf 95119232770189)) (node (lf 116562394103954) (lf 109958277054536) (lf 116562394103954) (lf 116562394103954)) (node (lf 1007725) (lf 108859503542342) (lf 1007725) (lf 1007725))) (node (node (lf 1695879) (lf 1035930178205564986) (lf 104465953325118) (lf 1695879)) (node (lf 100617327796375) (lf 954857685043019820) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232909840411) (lf 9372063005305799114848) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326231) (lf 7305676342096147333132) (lf 3326231) (lf 3326231))) (node (node (lf 50029859659795) (lf 11543085080) (lf 50029859659795) (lf 50029859659795)) (node (lf 1581121) (lf 126458065109076) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 1130512368188047382) (lf 1892455) (lf 1892455)) (node (lf 3457357) (lf 7305793440084505690132) (lf 3457357) (lf 3457357))) (node (node (lf 55528357437477) (lf 105563585773596) (lf 55528357437477) (lf 55528357437477)) (node (lf 8486430125394151096454) (lf 7379562422871689527354) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 974947) (lf 1103512761730449446) (lf 974947) (lf 974947)) (node (lf 3375485) (lf 6272631660065350516762) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13221601413) (lf 1116987274916986924) (lf 909818389563260966) (lf 13221601413)) (node (lf 3288719403) (lf 1144030862041055272) (lf 3288719403) (lf 3288719403)) (node (lf 9003002018649834291348) (lf 116555346788436) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 69826975096895) (lf 134706147213392) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 3422773267) (lf 116557561413716) (lf 972888582535184458) (lf 3422773267)) (node (lf 136352328261814) (lf 1116987273641803820) (lf 136352328261814) (lf 136352328261814)) (node (lf 761885) (lf 138004682154094) (lf 761885) (lf 761885)) (node (lf 3309863) (lf 7305793435686459179020) (lf 3309863) (lf 3309863))) (node (node (lf 1279072873654419468) (lf 17046683672) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 5033730115) (lf 17046683738) (lf 5033730115) (lf 5033730115)) (node (lf 15503777959) (lf 138001058578458) (lf 15503777959) (lf 15503777959)) (node (lf 3391835) (lf 7453178242589612261398) (lf 3391835) (lf 3391835))) (node (node (lf 56628540203047) (lf 8486367050803601473564) (lf 56628540203047) (lf 56628540203047)) (node (lf 14564270277) (lf 1116994970223067194) (lf 14564270277) (lf 14564270277)) (node (lf 2023635) (lf 138001058758704) (lf 2023635) (lf 2023635)) (node (lf 1105931) (lf 7453367395972985421850) (lf 1105931) (lf 1105931)))) (node (node (node (lf 1188989886728896516) (lf 1106010) (lf 7453367404769078444074) (lf 1188989886728896516)) (node (lf 11215908654132681310224) (lf 100067101294636) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 48934106603545) (lf 136347495645270) (lf 48934106603545) (lf 48934106603545)) (node (lf 3293443) (lf 7453151215494289850380) (lf 3293443) (lf 3293443))) (node (node (lf 10182728842672787832836) (lf 123151745499147) (lf 8781541999571487998020) (lf 10182728842672787832836)) (node (lf 9224227824150620029098) (lf 109963645616186) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843297) (lf 1130534357749841932) (lf 1843297) (lf 1843297)) (node (lf 3359031) (lf 7453160227091591118868) (lf 3359031) (lf 3359031))) (node (node (lf 6375596059) (lf 1116998268757737496) (lf 6375596059) (lf 6375596059)) (node (lf 1613893) (lf 7379535399074901999670) (lf 1613893) (lf 1613893)) (node (lf 61030076801099) (lf 134702523777060) (lf 61030076801099) (lf 61030076801099)) (node (lf 3506533) (lf 7969741119849947774998) (lf 3506533) (lf 3506533))) (node (node (lf 1333091880732508196) (lf 1035913683048022044) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 6241738765) (lf 8265096213702441074752) (lf 6241738765) (lf 6241738765)) (node (lf 8523817079) (lf 134703463465030) (lf 8523817079) (lf 8523817079)) (node (lf 9060401176) (lf 828759099465662500) (lf 9060401176) (lf 9060401176))))) (node (node (node (node (lf 548883) (lf 94567328481320) (lf 972867685371740196) (lf 548883)) (node (lf 59926403964941) (lf 12885426216) (lf 59926403964941) (lf 59926403964941)) (node (lf 130855776895174) (lf 954873077937373256) (lf 130855776895174) (lf 130855776895174)) (node (lf 206716307144792) (lf 1103500668712976446) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 774704907278172292) (lf 954863185889493046) (lf 891809488611885104) (lf 774704907278172292)) (node (lf 11437512784544503578662) (lf 8486340038001930223660) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136903762026697) (lf 126450951569498) (lf 136903762026697) (lf 136903762026697)) (node (lf 3244303) (lf 7453178237092054122508) (lf 3244303) (lf 3244303))) (node (node (lf 12215050374) (lf 900805692213133336) (lf 12215050374) (lf 12215050374)) (node (lf 96111964126363120197550110) (lf 13422477384) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 13134604257418382426180) (lf 1103473178237517846) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3457347) (lf 7305703368091958116372) (lf 3457347) (lf 3457347))) (node (node (lf 6644129827) (lf 139646433312792) (lf 6644129827) (lf 6644129827)) (node (lf 47834058006599) (lf 100062672404534) (lf 47834058006599) (lf 47834058006599)) (node (lf 13503516619794991923246) (lf 1103489671985922086) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3506547) (lf 7305793441184017317910) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1597587) (lf 136348502523944) (lf 101166210596902) (lf 1597587)) (node (lf 97318390243469) (lf 1035930175722176552) (lf 97318390243469) (lf 97318390243469)) (node (lf 102762974726246480931749908) (lf 1008916274808094792) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056413) (lf 134703462727750) (lf 2056413) (lf 2056413))) (node (node (lf 3288473613) (lf 105558888153099) (lf 891820490707484740) (lf 3288473613)) (node (lf 135801968320663) (lf 1026915279752052780) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584825608357357895706) (lf 1144040757645885542) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3277083) (lf 8781415867995595816972) (lf 3277083) (lf 3277083))) (node (node (lf 85232590831888008332066826) (lf 12214255640) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 21475369008) (lf 737366) (lf 21475369008) (lf 21475369008)) (node (lf 61029808136231) (lf 137998776270870) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342673) (lf 7453376399873705295892) (lf 3342673) (lf 3342673))) (node (node (lf 125905692565667) (lf 10469720092) (lf 125905692565667) (lf 125905692565667)) (node (lf 1646665) (lf 8265042167208377647162) (lf 1646665) (lf 1646665)) (node (lf 1007699) (lf 138001058709546) (lf 1007699) (lf 1007699)) (node (lf 3473789) (lf 828753601236353050) (lf 3473789) (lf 3473789)))) (node (node (node (lf 882795696851353733) (lf 12483354682) (lf 972868784883367974) (lf 882795696851353733)) (node (lf 3154468903) (lf 136347495612456) (lf 3154468903) (lf 3154468903)) (node (lf 52232641470535) (lf 116555346821204) (lf 52232641470535) (lf 52232641470535)) (node (lf 14093884496544902398014) (lf 134706147213406) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12013707411) (lf 116557561544788) (lf 12348801104) (lf 12013707411)) (node (lf 34638576115739) (lf 105565330604086) (lf 34638576115739) (lf 34638576115739)) (node (lf 123160135106716) (lf 1130484879725854732) (lf 123160135106716) (lf 123160135106716)) (node (lf 3162411) (lf 891789697402585100) (lf 3162411) (lf 3162411))) (node (node (lf 14832345243) (lf 1144014369366392856) (lf 14832345243) (lf 14832345243)) (node (lf 6644392003) (lf 136354475212896) (lf 6644392003) (lf 6644392003)) (node (lf 16711999717) (lf 1103492969715548186) (lf 16711999717) (lf 16711999717)) (node (lf 3277151) (lf 6493992586751244533782) (lf 3277151) (lf 3277151))) (node (node (lf 10847144912193109426215) (lf 900805693153017884) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 7181393995) (lf 1026922976736215098) (lf 7181393995) (lf 7181393995)) (node (lf 2056371) (lf 1103492971191943216) (lf 2056371) (lf 2056371)) (node (lf 9060024344) (lf 909811793433018394) (lf 9060024344) (lf 9060024344)))) (node (node (node (lf 221195) (lf 15033524320) (lf 909820588586516522) (lf 221195)) (node (lf 11879686289) (lf 116559775957036) (lf 11879686289) (lf 11879686289)) (node (lf 66526426882121) (lf 1117015860944044118) (lf 66526426882121) (lf 66526426882121)) (node (lf 3514795) (lf 8781316788803793485836) (lf 3514795) (lf 3514795))) (node (node (lf 117108525670533) (lf 9060565082) (lf 1071964470836330564) (lf 117108525670533)) (node (lf 9224227823600260169882) (lf 123157785346106) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1585320401457348696) (lf 1130493676355878932) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3391803) (lf 6493992585651732906004) (lf 3391803) (lf 3391803))) (node (node (lf 12953297041) (lf 109957203165208) (lf 12953297041) (lf 12953297041)) (node (lf 6778593349) (lf 7822320307239519846454) (lf 6778593349) (lf 6778593349)) (node (lf 109412288176133265261609034) (lf 1103489671851704356) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3424615) (lf 7453250300183650320406) (lf 3424615) (lf 3424615))) (node (node (lf 58827831894059) (lf 1008892085552283676) (lf 58827831894059) (lf 58827831894059)) (node (lf 12249124504285802479684) (lf 1026926274868330560) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 8523800679) (lf 16443179088) (lf 8523800679) (lf 8523800679)) (node (lf 123154362794008) (lf 7969786163542802956324) (lf 123154362794008) (lf 123154362794008))))) (node (node (node (node (lf 1138821) (lf 100064618266664) (lf 7453250308979743342630) (lf 1138821)) (node (lf 11068532859376786292772) (lf 737320) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1728595) (lf 9150539933640156676168) (lf 1728595) (lf 1728595)) (node (lf 1121531563521802424) (lf 1130534361105285182) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 385055) (lf 1008906381149601846) (lf 7969903263730184568880) (lf 385055)) (node (lf 105015777091763) (lf 8412580083304722071596) (lf 105015777091763) (lf 105015777091763)) (node (lf 136354476007636) (lf 139646433312858) (lf 136354476007636) (lf 136354476007636)) (node (lf 3178773) (lf 7305649320498383061004) (lf 3178773) (lf 3178773))) (node (node (lf 5972893719) (lf 1116978477548142616) (lf 5972893719) (lf 5972893719)) (node (lf 140200686117051) (lf 126457259802696) (lf 140200686117051) (lf 140200686117051)) (node (lf 107598678076771388835266596) (lf 1130500273559961622) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260743) (lf 882806691967041556) (lf 3260743) (lf 3260743))) (node (node (lf 15235063971) (lf 900805692213231644) (lf 15235063971) (lf 15235063971)) (node (lf 56630687883331) (lf 8486511180285328752694) (lf 56630687883331) (lf 56630687883331)) (node (lf 17114718415) (lf 1103492970520854566) (lf 17114718415) (lf 17114718415)) (node (lf 3408249) (lf 7453376400973216923670) (lf 3408249) (lf 3408249)))) (node (node (node (lf 106501) (lf 11543863340) (lf 7305793449980110340134) (lf 106501)) (node (lf 103915460010125) (lf 109957203165224) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510599237829) (lf 9371972920119112007752) (lf 121510599237829) (lf 121510599237829)) (node (lf 2007229) (lf 134703731048522) (lf 2007229) (lf 2007229))) (node (node (lf 5436219409) (lf 1008916276754251848) (lf 107764488323140) (lf 5436219409)) (node (lf 9076626847213796245654) (lf 1026915279752085548) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241869909) (lf 137999716098084) (lf 6241869909) (lf 6241869909)) (node (lf 3440925) (lf 7969786150348663422988) (lf 3440925) (lf 3440925))) (node (node (lf 85772310036618) (lf 14227767320) (lf 85772310036618) (lf 85772310036618)) (node (lf 12953575601) (lf 868438) (lf 12953575601) (lf 12953575601)) (node (lf 13208400238163494748198) (lf 137998776385558) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3473749) (lf 8781541973183208931348) (lf 3473749) (lf 3473749))) (node (node (lf 125355399856260) (lf 10469851164) (lf 125355399856260) (lf 125355399856260)) (node (lf 5973286983) (lf 8412670162993851039802) (lf 5973286983) (lf 5973286983)) (node (lf 111830139851395718072385586) (lf 909820591069544490) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3383707) (lf 7453277323980437848090) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2751668229) (lf 12885426187) (lf 7969786166841337839658) (lf 2751668229)) (node (lf 7449468967) (lf 139646433181736) (lf 7449468967) (lf 7449468967)) (node (lf 52232641372183) (lf 9150611997831264501844) (lf 52232641372183) (lf 52232641372183)) (node (lf 140204511772862) (lf 6051198665889813790732) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 14161207443) (lf 123154362794070) (lf 7453367415764194721854) (lf 14161207443)) (node (lf 11585104751532957909018) (lf 12214550582) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332690001951) (lf 1130496974353940492) (lf 53332690001951) (lf 53332690001951)) (node (lf 3309867) (lf 909804096851623948) (lf 3309867) (lf 3309867))) (node (node (lf 10537312397) (lf 102260621656088) (lf 10537312397) (lf 10537312397)) (node (lf 14161584323) (lf 136354743648356) (lf 14161584323) (lf 14161584323)) (node (lf 2040037) (lf 137999044821018) (lf 2040037) (lf 2040037)) (node (lf 3408225) (lf 738672807629848598) (lf 3408225) (lf 3408225))) (node (node (lf 126455045701766) (lf 900805694495195164) (lf 126455045701766) (lf 126455045701766)) (node (lf 13624688778) (lf 1144016568390074426) (lf 13624688778) (lf 13624688778)) (node (lf 9224480056518695862450) (lf 1103500667773452336) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 1138712) (lf 7305658340891777351716) (lf 1138712) (lf 1138712)))) (node (node (node (lf 1269899) (lf 15436144742) (lf 891813893100847152) (lf 1269899)) (node (lf 3959873587) (lf 125355869110316) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769429) (lf 1117019159478976598) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211529) (lf 6493929530858903093260) (lf 3211529) (lf 3211529))) (node (node (lf 116558232961156) (lf 139646433181707) (lf 7969903275824812474438) (lf 116558232961156)) (node (lf 12953559213) (lf 136351925076026) (lf 12953559213) (lf 12953559213)) (node (lf 15101296856) (lf 1103478675661520916) (lf 15101296856) (lf 15101296856)) (node (lf 3162431) (lf 7453223277486374420500) (lf 3162431) (lf 3162431))) (node (node (lf 12886179984) (lf 116554273030168) (lf 12886179984) (lf 12886179984)) (node (lf 125908377182403) (lf 9150485880549023481910) (lf 125908377182403) (lf 125908377182403)) (node (lf 1941613) (lf 134701180911652) (lf 1941613) (lf 1941613)) (node (lf 3441003) (lf 792716003158392854) (lf 3441003) (lf 3441003))) (node (node (lf 90068884532267569981440010) (lf 9371972895929856196636) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465223) (lf 1008911876090445888) (lf 5436465223) (lf 5436465223)) (node (lf 7986798647) (lf 138003206307928) (lf 7986798647) (lf 7986798647)) (node (lf 139647305891864) (lf 909828290805055524) (lf 139647305891864) (lf 139647305891864)))))) (node (node (node (node (node (lf 155653) (lf 819740903416971292) (lf 7453340379872779288612) (lf 155653)) (node (lf 837764100167843978) (lf 94564040146984) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 7449731147) (lf 9150593972437638709312) (lf 7449731147) (lf 7449731147)) (node (lf 17114783975) (lf 1130511271360757822) (lf 17114783975) (lf 17114783975))) (node (node (lf 3020136461) (lf 16644104312) (lf 7305766433879904206896) (lf 3020136461)) (node (lf 12550824083) (lf 7379517379178834346028) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769417) (lf 1035951066443415642) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178765) (lf 7969669056758351577100) (lf 3178765) (lf 3178765))) (node (node (lf 47832447000599) (lf 1144037459110920203) (lf 972888576092667978) (lf 47832447000599)) (node (lf 35738356244535) (lf 123158187999296) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504023779) (lf 1130512368053829652) (lf 15504023779) (lf 15504023779)) (node (lf 3350935) (lf 828753600833699860) (lf 3350935) (lf 3350935))) (node (node (lf 1335331) (lf 123151745466392) (lf 1335331) (lf 1335331)) (node (lf 1026930679425286276) (lf 9150539923744552026166) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315693613) (lf 1130534359360454692) (lf 7315693613) (lf 7315693613)) (node (lf 3309935) (lf 909828289865531414) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1204359) (lf 9060401192) (lf 7969786164642314584102) (lf 1204359)) (node (lf 97318390292621) (lf 16643981352) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107586627) (lf 1144024264971305032) (lf 6107586627) (lf 6107586627)) (node (lf 1007675) (lf 1103512763743715396) (lf 1007675) (lf 1007675))) (node (node (lf 1187975) (lf 102263910252602) (lf 882809992917844030) (lf 1187975)) (node (lf 101717107859607) (lf 900814490588217388) (lf 101717107859607) (lf 101717107859607)) (node (lf 52233044189211) (lf 9150621011627589025888) (lf 52233044189211) (lf 52233044189211)) (node (lf 3227927) (lf 7453232280287582666764) (lf 3227927) (lf 3227927))) (node (node (lf 50029725442067) (lf 6040125464) (lf 50029725442067) (lf 50029725442067)) (node (lf 139650863194298) (lf 14227816532) (lf 139650863194298) (lf 139650863194298)) (node (lf 15906676901) (lf 1130507970141470742) (lf 15906676901) (lf 15906676901)) (node (lf 3490121) (lf 101165002637332) (lf 3490121) (lf 3490121))) (node (node (lf 15235113123) (lf 9150359765465805717532) (lf 15235113123) (lf 15235113123)) (node (lf 127007486189767) (lf 1035927976967716918) (lf 127007486189767) (lf 127007486189767)) (node (lf 1941681) (lf 1130522264866586662) (lf 1941681) (lf 1941681)) (node (lf 3539321) (lf 7969903249436533407766) (lf 3539321) (lf 3539321)))) (node (node (node (lf 2483134469) (lf 94567328858156) (lf 891803991053746214) (lf 2483134469)) (node (lf 8707709976289488486540) (lf 1026937269984591912) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 9003002018649834406036) (lf 9372062992111659581512) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2089087) (lf 134704670638160) (lf 2089087) (lf 2089087))) (node (node (lf 1543675923) (lf 1144024265575612488) (lf 108863999950918) (lf 1543675923)) (node (lf 136352328261814) (lf 1026915280154820652) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510321693) (lf 138001997799494) (lf 6510321693) (lf 6510321693)) (node (lf 3211559) (lf 972878683977744396) (lf 3211559) (lf 3211559))) (node (node (lf 15944730714125) (lf 15435874328) (lf 15944730714125) (lf 15944730714125)) (node (lf 869299194305118384) (lf 15435874394) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16040911015) (lf 1130496975293464602) (lf 16040911015) (lf 16040911015)) (node (lf 3490135) (lf 6125012669280108625942) (lf 3490135) (lf 3490135))) (node (node (lf 30239724216359) (lf 7379562406379015110684) (lf 30239724216359) (lf 30239724216359)) (node (lf 119310502125765) (lf 1026922976333479994) (lf 119310502125765) (lf 119310502125765)) (node (lf 2007219) (lf 138000118562858) (lf 2007219) (lf 2007219)) (node (lf 3539327) (lf 972878684917268506) (lf 3539327) (lf 3539327)))) (node (node (node (lf 4899282969) (lf 1106006) (lf 101166479032362) (lf 4899282969)) (node (lf 91880723694654925561987088) (lf 136347495776296) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 53332287348821) (lf 123151745499222) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227907) (lf 7010429357724455305228) (lf 3227907) (lf 3227907))) (node (node (lf 46730922074131) (lf 139647037456470) (lf 891820483728162884) (lf 46730922074131)) (node (lf 105015911276715) (lf 136351656640566) (lf 105015911276715) (lf 105015911276715)) (node (lf 69825364418639) (lf 1130514566540247052) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211569) (lf 6124994653782087483412) (lf 3211569) (lf 3211569))) (node (node (lf 8117414155484147122316) (lf 105558888153112) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14161633475) (lf 16643981418) (lf 14161633475) (lf 14161633475)) (node (lf 61030211084363) (lf 1130496975964553252) (lf 61030211084363) (lf 61030211084363)) (node (lf 3391845) (lf 7305658333195195957270) (lf 3391845) (lf 3391845))) (node (node (lf 2751782949) (lf 85767947468828) (lf 2751782949) (lf 2751782949)) (node (lf 5436432397) (lf 9150485886046581620800) (lf 5436432397) (lf 5436432397)) (node (lf 2007269) (lf 138001461477438) (lf 2007269) (lf 2007269)) (node (lf 109960491499544) (lf 7305676355290286866468) (lf 109960491499544) (lf 109960491499544))))) (node (node (node (node (lf 286731) (lf 85771235967004) (lf 7969885242734605287460) (lf 286731)) (node (lf 26941055131661) (lf 1144008871808172072) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893198023) (lf 1035933474525855808) (lf 13893198023) (lf 13893198023)) (node (lf 1693419988264583256) (lf 909831586588475454) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 702640716170477700) (lf 17046683659) (lf 882802289357127728) (lf 702640716170477700)) (node (lf 34638307581975) (lf 837764094462738476) (lf 34638307581975) (lf 34638307581975)) (node (lf 103971162662587912732344344) (lf 1035953265466703962) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3326221) (lf 828747003226963980) (lf 3326221) (lf 3326221))) (node (node (lf 100065692762246) (lf 136348770959466) (lf 100065692762246) (lf 100065692762246)) (node (lf 34638576148511) (lf 136352327729216) (lf 34638576148511) (lf 34638576148511)) (node (lf 15504007331) (lf 1130534358286712852) (lf 15504007331) (lf 15504007331)) (node (lf 3506497) (lf 7453250299084138692628) (lf 3506497) (lf 3506497))) (node (node (lf 3422871587) (lf 7114276888) (lf 3422871587) (lf 3422871587)) (node (lf 1630279) (lf 1035927976699150390) (lf 1630279) (lf 1630279)) (node (lf 15906676909) (lf 134702523793446) (lf 15906676909) (lf 15906676909)) (node (lf 3391859) (lf 1071957876451164182) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1335435) (lf 126453166161960) (lf 909828290939273254) (lf 1335435)) (node (lf 130303739125925) (lf 100061329932328) (lf 130303739125925) (lf 130303739125925)) (node (lf 1744981) (lf 1117002666804461640) (lf 1744981) (lf 1744981)) (node (lf 893021) (lf 134703462613062) (lf 893021) (lf 893021))) (node (node (lf 113259362467974) (lf 102263910383674) (lf 972881985465417790) (lf 113259362467974)) (node (lf 105015642742935) (lf 954857686116761644) (lf 105015642742935) (lf 105015642742935)) (node (lf 50033349713947) (lf 9371981942711529554020) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162395) (lf 7453250294686092181516) (lf 3162395) (lf 3162395))) (node (node (lf 50031738740763) (lf 900814488306286616) (lf 50031738740763) (lf 50031738740763)) (node (lf 175926223028272) (lf 14227947604) (lf 175926223028272) (lf 175926223028272)) (node (lf 61029808365607) (lf 1103492969447112726) (lf 61029808365607) (lf 61029808365607)) (node (lf 3490125) (lf 7453367392674450538516) (lf 3490125) (lf 3490125))) (node (node (lf 10773096719422698307588) (lf 109961632350236) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1035937878814244998) (lf 864793389076840506) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 974931) (lf 1130534359494672422) (lf 974931) (lf 974931)) (node (lf 3391869) (lf 6493992588950267789338) (lf 3391869) (lf 3391869)))) (node (node (node (lf 11074183301) (lf 1144008872681259052) (lf 7969903258232626429990) (lf 11074183301)) (node (lf 3288719399) (lf 6040502312) (lf 3288719399) (lf 3288719399)) (node (lf 52232775721031) (lf 1117009263874195540) (lf 52232775721031) (lf 52232775721031)) (node (lf 69826438225983) (lf 138004682096720) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5570256915) (lf 1008922874092453972) (lf 111063023206474) (lf 5570256915)) (node (lf 16644571321) (lf 1144008871808679980) (lf 16644571321) (lf 16644571321)) (node (lf 15101305045) (lf 666609718516678668) (lf 15101305045) (lf 15101305045)) (node (lf 3424553) (lf 7453367388276404027404) (lf 3424553) (lf 3424553))) (node (node (lf 10537361557) (lf 837769590141796376) (lf 10537361557) (lf 10537361557)) (node (lf 6644342851) (lf 125359358771296) (lf 6644342851) (lf 6644342851)) (node (lf 131407143297191) (lf 1130507970409906202) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440987) (lf 7969687076654419230742) (lf 3440987) (lf 3440987))) (node (node (lf 10846928735012546469922) (lf 864776897476165660) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 118760746303684) (lf 1144016568389943354) (lf 118760746303684) (lf 118760746303684)) (node (lf 2023603) (lf 1130507971886301232) (lf 2023603) (lf 2023603)) (node (lf 100064618266635) (lf 7453376403172240179226) (lf 100064618266635) (lf 100064618266635)))) (node (node (node (lf 1188989886728962064) (lf 737291) (lf 882798990822244394) (lf 1188989886728962064)) (node (lf 11215908654132547092496) (lf 102266124582956) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 53332287348809) (lf 139646433181782) (lf 53332287348809) (lf 53332287348809)) (node (lf 3318163) (lf 666609716033650700) (lf 3318163) (lf 3318163))) (node (node (lf 83418980732527781374738436) (lf 123154631229530) (lf 909834882237677636) (lf 83418980732527781374738436)) (node (lf 9224227824150620029082) (lf 116560715481146) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690051153) (lf 1130485979774369812) (lf 53332690051153) (lf 53332690051153)) (node (lf 3408183) (lf 7969669061156398088212) (lf 3408183) (lf 3408183))) (node (node (lf 4228112407) (lf 1144019866924613656) (lf 4228112407) (lf 4228112407)) (node (lf 5704818755) (lf 837769592289312822) (lf 5704818755) (lf 5704818755)) (node (lf 61030076801067) (lf 101166076616740) (lf 61030076801067) (lf 61030076801067)) (node (lf 3539301) (lf 6494019608349008805910) (lf 3539301) (lf 3539301))) (node (node (lf 1400875) (lf 85769021243420) (lf 1400875) (lf 1400875)) (node (lf 7315529797) (lf 954868681233039424) (lf 7315529797) (lf 7315529797)) (node (lf 8121147495) (lf 138001998348358) (lf 8121147495) (lf 8121147495)) (node (lf 9328836632) (lf 7010555471708161441828) (lf 9328836632) (lf 9328836632))))) (node (node (node (node (lf 548899) (lf 1105960) (lf 972867685774458916) (lf 548899)) (node (lf 26941055082509) (lf 13422362664) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465225) (lf 8265096218100487585864) (lf 5436465225) (lf 5436465225)) (node (lf 16712130777) (lf 1130522266477199422) (lf 16712130777) (lf 16712130777))) (node (node (lf 253969) (lf 100064618528822) (lf 7969885249331675054128) (lf 253969)) (node (lf 11437512784544503578646) (lf 837764095804915756) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136904298930377) (lf 1117019159478976602) (lf 136904298930377) (lf 136904298930377)) (node (lf 3260687) (lf 693631314737446924) (lf 3260687) (lf 3260687))) (node (node (lf 100065692762246) (lf 954848888546885656) (lf 100065692762246) (lf 100065692762246)) (node (lf 96114251527134608588390430) (lf 13422510152) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 13134604257418382426148) (lf 1130494776001740822) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3162439) (lf 7453277320681902964756) (lf 3162439) (lf 3162439))) (node (node (lf 11208532131) (lf 774704900767809564) (lf 11208532131) (lf 11208532131)) (node (lf 56630151028807) (lf 1116992771199811638) (lf 56630151028807) (lf 56630151028807)) (node (lf 13503584176538181550126) (lf 1130511269750145062) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3539315) (lf 7453367393773962166294) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1597603) (lf 136348770959400) (lf 1071957877524906022) (lf 1597603)) (node (lf 130304007577765) (lf 102261695397928) (lf 130304007577765) (lf 130304007577765)) (node (lf 119311307530437) (lf 9150593976835685220424) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056381) (lf 138001997611078) (lf 2056381) (lf 2056381))) (node (node (lf 5435957261) (lf 109960223178824) (lf 909834889216999492) (lf 5435957261)) (node (lf 7010591510958326464662) (lf 1035922479141011500) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584816600607743361050) (lf 9372063008604333998182) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3293467) (lf 828759097855049740) (lf 3293467) (lf 3293467))) (node (node (lf 85232590957989897477251082) (lf 12482723864) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953575613) (lf 15033172054) (lf 12953575613) (lf 12953575613)) (node (lf 65427854647335) (lf 1103500666028621846) (lf 65427854647335) (lf 65427854647335)) (node (lf 3375445) (lf 891794095449096212) (lf 3375445) (lf 3375445))) (node (node (lf 94569074278532) (lf 123155772080156) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535120453701) (lf 9371846811632964010042) (lf 44535120453701) (lf 44535120453701)) (node (lf 811091) (lf 1130507971483648042) (lf 811091) (lf 811091)) (node (lf 3506557) (lf 7453232287984164061210) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1237127) (lf 12482723851) (lf 91265773994022) (lf 1237127)) (node (lf 4228243499) (lf 139646433148968) (lf 4228243499) (lf 4228243499)) (node (lf 52232641470487) (lf 1117009263874228308) (lf 52232641470487) (lf 52232641470487)) (node (lf 140204310388927) (lf 138004682096734) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 14161191059) (lf 1144030862041055243) (lf 118759604600920) (lf 14161191059)) (node (lf 34638576050203) (lf 109963377180726) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690034775) (lf 1130488178260787212) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195179) (lf 7969885229540465754124) (lf 3195179) (lf 3195179))) (node (node (lf 86322065875085) (lf 864793387331960856) (lf 86322065875085) (lf 86322065875085)) (node (lf 97322144410151951708749891) (lf 139653010145376) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 2040039) (lf 1130514567479771162) (lf 2040039) (lf 2040039)) (node (lf 3318163) (lf 828752501456273430) (lf 3318163) (lf 3318163))) (node (node (lf 10847144912193109418018) (lf 900805693421453340) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 58829979607107) (lf 9371972912422530613306) (lf 58829979607107) (lf 58829979607107)) (node (lf 1859795) (lf 1130514568956166192) (lf 1859795) (lf 1859795)) (node (lf 94567060045848) (lf 6272640672762163413028) (lf 94567060045848) (lf 94567060045848)))) (node (node (node (lf 352267) (lf 15301927012) (lf 7969903260431649685546) (lf 352267)) (node (lf 12953460881) (lf 11543429164) (lf 12953460881) (lf 12953460881)) (node (lf 48934106505241) (lf 1144037459110920278) (lf 48934106505241) (lf 48934106505241)) (node (lf 3547567) (lf 6051207673089068548108) (lf 3547567) (lf 3547567))) (node (node (lf 85771907383428) (lf 9329000538) (lf 972885277960503364) (lf 85771907383428)) (node (lf 12953559227) (lf 125356808634426) (lf 12953559227) (lf 12953559227)) (node (lf 1585320401457348688) (lf 1103473178103300116) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3440955) (lf 828752501322055700) (lf 3440955) (lf 3440955))) (node (node (lf 15100780689) (lf 1008916274136809496) (lf 15100780689) (lf 15100780689)) (node (lf 55531042054213) (lf 900819987072614454) (lf 55531042054213) (lf 55531042054213)) (node (lf 109412288176133265261609002) (lf 1103490771363348516) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3457383) (lf 765694406333644822) (lf 3457383) (lf 3457383))) (node (node (lf 90067113590792198824411146) (lf 9150593952646429409308) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12249124504285399777292) (lf 105560230510656) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 8523800663) (lf 16845832272) (lf 8523800663) (lf 8523800663)) (node (lf 125353386082328) (lf 855785095276511268) (lf 125353386082328) (lf 125353386082328))))) (node (node (node (node (lf 1204357) (lf 100059182333963) (lf 7969759143044550311974) (lf 1204357)) (node (lf 11068532857727317475340) (lf 15033172008) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5839167571) (lf 9371900862525073948744) (lf 5839167571) (lf 5839167571)) (node (lf 2056315) (lf 1103490773510832196) (lf 2056315) (lf 2056315))) (node (node (lf 647199) (lf 100064887128118) (lf 909823888060923952) (lf 647199)) (node (lf 101717107957927) (lf 8486367059599694495788) (lf 101717107957927) (lf 101717107957927)) (node (lf 136354006204616) (lf 1144050653250650202) (lf 136354006204616) (lf 136354006204616)) (node (lf 3195157) (lf 7453223273088327909388) (lf 3195157) (lf 3195157))) (node (node (lf 5972893717) (lf 1144000075715018776) (lf 5972893717) (lf 5972893717)) (node (lf 140200686117047) (lf 13422641224) (lf 140200686117047) (lf 140200686117047)) (node (lf 13134604257418382180388) (lf 134702523662358) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3293511) (lf 891813891221798932) (lf 3293511) (lf 3293511))) (node (node (lf 11476983971) (lf 1116978477548240924) (lf 11476983971) (lf 11476983971)) (node (lf 12027664488512367419458) (lf 9150593966940080570422) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 139654017630414) (lf 1130514568285077542) (lf 139654017630414) (lf 139654017630414)) (node (lf 3424633) (lf 891795194960723990) (lf 3424633) (lf 3424633)))) (node (node (node (lf 172037) (lf 837764098019508268) (lf 7453367402570055188518) (lf 172037)) (node (lf 130303739076749) (lf 1026930672914726952) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510599237781) (lf 1035937872572366920) (lf 121510599237781) (lf 121510599237781)) (node (lf 1941725) (lf 138002265931850) (lf 1941725) (lf 1941725))) (node (node (lf 1187981) (lf 1026930675263766600) (lf 1071964475802632260) (lf 1187981)) (node (lf 9076653869361651826838) (lf 1035922479141044268) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761947) (lf 137999850315814) (lf 761947) (lf 761947)) (node (lf 3178789) (lf 882806691430170636) (lf 3178789) (lf 3178789))) (node (node (lf 102265051635850) (lf 704536) (lf 102265051635850) (lf 102265051635850)) (node (lf 106115557171377) (lf 16643981398) (lf 106115557171377) (lf 106115557171377)) (node (lf 13208400242012120989734) (lf 1103512760656707606) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3490133) (lf 909808493958610964) (lf 3490133) (lf 3490133))) (node (node (lf 1026915284114751620) (lf 136349911810076) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436416069) (lf 8486457139288823463994) (lf 5436416069) (lf 5436416069)) (node (lf 2023669) (lf 909820591472197674) (lf 2023669) (lf 2023669)) (node (lf 3408255) (lf 882806692369694746) (lf 3408255) (lf 3408255)))) (node (node (node (lf 4899151877) (lf 13422878792) (lf 855785095679164458) (lf 4899151877)) (node (lf 7449600047) (lf 1117015860944044072) (lf 7449600047) (lf 7449600047)) (node (lf 65427317907479) (lf 9150621005030519259220) (lf 65427317907479) (lf 65427317907479)) (node (lf 140204511707326) (lf 6124985642184786214924) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 12013756563) (lf 123154631229526) (lf 7453376422963449479230) (lf 12013756563)) (node (lf 11585104751532957843482) (lf 123157516910646) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 52232909938767) (lf 1130500272888872972) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326251) (lf 8781559983183671934988) (lf 3326251) (lf 3326251))) (node (node (lf 12684861589) (lf 102261695397912) (lf 12684861589) (lf 12684861589)) (node (lf 15235326147) (lf 139653278580836) (lf 15235326147) (lf 15235326147)) (node (lf 1876169) (lf 1130534358689366042) (lf 1876169) (lf 1876169)) (node (lf 3440993) (lf 7969732112650693017622) (lf 3440993) (lf 3440993))) (node (node (lf 1035927981061849222) (lf 9371846795140289593372) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 113263322349706) (lf 9372062984415078187066) (lf 113263322349706) (lf 113263322349706)) (node (lf 991349) (lf 1130522265537675312) (lf 991349) (lf 991349)) (node (lf 100064618266648) (lf 7453232293481722200100) (lf 100064618266648) (lf 100064618266648)))) (node (node (node (lf 1400971) (lf 15435874315) (lf 909828291610361904) (lf 1400971)) (node (lf 12550856883) (lf 126455380754476) (lf 12550856883) (lf 12550856883)) (node (lf 53332287332377) (lf 1144040757645852758) (lf 53332287332377) (lf 53332287332377)) (node (lf 3227913) (lf 7231799293808627335180) (lf 3227913) (lf 3227913))) (node (node (lf 954848892909928580) (lf 139647305891930) (lf 972886377069412422) (lf 954848892909928580)) (node (lf 12953559197) (lf 109964048269376) (lf 12953559197) (lf 12953559197)) (node (lf 6913040483) (lf 1130500273425743892) (lf 6913040483) (lf 6913040483)) (node (lf 3211583) (lf 738671708118220820) (lf 3211583) (lf 3211583))) (node (node (lf 15033663632) (lf 1008922871206674456) (lf 15033663632) (lf 15033663632)) (node (lf 125908377215173) (lf 9371846809433940754486) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315742821) (lf 137999715794980) (lf 7315742821) (lf 7315742821)) (node (lf 3457387) (lf 7969786155846221561878) (lf 3457387) (lf 3457387))) (node (node (lf 102815948431523) (lf 11543085096) (lf 102815948431523) (lf 102815948431523)) (node (lf 6376005711) (lf 1026926274868363328) (lf 6376005711) (lf 6376005711)) (node (lf 7986667575) (lf 16443179102) (lf 7986667575) (lf 7986667575)) (node (lf 774704907143184412) (lf 101166076264484) (lf 774704907143184412) (lf 774704907143184412)))))) (node (node (node (node (node (lf 286725) (lf 954848892238331932) (lf 7453367401470543560740) (lf 286725)) (node (lf 102266058326154) (lf 1008900880973791272) (lf 102266058326154) (lf 102266058326154)) (node (lf 6375989319) (lf 8486529200181396406336) (lf 6375989319) (lf 6375989319)) (node (lf 17114783927) (lf 1130512370872401982) (lf 17114783927) (lf 17114783927))) (node (node (lf 80999653353768227677749252) (lf 16643981323) (lf 7453340386469849055280) (lf 80999653353768227677749252)) (node (lf 837769598262853778) (lf 7822239236948668891180) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 53332287234073) (lf 123152416637018) (lf 53332287234073) (lf 53332287234073)) (node (lf 3195149) (lf 6051225687487578062860) (lf 3195149) (lf 3195149))) (node (node (lf 10256632915856673923090) (lf 1144037459983581280) (lf 118753564754000) (lf 10256632915856673923090)) (node (lf 69823350956091) (lf 125357211287616) (lf 69823350956091) (lf 69823350956091)) (node (lf 15369789635) (lf 1103492969312894996) (lf 15369789635) (lf 15369789635)) (node (lf 3375425) (lf 7305658332095684329492) (lf 3375425) (lf 3375425))) (node (node (lf 2617548835) (lf 125351037157400) (lf 2617548835) (lf 2617548835)) (node (lf 8412670170696942895236) (lf 9371900852629469298742) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 892973) (lf 1130496976098770982) (lf 892973) (lf 892973)) (node (lf 3342703) (lf 101165136740374) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1335431) (lf 9060433960) (lf 855785095410728998) (lf 1335431)) (node (lf 130304007577771) (lf 17046683688) (lf 130304007577771) (lf 130304007577771)) (node (lf 14295916739) (lf 1008916274136957000) (lf 14295916739) (lf 14295916739)) (node (lf 2089211) (lf 1130534361507938372) (lf 2089211) (lf 2089211))) (node (node (lf 1695889) (lf 1026922978950807610) (lf 891817192172601406) (lf 1695889)) (node (lf 135802102669479) (lf 9150485875051465343020) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133398212635) (lf 1117015860944126048) (lf 51133398212635) (lf 51133398212635)) (node (lf 3277079) (lf 828755799320117260) (lf 3277079) (lf 3277079))) (node (node (lf 50031738724379) (lf 7113867288) (lf 50031738724379) (lf 50031738724379)) (node (lf 139650863194294) (lf 123159530176596) (lf 139650863194294) (lf 139650863194294)) (node (lf 15369543845) (lf 1103489670912180246) (lf 15369543845) (lf 15369543845)) (node (lf 3195211) (lf 7305766418486741418004) (lf 3195211) (lf 3195211))) (node (node (lf 8338730055520019054755) (lf 100066027552796) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127007486173379) (lf 9150620988537844842550) (lf 127007486173379) (lf 127007486173379)) (node (lf 15973843120) (lf 134701315244070) (lf 15973843120) (lf 15973843120)) (node (lf 3187075) (lf 909809594409762838) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000375941) (lf 1035922481624170540) (lf 7969885243834116915238) (lf 10000375941)) (node (lf 8707709974640019669132) (lf 1035944469373550632) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9002984002601856041108) (lf 116554273046612) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 69826975227999) (lf 16442441808) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1812111379) (lf 116557292978260) (lf 1071965575314260038) (lf 1812111379)) (node (lf 136352328261814) (lf 9150611975841031946284) (lf 136352328261814) (lf 136352328261814)) (node (lf 761941) (lf 138002266234954) (lf 761941) (lf 761941)) (node (lf 3227943) (lf 101164465766412) (lf 3227943) (lf 3227943))) (node (node (lf 51129237069837) (lf 868376) (lf 51129237069837) (lf 51129237069837)) (node (lf 1597507) (lf 868442) (lf 1597507) (lf 1597507)) (node (lf 16577781959) (lf 1130500273828397082) (lf 16577781959) (lf 16577781959)) (node (lf 3277145) (lf 828747003898052630) (lf 3277145) (lf 3277145))) (node (node (lf 56628003282983) (lf 864776896133988380) (lf 56628003282983) (lf 56628003282983)) (node (lf 13490512069) (lf 1035930175722438714) (lf 13490512069) (lf 13490512069)) (node (lf 2056439) (lf 1103512761998884906) (lf 2056439) (lf 2056439)) (node (lf 9059893259) (lf 101165405290522) (lf 9059893259) (lf 9059893259)))) (node (node (node (lf 1188972293469110276) (lf 704523) (lf 7453340383171314171946) (lf 1188972293469110276)) (node (lf 11215841098488869093392) (lf 139646433312808) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48934106603593) (lf 125351037190230) (lf 48934106603593) (lf 48934106603593)) (node (lf 3252619) (lf 7231790286609372577804) (lf 3252619) (lf 3252619))) (node (node (lf 46731190542357) (lf 139646433148939) (lf 7969885260326791331908) (lf 46731190542357)) (node (lf 105015911276699) (lf 139650191573046) (lf 105015911276699) (lf 105015911276699)) (node (lf 105785658228184424664121374) (lf 137998105182220) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244337) (lf 828744804740546580) (lf 3244337) (lf 3244337))) (node (node (lf 2080595991) (lf 1008911876090232856) (lf 2080595991) (lf 2080595991)) (node (lf 15235375299) (lf 17046683754) (lf 15235375299) (lf 15235375299)) (node (lf 61030211084331) (lf 1103478676735262756) (lf 61030211084331) (lf 61030211084331)) (node (lf 3424613) (lf 7453232285785140805654) (lf 3424613) (lf 3424613))) (node (node (lf 3288670247) (lf 1008892084881113116) (lf 3288670247) (lf 3288670247)) (node (lf 6241738821) (lf 9371846814931498893376) (lf 6241738821) (lf 6241738821)) (node (lf 2007253) (lf 134703329247300) (lf 2007253) (lf 2007253)) (node (lf 116557292929048) (lf 7453250307880231714852) (lf 116557292929048) (lf 116557292929048))))) (node (node (node (node (lf 548875) (lf 1116978478823964700) (lf 909817290051633188) (lf 548875)) (node (lf 59926672416811) (lf 12214255656) (lf 59926672416811) (lf 59926672416811)) (node (lf 16040714443) (lf 1116998268758081600) (lf 16040714443) (lf 16040714443)) (node (lf 206716307161204) (lf 1130514569895690302) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 774698310208405636) (lf 837769595577647158) (lf 7969876242132420296752) (lf 774698310208405636)) (node (lf 65425170161703) (lf 837764094731173932) (lf 65425170161703) (lf 65425170161703)) (node (lf 123709622493385) (lf 125351439925338) (lf 123709622493385) (lf 123709622493385)) (node (lf 3162383) (lf 7010456379322219577356) (lf 3162383) (lf 3162383))) (node (node (lf 10134634630) (lf 139646433312779) (lf 10134634630) (lf 10134634630)) (node (lf 69823216705591) (lf 139650862661696) (lf 69823216705591) (lf 69823216705591)) (node (lf 1035953273856082082) (lf 1130488178931875862) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3522881) (lf 7969759133148945661972) (lf 3522881) (lf 3522881))) (node (node (lf 6644097059) (lf 123152416636952) (lf 6644097059) (lf 6644097059)) (node (lf 43435608825923) (lf 1116992771199778870) (lf 43435608825923) (lf 43435608825923)) (node (lf 1957999) (lf 138001058676774) (lf 1957999) (lf 1957999)) (node (lf 3424627) (lf 7305766419586253045782) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1597579) (lf 9060565032) (lf 101166210482214) (lf 1597579)) (node (lf 130303739125901) (lf 864793387331960872) (lf 130303739125901) (lf 130303739125901)) (node (lf 102762974726248130400632900) (lf 1144024264971337800) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1711434936395595868) (lf 138001997496390) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1187857) (lf 1116994971498381370) (lf 104465953439806) (lf 1187857)) (node (lf 135802505322663) (lf 9371900847131911159852) (lf 135802505322663) (lf 135802505322663)) (node (lf 104576584825608357357961290) (lf 1117018059967381604) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3195163) (lf 7969759128750899150860) (lf 3195163) (lf 3195163))) (node (node (lf 50031738707987) (lf 1035922479140667416) (lf 50031738707987) (lf 50031738707987)) (node (lf 21475369022) (lf 136353669906516) (lf 21475369022) (lf 21475369022)) (node (lf 56631493189671) (lf 1130514567211335702) (lf 56631493189671) (lf 56631493189671)) (node (lf 3178833) (lf 882786896194338836) (lf 3178833) (lf 3178833))) (node (node (lf 88255274378863047984037892) (lf 116558702215196) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1035941177416278150) (lf 7822320309438543102010) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 974899) (lf 1130500274902138922) (lf 974899) (lf 974899)) (node (lf 3416479) (lf 828752501724708890) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221666949) (lf 12214919222) (lf 909818390502785062) (lf 13221666949)) (node (lf 4228259887) (lf 125351037157416) (lf 4228259887) (lf 4228259887)) (node (lf 52232775720983) (lf 1144030862041071700) (lf 52232775720983) (lf 52232775720983)) (node (lf 14093884496544902529118) (lf 134704670687320) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10134659219) (lf 1026937269984591883) (lf 1071967774337515594) (lf 10134659219)) (node (lf 1531963) (lf 9372062976718496792620) (lf 1531963) (lf 1531963)) (node (lf 15101304989) (lf 1103463281961631756) (lf 15101304989) (lf 15101304989)) (node (lf 3457321) (lf 882782498147827724) (lf 3457321) (lf 3457321))) (node (node (lf 10537361549) (lf 864791188308672536) (lf 10537361549) (lf 10537361549)) (node (lf 5033746499) (lf 126458870415456) (lf 5033746499) (lf 5033746499)) (node (lf 9076870067985174806694) (lf 1130511268944838682) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473755) (lf 6125057705276382412822) (lf 3473755) (lf 3473755))) (node (node (lf 10847144907794660253730) (lf 9371810766343270563868) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 1663051) (lf 8486511182484352008250) (lf 1663051) (lf 1663051)) (node (lf 2056419) (lf 1103490772168654896) (lf 2056419) (lf 2056419)) (node (lf 85770966892568) (lf 891797393983979546) (lf 85770966892568) (lf 85770966892568)))) (node (node (node (lf 1138699) (lf 1138778) (lf 7453376411968333201450) (lf 1138699)) (node (lf 106114751766673) (lf 105564659515436) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526963769431) (lf 1026943867054456918) (lf 66526963769431) (lf 66526963769431)) (node (lf 3350935) (lf 7969660049559096819724) (lf 3350935) (lf 3350935))) (node (node (lf 10182981046450943836164) (lf 125351037190155) (lf 972885277557784644) (lf 10182981046450943836164)) (node (lf 9224227824150619963546) (lf 12482953274) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332690018385) (lf 1130488178797658132) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522871) (lf 7453178241490100633620) (lf 3522871) (lf 3522871))) (node (node (lf 6375596055) (lf 954873077803057176) (lf 6375596055) (lf 6375596055)) (node (lf 6778560579) (lf 7379562420672666271798) (lf 6778560579) (lf 6778560579)) (node (lf 61030076604459) (lf 138001058660388) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359079) (lf 828755799991205910) (lf 3359079) (lf 3359079))) (node (node (lf 58827026571307) (lf 1144000075715526684) (lf 58827026571307) (lf 58827026571307)) (node (lf 5436383245) (lf 9150539929242110165056) (lf 5436383245) (lf 5436383245)) (node (lf 8121147479) (lf 134703731900490) (lf 8121147479) (lf 8121147479)) (node (lf 9060433944) (lf 7305703376888051138596) (lf 9060433944) (lf 9060433944))))) (node (node (node (node (lf 9518817198302440800260) (lf 327691) (lf 828755801064947750) (lf 9518817198302440800260)) (node (lf 59926672416805) (lf 14227767336) (lf 59926672416805) (lf 59926672416805)) (node (lf 6510223433) (lf 8412670170690432434248) (lf 6510223433) (lf 6510223433)) (node (lf 16712130745) (lf 138001460740158) (lf 16712130745) (lf 16712130745))) (node (node (lf 253963) (lf 100064886964278) (lf 891809489551409200) (lf 253963)) (node (lf 11437512780695877238806) (lf 864785692495446060) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1117015867454554312) (lf 1144040757645852762) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3293455) (lf 8781343810401557757964) (lf 3293455) (lf 3293455))) (node (node (lf 1677910037) (lf 85767678558232) (lf 1677910037) (lf 1677910037)) (node (lf 96114251522628260181950494) (lf 123158724870216) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 13134568224772871192612) (lf 1130496975025029142) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3211591) (lf 7969786154746709934100) (lf 3211591) (lf 3211591))) (node (node (lf 11476967587) (lf 10469310492) (lf 11476967587) (lf 11476967587)) (node (lf 56630687899719) (lf 1144014369366687798) (lf 56630687899719) (lf 56630687899719)) (node (lf 17114718439) (lf 1103490771497566246) (lf 17114718439) (lf 17114718439)) (node (lf 3252619) (lf 882787995705966614) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7158066364012550996100) (lf 11543830572) (lf 7305766428382346068006) (lf 7158066364012550996100)) (node (lf 103915728511117) (lf 1144016568389681192) (lf 103915728511117) (lf 103915728511117)) (node (lf 119311307530389) (lf 9371954905720602493000) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007277) (lf 1103512763877933126) (lf 2007277) (lf 2007277))) (node (node (lf 401425) (lf 109960491614280) (lf 107764488208452) (lf 401425)) (node (lf 9076653869361651925158) (lf 1116987273641639980) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810525) (lf 1144050653250650218) (lf 1810525) (lf 1810525)) (node (lf 3326235) (lf 7453277316283856453644) (lf 3326235) (lf 3326235))) (node (node (lf 85232590957989897410068490) (lf 12885426200) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691389105) (lf 15301640278) (lf 106115691389105) (lf 106115691389105)) (node (lf 13208400242012121219142) (lf 1130522263792844822) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3391829) (lf 7969885233938512265236) (lf 3391829) (lf 3391829))) (node (node (lf 125355869642914) (lf 125354795368476) (lf 125355869642914) (lf 125355869642914)) (node (lf 4899528773) (lf 954865381355978810) (lf 4899528773) (lf 4899528773)) (node (lf 811059) (lf 1130511270018580522) (lf 811059) (lf 811059)) (node (lf 3539325) (lf 828755800259641370) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1368199) (lf 12483387450) (lf 828759099868315690) (lf 1368199)) (node (lf 7449468971) (lf 7114276904) (lf 7449468971) (lf 7449468971)) (node (lf 47834326425623) (lf 9150593983432754987092) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204511772910) (lf 5534689831825006821388) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 10403111059) (lf 9060434006) (lf 1071975470918910040) (lf 10403111059)) (node (lf 32439015923739) (lf 116560447045686) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825498701915) (lf 1130493675819008012) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244331) (lf 909804095912099852) (lf 3244331) (lf 3244331))) (node (node (lf 103914386186381) (lf 954865381221548056) (lf 103914386186381) (lf 103914386186381)) (node (lf 13356277955) (lf 126459138850916) (lf 13356277955) (lf 13356277955)) (node (lf 1892553) (lf 137999044706330) (lf 1892553) (lf 1892553)) (node (lf 3342687) (lf 7305649325995941199894) (lf 3342687) (lf 3342687))) (node (node (lf 127005875298467) (lf 8265042150715703230492) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291233317385788735498) (lf 9371981919621785370682) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1859763) (lf 134701986218032) (lf 1859763) (lf 1859763)) (node (lf 94567328481304) (lf 828753601907441700) (lf 94567328481304) (lf 94567328481304)))) (node (node (node (lf 614411) (lf 15301640203) (lf 909820589526040618) (lf 614411)) (node (lf 105564995944592) (lf 11543461932) (lf 105564995944592) (lf 105564995944592)) (node (lf 66526426882073) (lf 125351439925334) (lf 66526426882073) (lf 66526426882073)) (node (lf 3383707) (lf 6124994649384040972300) (lf 3383707) (lf 3383707))) (node (node (lf 954848892909928580) (lf 136348770959450) (lf 1071964470836445252) (lf 954848892909928580)) (node (lf 12685107373) (lf 126456320278586) (lf 12685107373) (lf 12685107373)) (node (lf 1585320401323098192) (lf 1130494775867523092) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3506491) (lf 7231862348601457147924) (lf 3506491) (lf 3506491))) (node (node (lf 15101075613) (lf 1117002666804314136) (lf 15101075613) (lf 15101075613)) (node (lf 6778691653) (lf 8265042165009354391606) (lf 6778691653) (lf 6778691653)) (node (lf 109412288167125515646877738) (lf 1130512369127571492) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3359083) (lf 7305703369191469744150) (lf 3359083) (lf 3359083))) (node (node (lf 90068884478223274941366282) (lf 9371954881531346681884) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 1116998268757917760) (lf 1695823) (lf 1695823)) (node (lf 8523800631) (lf 134704671424600) (lf 8523800631) (lf 8523800631)) (node (lf 126452897726488) (lf 882806693040783396) (lf 126452897726488) (lf 126452897726488))))) (node (node (node (node (lf 1335429) (lf 102263909990440) (lf 828759099599880230) (lf 1335429)) (node (lf 11068532859376786243596) (lf 15301640232) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6107603027) (lf 1008916274136924232) (lf 6107603027) (lf 6107603027)) (node (lf 1040507) (lf 1130512371275055172) (lf 1040507) (lf 1040507))) (node (node (lf 647215) (lf 1144014369970962486) (lf 8781560002974881234992) (lf 647215)) (node (lf 105015777091751) (lf 864785693569187884) (lf 105015777091751) (lf 105015777091751)) (node (lf 136354476007624) (lf 8486529217773582450784) (lf 136354476007624) (lf 136354476007624)) (node (lf 3277077) (lf 7969732107153134878732) (lf 3277077) (lf 3277077))) (node (node (lf 1269787) (lf 327704) (lf 1269787) (lf 1269787)) (node (lf 140200551866551) (lf 136352864600136) (lf 140200551866551) (lf 140200551866551)) (node (lf 15369789637) (lf 101165137092630) (lf 15369789637) (lf 15369789637)) (node (lf 3342663) (lf 909828289731313684) (lf 3342663) (lf 3342663))) (node (node (lf 12013854883) (lf 1144000075715117084) (lf 12013854883) (lf 12013854883)) (node (lf 12027736546106405347394) (lf 8486529194683838267446) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 1958125) (lf 134701315129382) (lf 1958125) (lf 1958125)) (node (lf 3449251) (lf 7969885235038023893014) (lf 3449251) (lf 3449251)))) (node (node (node (lf 303109) (lf 954857688331354156) (lf 882796791798988838) (lf 303109)) (node (lf 6936768500368374268044) (lf 109958276907048) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 119311307415701) (lf 9371981927318366765128) (lf 119311307415701) (lf 119311307415701)) (node (lf 1941693) (lf 111058526912586) (lf 1941693) (lf 1941693))) (node (node (lf 11879456909) (lf 1035937874518523976) (lf 909835988728627270) (lf 11879456909)) (node (lf 9076653868811560468630) (lf 94565114265644) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241869853) (lf 138000118751274) (lf 6241869853) (lf 6241869853)) (node (lf 3195173) (lf 891813890684928012) (lf 3195173) (lf 3195173))) (node (node (lf 837755303000948874) (lf 737304) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 12953559225) (lf 17046683734) (lf 12953559225) (lf 12953559225)) (node (lf 15504007367) (lf 1130534358420930582) (lf 15504007367) (lf 15504007367)) (node (lf 3359063) (lf 909808494898135060) (lf 3359063) (lf 3359063))) (node (node (lf 125355869642884) (lf 139648446742556) (lf 125355869642884) (lf 125355869642884)) (node (lf 5973286981) (lf 102260621885498) (lf 5973286981) (lf 5973286981)) (node (lf 2056437) (lf 1130514568553513002) (lf 2056437) (lf 2056437)) (node (lf 3441023) (lf 891813891624452122) (lf 3441023) (lf 3441023)))) (node (node (node (lf 2751668241) (lf 13422911560) (lf 909828291207708714) (lf 2751668241)) (node (lf 1450033) (lf 1144039658134208552) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151174) (lf 1117009263874359380) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3162371) (lf 6272559594774731063308) (lf 3162371) (lf 3162371))) (node (node (lf 14161240211) (lf 126452897726550) (lf 909831583702794302) (lf 14161240211)) (node (lf 11585104749883086422042) (lf 125356540198966) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 69825364451415) (lf 134702523580428) (lf 69825364451415) (lf 69825364451415)) (node (lf 3457325) (lf 972854491232206860) (lf 3457325) (lf 3457325))) (node (node (lf 14832345237) (lf 1144016568389681176) (lf 14832345237) (lf 14832345237)) (node (lf 13624729795) (lf 15435907174) (lf 13624729795) (lf 13624729795)) (node (lf 16711983305) (lf 1103473179177041956) (lf 16711983305) (lf 16711983305)) (node (lf 3490145) (lf 6494001593950499291158) (lf 3490145) (lf 3490145))) (node (node (lf 126456052375686) (lf 954848888949997596) (lf 126456052375686) (lf 126456052375686)) (node (lf 5436432453) (lf 7822320312737077985344) (lf 5436432453) (lf 5436432453)) (node (lf 958565) (lf 134701986332720) (lf 958565) (lf 958565)) (node (lf 102263641554968) (lf 7969741127546529169444) (lf 102263641554968) (lf 102263641554968)))) (node (node (node (lf 1663115) (lf 15436177510) (lf 101166881570864) (lf 1663115)) (node (lf 12282388643) (lf 11543593004) (lf 12282388643) (lf 12282388643)) (node (lf 66526426865737) (lf 136347495776342) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260681) (lf 7305586270103599759372) (lf 3260681) (lf 3260681))) (node (node (lf 116558702747780) (lf 1026943867054456843) (lf 108857960038470) (lf 116558702747780)) (node (lf 12684992669) (lf 116561118134336) (lf 12684992669) (lf 12684992669)) (node (lf 7181475939) (lf 134702523645972) (lf 7181475939) (lf 7181475939)) (node (lf 3244351) (lf 7969732111551181389844) (lf 3244351) (lf 3244351))) (node (node (lf 15033958556) (lf 116555346771992) (lf 15033958556) (lf 15033958556)) (node (lf 125908377182341) (lf 8265096208204882935862) (lf 125908377182341) (lf 125908377182341)) (node (lf 893035) (lf 1103500666968145956) (lf 893035) (lf 893035)) (node (lf 3162479) (lf 855785094336987158) (lf 3162479) (lf 3162479))) (node (node (lf 837764100167843978) (lf 837764092583575592) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 7449747535) (lf 105560230543424) (lf 7449747535) (lf 7449747535)) (node (lf 17114800375) (lf 16845832286) (lf 17114800375) (lf 17114800375)) (node (lf 10470088732) (lf 972878685588357156) (lf 10470088732) (lf 10470088732)))))) (node (node (node (node (node (lf 548869) (lf 85771235803164) (lf 7453376408669798318116) (lf 548869)) (node (lf 1417261) (lf 1026915279751708712) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 1026926275271098432) (lf 7449731143) (lf 7449731143)) (node (lf 16577781943) (lf 909831586185822270) (lf 16577781943) (lf 16577781943))) (node (node (lf 95118293082253) (lf 16644137080) (lf 7305793455477668479024) (lf 95118293082253)) (node (lf 1499191) (lf 8412535047308448284716) (lf 1499191) (lf 1499191)) (node (lf 66526963769369) (lf 1117015860944044122) (lf 66526963769369) (lf 66526963769369)) (node (lf 3244301) (lf 6272586616372495335436) (lf 3244301) (lf 3244301))) (node (node (lf 10256777031044749778962) (lf 125351439925259) (lf 130849266450512) (lf 10256777031044749778962)) (node (lf 69823350956087) (lf 126456722931776) (lf 69823350956087) (lf 69823350956087)) (node (lf 15369789603) (lf 1130514567077117972) (lf 15369789603) (lf 15369789603)) (node (lf 3408193) (lf 7453232284685629177876) (lf 3408193) (lf 3408193))) (node (node (lf 2885984291) (lf 7114244120) (lf 2885984291) (lf 2885984291)) (node (lf 1026937276495052932) (lf 100061598629942) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1941733) (lf 1103478676869480486) (lf 1941733) (lf 1941733)) (node (lf 3482023) (lf 972878684648833046) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597575) (lf 123154362794024) (lf 882806693175001126) (lf 1597575)) (node (lf 103915460059301) (lf 837769590141796392) (lf 103915460059301) (lf 103915460059301)) (node (lf 14295916691) (lf 1026930672914874440) (lf 14295916691) (lf 14295916691)) (node (lf 2056379) (lf 1130514570432561222) (lf 2056379) (lf 2056379))) (node (node (lf 1695883) (lf 1035930177937129530) (lf 909831590682116158) (lf 1695883)) (node (lf 105015642841255) (lf 954857684774584364) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232909905947) (lf 1144037459111002208) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293463) (lf 7010528436916257636364) (lf 3293463) (lf 3293463))) (node (node (lf 32437673615379) (lf 136347495235608) (lf 32437673615379) (lf 32437673615379)) (node (lf 139650796044470) (lf 125358553464916) (lf 139650796044470) (lf 139650796044470)) (node (lf 9003074083391570215076) (lf 1103490770423824406) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375437) (lf 7453340371076686266388) (lf 3375437) (lf 3375437))) (node (node (lf 1351717) (lf 102265050841116) (lf 1351717) (lf 1351717)) (node (lf 927851487757353094) (lf 9371981917422762115126) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1007735) (lf 137999850127398) (lf 1007735) (lf 1007735)) (node (lf 3219847) (lf 972859988790345750) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074117765) (lf 94567328989228) (lf 891803991993270310) (lf 11074117765)) (node (lf 8707709976289488437388) (lf 1117009263874179112) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 9003002017000365523092) (lf 1008922871206690900) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826975227967) (lf 16845094992) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1812127763) (lf 116554273030155) (lf 111063023091786) (lf 1812127763)) (node (lf 16644513974) (lf 9371972904725949218860) (lf 16644513974) (lf 16644513974)) (node (lf 6241820701) (lf 16845283422) (lf 6241820701) (lf 6241820701)) (node (lf 3260711) (lf 7453340366678639755276) (lf 3260711) (lf 3260711))) (node (node (lf 1279072873654468620) (lf 16643981336) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 4765294659) (lf 16643981402) (lf 4765294659) (lf 4765294659)) (node (lf 16577781927) (lf 134702523695130) (lf 16577781927) (lf 16577781927)) (node (lf 3359067) (lf 7305604289999667413014) (lf 3359067) (lf 3359067))) (node (node (lf 56628540153895) (lf 8265006121918684200988) (lf 56628540153895) (lf 56628540153895)) (node (lf 14564270279) (lf 102261695660090) (lf 14564270279) (lf 14564270279)) (node (lf 2023651) (lf 1130534359763107882) (lf 2023651) (lf 2023651)) (node (lf 9060024331) (lf 7453340374375221149722) (lf 9060024331) (lf 9060024331)))) (node (node (node (lf 1188989885655154692) (lf 1138774) (lf 7305793452179133595690) (lf 1188989885655154692)) (node (lf 11215908654132681342992) (lf 1144050653250650152) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526426882133) (lf 7114276950) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260675) (lf 7305577262904345001996) (lf 3260675) (lf 3260675))) (node (node (lf 46730922074117) (lf 139647305891926) (lf 891820484667686980) (lf 46730922074117)) (node (lf 105015911211163) (lf 105565599039546) (lf 105015911211163) (lf 105015911211163)) (node (lf 105785658223678075989245982) (lf 137998105296908) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3309873) (lf 7305586274501646270484) (lf 3309873) (lf 3309873))) (node (node (lf 4228112411) (lf 105560230330392) (lf 4228112411) (lf 4228112411)) (node (lf 8338874188302428700867) (lf 139654620758136) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 59930564976683) (lf 1130500274499485732) (lf 59930564976683) (lf 59930564976683)) (node (lf 3457381) (lf 747680006884605974) (lf 3457381) (lf 3457381))) (node (node (lf 3288670245) (lf 1026906483659063324) (lf 3288670245) (lf 3288670245)) (node (lf 5033730061) (lf 954868679890862144) (lf 5033730061) (lf 5033730061)) (node (lf 2023543) (lf 138001864130628) (lf 2023543) (lf 2023543)) (node (lf 116557561364504) (lf 7969759141945038684196) (lf 116557561364504) (lf 116557561364504))))) (node (node (node (node (lf 286739) (lf 1144000076588236828) (lf 8781559996377811468324) (lf 286739)) (node (lf 24741897609229) (lf 12482723880) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714439) (lf 1144019866924957760) (lf 16040714439) (lf 16040714439)) (node (lf 1693419988264583256) (lf 138001460625470) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 774704907479523466) (lf 900819990092513334) (lf 7453376415266868084784) (lf 774704907479523466)) (node (lf 11437260579116744491030) (lf 8264979109117012951084) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 136904298930389) (lf 1144039658134208602) (lf 136904298930389) (lf 136904298930389)) (node (lf 3211535) (lf 7305604284502109274124) (lf 3211535) (lf 3211535))) (node (node (lf 100065692762246) (lf 10469212184) (lf 100065692762246) (lf 100065692762246)) (node (lf 69823216705583) (lf 116561655005256) (lf 69823216705583) (lf 69823216705583)) (node (lf 1876069) (lf 1130493676490096662) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 828759098391920660) (lf 3547567) (lf 3547567))) (node (node (lf 3422904355) (lf 1117015860944044056) (lf 3422904355) (lf 3422904355)) (node (lf 47833655337027) (lf 1026920777310224438) (lf 47833655337027) (lf 47833655337027)) (node (lf 69826438324327) (lf 1130507971215212582) (lf 69826438324327) (lf 69826438324327)) (node (lf 3473779) (lf 7453340372176197894166) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1335443) (lf 9329000488) (lf 972878685722574886) (lf 1335443)) (node (lf 103915728511141) (lf 102260621656104) (lf 103915728511141) (lf 103915728511141)) (node (lf 102762974726248130400632852) (lf 8486511190180933402696) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056429) (lf 1103500669249847366) (lf 2056429) (lf 2056429))) (node (node (lf 139277) (lf 1144016569262653498) (lf 1071961177267748926) (lf 139277)) (node (lf 135802505322647) (lf 94564040491052) (lf 135802505322647) (lf 135802505322647)) (node (lf 104576584825608357357961242) (lf 1144039658134257764) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3244315) (lf 765688908775505932) (lf 3244315) (lf 3244315))) (node (node (lf 85231410240267290920763402) (lf 1116987273641295896) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 175926223028272) (lf 139652204838996) (lf 175926223028272) (lf 175926223028272)) (node (lf 65428391780391) (lf 134700241387542) (lf 65428391780391) (lf 65428391780391)) (node (lf 3244369) (lf 7969876226739257507860) (lf 3244369) (lf 3244369))) (node (node (lf 10773348923200854310916) (lf 10469687324) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1035941177349128326) (lf 900822186095870010) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1007715) (lf 134702523826218) (lf 1007715) (lf 1007715)) (node (lf 3441021) (lf 7453223280784909303834) (lf 3441021) (lf 3441021)))) (node (node (node (lf 13221798021) (lf 12214951990) (lf 8781559997477323096102) (lf 13221798021)) (node (lf 7449485359) (lf 7114244136) (lf 7449485359) (lf 7449485359)) (node (lf 48934106488855) (lf 1008922871206723668) (lf 48934106488855) (lf 48934106488855)) (node (lf 14093884496544902529086) (lf 1130534362850115672) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10403094675) (lf 116555346771979) (lf 118759604551760) (lf 10403094675)) (node (lf 34638576115755) (lf 102266795671606) (lf 34638576115755) (lf 34638576115755)) (node (lf 14832803997) (lf 666609718919331852) (lf 14832803997) (lf 14832803997)) (node (lf 3522857) (lf 7453376395475658784780) (lf 3522857) (lf 3522857))) (node (node (lf 12684861595) (lf 100061598367768) (lf 12684861595) (lf 12684861595)) (node (lf 5570650179) (lf 15033253984) (lf 5570650179) (lf 5570650179)) (node (lf 1892581) (lf 1130512368456482842) (lf 1892581) (lf 1892581)) (node (lf 3490139) (lf 6272631657866327261206) (lf 3490139) (lf 3490139))) (node (node (lf 10847144912192706764834) (lf 7822320292945868685340) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 6107521091) (lf 1008908578226700346) (lf 6107521091) (lf 6107521091)) (node (lf 2056403) (lf 1130512369932877872) (lf 2056403) (lf 2056403)) (node (lf 85771235328024) (lf 909811792493494298) (lf 85771235328024) (lf 85771235328024)))) (node (node (node (lf 106507) (lf 15033491552) (lf 891806190077001770) (lf 106507)) (node (lf 12953460909) (lf 109962706092076) (lf 12953460909) (lf 12953460909)) (node (lf 53332287348761) (lf 123152416637014) (lf 53332287348761) (lf 53332287348761)) (node (lf 3449251) (lf 666609716973174796) (lf 3449251) (lf 3449251))) (node (node (lf 117108525670547) (lf 126452897726554) (lf 107758448410692) (lf 117108525670547)) (node (lf 9224218816401005428890) (lf 12482986042) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12986944728738600517712) (lf 1103472078591655956) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3359035) (lf 6125057704176870785044) (lf 3359035) (lf 3359035))) (node (node (lf 6375858207) (lf 109956934729752) (lf 6375858207) (lf 6375858207)) (node (lf 5704851525) (lf 864791190053584950) (lf 5704851525) (lf 5704851525)) (node (lf 58830516477995) (lf 1130507971080994852) (lf 58830516477995) (lf 58830516477995)) (node (lf 3408231) (lf 7305676347593705472022) (lf 3408231) (lf 3408231))) (node (node (lf 58827831877675) (lf 8486511165991677591580) (lf 58827831877675) (lf 58827831877675)) (node (lf 6241787917) (lf 1008911876090413120) (lf 6241787917) (lf 6241787917)) (node (lf 8121147447) (lf 138002266783818) (lf 8121147447) (lf 8121147447)) (node (lf 9328869400) (lf 7453277329477995986980) (lf 9328869400) (lf 9328869400))))) (node (node (node (node (lf 1106053) (lf 1138728) (lf 7231889380094826070054) (lf 1106053)) (node (lf 59926672416781) (lf 704552) (lf 59926672416781) (lf 59926672416781)) (node (lf 12396644407632502259728) (lf 954873079279550536) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16711884985) (lf 1103512763341062206) (lf 16711884985) (lf 16711884985))) (node (node (lf 385035) (lf 100064886997046) (lf 909823887121399856) (lf 385035)) (node (lf 11437512784544503480342) (lf 8265006130714777223212) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 123159866671304) (lf 136347495776346) (lf 123159866671304) (lf 123159866671304)) (node (lf 3326223) (lf 828752500785184780) (lf 3326223) (lf 3326223))) (node (node (lf 48929945346069) (lf 85767946993688) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115691405495) (lf 125357748158536) (lf 106115691405495) (lf 106115691405495)) (node (lf 13134604253569890156580) (lf 1103478675795738646) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3227975) (lf 855785094202769428) (lf 3227975) (lf 3227975))) (node (node (lf 12013838499) (lf 837755296490520604) (lf 12013838499) (lf 12013838499)) (node (lf 56630151012419) (lf 8412724203990356328502) (lf 56630151012419) (lf 56630151012419)) (node (lf 16040911055) (lf 1130512369261789222) (lf 16040911055) (lf 16040911055)) (node (lf 3375481) (lf 7969876227838769135638) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1089541) (lf 11543085067) (lf 7453340380972290916390) (lf 1089541)) (node (lf 130304007577741) (lf 954873077803057192) (lf 130304007577741) (lf 130304007577741)) (node (lf 117112149942421) (lf 9150611991234194735176) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007261) (lf 1130534361642156102) (lf 2007261) (lf 2007261))) (node (node (lf 663569) (lf 109957203165195) (lf 972885284000301124) (lf 663569)) (node (lf 9076653869361651925142) (lf 1008900880974168108) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321755) (lf 137999045009434) (lf 6510321755) (lf 6510321755)) (node (lf 3375389) (lf 792710505600253964) (lf 3375389) (lf 3375389))) (node (node (lf 102814874558611) (lf 13422362648) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953575609) (lf 15435874390) (lf 12953575609) (lf 12953575609)) (node (lf 13208400242012121219110) (lf 134700241502230) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3424597) (lf 891794096388620308) (lf 3424597) (lf 3424597))) (node (node (lf 1026915284114751620) (lf 126454307012636) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436416071) (lf 8265096210403906191418) (lf 5436416071) (lf 5436416071)) (node (lf 679987) (lf 1130512369530224682) (lf 679987) (lf 679987)) (node (lf 3359103) (lf 7453250302382673575962) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1630343) (lf 12886007872) (lf 7453277332776530870314) (lf 1630343)) (node (lf 4228243495) (lf 136347495645224) (lf 4228243495) (lf 4228243495)) (node (lf 65427317907527) (lf 9371954912317672259668) (lf 65427317907527) (lf 65427317907527)) (node (lf 1148555360443678910) (lf 5682263784414951669772) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 12013723795) (lf 9328869462) (lf 130854232637534) (lf 12013723795)) (node (lf 11585104751532957909034) (lf 12214517814) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 69825498701911) (lf 1130494775330652172) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260715) (lf 7969903243938975268876) (lf 3260715) (lf 3260715))) (node (node (lf 121506572230797) (lf 102260353220632) (lf 121506572230797) (lf 121506572230797)) (node (lf 13624713411) (lf 15301689444) (lf 13624713411) (lf 13624713411)) (node (lf 16711999689) (lf 1130522264061280282) (lf 16711999689) (lf 16711999689)) (node (lf 3375457) (lf 7453223278585886048278) (lf 3375457) (lf 3375457))) (node (node (lf 100066766635142) (lf 8486403079600620503068) (lf 100066766635142) (lf 100066766635142)) (node (lf 13826089098) (lf 1116994970223198266) (lf 13826089098) (lf 13826089098)) (node (lf 1728691) (lf 138000521101360) (lf 1728691) (lf 1728691)) (node (lf 1105944) (lf 7010510435711887654948) (lf 1105944) (lf 1105944)))) (node (node (node (lf 1155211) (lf 15301959780) (lf 855785096081817648) (lf 1155211)) (node (lf 1466419) (lf 123156845821996) (lf 1466419) (lf 1466419)) (node (lf 53332287332425) (lf 1144039658134208598) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178761) (lf 6272568601973985820684) (lf 3178761) (lf 3178761))) (node (node (lf 116558702747794) (lf 139647037456474) (lf 909835981749305414) (lf 116558702747794)) (node (lf 12685107357) (lf 12483117114) (lf 12685107357) (lf 12685107357)) (node (lf 15101305049) (lf 1130496974890811412) (lf 15101305049) (lf 15101305049)) (node (lf 3522875) (lf 7305649324896429572116) (lf 3522875) (lf 3522875))) (node (node (lf 15101075601) (lf 116554004594712) (lf 15101075601) (lf 15101075601)) (node (lf 117111478853827) (lf 8412616117599299239990) (lf 117111478853827) (lf 117111478853827)) (node (lf 109412288176132714901618730) (lf 1130514568150859812) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3391851) (lf 7453277321781414592534) (lf 3391851) (lf 3391851))) (node (node (lf 90068884532267570048622602) (lf 8486529180390187106332) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5436465227) (lf 1144019866924793920) (lf 5436465227) (lf 5436465227)) (node (lf 7986798679) (lf 118759604838488) (lf 7986798679) (lf 7986798679)) (node (lf 136348502523928) (lf 891813892295540772) (lf 136348502523928) (lf 136348502523928))))) (node (node (node (node (lf 1597573) (lf 109960223064104) (lf 7305703377987562766374) (lf 1597573)) (node (lf 97318390292645) (lf 15435874344) (lf 97318390292645) (lf 97318390292645)) (node (lf 5704933443) (lf 109958277021768) (lf 5704933443) (lf 5704933443)) (node (lf 1007723) (lf 134703328395332) (lf 1007723) (lf 1007723))) (node (node (lf 9961593105864873607178) (lf 102260353220619) (lf 972874282441506864) (lf 9961593105864873607178)) (node (lf 105015777091735) (lf 7822320301741961707564) (lf 105015777091735) (lf 105015777091735)) (node (lf 1117015867454554312) (lf 1026943867457142880) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3162391) (lf 8781388846397831544844) (lf 3162391) (lf 3162391))) (node (node (lf 32437673631771) (lf 105557411561496) (lf 32437673631771) (lf 32437673631771)) (node (lf 105565935583414) (lf 139651399532616) (lf 105565935583414) (lf 105565935583414)) (node (lf 15369789605) (lf 138001058545686) (lf 15369789605) (lf 15369789605)) (node (lf 3408201) (lf 101165002522644) (lf 3408201) (lf 3408201))) (node (node (lf 15235080355) (lf 94568469331996) (lf 15235080355) (lf 15235080355)) (node (lf 12027736550504854519879) (lf 1026920777712959542) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 16040960177) (lf 137999850012710) (lf 16040960177) (lf 16040960177)) (node (lf 3473785) (lf 891795195900248086) (lf 3473785) (lf 3473785)))) (node (node (node (lf 565253) (lf 94567328825388) (lf 7969876236634862157862) (lf 565253)) (node (lf 8707709976289488486564) (lf 1117002666804314152) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121510330671253) (lf 1117002666804592712) (lf 121510330671253) (lf 121510330671253)) (node (lf 1810621) (lf 138002266046538) (lf 1810621) (lf 1810621))) (node (node (lf 1450129) (lf 109960491778120) (lf 108863999836230) (lf 1450129)) (node (lf 136902151184567) (lf 1008900881645305900) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510321749) (lf 138001460928574) (lf 6510321749) (lf 6510321749)) (node (lf 3227941) (lf 909828289194442764) (lf 3227941) (lf 3227941))) (node (node (lf 102264984453258) (lf 15033171992) (lf 102264984453258) (lf 102264984453258)) (node (lf 12953559217) (lf 15033172058) (lf 12953559217) (lf 12953559217)) (node (lf 15504007335) (lf 1130493676758532122) (lf 15504007335) (lf 15504007335)) (node (lf 3408215) (lf 972858889278717972) (lf 3408215) (lf 3408215))) (node (node (lf 1368103) (lf 7379517370382741323804) (lf 1368103) (lf 1368103)) (node (lf 5973352521) (lf 1144016568389910586) (lf 5973352521) (lf 5973352521)) (node (lf 2007267) (lf 138000118448170) (lf 2007267) (lf 2007267)) (node (lf 3473791) (lf 909828290133966874) (lf 3473791) (lf 3473791)))) (node (node (node (lf 4899151889) (lf 14228185172) (lf 101166478917674) (lf 4899151889)) (node (lf 26941189365801) (lf 1117019159478976552) (lf 26941189365801) (lf 26941189365801)) (node (lf 103367511432038939215151126) (lf 1144030862041235540) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3187075) (lf 6493920523659648335884) (lf 3187075) (lf 3187075))) (node (node (lf 7748434236364146507923) (lf 126450683002891) (lf 909831584642318398) (lf 7748434236364146507923)) (node (lf 105016045559979) (lf 126456051843126) (lf 105016045559979) (lf 105016045559979)) (node (lf 69825364451407) (lf 1130507969470382092) (lf 69825364451407) (lf 69825364451407)) (node (lf 3522861) (lf 5682272796012252938260) (lf 3522861) (lf 3522861))) (node (node (lf 12684861581) (lf 900825483422728216) (lf 12684861581) (lf 12684861581)) (node (lf 14161600707) (lf 136354877866086) (lf 14161600707) (lf 14161600707)) (node (lf 2040009) (lf 1130494776941264932) (lf 2040009) (lf 2040009)) (node (lf 3514795) (lf 828753600967917590) (lf 3514795) (lf 3514795))) (node (node (lf 1035927981061849222) (lf 8486457122796149047324) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6241787979) (lf 900825484362317888) (lf 6241787979) (lf 6241787979)) (node (lf 958549) (lf 138000521216048) (lf 958549) (lf 958549)) (node (lf 102263909990424) (lf 828755800930730020) (lf 102263909990424) (lf 102263909990424)))) (node (node (node (lf 1155085) (lf 868363) (lf 972878686393663536) (lf 1155085)) (node (lf 12282388627) (lf 136350985551916) (lf 12282388627) (lf 12282388627)) (node (lf 48933972287513) (lf 1144050653250650198) (lf 48933972287513) (lf 48933972287513)) (node (lf 3293449) (lf 7453160222693544607756) (lf 3293449) (lf 3293449))) (node (node (lf 1237015) (lf 1035951068658057312) (lf 1071965570347958342) (lf 1237015)) (node (lf 864795044787617948) (lf 12885606464) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 7181492323) (lf 138001058529300) (lf 7181492323) (lf 7181492323)) (node (lf 3277119) (lf 738671709057744916) (lf 3277119) (lf 3277119))) (node (node (lf 123158188490896) (lf 1117009263874179096) (lf 123158188490896) (lf 123158188490896)) (node (lf 1026937276696404162) (lf 8412670160794827784246) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7315742765) (lf 134701181026340) (lf 7315742765) (lf 7315742765)) (node (lf 3244399) (lf 882806692101259286) (lf 3244399) (lf 3244399))) (node (node (lf 94569476931722) (lf 900814488306286632) (lf 94569476931722) (lf 94569476931722)) (node (lf 5302214727) (lf 1144019866924826688) (lf 5302214727) (lf 5302214727)) (node (lf 16712130791) (lf 134706147819630) (lf 16712130791) (lf 16712130791)) (node (lf 10469212171) (lf 101166076379172) (lf 10469212171) (lf 10469212171)))))))
set_option maxRecDepth 524288 in
private def p35469 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e9c33c49fd9a8615b46a9499384ba48948e79215132607946c64993a38217142e886250c4e0c9c8e79215057206f4907928506460ca48e88a0b13fa280c40892870b3602ac29480ad02e248ec4c984df024a3562943c3f5081a485c8d780b91c8e38ec2548d54a42f04ac2708d58a42b189c3128327239e47448e082ab0a86166c0ec83f5005e464490792150c4a189c19183291b6237cc12480b9242d4a16124824b1b0948ae6e18db7245648160b69204a5070d3400a528183ce357a936c0cf232146e602991b8a44f1894913859a9ac7027c8ee86d28da31e943684cd59ac6335466c46659b7a453c6db465f849e027c34886650d8a1a3432f86e124d947de03d862704020814103818323ed49b6313862524da46ca93fc1890a62074a93ec09f24f7486c8d952798f2a1b1293bcd1519ee49d608a81049ac7084c1058d62a4e70a7c93752718f2a19ea937c0530221497e0f2925ea4db0a1c190832904d149ae04f921d021149a622c8da68ddf1ee4377526780fa0f5a932c4a91b85488603b808c8d0b488434252638da648869108264a4c305040984cd58412335292fc03b00c9497631386250ba217148e782b9064d496e6cd85311c4d49663d38684a35b46b41325257850e46ca92acd411aa614c48a78d4ea24f16e431691270f11494e34686d1013e04ac0fc46758cea1942928c5db0cea461a927c047011149360398189246e492e0fa86c324931e9c369521ba4361b12923c0490119484620184071c4d19b638e809f0cda1a5a335c6c10d92197c33586770e364842922c66524871a4404f5241813e1a34348865f0cca19dc38b9211a42201a291fc7950e2d48ee0de86270c4a0c8c1938329050e09a4370865f0d1a1b0404f81d1247548f63609236a47704ac6a05239a36e37f291bc189039948d60178204a467189c0e591b3030608146d652319ba6453c6e741bd80f206f2917d14f1c6548b63518104a457030406391911a8548a603280030209489e1fa9216a44b18bc2d25223810a098c34292218f4e1b8a90cd219013d487e3ca86a2a43b1a8c90dc7950d214866349913d0209485e04f869504ce1b9e33586e6a42b484c6ac816d1a19484e0b281691a714846003839ca41f01c40398d42a41b011c0d9520b8b1e29ea8d4c07702b246a234fc7a50d3d48260329207813e46ae8d58676a40b1164084520380aa0a740eb52018f021ac28ffc1e71b9147f6313819b040947ee3138625066a0a7419051f9850e0ca48f751f78496189c312809f235e1a44194866506421b1414381caa3eb01dc04551c5a38a1b028f9c165020947c60a691d4a3df098c8a481caa3db1e9436051eba3b6479a8f4c7a70d59479e319862f0c4e090c8f2c24723c701ec0ca8204a3c31e9438951df8d5a47763d3868ea3b7189c31291d986720c8a8ebd1cf1c01475631391d380f204ea8e8c5d10b8a014c02a82b92345473e3138625066e0c8a8e6c0cd0215472e35287810d8d47260828065238f1a7c8e2c7a50ced470e3d3869aa383189c8dfc07b040146f633586c8a3771eec3bbc7ad0eed46e614f810aa3631b2404f866b0d2906f631391b0836b06d400e81bca36f189c312829f066e0c828dac079236146ce0c481caa363035409f51af84c646b604f86e123571e9434651a9808a02228d3c4050802469671b914f1c81468e3138625064d468602a819303ad467e21e80f8a33b01540c981d8a33717a4327911ba236182a8ccc05706aa0eaa8cbc01f006606ca8cac5f12327193c33ac7b70cea1ea63d4862ca323189c8c7c079027d44762f4911c8ddb189c31283228ce7165432b419f8ce61bb20cec19d033e1762307c42f0e76183c338c6710f4146362f28640a317130c27851898bd6182a8c3c5e922f119be3cd866f0e120caa8c2c6010bc20afc30c5183a26e00d28c0c195008e06da8bfc5f50ca145f619682930e0a1ba63dc86e8a2f71cd43d68758a2f31874328478d82060a4a3a3c78d0b711ae635c87378f3a1cda35bc7470f721ada8bbc6250bfa195a37ac74f0ebe1bd28bac73322e71ee43a351718e8e1ee43cb516f817e09d28b6c7330e7b1ee439e516b8c4e0bac176828103fd143628685d8a2d309cc05551678b3a1902286c02f006214328b2c5fb08de458e081845ea2c30bec320515f8c1613bc8aec79b0f3a1d6a8adc5df08ca106c2165159803600c41c05157809a0e228aac197032a451a113d14700f606540ff41fd832a089c0fe515386320baa8a8c0d101e5453e03e840b06ba0f6a8a6c0cd01e5452e079802f0371452636087a50dc10bbe31382f505dd451e31382ee8df31e9437c51458c4a450e17c8640a28302940bd513f80ae0e9a89ec7810d49151629e85450bb144ee05380a9006944e631687650f3a1eba89bc1970332176289ac05708160e9a899c0cd01e944c62f085fd0c3144be38987a50e5944b62f784870c1d44ae25d862107a215f425691298c5a1d1c893c7b90f5144962ed860d0a26448e3cc87638f5a1d8a890c2190c5a1b743c387b0a23f188425d83d109654476306864f22371e5c88cc7b90f6d445e2ed85ed08ea183a88ac0dd0271444e2ed84830c2144462ed85ef0c1d443e212842700694436311827906060b5a0efc19b03bd442e25b862109a61084256510988d61054884460b8bb6182a884c3950781) (ReplayFast.packedGroup 6 0x46c68d881cca5334a6404f52cfa29207426b6cdb1131a35b28a4d14904d14b361d483b100d14b2e30b82c4a5931eb43c585b8a58f0f8c7064a27860a289a5d5c18905a6081c0f94b6b8c4a189c5b58303060e2f2a5b7c6250c4e2dbc5ff830d17554b161aa843d07014b0e02580f2a583078c01e8064a57f0b4c18852bda4e21b9295dc04501154ad6294859a9b07371c4c68d82a553094c1248dcaa543152c2cd4153807200ec66b815319e948a612d8dc6a43714a40ec51c98c4a150c2cd46c9a4361d4c36481cb001e00148e4521b8cfe1a9c91451a78812469a5cad21b03a12dae3128627172a0c145b552998d264a5e3c086fea3ff027c34687a50dc209a28eec3291bf3081c13a4de79b960a2c68c4d57818e059403982d3051604bc366921f0d5d2bae031805d00b2355c0f281e315d635b46e4898d1b6209440c485d10b8a476c05f8de3056a47fc68f828b022a046467f8df91bce49b46a44de782d601cc31380c705a62da41e483c71bce37cc6f5834707f2005404f91dd0cc147fe03980ff00a64a34085816705a600bc014801b01560fd40d9809f040e1a540f98ddb8ea61b62575cd5703c60794575825704a2359c6ed91db1add376e4c691db1b65359e3138d6723c636b2575cd570c122baa69fcd3f1ab526360ca898c821f014c0874aeb83c607940318bd715d534fe1698dc695d7359c5758dcb066e0b2a575d1ff19f6046c08a8ddb1a3206f46a280c50602189c16582c706520a1c94b8cdb017634fc5058d93028203940bd8ae9091a2baa94bc0c50602189c0a18d9323c6282a6c9c16700e2364a8ffc30123fd4a560ca82429aaf36348e78d56a37303348dc4d579aae363430491ffa3fe4856066920380a6043238ec7030e3947fe2e885c5057a0b1a8f5c0770c4e088c10051df817a01146d1c07702b2022a6abcd8d0c12355a6c9c311025e1c043a986b29aaf33d408a8d13037a350408d8da300c618cc3188d5719ae058c0a18cd713560f246c983ed1b3d355e67a81151a2606f46a091b71b1e059c038811b1b460174031862717ae36240f3824d1abe0b2c1638329050e34fc6c282d315d20c441e387011b3e365c3a983f9252134fe0238229032a06ca678c68f013d33b6169809f23be04ba5ebc34105951a6e34d80e8941736b41698dca932301ec8fe498d8c4e01ec10f82029317064c90146f1815e1bc24c3c609059525f608a8cfe8de3021403386cfa4e21a1a366c0c702091b2e16981f28ca312dc21084d3095d06fe2698ca0827701cc0f941179442282c08b8651252e04ec4be81be83d31e6c0f486cd0f3d06fe0de80790c6617442e2862f0c4e46448f8802323d60adc15e81bf23fa090c12e834103b2154c0f486cf0d961c3c3ce87a30e121e6c60686f117ad1e6e2ed92a08277045c0de86510f36343c03c86270276052c678811512891e6e08b879b036625f601791908f870984198479b80f2189c00d813e8ca318943288b648de30c141954651944219442ed92a10f361e7438481e7034e045c0de8079141625f48c891f1005e1bc491d87c306622c2490a83411b591f0e08b8079034e47c48c8802f0de229f2328ca2103ce045c0de8a0b0ca225f2378c6330c5e189c10282448ca3282c30d86250c4e2d945b18af725320afc5848331060a1c1c38687ad0e1e1bc43e182d90b5a19424bec5d10b8a0adc8ed91fe92b71eb437845bd8f021b5a08bcb3914424a546a28d490b7a185c50581e51a820a8c6868117093a35641e384591a9d045e510895b00c64a546a28d49022e33b40f38d3f0c2e0b2c025862502ea03f46ac848d18821374614495b8c4a26444c584dd1ab116f694a8d451442079c69f811719da012c0f28d41032635240dc852514160a8c68692a91a9618c42de85cf1aae110408c80fd12fa256c4c3817508c6263294ad29525124a5450585d10b8a4ad41a082b6a56b4a5450585d10b8a4ad495cc34105694ade30b82caa56b282c1518d48a52b28848ed92b500b2017494a811719da02fc13a8207030205e4274814102b235546ac8cd307f6105c03780850e621c0c34552959442018c94a8d58a56b352c4adc6250c4e256a959c355074d4ac636c87530d114abe05e823104e94aa614e91db25514ab603b80bd0462493a955d1db1a89259e949870892b726444ad830512cd045e9558a0b0c4a189c57b8b65161225146a483050596352c14f8d0d022e185c6ab52ab941635245108945022a34341518341255335040f28d44a54f34e43258d3ca54b1834951c62d0f321eb43d546cd8f0e1b32505ca0b25461894570830d16c946ae04f91ab00cd473602991cc8c1f176c20e84810972183a338c6710e75282e50592a38c4e2bda505ca0b15c14a862f4860ca53f476c8c891f1005e006c8f381b2a53b15240ee529b8f761d263d6874894174a5c30d929922fe282c3dd5299968a137459c4a0b8f5a1bc450552978c4a2d9294ac6251322262c26e8986a5271e743cd52918d2a027a947cd4b037a348a946cd1f251706f46a447438e861d7c3e047358f5a1cd2925c189249646ca944c3351a914a1e2f984d70ca148ee03c8627040148560f5834123e2335466d820f1acd054e03c862702a5474603c8627007200ec66f8d0102a7033c0a9813c941709e418682d8940702ec8d447b78f721edc8c3469b8d36)) (q (ReplayFast.packedGroup 6 0x371c662c2050c6700cc1ec44a7813e1a543a987830b25128e0f2865e851b12a471d80b70242390425184a7234e05a4038863319c636f412a809f0d1e1a4434987a70f2a1e0436986c50dfe0a3402a8cc51c1a35de8ed9224998b3904312862f0c4e0b4c32588af015602fc2d2428d84aa18943138d9b051a38341938323050e49f2146cd9b03120954662816900e2186c169864b03e607e418a857f0ad60a32671c62700f647f41028d9b004a00cc0c1819504b235dc04f81e3007a1a348d887a50a524b3492d4633895238ec05b81211c82469c0b480710c4a189c0548411071618cc6de8255013e1a4434987950f021b1437f8ce325ea0c9c191828724fa366c14e8deea4fb46cc0f28def066a374a671c4a91c8209540b482d30c960c54143929d02d2095496946338152029c09084a91c82469c0b480710c4a189c8fe82051b3600bc0c1819504b235dc04f81e30d221e5436281cb050e042c19392fb05163832090d309024104a693886d48243338c71f8e4707ee02dc3128627025204846e186330132059c9098e15064e0c8c8ed828705560ca46ef8da71c4307948a446338c4a166c2948ce31c7e116c70a927d0c66265e1fb834d0259116e312859b0a520fdc05b807104a6027c34786910f4e1e5435686d30e2e116c09686338a8238ca096c3b7073904866718e47016e04b403886330c5e189c03d91fd040208146d38207004a06540558d8104e2078c6ef8247049646b40438121132d04a66718e3f1c8e029c052840f1c660d341db930f1c2a04a46e18e21247348e49095149a29246ca710c6270c4a0c8c6718e3f016e04b40388e210492377c98ac3351bf938861fb8e20a4fb38fc1fb80b700e21c5c3ca8691013e092498b41298c4a189c19382871c8e02dc03891fd040a369c0c181951b02078c01e80690cee1e9432e8015025249f2987cce3081e38cc1db80a5014e0fdc05b812d00e2059c9828dc304a6388604f868f0f4e1b4c1e883dd07c607dc7108ce7248f081c92353058c4e47f41028da7032a095c9828d80a61702d40578cdaa6074c0c04f52838312486e0f291b099c7486c93386252436166c67184a91c1a4c542a1925ca437338c94184a902d201c4312862707ea103c2068e271c1a4c5471d832725f602dc14380c708b249ac124921aa50712a40b480712506499c31286271c1a38ec6de8323016e0fec03d91fd0402366c1378dd303ca47da941c0710c4e029c1fa840d1c1a38ec6de80b723fa08146cd81951aee078c8fb921ba3b6374a671d3092506094c98584a902d204b4038862525f638ec06380b707f6027c346868f0d221e943d387950e5a1ab436987170d8a04bc671859b0a524c3471385631b360a2c0c481d299c738ec1fd80a7015202942078e27076e486c67181f2a61704b49418253261212a40b480710c4a38ec05b83fb013e1a3434887a50f2a1cb438b930b0b3614a498685411c4d4c361fd80b7076e105c269839ea61701c42548e3b016e05a41fd809f0d221e5438b868f0f4e1b4c3568053014e02942078e27076e486c0f98ce3025e0304086521b8306004c0c4839d2436366a671c141040e023c0418ce2a50712a40b4807125064c4c9858664a507189c71d8dbd07f601ec8fe8205260e060c0ca930e825b04ac096930d250638548e78dfca633009c055530da6124c342548e0d239e37ba93ece4700e20fdc98c8dc304a249f298cce4707ee01c48fb9317a3b6377a941c0710c4e0b4c6e1807b23fa4c4c1028da71c7e060c0ca82571b02078c01e8e470c4a02dc1fb91b1013e14a4347859b0f4e103c33092831c654c5670691b71bdd4c36254812b00e2189c169930d24ca01ec8fe82050306065498793138c4e4c4603d8205006610341ed530f8c4a389c71d8d9b1aee103c05b83fb04ae078c2cd852923614c36169812b26171014254807126124c1e3138dbd1c7601ec8fe80b7260d4c2603e840d07ad4c1e10283b71b36065412b8d77260b027c0f1803d26071a449388068a603158c71652ff9ca6116469e52fd8462483234bcd3d1c32031c16981348c8f1a5c04f418f897a0b4c30d86250c4e15b425484ab17b207dc0fc8cc70c8e063a97dcd39095234b297cd2f904a6095470285631c314be64c88db31b6e158c91452f787620e9a979d22925e54bd67028e15229e12a47065265a4ca1992979cdb304aa3862972c3db25ca0d5c70152a7a41e189431392f3179604d406392a6a5e734fc1698d151b86192c22c84e6a5e3045408352ef83ba09d414383290621477604f86930f021bfc34887950e2e1a3c3d386d3076a0d1c1ce852903b207740c1828703e6477418852ed803a0762975c4591a594ba608b89fd1ab54b9e2b683d4a453094c91452e58d221e5438b834500660ed490d839ca5c70a1c0eb52a1a3f637f20c7c191031e161489345638c4a4a8222dc25305a60044009813507a607e2229d2671c4d0b4632580c7095215a42b181350262139427382d10986116c2299126a5c3453c71f52df88b249aa916c795245948469088e3707fe390296ec68d013d4b6e954824d1b654b660c491b0a5af15046e752d5a5aa096412d8d8ea5ab36ac12b8e18a45f48bc71f52cd8cee4b32969c61b0c4a189c32582d317960c545ec84a9094e128c2b585651b363314146c28d0512449a968c56d178d) (q (ReplayFast.packedGroup 6 0xfe41db852b0b424b542a683991c2a363c70c81690a62027c64a868d0d221e943ca872d0e2e105c26b8d0e873314ac2d092d5076e0fe40388167013e1a443ca87171a1e02fc1cc807d26310e6634887950e2e1a3c3d387250b8a0e2c2e6854d07f201840388399025a36c492d853125ce0f8c6c291eb19ad36c603083b70c4e394c72083cf08960b4c72783dd175e0f2471243998c4a0d341cc8e3f1c82192c64a4d0f87160e6c1cf8345069a331c92d8e408a570edc1fc838b00c201c42e685c50c4a14ac70a8d8f02d2168470c92d50a9a14c404f8c950d1a1a443d287950e5a1c5c20b84d7073d14ae1db83f9071601c40b385a125aa104404f8db10a5602a4053810d00620f62295c07102ce027c34987810ea21a3c3d386ad014e018408e8627254e4bfc982898d040a116468781830a56344a6d8c6910f2a1c5c05383b707f236c2088c0a5015217442e2811125720602897c68f0d221e9c3ca86ad0e2e0e6c6c1c16700c201c4008834d026a0b4c9834d81813e48740834d778c4a189c19183270b360ca414385290a824b5c6cb81e5259d338e1558326998f01f41ed4cc5a25e105a5eac0550155229e67291eb1b7d197e29491b103ca4b5a090c16700e20482297c047012114ae29881e323610f3e34887950d8a371c03d91fd1b560c0496a86271b06078c0c282050396009401782870516042c69e428d85161b2210ac24d04ae36220c7c6250a82166a091c6271b2e36dc6e7807b040a07940c181cc8243031c145926a80c304840308123229e38cc0c7828d0946385491c8e53079e0954203807103120854298852b2361128e146807102ce0b4c8a78e531c66101c12a809f0d221e5438b86c50946015434987810dfe1a3c3d386d31c8e14bc096852903b207740c1828703f2163c18a452f80fa338a251ce5304aa38cc2e685c50c4e369c2a681890a62074c45382870516044469c418f824201847298123229e38cc20380711b8649940c78e1502ce128a295c1e51bbd128e8a78e3300fa4c141db8e4682470184091828d816e391a091c12100c2394c71f8403024638540c78dc30ada0a341e7cda725424892146c12100c2394c0c78dc300e204743128627042a377c0f28a650cbe485c51942158c4a189c98a8322831f1894313807b23fa47046d38205064e0c8c10382590306065414383291b02078c0e586c10f4a1b841319316824704840308e53080601c40b3825b013e1a3c3d386ad0da6048c4c88dc30ada0b4c0c781f9001e04ba091c12100c2394c201807102ce096c04f868f0f4e1b4c6d381231b8615b4169818903f1048e0308da70242394c201807102ce096c04f84a50956048c6ef81e504290a262fd9126842b01ec12d809f0d221e543628cc70c36189c8d682070406060c0ca91b103963604297852b05120854893412380f61a3c3d386610d1a1e94341806100e2189c8f58201040a339c1038183007202141e7812300290186090828d198a128c0308bd5016e35dc7074bd58242489409091a700e205a4662828d0946018470c8255013e1a443ca87170d1a1e943968bd5229e475c51ac07d1469473e03e91ce97ab383c5dfd1fb1be528d61db841709a636c2030c16900e20b4c5df80b71c96192c96686250c4e2f5451a80610aaa2eca5dfc253177d473e671812c977f469c04f86950ea61e0c34987810dfe01545df864b062a0a1c8e78592977f469c04f86930f021bfc34887950e2e01548a78e371c964bd418a8287177e473e29481dc977f027c34887950e2e1a343d2872d2619128e5df84a3016a02dc70791db1bad128e6628121177e386412a828d229e469c0b48071013e1a443ca86c5248a128c97d91a700e205a470c8255013e1a443ca87170d1a1e9439691cf0a624c328e7cd8f239e3632251ce191c0a365c2518dcea48b04848d3807102d233145df8e1904aa027c34887950d8a1c5c146914f261e4c74038816904aa027c94e9244a63b453c312862725ea381419183351bd54c3e97d8e2ca53b4a748eb52458c4a189c6c7924506454a7634a87530f06095494e52fb84aa18943138d9f1c1e06242988327050e074a8ebd1db1c092efe09085c5051a453c2e6854d198a05a403886250c4e0b4c129930f0c962f545df80b723ad2efe32591a7013e1a3434987a50f021cb437f83150c96189431385c5229e17342a68bd5234e4bec2988bbf1b3d4bee312862725f6365a5dfc6250c4e0edc5df8416a61f4c3c05b8e4aa61f36ac12985c5229e17342a691a7013e1a4434987950f021c5c37f930ea6370d5c1ec530fa29e38dc8d3930f25ea392a98cd31907b54bd61db92f4a61f18943138bd5062a4bee0e38a34a5eb01f426e8db18736338e1a283d8998b04846718cc5132235dc6d94cc59b6233141465245866a3632662c07d0c4e33128ebcd9f0a6238b270cd1d71c3136c6671828d229e04848d3816900e2371c6c28db304b2499492286a30c4a189c1938287245634548db8db0977f134c5df4ce3851a048493292d319c518ce31386251766155431952d39322469c03881692452027c34a87530f06371c3258593259b14a4319c05500fa18cc0ec5265816a02bc05b8dbf1bae47ac6724ce382420a3403e862719c633143258121234e01c40b4830125aa027c34a87530f0649946c2929d8a62164a671c07d0c4e) (ReplayFast.packedGroup 6 0x2f2c3258e4a8dff044c088834f932236fa089c113061f476c4c64113a3b6044c088830f069e472470a86459322128e03083d78c4e38cc6e18e53229e0b4c9688e3e869f01c40898111061e4be404f868f0f4e1c944c880610c36189431385a10c8a32fc6d98e191c0a453c1a78e0c861f044c088899100c201c418783d725e6027c34787a70e4a116c6d98e1907be499c706445b8d1e1e9c3928111132201840388e531b86128c1ef8e3e87af04444c88e1500c2189c6e1845b05a60f5c71f430f822604444c8805500c201c418792f3013e1a3c3d387250c8a36cc70c83df1c1a01f49724645822604444c8805500c204743128627017e02ac45188fb0c9634fa187c1130222015418780bf015601dc03e92c719bd0c3e08881130c4a166c294805500c201c431380bf015601f445188fb0d760c3c04f43d791460f5a089d1db02250f862078dea87bf0d349734351873600441a681091a590b46312862717962f0426b8bbc82272634089811113221684979806100e2186c3128627013e1a3c3d3872505a232fc6d98e051c32453c7068e15069f15b45d58bc719320d3c1a882d50c8a0f7c1f0912685a304444c885a125e601c404f86930f021d4434787a70d5a044c05280610c4a189c72782d11b860b4c5e38bcb0b1e2f142a48e3285a3264402a80710c361894313864b1796326427282d309d2199465e82d11a2a04340bd80c124c1044e08886ff02ce05940898d228dff04444c885a125e62e5470a8111132216849798071013e1a4c3c086ff0d221e5438b868f0f4e1b4c3568b95014a01540308c6b05a604d4008800f025a07cc294820725dd31ae4c88dc2972b0edc2d0811100c201c404f86910f2a1c5c5ca8e1918d6044e0898de298d71894691845918ce0e7c2c78c6a972b01c41c58411014a029c088805500c218943138b9505a62f2c8ee864b263638925cad2d30221044e02a82a303ae00bc089498d82ce05a470a48ef80c21894313912f05a6135c5e546bb8d221e5438b868f0f4e1ab44cb812d1b0638321e7c3f91ad904468ed8110874f2e5404f414584a246ca088c1111c1e01840a283f50b42469c729840708064b8490b41458222367c0b3807102220e9c2d092d5013e05147258e4700ae01843128d0e828b4b5403085cd0b8a1894313854d242e051429888ef178a3254169864b23ae370a0a2c68f0f4e1b4c356816700c201c430d86250c4e394c66483cf05a606245e38bcb026604d40f98bc50c92031406580c9040e15fc29691271a1605145018ce8874f059c088806100e2189431380a70b424b5404f868d0f4a1aec7238d9f1c96192c5e582d31b7e229c4c68205040200e46bd8183040e078c0d543998f4e1c921a4c07b015504460308071073204446b683a71c2a363c702816900ae453c70685a125aa386404f868d0d1e1e943d386770e4a2eac1a292f7069135b61fd83f7245d0e9e088839900c218942d092d5242e015c1d38da71b56343e32588fb0d2f02fc05543a7a29e01c40b3809f0d1e1e9c39280610c4a189c68783a71ada0b4c5e58e1d02ce01c4030868f0f4e1ab416981350182015c08686969adb1a4c3c0875102ce01846d883ce874f0ec402b8345074d343e8a7868f0f4e1c94356816700c201c431286271ada343c1698bcb026605047008e1da5ce3872700d2391c01343e8a780570d261e043a8816700c218941e78d0f0c96139461684ed23ae19946e083c307ba36d26b6c68f0f4e1ab434687a50cee059c0308071000e004403481350262078c16981411ada48e605f8ce0a42f18943138e331c6e192c5e588f705a6475c6db51fb813e1a343d2867700d200148d851d78c4e01ec1008a5984e202aa088c39900c201c430d862507ea044470a8cbf1c0a05a48a7840f1c1a4b5470c809f0d1e1e9c35686d30e4a2eac0088013069e0d4409a8a591b660b542b68c9903ea19142c28cbb87be449a5d5d2e71b6629661f191eb19bd0d268a78e0d068a001c1a480691c06078c6b783c50a4a14ae027838282230fd41cc806100e2189431381670a564b5404f868f0d261e9c3c086ad0e4a1d445d5914f022229647278cbb1b620b4c9738bcb1c3b192c71f4db19a1e192c20a84e49a1f38fc6e191eb07c6339a65dc39900c214ac1fa807102ce4b5404f8e4f17561a3c3d386ad0d261e043a8914f022229641d886950ea61e0c34887950d8a02a41a28011002604d41d5852903a60c342c9411182ce0fd4038861b0c4a32ec6d38d9b1b56192c64c84e509d20b440888d1294b3453c34787a70e4a01843128d0f1c3a393c6d8864b193230b41d18c950bee13fc2ad855f0afa29646478c9b03c644926d8c16707ea029c03080711b61393e34787a70d5a059c05280a700c201c48d283cf05a60f741f181331c4a33a40a08049011538768a786930f021d4434787a70e4a01843138e1d079e0b4c5de4e1d82ce0fd4053806100e235d46d8d3051c7e4b9c6e14d758c96139a687c68f0f4e1ab434687a50cee059c052806100e2001c0088069026a04c40f182d3028235b4670c34102f12eae03086250c4e38cc6cb8e370c962f2c1698db7131a35d40f18a588a57059c1fa8071081a103c7138d9704ae027c34787a70da6095c05280a700e20f741f18e1d19c247ac0248db7175602321ccc06100e217342e286250716)))) (q (q (ReplayFast.packedGroup 6 0x476c06480b7015e02d403086271bae383c45382d3145e0324030862700ba2562065c14102f1032606580c9024638b48a78e3b0802391a091c0cb0192114a088cb6b16dd032e08892250196048c06486250c4e0c9c1008249061e0a1c0388d9f0556472469886ff1c8e031c0b292de861f048c10082490c4a032c313820d864e0a1c19183291c4108060658123019207ce3128627064e0a1c19183291b7e01ec8fe91c1040a367c103818303ca092c8f740cb840203244c6807102460444065899125b6027c34787a70da61ab41a78e0f01920184038862705a6228c09a8133001e03140a081f3040e082c1048d0919ca35ec8e4804b014a0222100c1112449044e0c18203040e46b2065c0cb0246032403086271b3e044c70740cb824603243138d9f1b7e383c12b807b040a08040b38183040e032a091c0c90222375a064c3cf0191044e0f2830e8193044431780c90b49032e038809f0d221e54362806103ca46bc0e5828716d5032608986250c4e032419380cb23920a741f040cb822207c40658d770496063c6cb40cb8c4a189c193828700e2103c6cb8e3303ca092c0b491f7013e49ec6db40c98226044403080710c3618943138351024626448e492db081a103c4c68cc31c4e38cc7028db7013e0b4c3478bc717961e9c2b3856f0c921ab409a80cb019232ea091c98d02260d441eb8123031e3812091c11306a21634088806100e2186c3128627049a027c346868f0f4a1e9c33b86ad0da6048c1698bc717960f5409a83bb001e032c06481f3041a082422d8bc509fe17c429a876d0ede1ee43d687610f1614542dc8bc319721494660445b8a82197c6cb4123822201c40898351049a027c34887950d8a0f5c312818f0b3614a409143d780c201c431380a7081e26346cb8e0504ae079404f868d0d221e943ca86e10d8a46b4134820716d6080414391b31b6d0d4608881f19b9e103c0c74113822218bc2d28113076e018430d86250b1a07c4180859b0aaa153c2a98c2d184e30ac2ee911c83e3044c8e4898d02260edc08880710c4a07c4954809f0d1a1a3c3d287a70cee1ab41a883d505a6363c0f292b523f50f5603080710c4e2ebc09a800300d2019c2af8aeb17910d4603881112552027c34787a70d5a07ac03086271416228409a80c1018e19120f8c11103e20d4410a824b1b1d0d460f88113076e01c4312809f06a24c4c95a86ba86a301c404f86910f2a1b1434787a70d5a1a343d286e10cee01846c28db303ca01a40018005026a072c181826883e304446e58dad26260f5c6ef4113822218bc2d281130c4a189c0f8898d19c6484a0f8c40d022626441db811100c21894313845b06460c9c1948287053a0aac251835104921c9463381f117790d461db811100e2027c34887950e2e1a8c1a887251bfa0f5497547259bbe116468c44a38716370c6de8d15069a48ac22c86a90e3a0e6a22dc40d0226029405480a7076e0444030807109464aa404f868d0d1e1aec3d287a70a521cb435692ed082e116c71f8e1507c60b4c67381330e270504045445b8d221e5438b83b700c2189427688ef1c2638341a683dd0736116c70144a3881a044c4c883b70222018403886251b66370c6d68dbd049a027c346912f0f4a112c3968dc107ba105c6da845b89ae0f246164113822218bc2d281110c4a189c089809902d226346d38ddf06460c9c0f28329050e116c8a48dc288b7029c31382050402060c10391ee8227044403886250c4e044c193828708b6369c6ef81e50496027c93d84a288b7044422d81eb0e264a141288d888e27116c312862702260c9c1438323065210341db811100e2027c34887950e2e1b1438983d524fa366a1eac071013e1a443ca87170d1e1e9c392868d0f4a1cb41db8061069a265c1ea8529244e07bc20b84e905a11c4e6e9834d0736372422c91b71a31116e313862502260c8c194840d014e0edc088807108b60814100802f032a081c25187130496357c01e81e700d219ec3ca86e504d51c4e05481111b12374c6b3834d007a078c03486770f4a1c4c1cd84590c8b043468c44a3814e189c31283230652116c1008207081a027c34887950e2e1b142519227235e14a40f289971b35128e3128627064e0a1c0538d891ace078c919445b9b5a361412581e523fd044e05383b70222018403886270226369c6ef8e1503ca4c146e1830f85a628ba089c40d014e0edc08880710c4e0c3c0898205032a0f5c6c78dcb1ade092c0f2803d26050f5e2c683b702220184038861b0c4a0854983809f069a1a3434786bb225e1e943d3845708961cb439283d509fe15f420b857309ae1dd461687b90abe1e5c3058c9a861f103405280a7076e044403892a9013e1a343d2872d082e23bc6c78e0d1b960f8c1ee81e5235a337c9238e028227029408880711b5a36cc6c2824d03ca027c34687a50cee1b840348265007200ec1038cd9235233da088c1111322044c1fa830f08b64c042518e1908060f5a251d1a70945116e187845387ea0ffc1ebd2671c750c3e1fa83f907fa0fdc8d2856308a5044e18791db08b6044c088899100c20f5c9808e0f0c8a36fc5d58e4a87af1bfc6df8b951c1e0f5c5d5c6250c4e0b4c3258bca972b392c37fc40f1c59116e0898111177e044c088899100e21684979809f1c1e116c08985a100c2189431386ff05a6) (ReplayFast.packedGroup 6 0x15b497f92f11a150f4e67b84531b8508562758d3c840336f46968d071c7e01cc08a84591b01063e030812302224b54167818f00f206f41f08627027e0304067838b24220f4c04f86910f2a1a8c2518111059e4b540c781bd07a6189c03c813f018217442e282bd07c20e2c9088201042a48ec1e7c207079d0f4e2e2838b0b9a153403a8e411a5a38fc92d845911bd0f3e0f291ac842b374c6f38d190e4a01d49354201831e06f41f0838b24220804228845b1ba601cc0c4925b2435063e1c585c50b9a15340308d5b1a8214c40308d4503ca18946ac864b14c1044608891c9059e04441e7818f00f206f41f08627027e033c10a86250b36150496b8d970aca34a42b38d02831f01840c78d4e879f04448e48111079e06f416785d10b8a0af41e9461b9b3634b4683856783ca0a2c08a86c88acb018409143e1a3e24c2a100c34d07fe01d410a862700f204fc06780c1037a027c346868f0d221e943d387950cee198435186c504020f84251cd1319ea49a497843e18c4e01e409f80cf018206f40c48015007633ec67581e5051646ca100c62700f204fc06781bd1b5a33dc68a82011b090f4e3138079027e008c01781bd0c4a166c05582050a5202b410a806102460f4c6e98d9b1a5a38fc0f28459051628aa1e9c07507fe03246df8d9f2506375a1e7c11100c2354c8e482cf00c235140308d4103ca018408b86250b3615546aa83b707a228e2088c2cf00c2189c05380a907ea103c1e98123079e06f409f802f0182033c10282d10222373c7138d291a0601d408a809f0d1a1a443d287950cee1a8c92f810525c6365a088c2cf0c4e029c1e7813f005e02a408883db8a860762168d2a925b636b2088c627014e0b3c1e7813f005e081406780c1037a018409183d307ea08542b38073013e1a343d2867705a204446e98d9b1a5a080468342d187a6367c6988d091bae080608a925e82230d341fa82cf042a018409183d30c4e029c1e7813f005e08140de80c1019e159c039809f0d221e5438b85d10b8a0af48ea8117076e128c100839b0a522dac08883e30e4a489c0f791f102ea0b4467343cf80c2048c1e9840f07ea02940538d451aa635546a7824d00ea03241db809f07ba0f8c294868d1a9a334c3d28049011a1cb41038417244e13a41948180859f018408b86270b420b3c6a5928f1c3201e409f91d10062033c6808115079e01cc12a856d1c1a453c1ed8e0507ea0f4c7078e15076e05b48d543cf879e0b3e2d082cf0aca26441f0926708ad159616780610c4e159430d807d229e0f6c6a78031027d186e2b285a1059e0f8430d456b8c4e01e409f80cf018206f4030811700ea100c2b68d8519ee345408a828b020a1a943c08693013e02bc8f88cd888b70184091862700f204fc06780c1037a371c729856b00e6469c35287810d26116c04f461b80c2353c22b805723ad15962e285a10b9a0e2c2a692d5059e018431281230aca0f3403e83db00620d141ab91911a9a356c6ac9255076a101c325839d12121c5c3ca869107a6027a2b2c2cf0c360f842b2445b815e116a30dc5a100c2048c96a82cf07c202dc1c5921100c2356c6a08d530a6203221f0c62707c1115e03092e8859f16840308117059e048c22b8991245218cc5ca8dbf0ada186c71d4633815226442b281bd0c4e029c09f802f01820fd40eb828707a6391c6988dbf08b201cc935456580c2355222bc061059e048c05385a10c4e4b5422b8d55037a04fc01780c1019e08142b2861ba29e38b22b2c3d30c35115e2e285a10b9a0e2c2a682cf00c218947258d551b3e391c29881bd0c9634c422c8c7a88a317142e6838b0a9a370c22b8450859f0fd405480a70b42018431380b7059e048c3198991245215940de813f005e030406781d90c8a0f348a786651a52340c03981150cbf027c324c1d70d220a1c91646458a921042319c061059e048c2d092d5016e0fd405386270aca06f409f802f0182033c102861b079a453c3328d971a52340c039828b022a486230dc3f500c2045c2b38073013e1a443ca86a30ad615b46cd8d2d09ca341a2b5cd3d1a1613946d5456787ea029c1a78d851a2a01d4145809f243a49da2b2c061022e353c6ad914f13fa354c8f583e319a5128e1db80b707ea029c064834f1a5a341c039803b022a46aa167c5a109460b3a28ac16b1a7a34b4275c56d1a291396145927489470e2c31380a7027e00c41ec841088b747c467444579b8e14c46c244518c4a371c6c28d150c960a2c5d342cf876e02dc1fa8061022e186c65b8d5b04b6116c4c8920f1a8627f42b585650246356404f864b0d1a1a4434987a50f2a1e0439687170ea228d431984e51aea0b3c275845708a2449a22dc0611ab63504298838b0b8a17342a6825b016e0fd43128123082235643258909013e1a443ca8717239d114e22c92f087c301e409f80230d2d0f4e03080af016e33948f88d5484030184091840d07ea029c31382011aa638fc6cd81bd027e34b4060828b25bd0d460308d43037a34543138079027e033c67b81150076045c206840f069e370c1a883d3076e116403383d787360f568f08676879f01843138d4b1b660c3e03c830e86a301843138d4f061e36da1a7c0610c4e354c6de830fa46a04fa100c06107a2045a091c16b02de34e40de8d58819301d4336899680c3032405a80b71bae)) (q (ReplayFast.packedGroup 6 0x3c9c023925f011219dc0a087a50d5604c2167c121059e408480c8fb31eca01cc1698167018e0f4c097814100e6093405d834f08b701cc03b81f903ee061c103924f1fb50f4e1698073049a1ac43c086d703f207dc0c18187040e48347ed425f818e059c05a82d300e609341e98135209a115c935810909be1a9c12f831488af137426d929906290f4e03986af0d621e543c086a30dae1b340fb8115040e280c78342cf8242095c167828b1e923ddc7b8807102ce0b4c0c481f90da61e9c34783d31f490f86038814102b204bc0628ee887a7044c7d042cf84ae0b3c7dc8fb71e9202d40f28073031205ac8d986c90d8a04543ca8eed0daa280c10381f4859f095c0388167059e0b4c0c481f90daa1b4c3ca87a70d8a1bec8d992bf041a0ca416042cf82ce095c03b90571ee2079405a86c9017604547858159257504861f08121059e408480c8fb31d46093403982d302ce082c0fb834f8da61e9c347904d049a044c82442cf85160b3c7a4412187c20f4c1f0834f00e2059c090902120323d94751824d05a6031c10581f70daa1b4c3ca87a70d461bec084831508a71374826412182ce01c412b812120ae3ddc75a82d30312031c057803903f21b5436987950f4e198c362868f002a074c04f8451868a0e5c29483f5211e0c4e02b83ae8243095c038812105a606240fc86d50f2a1b140f291b282433dc475580b50626417401c9075024219642fe82c4824302d4228816704ae0794038889d20e2044c1fd868d02420e9c3d284590a5219dc836806907620eec1d5835520d10c4e1949075018e095c0b3807108a20c4c37e87010f2a1d4c35186950212136c04f445184ae137c26e812087c340dc8428fc720ca3b1c12580710312079405a820b07b7498c0fa43d39f663ee47488fb704ae0794037820b24950d3e1a78b90879f0b440fc43518c2e12721a7c34f1f660a2c7a4434f80e2059c167902120323d94751824d05a6031c105813503ee0b462de86b0859f01c412b828b1eee3dc473f81e5016a0b4c0c4820b24c607e212fc7530e01085612b8167257e46cc36287950df908360f2907a83e740ac0f8c28b1f0507b626b8aae837b1e94355418f80de02c410980430109054e0c9813f80aa0f6a091cd6303f1045e25584a5224d044e05c83fb013d033e349809e813b10848954061819e01844c88113059e47c48f3809d13264a7c66a409d80c2033c16786270c4a0c9c155809d1a3205b46ef4113819e06f4030c15300c104363c0869c80c3043404e80930132033c03086250c4e35046a281e5022601ec8e08205040e0c8c193818323f1044e030809d0126026406786250c4e08346a1409d813a0b3c089409d819e02740c791db07c1027606781230c4a189c19382ab0646264402a813f013a085403c91d524da0504167922523e205c48f380ab05a2045c124899319ee07cc1a8825f022a248a08bc09700c2045c67d8dad19b607c46eb803b022a07b41db86f085a334641248d14842b033c0308d4304924aaa09fc0cf02461894313832300aa085403c91d5027e49b4060817101560fd4168809f00e601d41a742d1819e18943138327053a0a1c34887950d460b444be810485a3033c3128627064e0a74030928c859f476c0674215819e048c0dec6250c4e0c9c14e80611a91048e06785d10b8a048c0c781bd07c21bb48d183350571063e05a80cf00c24aaa091c0cf0246063c31380cf0c4a0c8c0308d4104964a246a2418f837a4972091c12302a706f492e80ce824704340308d451aa6350409183f71aa9048e0f280611aa601d406786250c4e027c8fb86911a861e543629257064d043606780610ba21714312862706460c9c19a928b0571033e0308627021a352c03c813f0062033c1ec8e0c819f0184086928f1a96189c03c813f019e340408a80c1004600bc16783e1022e01d40918d8f132236cc168856d1c32063c0a9865e831f0fd41ff85631c09048e030810d251e048c0a9c16d1c29048e167810d1b9601849478d4b0c4e01e409f80cf1a0204541f0925f0cee1e94346824b00ea027c2008e14821b0b3c0868113a6124892088c00b039904360308117022204344c88457037a1454088810d1322115c3138079027e033c060802f059e0f840de9229022634b46838dbd022a01cc091809f234e38fa091c0550c91044e088810d1322115c3138079027e033c0608031005e0b3c1f081bd2452063c03a8113079e027a089c061022e264410a80550d221e5435181130ada4b8c93b41138d1a1e9433b80551a1638dc01d811500ce0ec42a483aa821b018409182cf0222063c96a810d0c4e01e409f80cf07c206f4089861b2461044e08892d5059e063c086811302a60f3e20084031ca5054e91d820700ea189c03c813f019e03048ea814107c206f404f868d0d221e943ca86830cee1a8c1e983cf02a6344c67a8085022a335c032822925010f3e03a83ce87a7346467d84e51b11044e2b5845a821b01846ad84571a8a354c6a78d4100ea100c09181e5016a01ec0308627013e1a3434887a50f2a1b84362810d1a1a0a2c08981ca821b079405a807b0c4e043401782030403081c132410d80ae04320c7c111059e018408b818f1322115c0de83e10a2a48a422b862700f204fc06780c1037a0e2c9088061022e080403a809f0d221e54351821507a6) (q (ReplayFast.packedGroup 6 0x21410b84bb0f5203b4074841d0236196c839853320da0f1c1d644df8e5201a21c8c14102861d047854015a0ca3dc40f2828700e2059c058824b002a1cea1a8c3b106a1005614380b10496059c03880c70d9204547858039002a06147f2804b023241cc0c184df0a5200e4058828707220ca436381410d0a0212363d2c302fa1bf4018872b091a0eac935907508b241b21c8c0b10e5646ba00ac1cb0d8e46f489e867f252204241fa8069002a0ec41c883450e411d0606692c288a7097c0c4824b071a018404f828708a63a4410581f50daa0794398d2790289114e0c4824b08a61b5493c81e50395114e0fc81f505a6082c763438d84be018404f838d050e415c0c4908504a63ee416981f90daa49e40e581e31fde011c26d8f13018a0f3a1c6c25f00c2027c2298fb704960794832816700e20a1c26d8f0b018a0e340c287311fc91cee39583a68e63011c05d80b50e5602348d6472ba0ea0fec838472987ea14a41d88393075a41b2392c03b018a1c8e34d84a2871b136c785803b016a079412581cb0d8646f433f929107ea01a432a83b1068a0e34390d13f20d91a2678584db808a0564045445384be0184229809e88b707e492486fa88a7062412582870176116c0f281450d8649240fa82070412114c801445b850e079405d818904960514361924903f207d4169820704123ebc229c04724410aee062812085670acc2e582ba84bf018404f82871f6640dc80c902105a6094c0b3825f1d46136c10580b103ee1b5436b92491bb6487c90092970dc61a2418a8039010a05042298f65019a4b0c7ed81e704c9114e063810908a604d212fd03720324084030809f050e3ecc0b382d308b6097c0ac8f0684bf3ecc169816708b6050412980c504be04bc6c986b304c2376c0fb445b8176094c0bc845b06521b5c94b831084bf00ec7d980c504be3d9405a816704a60b4c0388141025e1abc8f4927119e2480c03483f500620ec489f9041080a0edc82943af84a60eba38bc06f244519d630e867481930ffc064412184a60482365c0730d950f7e03a83de8e27187492846f180de1bc2388c61d22391c3e025914a825b0fe4096470d809606ca381c61d23351c0630e917e8dff189c8a946fd809603f22bbc61f0aed15d630f85748ae7187c2b945718c3e15c2258c621096112b631084ac8a2f177428b45198bba1462097c071025d07d603981f4826301c4098413580e204d2042c06f010904ce03881328863177c218442f8bbe10ba0fcc07303f118362ed860c8c9b187432642d78c460b5a259c621096512be31084ae85bb188c16e42db8c460b6a16cc62305b118462ed8610885b177c216464f8c3a193a0fbc07303ed146e2ee851a8a23177428845138bba144a37bc79d0e8d1bb63ce87708dc31e743a046df8f3a1d92332c7ad0cc9195e3ca86568d7f1e5435f46dd8f4a4b72328c7a50ca11b663d2877c8da71c3c38646cd8e1e1bda362c70f0dbd1b063af875c8d7b1d7c3a746bb8ebe1cea358c75f0e551ab63af872286a71e1c1a946ab8f0e1dea352c7870ee51a8e3c387288d3b1e1c39046958f0e1d9a32dc7b90cb51a4e3dc87748d231ee43b6468f8e061e12346c7030ea919ee38187308ce71d4c3c1466d8f021d1232ac7a70ca919a63d386bc8c5b1ed431646678f6618b2332c7ab0c59198e3d8862c8cc31ebc31645b98f2616e232fc7910b7119763c785b88cb71e242dc43538e220d4a00ac6690029196633380148caf198c00a46558cc20052328c65d00291926169816704a60c42322c319040918ce06391f28c37188432846198c3a4a1a2dec6250ce515ae025915083fb01ec0fe409180ee02420ebc05503ad0f6603e83d883b701540ed41d980aa07620eec05503b9081603d820483ff01ec0ff420380f6080a2b3c6250cb51596312865685d7189c17545638c4a1952297c6250cb1110e2f284428753015c1d4408980ee0222047c077011d149e2f185268893179422444458bca1112220c5e50881111e2f284468a2b178430c42f18c4e0bc2176c62705d90ba631382e889d701e488a413980f204e209ec07902790eae02b83aa875b015c1d644e586ba44d20efc05503bd137e10381b289b701cc7518f07041603140a181f705a204ba085c0530216006c06083ce89571e1c36e44a3816a497a1e9c2f9047d0f3e05d80770e26048204fd26f013d0ebe03982d303f21b643a986890242000c04242cf83ea1b4c36c87a70ea61b8c3448263010a0ca4065412180e6059c16983cf025d044e0b3828b0d99027e09082cf206e42147e390651f1e092c038818902ca027c08a8f270176044a04fc09f016a062403881e504960f4c1d7408b80ee02ec04543d387a6056479343db86aa14941c1408d80ee081c04643d3818e02d40c4807103ca092c01d925f0cee1e9432e86c124a600540e683f5068a0e5c86d8057069d0ebe1ed8077040e08242979002869f0d3c1d786770a521e9491e434f80ca01ac01f83b12566436204fc165031201c412580bb013e04547938113a352081c86f81f50da61e9c347811321b9027e0638165016a062403881e504960d3c92681f50a521b5436986d90f2a1e9c3a9867b0d461a3c359925f00ca01ac083809f02623c9c01b83b107220fd40a080f321b6008c01883a8869f02ec05a807100ee081c1048a032006) (ReplayFast.packedGroup 6 0x3ecc6cc87ad02b2057c0b08f070f1640dc19c87b184ea08dc320478b818a1e2c09047af82821eb600a902b017a33823d5c01723e91e9e3d2867700ca000c00281208f4b0b4c12981bd0da21dd400781f88f3b01148fa478f817a0d4e02383528f17060c0c392fd1fb51dd61698167025d1d5619c81788e830c9439dc27b228d1a2612a85a1209d14ce17e858904890d4e1189220841b0d1c1cd4015802a41ec00a820d20b90a861a9865c841b00543ba8fbe813f43ac3c190f6802b005404f820d05424082228c20f0e810a8682b8fb91d6a0cdc05780390d123c4c8dc8f7702ca0a8422881190e750a860c482511ba2374c0f18fef00960a840a0815b02ba14cc39046898d1204543aa468984a2062419b86890eab49cc7bb4689818a01c40b286890e774adc84c4689807202bc84b83bf0d111c8601c80af0e75085e8dc8e68841b083404f82171f6e3a440c4820b016207943aa4217841a092c04f80150eea3aac05881e5042e1c84395d2731ee11c860388165022a046478590731d5600e4838878b0dba19dc03483b107760edc834906d009a4b1210bc1e5066e02c412582170e423dc210bc03900ca19dc03881650e561b72106cfb3041a406204fc015013e085c810445180e2031c128818900ca19dc8f686dd0ca2114491b468980ce19dc36e865107ea0fe41fe8345211e427411dc5410625085e7dc905724e6136c7bb8f13022a00ec038816504a2425c05b823b03c63fbc344821700cd1a2684b80bb07620eec1db83bf2112423c84c83af0a4a185c2b085410b4908ee05b825100ca085e33b878f0db9027e00a809f20321a2483880b51f6e01c4125878b24e63dc40b28115042d08e611d82390c81027e05d809e8f2b06ec3c9c03307051e4636e86470cee1c743c9409f8f22079404f479380d2001c1cd47238bc2190204fc791002a027c19b817909b60504776927300763d2408a80c30e451e461068fb28f1f0fec84d478b87f641d2086c0eb021a19623bac20d03ca027a363c35506251a160ac8178848300940d9409f813e083400a80b503121a143ba86c7016a06241248337237209040c480731daa39fc0b2878f059a0c7c1438145237a1e2c948478f80e607e49248cf10f170fec76c46c783121e2c3638ebe8f1706243638e69022a49cc73f46c7816a0902342c0b50312092436386848ebf019401c8ebe8d8f02d412483370f1219dc032806b0d8e00e48dc8e7f1daa1d7c1df828725963b5a3c4c18923da1b443b9c1cb03f21d161438725859a0c7a363c0b50946019401c8e688d0b3afc10580390e890b3e05a824900e6082c01c82ce85a304bc16881f884bf011c8fa409f841a0054392809f017602d40308ded0ee61b1c7fc409f81760cdc0c08179099a05640af809f24e61a14023825e8d0b02ec03081151a561a1212fc0bb00c2341412f475d87f63cf204fc0bb066e05e40ac80b5013e04543ae82090f0f49cc7ab409f816a062404f8ef88f0b103c3c1c35507511c963c18785008e136c0458f1d02821c923c2c7831ff202d412482090e8d1e0e05d80610312092419b818102f213340a0815902be1e0c1d787850cee47b40e582870c821784162478581760ebc0bc815f02b2060426680610946341432047838f0608243928ef88f0702d40c482490e8e07d477c86d524e2128a398c7310da9097e12f86408f030d1c1ce477d866e0b023bdcdef1bda19023bacebf0483082c3aa423d848218f411e47738312027e1248209013d1dc61aa83c507091db602380bb04721d9e0af80888ecb02ec910475f828a472c319475d83121d56124809e8ad714941c242a18e1e15ac079851f01a617641508615058d1d4e1668329063d1d461d883bf076e412c820843d0a4a0d541c2474f808a02423a3c187007a1d160fa812900c91d0602181870e77021495881f48e430a7c160420d849200541068ea3041602c481583371d4600e4039872123723d9416082cb02ca0a1c30b904b023218cc89e867d019e019c394c41320911c8619b8ea300723c1c0a180850d0e487c1608717850e0a7c7b281150c651a6e31686d30659083610681e71fb6366c6cc804701761a6c045435b82be0584320420d841a005438b902a86b30d6c1ac85d88e2f0a1c14f84db1eca3c1c05a811500761bf603291c70c65083605d8d9b1b3208340f38fdb0d8f0e3434dc15f02c21a1632083af808e097a1c6c0470115097e11d9220841b40ac05a8015041a136c783420d866e02ec0bc8141041a49bc7b2420d8076031408a869b00c9027e93181f4802b018404f825f071a00547dc90571d6a42140c482bb1e26094c169828702ce07e436b929706220ca436a927903963744030820d015e078c7f782cb0c02114c0a0815b02ba0ebc299c641040e137e29181b488a7012c2b5914d05790aee0a182ba8723092c0f080ed8162010c1098716802b097c0f28061013e097c2298fb7071a3aac00a80ed20c9085e90384a281db00e4058816700e2092c07691bd0cfe4a44034818d882641c20c5c6b10ccd03b60b3824b050e072c0e8800f031a062c0c28fe5072203b490a8f0a81db00e405880711b7236ec12584df19e2490c92c91c323d249c4042813100d2019410b84bb0236198439b80ed083a0dbc21644df8a5200e40588db91b760fd426f86770cf206f492c91c30262))))) (q (q (q (ReplayFast.packedGroup 6 0x3f949578eab20e200e41a98f0b009614041f690690a4a06d40dc820700661bc41d883bf070a10f483943538e5603a40f18fe5066a4abc75590711f6e050c1f690690a4a013c06283530c660a1c05f8275063e08bc0c6d155037103a619a8fb701d23c2c8dc8f7102ca031c0c68eab0072019437e8677050e06f41cb8501866a05041edc0bf02f1063678591b91ee2031c0b28335017a4abc0228fe5030a00f496086fd0cee19e414381bd0cd206341cbc725025d06360a08089040e06aa074c3351f6e03a4755814324e60e5c7b840e98076019433c91c31f6e03140c680e8872f00ec0328677037a03140b286fd0e8a04ba0c6c0bd0e8d044e08f905d023e3edc832816703ee095c0388015124a078c7f2878f1d560e5c0c68113242a3dc20c6c039227a19f4067818d00cd0e5e05f8fe50f1e0b521a9c0390d4244f492c91c30cfa02140758067040e0dbc0da852520d1085e0c292c1025347140e5411f83ee00540c48251023e085c1a98e91072e078c7d78fbf066a3a4401c80bf04ea081c1ed81f50252019a1cbc03900ca19dc7df8251066a1e221a9c21706a6078c7d78fbf066a4aba1a9c2171f7e094419a92af1f5e4b043c48676842f14040b490cb066a14040b2821703c60d4c05f8275040e49cc0c4825103ea1b54938839686a71d7c1a942178f06085c2dc4783842e0d4c12892c10cee0ce43c442178a02059412883350f1219dc9608065007200ec3af82171cfd1d7e19a92af0f0d140612881890a021d7c05f80730f064a446ed81f5040e0ce413a47838b42431c1fe90cc8ebf02fc19a807304ea081c0fa924919e21924390874782820cd40bc46498b423b541fe8eda8b73094419c87890cee1d7a280c2510672140433b87890577078c15d450186724b0415d43538f1e3fe215dc0bd04a2062403992af04ea081c2d081f5201a1e2c807411f823e3f1c15d816f1fa10aee08f801503ee0d4c15d43db9f9e0ec41db83bb1f960f6c7e44393805e03ca15dcfc707263efc1a080bf03c63ebc7488251031233840a08721040e0aea1c9ce91007209440c4839300ca07e433b91ed028a0c0c7df8341123d0d4e05e83531249114e19d864086a7078c1a98fae883f0a1c937411f802a02fc08f816702d2437a1b5c3bf00ce049e340867b082d047e0fb811f03c609440c48015024e0dac80190a71d8e38240308341083e3c9c16582c10c02114c0ae815b0847168c320441f828637e4390436b83ee0944039818905a607e49248cf107ea1b5490f81130dae4a5c9388015023e078c093836b03e60e5c029817902b60bb43ef80aa872f3e0c73f80390596019c30b8fa3077e3e821b5c21505420b561a08ce1030213340b1822f057706d42ac82ca85431e9475f42159d360aec77c41278c9209440c4807305a607e436a86d72492487c9008cf10226049c02983f500ee02aa093c2d31eae0f84956411f83ee09440c48073002a085407f82a102ce0b54763803900ca19dc33c91ed0da2470c0a281f903ea0a1c08f8127041e473432890031e4e0d14075842b06d643640278525070d0b560b38e0b1c0e09440c480730e8e280c79380c50076019433b867923da1b4432891c3028a48dc0fc85010bf20b5408f80eb083e0d3e2dc819f05250a8600a81f7042a09440c48073069e0e4c0fc862305a60b547038ec70072019433b867923da1b748e18145246e0a1c2fc82a1239a3c9a150c1bd05410e4e12880730daa4924938927919e20194035923707ea00fc01c83b1072614a476587831d9d0d3e00a81f7042a108c128874700a609440c4807314063c9c062803b00ca19dc8f686dd0ca248dc1fa8345072e0d3c86d442384a2062403982d30f4e07e40a086d524924ab4938927919e24b04032806b246e0fd401f83b1072614a48028783200d0a8606281430ca204c40758501072e108c1b582a08f4b0aec78e421584a2062410a8f8f05a61e9c0fc81410daa49c496080651eae00e43d6464986a6400a10ac2510c921b2414590a7050e0b0419487a51f1e08541a081f08f5b4ab473f47a584a21b241458341214d1d1e10382310e8e400a3c5d24907fa33c23a8c0cb0ea11ca63948cf08e770c8c19282f70e751dce128818900e6490c94892791bb61dca3aac16921951d4619c82510312059406382d1059a0c7c14386330d421ca613a9249040e07d238bc3411f7d1a2609080c51e391a0e02980aa8c93059c0b28f8e87b7013c1ed41f7802a4064344801520321e2c751864903ee0ce405f8729015e11443a88fdb02ba056c6cd8d9904ea08cc32041f78d123ecc7838729015e0ce405f803904ea081c04286870d06487c36881f7059a0c7c38b902a8ea302fc19c817f0e5202bc01c84511fb61d4433c92591bf202123a8c0bf1b3636640338275046608bc320904909ee0efc8254729828202fc3aa46f984aa490a324d019206e094c3c58ea3015e19242288fdb00723ecc3d2867700ce1a0c04282070df23c1c824804b07761d4481d46f98f4a1a6406282bb01d6060c1b781b3009e40ea324cfb3206e059c80c82d304a61e2c75180af007201c400a80bf0c92019c3948275040e1be40fb4729802a0d0481546f9a4921ca46784649817e050c783903705a6094c33b86d10df207dc103827503e70ca41a08649050e47340f9478b8f5e005405e8d9b2032) (ReplayFast.packedGroup 6 0x10ba689c4c70bf6040c23480e508be45b42174d0f89821982686c3d10ae9342e03b807b00f23a147d4820b1f55342603b807b068208f2683c029021d341608f82449a0716241214d018cc61a542884cfb8d5615ca67bc8fb061a225a67ac019005606e236ac6d50ae533b641c8ceb8afe22020d1c623034533a626a912a99cf0a4c0cfc19f0f4533963d09110913715fc44d4ce389aa12ba670c5ef04f20c0c8be4cdf8dee1ef23d8c7b10859290e0cd81d8946f290c1b88a368ddf18742bf858f2329068e2bf81ef0f521bbc16b41a18342068c2ec4cdb8bb2068c8a34cd7a21611b426987490eb213c2328c1850ca133560638d8099a7095c0b792429993078c0c281aa998702f4111922099830b9c09e4cbf8be2193a65ecf1f07763c6265dc40f075932e610f8195040532de83c90a506720c7a3dbc7b70f2d3256891860c98d713f428c48bb86ea0dbc45d4c2d87c62f2e1ee8e64978f176c5e2d2a322212efe73681191ca916b694d84ae85830b0428a4297817639aa147c28f0b5a0a5a5dec3bf07763e5a5d7c04b01f12eae0b280c7025d2e9e3678084972b1b0433340db81b6463a5c8c52503712dbe027803496d71424575c6070bb12abe06a810e8fbf102c3ef4a3585ce0c7a505c2e7040527f62b98993860207ac174498d8b5219324bec237017a48824acc15d0c81249611f824302c2018411c4923862e09ec174491fa2321932484c1c7204923be27d851291bf106c231842e914f1a443b048a18996190244ec4cb088103de07e801b01ed1f7e1ae83a88f731b7c3bc47b58b0e19023d9c5e107130bf42c4864086ff0dfc00f83888f631aec33347af8d460fca3d6c4d50f4f12dc27847a58af619223c5c7350ec614442d9842c85b70c1416d478986f611223c3c36f0e6e10b23c1c6630d5615d23bdc46109f11dce18082ea8ebf1cd426b84ef8eb213ba3aed15d0c151d5626a84b08ea31aec3d0860a8e8f01c403a8397083a1d2c39b842e8e8b17a430547318a0e141401a472b85ea1902394c7170acd0e5e25c83968e2f16640b946d792ce0cb20b9c17301551b5635586628d130c04196468584de169232ec5dd0c3e1ea2324c07500e60f3a2cfd2930ef11146951860a87c3186c1eac74b2526182a1e7c4fd0ae90e5e20e84b2862b0b9c19341118e3648fc8de811124850c4603b80bb01550b5600d81b285a30d541e1913e857714dc352865c854301248fa423385a60c5210ac04b037107ce05b80af016a3ada0f8c39d07aa01a208fc5e3037103a601f83b5073a0f54033405d82d60a2c0824015802a03a402e811e824719dc034411fa0ba0d0408f921505963dc430b811920e5047e785811b20e60d0495b410b8092488202ec0e9002a1a1408f805d016e02bc085412186720602085ced5218e38e4030834102163e8408a81191e76440c5018159046e08d40be84f70c81042e7e7825124e6042c86e411f80c21a1412880e9002a047c0908eed0e2e354405f8179028205640ae815b04663a442288fae824302fc08a8fbf1e920d047e78fd1024249cc7e3412187f609440c4807302de1ca208fc01501d21a1408f80bf04a20624090833902f205740ad873b024607c490a8f8283e302fc19c81790282059406382d10ef60b3418f86050b3e158a091c11f017e0ce40bc815b02ba05640a0806104a2062403991b903e205943948339017e05e408f8159028209440c481f28243048405f806104a205e40a0815902ba056c0918e0904660852091c0bf04a206240b3812303e709d410387210c9107c673f8d2b08a208cc7ab412184a206241a081f3214d047e05f812103e20ce40bc8181099a047c15080770d060fd43aa82bb0ee50a8616a8f8283e304840c490a70542048485381f1031202fc0bc81410d1107c60c4825105a607e436b929702ce0ca4188828703e23c7408780c500360f3a16ac1151e39048605f834102f20604266811f017e0d04090818102f213340309273255e057c16a8d2b0f610b560b281151e763be40f1875d0ee5048605f825103120e5c0908f271d8e050c16a8214824302fc670814105aa04821cbc341017e0e5c00d8037008e01241f090dd1e4e400c86c811503c60eec7c78069021e19dc14391ed02890e5e1a080bf00c24abc1f08e09072e33821f0c25103120b4c0b3812303f20fd436a86d724f24804395807702f202ac02983e08e5704541458ef903c6051226fc4cf0c81116e30285628467190411984de83e70b4c22d81f2842b3b1c22890028243048410a80c508a239a21b0c36106be1762342c685016e4122342d02b002a03a43958f070d0a3a8c1a080bf1b3636640c08179099a05040ad86410e623f6c11982748e63114412a859f209d1a161a080bf0d091cae05f8fb3018a04548158f6519c20504824904d02d20fec0fb9273206d07de039825319d9048e039825305a6048a074c0e903ee02dc8384501a38a07320fbc0e9016e3f3c07480af016e3b5426d80e903ee005428080b7015a431c93983390ea23e82280c0e903ee140400a4725867e1902085c18905a6042c0fc82870e61140605680b70a010e5e1cb835a8b73057c32045018312437479d80c50242050467090c6872f08dc910411f82c60bf413a41138dee1d2c25640e983ee005408f811301d241721a9c5990ac503a619a80e903c6)) (q (ReplayFast.packedGroup 6 0xedc88041c9a58219dc0e486dc91bb106c21648d98abe207a45cc44f1e9903a61a380e89167015c02a88999fb2079c80f47d18fa220a605181809033079408d8ef08fe3157c3f847d191ba358c02a8053002e009415f87d110523da42ac81b91fba0d0481181e71031224e02a80530232046c771482780aa014c413482990c61f5c237886e904f04647a647d191ba0afc41387f10aae1f4444947f18fe220a446c8485116520a6237847311711fc63f887e108d61fa2413c8dd1ac6014c7d382bf103207941a0909e8feb07940f18ff08fb70e5441447d18fa211bc44c88ff038e209a3e8c7d10fea1f6a46ecd6300a6015c86990c31f120ee4227855f1165224e46e8893038e208a6bbc05321a604647c4410983a6472c0844d758046005c07c4d6f822a3e126b6c0a303020bec0bd4d679f1204547914d638c2e434248fc91f0ead357e02b90c28feb071c3fa4d59860245da422c21f04e91ff63fe87d6906b211441a4d558fea1f841ca87e890331f444118103103135460f281e31fd135360f287d09a97015c0f290789a93005c01281b89a0b18e468247198cfa1c641db839b000e019a6a2c24b236119ae33581cc9a7f09ec69ec2f505d534e60c28d3184b20732696c4cf088134ae00f8027005a00cc88784448753103c1d44d298a92467268cc0a50301344e1ab8cc69a0f18142b24cf7833a075a09ac4a9026933ae0b6929092470cdc19e82e8920b0d942ec48f384a2074a473c0d9021d1b6e0fa86db0d1e1642440c8810b21236e1be804b0a4d235e36b8610915310341b28cc6914b198c3558570911b1aac3a64873a4060af2427c2f31245211e4a089b501ca2c9a3fec7fd01ca217a422c8730352204a421c05503b200ac05546b78f321d8c28841478d6e051a0a4c083029120fe31382f30c8120f62ca86030ac51fee2c087fa90770dcc405c4fd0a21201e302831b0a5d1fee1b885108fdf13ec2c0851107e21f5635887688d7312dc26a84ac8293052435c84308f9f160c0d4826104391b3602480908a034054815856d2065070e465801480db140403440159002005441d888d1a0e01dc00c802b03ae207436681c3038e22a42a788a5036e06a474b80af1ea601e47d6807d1ff222a4446806d05163fcc19381650c86165444890008d9b20ec03e8077003201ec01590151d4240ac1078fd5036e1494816808187ba409a00ac8011a0e213c00a817501021b3441f87d50a2a1f3c42347d58ff601f4014801900f2123c07a883d0faa106c07281031a263b7c77484a910851f3e05385ff0bfa21142cd83271096163c18690ae8d9b20040ba8d070d9a201c40581ef00f61f3c0818f6c8d9b2004366880111ae1fbc0f788f291af0c0467b88d18bfa14ba3f7c27900f60b5c379873720b60c9c2fe851511ae123c46487ef098e039468a489b860216f630185bc802b0054040c081110d1fe61098ea4861706a428d401590021fe400a807700f601e441f8ec51f8a418c169820b215a0ce484040158ff22004185889b11ae225403e807900f6005425480771d1620fc04188069137235c41f807b00f207bc40381251f690c2e46884cf10021fe444d830a8577071c15d48d185f61fe444d85e100c21904400859d0b46158c1938342913717f446b88db09aa239a3fcc80111360bec3fc890511a1335666a8e8107ba39ea66ac3e307ce3e523fcc89b05f6200442787f9120b17f428a856304221784470c061099e459a3fcc8011a0e0c9c03d80791f8a42b418682d30ff2040c7b948d191a223ac26b88fa91a3134c26e8904913702840bd48978b42158a44ac02b03ad200e14285d88fb32e54278430b8a2a08462af84968103200441c8081061608443ec880290db1e6430547d9912e1b36092807700f2020c74542119a0e200441c808106161f6443685db00ee01ec0158079097a049413c86231f6a3a2c7a282110c5a1b3416c828b03ae3ec23ecc8090fb217bc2ed862309764a9232fc65f0fcf1aec21644f3898a1142185c17510e1020641c80610102213c18585db0c4613cc40487cf096e44b43cc86650fb315fc40544f38bb6188c43684b709e619943cc912d0fb113ce26782fb0af24632185c84f061612fc25b88c8861713a431184f308f20c2a279c7e70afe2342185c5db0c4644443cc8ceb0cc9068e1ba842c810320e42ed86230986020444d87a922e6225c092861b112902066838801107217bc26185db0c4601f403b806d00f601e467586670cca1b043cc912d0c1611b44708279098607bc0d18fb51eda3a9482e830b0612020466a83f7080213ca685cced0cc9342603b801900f600ac0dc82449a0701dc03d8243047a162c67a4925891a1102465c2f900ee01ec1378d029123100c25348818ce64a4242ac4fd0a25200640082c6902f01dc03d8079024a020c6858e8904123a1a3f3c5db0fce224446592a322592006683807d00ee006403d802b0bc2075c4008341066e213c42a8817124a06cc41c8d09110207bc43683d11d56084c82b4d0980f63462492c34105f601ec4928019005634242c581b89a470f442b84d199a1634641698fd703ca3faa68ccfe11e9e0a2c7e9487d87a212b242ec41d085d200601581d71a0e200442787d910aa205c436812510ba040c433485d80f23d0c0e3806310fa155c42e478d8bf61e3268ac41b08d2) (q (ReplayFast.packedGroup 6 0x23602b80531f3a0efc7cd405f8762053c10a88250076015c0298d490e1a07cc08a805f1f363dd47aa83ef1f1a03b473e87ab011a05340628f4681db014c02b8055022a3d8c01d806f042633247cf86bf07f6334a054c185049603b420983290d0e49e40e5828705890236029805700aa3d8c12583b11b863e6c05180170f5602a435986e7011902a6029805700aa3d8c1258061015200940a0814d1e8e01c40b38775025e3dbc1668d1304063e64103822d07ee46bc19485b887df014c02b80551ec601846a48f55030a092c30b8dc30146009c00b833707de05e4143814103961b0c92c84131cfa357c2dc4413842602120f9c215104a015c0a78d490e1a185c01d805303e602dc03286770d3e104c6a68f750186017484183ef050e42540b681048827015c6a48617104a00ec02a80531ec6407c061805300ae01547b180b70f8a1c3403286770d3e1a6481a824d02d6104c36e469980a6015c02a8f6307de0a1c082816d208d0fbe19b82c483e7015c412805520863534848414f8762015c6ba8617093a015c10a8d750c2e1f4408a87f70bb611846de88250076018405184f70d32190419e81790b721f6c17e82f7029e07cc3e982c50fba184414386230f32161437e86651f9a0fbc747469980ae08546ba86170fa204543fb84610af21a640ba87cd0bb61fa43f685ed0c4212f4228469980ae08546ba84f70c2e1f4408a87f70186118401d80e1014605e40a086110f2e1fcc39e87e501d6111c34c84190fd21a7c2f6845d02da0414416c28725951fce30887990af20ec42c388bb0fe613143c547d180ae014c3e88f9a904b0d0495b809f876202a402b8027002e36dc6ba8369070614942a78cc71b6a078c416882507a2027c1df90f89aeb36e41df83bd21c516e6051882902f213dc2dc4d558146005c9104d4b885603aa459c05700aa352c81447db85f60bf405187da90470c146e747db84ea0904386cdd300ae22cc21fc1e31fd9090600b82408847190c19242e18046053c170813c86a3009c00b84cb07010b3e2e98446842b015c02a843f06a20eec82182cf06a20eec21f87db042a015c7998dbd00c2372c32084f708450b3e1a883bb087e015c0128823059e06240c2906f0e1a4022411c0571e650b3e1a883bb087e015c2d1909103ca028c02b8017004a16242ce8d8503fe488487b90ff20de0b3c7684351887e01843ed821500ae42c47948e1b06a2372c27b864100ae015481c85a3210e0794411470d84561c32411c05700aa40e40518017004a168c2c4859d1b0a421c0ff922121d243848338ec903120b3e2b682ce887f0edc1da87db087e014c41187e908b23e52411c7db076a0edc0298f9500c637ac21f47db8762009c00b83831aea0ec42a78d5500c61f6c4114d759bda085421f80571aea3ccc02b8e070c2e014c773816d07f602dc02a8f050762009c00b8e05248649e41c185251dee078c0c281cb050e0a2c16283371e49382e0c281ca9c1305348fa4e0780aa015c782824b04b23c442d08f389c0b02a402b80751a263cc26bacd750429380e0f7910c9bfb3c6c1db8f1e9bdb08546f68d751e3d37b61db821500ae35d478d4da7804e005c21c83808ce30dbc1c8c6710859085610a8ded0722108e051815d02f50e460118017099a132c07a4215887e108c6f6805700a6369c6db8215077e3e6c848844d1bf9085602b8db7004a43ec84983bb21ca08546da84f90721369e01283b507720edc876909f042a404427c8da69c0302d40f2824b0dba360433b800300c937f60f288229bdf11344114423884637b602b8ded1e6a0efc7994ded87720edc79f44239b96108a6f5c4591045379e02b8ddb9bb60ee41db90ce9bb743041df90be88470ec402b84231b8636f46e8c3b7076a0ee48764dbd9c5636ce1dd8e1a88470184211443f876236cc6de8dd1076a0ee46ed843f21e5376e6d98dbd1ba2372c6ed4ddf835a143c1c14ddb87720ed41db80610762009c00b8e4321da357c3204dd784a248da6e8cdbd1ba1085e0f182169ba709740f288b29ba3015c88083bf21f9373e3db879a9b97008c00b815b01e51b8e33486e29b93084c8d64dc7a4f207326a2c1e11a89370e01380170bca178c1c2443f804e005c21f83809b83008c00b85e501f1217625c885c9b7b015c6de83bb1b7f0ed487e4dbd9b7a36ca6bac43d1ae936f60118017233e015c87783b721cd36ee0f18ffa9b7343941dd90fa8723028c02b817b030205040ac832907223b4a6dbc05700aa41141df90429b6b402c1df90089b67015c79b83b71e8136c601180170c820bec0794dad89fa15ec2894dab8b46190419d82ca851b095c1464da780aa414412581e3014605ec0c0814102b20ca40768edc842b149410a4d9fa17e15ae1da90b484cb009c00b856a811b02341324d498a4a35223d5c0a30f55366e2f187b49b2f1f1c36e4d8f8bd219326c4c305230d36160548027198d360e01380171abf14841c147f1897e13c20f8c013000a07c2185c58306151f461dd8f90842308443f886170fa212446af885a9aef12dc33a4d5f876e357a108c2110fe1358e1db83bb216123fe0dc88d98b1619023f8c8ff11b21f842ac87f091b315743eb87f191b220a43f88055002e00946bb81b91ac63f741a08d7b83ce408a6b1c1e303ca0d047f848d991b223fe3f887d100ae) (ReplayFast.packedGroup 6 0x3b1e2bd8d5a914b187c27e857b11493b166cb88749d6f01f4887844108860d5c07780348e57189c3954eb589ba12b2751c4d30fb13a6e2f98e8f89ba19d265bc94919662b925fec07d006a03cc65b4bf38f321d245f9475d8eba13c25f9cbfd22162fca745c4d718c9372e2ed85dd16b1230e02f88c29183017c46046f5860e372a16ec6f505b9350e2f68d429d1300bc1024e858e9213ba740c031003e03e273ec1eb1abd0f3e2bd83ce9cf70b2c6b44e538bea0c1c3274e4f88423122725c6bb0ed10f561ea8e2c9b87370c3de4c1f88ce11f460f4e4788f211f46184e4181aa04e271fc47908a136e630e8db89c7732d464b861d1c6538e62f488b30ef138de3cc861098df1ea48b984ad09ba31ba719d1291c591e0e27f87829c5b107435c4e13883a1ae42f48e129c4f11945994e258bfa0d4a70ec41d1c3a0e5a710cb45169e2d8c5b2841d08f21ae470ed1750859381627e8e050a21383e707835298171e2c3cc42bb8bbe28745a08b5b16aa2b7420e84ff0be2163c15d4beb98022fac6068bfd181636c41cb91712311335e66b8b349c3303943074e15803e06e2709d1710c19383e2dd86409c1b10342d24e0784da091a702c7b90ae91ede3db860a9bdf0e5429a457789fe163c2bb4ded8dee1de42ba4deb832a149a6f3c7450c16377e2f68b3c9ba7124c27c4dcb8dae44426e1d2930f3536f62ed85df165936e633287990f351e0e30f87829b6f017c42d4db58b3e46226d8c47708f230fa6d5c5e92249369e26b8b389b3f2c9c5958d978bba357a6c1c47708c62c426b7c19b040935b623689769abf187c2bd84fd0f05356e30e8d538bd211426a7d2a30c2135365ac857b16c52bde311861f15ed352e3a2911115c9352623b84791639351630e861f16c9350e23684509a8311e423d89469a6301846d84149898e05220fbc16703ed341631a8d048e3302dc38c47ef86e21fba119c2530465032605b80c88fa715ec3e94121817e048209ac169026920ee2bd883a999300f46644755896e1d52365c2530d950f7e1ff83de99a7095493f46f180721bc2388c5db0e21249626589248f8b013c3e24c6b8af631aa5cac0d524052646183870091bf12fc46f474789721d1a37fc2f30dfd171603880751aa6453c6a780731a8626446a093131ab617342e28b949967176c89645b98a7e16e25d3c22d174e32cc9104cb786ae111a659c01d03fd07c629881f0974f02940ff8033198d2e56298854d10f52e4630e866291e7187431088f89177123427c48b3a526183244cc27b056921fe2478514904b1b7c289465d87aa442a324c649097621aa324c58710ea15e443f86490d26197218dc31b1a0d1fde0d4858311dd1fce017801b03711fb60c981da8fd302d40f847e58bae0ae2335c3410d6507c60f8866a8fbb062447947db809603ea3e9c37518d51f4626584428f9b17dc2f685f319651f2e8a3821f044d1c3601c870c8f8b087c2928195036d1eae2858034894717a425147758a820ea23b3c19b03fd1c360578ba700c910fe44c81e5087d1bf6191845b063d1ade4ca899f035226d2359c0bf02f2060413a8389899a0e222dcc5c70b7e17342e9819d833a0762209c6690d850d46234846f08ea315210ad14302f1053e2c08510815317ac27d86b70c19027e2988d3080bf014c02f814f013e0ee41db8fa6813f053c02f809f00c20ec40138017076a02a420986b2813f027c6b640a980a6370c692409f8762017c0a786b3013e085401d83b70c2e014c1a88dc300c235247ac8dab1ef2360c05a805300aa3d9c0f180610146190419e81790b7205040548e808d67014c1da83b71f291a6625c841d0859128e88d864c884706146a2441387020e0c21c85210c810fbe5ca84f483fb0b7c0fe42e18366149a132c287146908d62c98335084507ce21485d8829f085408a87d6813f085404f805f00a60edc6b740ed80c2190204fc09f016a017c1db907d013e02bc02f83b700c20ec40518057002e379c6cf8df11d82369c2d18641046a1d9a04fc05f076e015c02a809f1b3e40b49608d491ff5027e33b869f00be0edc10a80531f0a030c868808982da1164083405f80ae017c044808d9ac642fa044c21500a6015c02f8f81022a01548148017004a42fc05b80890cee4b045c88ff68113017c10a805300ae3e0408a80c30762027c85f80b701da430c0b683fb011a0c0427b8de900c2028c00b869f037a0414143814f196e0b346c1864105c20bdc17a8fbd01122eac0a18ebc829f015c02a902903ca092c6cb40ed80be015c10a80531f02045485f80b700aa40a4861816d07f603b483c88b30496128c6cb867681db017c10a805300ae3e0408a80c30762027c85f80b7218605b41fd808d1bd2018405183391b0605fc0a080ed020a0a1c18f82f7029e10e4320414f804e005c1c28559092903b602f80570762085401d80531f02045485f80b70186015481486a1227a470c33e80eb258210ac1328ff6811b014c02b8f8100aa40a415990a504ae0a2c3e5921880bf0ec402b8053004e005c412814f00be02348498f750706149484a870d1bdd023602f83b1029e085401d808d022a030c0768db7094619e48e180a3004e005c8fa83810282352a076c08d022a00ec1d880571b6e079425186790cd235246da80ed1da20efc76940ed830a009c00b82131bbd)))) (q (q (ReplayFast.packedGroup 6 0x103401885590d0a154c61384cd0e8207ac6af878313ed309e2f0872b096a0bd41e6926707b2103401883570d0a154c2af8cab1e8a309a64ec5df2251309e30f85df0afa309c6748f59193933a620e85df19d1309e6408c271e4a322a655ccab1fa13c4e2be83d51daa3c4c3b0837510153c4e8b986931f8d3b565a58b41162e2d5426a84150b1e441a1eacb5316b62d847838b1e825f0f540978e059f9a1dee2f182f50e56133493383d9081a3834018836506ae1a143a0821f0a4d13864d08fb913cd04be09783d505760f3493383d9014a00c400f92211f6a3f643bd84b909c11dee53f8fb916b1138627082f7099a13e407c846102c61d1408e8ed489c3187c7b8899e868b1b7c384412f898a3d041ea82bb05ea453c1e6926707b215f41fa840d00620d141ab868509c2133427c8461025e2d645a386b5883a3e32097c2f509d204bc3bd44e18afa1d040f58e04825f10742f482cd0e8a1e6439a87490aee10bc2568397018a1374270812f0d5e1ad491f867b07420b2c85f8d63016e105a3bdcb41136213f4266877b1e253d062629267081a3834342825d0afa187c2ef86650e0e0cc47a08c08995715f430f85df1956199c0f586bd0e820e5c08e873b05d93f467a28c8e9a9715fc333457789fe107430f85df0e921ddc96483971a9615da7d6c11d03d6451a7b6c61f14ea3db45a1464d8b1e17c43264f258b1e0dbc20a90f087ab3f441ea83cd24ce0f6420683570a9e156c7928b4716a23e7c58e84d506de43d2792c4c51e4a11e4709874516861e642be8fac9fa33f441ea4feb883a1ec27e8cfd116922d9c5a9841d08f2153c2ad8b61163e0e461b7839123111e2e1ba878a98db13746364993883a13f42f4861f0bbe38b426a874b0e9a1af437b86ab0f8209dc1e78993230d3f960d491249fc32d047098b4a9fb7442c59e4f8d86ea38ce7c6873908590f561ea83cd1fae13147ec841d0afa187c2ef8fdb1c663ee453b4fdb99d22d2a7eccb411f7229d27ebc3cd1f693f3e39d916a9f6b3ed45404f1d9c1a499a774c30104ee0ba21eacfcf05ea0f3426283d516b22d1c5a8841d1a823ba21eac2f507aa2d2c59f841d1e463ba21eac4791e3a11e42f483d516813f4625c84bf19113f3e17a83cd16b62d245b38b530972107423c8ee98af60dd421687390d2a1a8c35587d307e60f3c0d3807f03d6091215dcee905763f3617083d89f973ce49334ee982820bd493383d9081a00c41b283570d0a1d0415d85271b2f087c70642bb85760f345b2861d098e177c5a28b57083a16041ba86610f52198c39b91730d4610c41cb814307e5352e0f58fca953315fc54c4cab9b2e1e0c65546ef81ca252215dc2bb098e050403e926707b2103401881391a960bcc342916b05c21bba6a5c141098e177c9338f3907b200c41e682f50e8207ac77487830ab2153c5af42bb8576352a7e5c11d1f9309dc8a342bb85e6187c2638141229e499c1ec840d006600c41b2868503fe04e42be82e1109e451c0eb82770b9615347a082ba9a97352c2bd84c71e811d0609c87409f8f3d345a18e2d1699352e2ef83d91a960b847e34d4b82820f64018857d0272131c17a83d906ae0d94933861f0bbe0f3433092931f92153c293855b1f960c941768d4b03d611f43c18b189f970bd413d87cb1c193f262ef8fc796822d6c20e912b09ba2cd23a0c74105d93dde22c8e6e9ee713f42ee84c90c123ddc33086df1ee53de67bc8a7e9f8b07ac1e74f33898e35147994fbf84f6213c18b8601057e1d9c15a4fb9898a187c7b74dd38c76374a7dac61f16b613147b74fb386ea154c2aa8a7f14de11f4788459f8b3e15c27d7c4fb0bd64492793d1111e4d37be27f858f1bdd3eb63bb8f4c9f5709ec30382b89f531b4c3e14fa588ce11f460e47b18bbe1ec27cfcb670b1e2d7a7cdc20f079d3e669058a809f2b163c5a64f9189f211842284f8f8bfa158a7aac5f90bba4a923eac2e11ea914661f987d50a313e3634a880a9f1317ac3064f7994f202a453d4f778c3e15f45948dbd1eb13dd62c685a49ee71fec2aa8b0e9ee326d47b7c3750afa177c33386611abe1ac436f83f3041e1f4a482c36312093db62bf8f598cc61aac7a64f559e72331a170c033003e0b8279cc0a51e713d3627f858f0ae11bbe180857d0bbe1bbc1ba8f488ddf2d6c5ac8a790dde154c5aa4f4989fa187c6804f4781060fca7a2c4fd0afa187c2ef86610dbe3d0e1ba814e9e830dd427e861f0bbe3402774cd5f1dd2154c5ac4f3d85e609ec18b82ea958716042c28ac29e7309d47064f338bbe3cca79bc5851ab53cce53e8b570b0a0dd40418f318cce1ac41f942e186ca0d5c1704f298a4e156c1c0488f80be223a793d18915bd3c9630f85df16a22d4c2f4857d08a23c8e2338b329e3b13f4789c3751e23053c8918744914b163c4524f0b9c1a331a71fc5e91c7d3c1e20a87ee9db3172c37f40a986ea02a26cfcd9f1db2177c7748d9716ba0dd42c080a89e0b0c74776c6050a5d3ba65ab8b550f0715f43c14ee786ea2372702c9b506ea381276fc62704f62daa76ec4d70fb13b6e1b18cc69db32d646cb8b629daf287c5128a210b1e32fa3a0c1390e813b568b883969da315ec33244b1823a12c2767cb23164e2bf456a8b25165a2cac59784d50af60c1c3894e8f860e3a3a765c61f09fa15ec764d1390a25) (q (ReplayFast.packedGroup 6 0x132426089f2938f130426489c693eb130426489f497e7130426489b297d713244da4a558096111a3dec4d50e961ef43aa8773a30e04743b941a38b0e0b82054c0a903462caa452c58f1e9a46ec65f41a3a4ce068c712855301520f342be8b23165e2ca459084dd025d07162f0862704f618042ec41a3834619740e241e983d207fa342cb23165e29c45928b290afe229232ec58724ce0f64206868505c107160d181c501520f3432e48a589aa04ba32ec61f16462cb45978b270afa17a47b989ad02ea2c9432e8b208fab1624342466f8cde18323bdc27b05e11c262bd8c9510151976236865c865f108462541a381522cb419781a30e122954593470981523c1456a883d16522c8c2bd861f09763d520d1c32f0152068c59385870ef60702258c57b1b6a3d320d1c4fd01522cbc1978b2d1b7a2c8c1e683d906c612ec4528b290962068c26e8b2089633b7c31b855509f22c3c23083711e210cbe0548b2d16460f34592832f107a2ca47c487990e92442c590432f81522c8c5928b2f09aa0cbc1e6857d0a9e04bc594432f81522c945918b2f09aa2cb42f484b71b7a187c1e68b270af619d46af8ecf0cce0c040f5827b0d7a12c417841a3965e2bf456a8325060e0b0c856412f9e9a46ec32640a9879a04bc41e81c5034602a42f1858703820bd4395926707b210341a98e251c1a00c41b283570ace172c2f3825d0ab6149c180821f0f961f5408e832f17d502a609784d1015115de2c18664815304bc41e81c50346499c1a985cb0b76179c2068567060215dc5618b5716c602a45ae4577a4ce0f6401883cd0b121cac70684b50e1215dc3ea470984ba0cbc6068c0117e61832197c32b0e0e1c243a492930c1a329463e910b192d068e09781c5034613441978a558bc6161c0e082f50e56499c1ec84cd06a63834018836506ae172c09c87cb0a4d264e1b98e328fcf0dcc41d860f8fce1da2197c1a3025e499c1ec80330062183c0ff832e8fab18fc2668139228d1e1e20d8c68865f15f430f83530b963c1441e85df079a1314197863b0c7a13e48a38461023a177c33386650d7a1e641cb8f27168d0cbe206856706020d4c2f385cb0c4e383412e832f05ee1334707432f8272451c31686650c7e1b4c3cc84f908c20cbc3058b0a8c1f04bc933883d07b20d4c2dd85cb034600c41e685890e5612d4266813905de15de0f58d9e8383161c3ea41a38382068a268ce2524cd070609781c1038b0c6498485668383161c2f1812f24ce0f643ea83531c1a0d941ab82f50e56172c29384d102a21f2a0d1c12f107a499c20683531c4a159c2e585bb0bce0c641ec801f0066499c262861f0bbe0f342be81a303fe3de433386bd1e7218f48a3811d072e3ee45a041a38afa0f342c482f50e5613440dc81a309fa07043bc83cf03d609140ab914683831b7c1ba851083472d2c5ac8b41166a11e432e412fa29e04bc2c383d906ae068c0e28dd30aa607045b28b4516ae2d7459c8b1b06ea13741ca90e6838304bc0d181c507b2154c2c4803303fe0f3426285790b12161c31d84f908c2070431e8786838b04bc0d185890b0e0f342bb85df1a8a2d945b184c50bd23ccc0e24577879a04bc2bc863d0b120f6401981ff0c76068c27c84610b0e295431a83630aee3ee427e8fb3132515de5ac8b410bd215dc5aa8edf15ba1bd45828175108e183c4a04a5589f211841e681c196b62a045a484c506ea107421687390d2a1a8c35587d31f360fca0d1c12f0b0e0f340d1855314aa13140e04a55825e499c20681a30aa6161c1e684c5195527e659f8b431e0e2c4a4c9ca750aee29ea3c3c5df1eda15dc53d8fb916a9068e0978587079a068c2628b5706ea38820d1c3cd025e18f42c4858703463f5a15dc1d70a99068e30f84c503460aec7b78a7e8577187c2628f6f14ee264c53a41a39fc22d62097c787025e0aec0d18fcb02ea26e20d1c7870346178409782bb0e5613344dc4787834615640978c2703460f34338c5530383157c0e04391882a43ba0e0cb57169e2d747838b1a8347070470281a2838b26e45ab8a7d099a160c7c841a3857604bc0e08b65168a2d8c2f4841d097226e45ab84cd09f2118430587990e6a068a0e0c12f03823f340e241e98a0e37aa0e2cc27079a07a41c88671159232b46528583038919c620e861d0bbe384c64f8abf0b0631ba1c8c61d184e177c55e8c8d192e32142c18e3e83d32b0c6138c99195e32d46538621083a11e44f341c58bbe384c71d41c1825e309c15d83cd040e1e1c93383d91c1a0d941ab854f04ba156c2938391034e08c410f8671192e321452a8c91185207a41b784150382071483587211d991e1e09783cd13f232346578cad1c26327a338c41d0f0e32946188e470ce21e6a3c3c41d1c5a384c6d8874b0f0e30fa1c8cc27193232d46588c41083a391c1c84c27897212fc64249f9879a27e45a28b631c262d3a4fcc4c5193232d46538621083a11e44fbc58113cf0dd43d844e188ee0dcc216412f825e178415d807d079a309c7e68ce91f960bcc41f8175096a0f642be80330062154c0ff813922d6451c19b85cb0a2a11844f38f8d083a13824f3c9f913ce15dc4fb4ce9879a499c262840d0aa632ae2af8f128aef107430f85df09fe163c2f88f4d0aee1de43dd86f71dd2193a613c12f0bc20aec2ef83cd05ea1cac25a926707b2) (ReplayFast.packedGroup 6 0xdbc2f787510d31196690086588d0b16142be8aaa844f3c143da8c550d0a3e6c6de84c51f663ba413d86270cce199435d86bd0f32089c7b98b46844f3ecc17b841d1f4a21cc217811d06d203847a2822719d2149c00e863b0ec93dce2628b1306de46243d88f7316853ece2be858514f93e96671839707a22d927cdc4c5162a2cfc55f836f10e51a163da8b2316560f442a786848ecb1d940b14f91883a447a7bcc01d00660e027b9c41915d5313e26084bb189d3dc62d587b095d7178c2818aea996715f46594ce3883a338a55fc57d0b0a2afa7b6c4d515293d5623c8fa498af188430f8c509837315c2418c1a9e8b17542838ce897d33d145f4432b84c20caa7a6cb1d16a211dc5964f4589062f7279cc41b0f611f8602f87e0804301e40108e849c3b12e470e4d499c720ba262acc551a92391c4bf83511895315662a8fa51e7131566238c5508e2304a7a0c079005633a279ccc3308ca31c2799d2030565369e6d38b649e4f11b45884f25968e11b45984f138bfa383a788c40d1f1d3b6659c894515c23b6421091649e0f3adc5a88b3b08de251a774c6210c3e2d1276fc5ef0bda2b5a76ccb4509a62ce276ac49d08813b3e767893708de2c42767c48508d624ea766cec71692134c59e4ec789ae13545984eb79d6a24fc23a8b329d6b121c236893a9d470bdc7164e8b8bb6353a742c2eb05da01ec71c4e7d80f201ec1764e47890e11b4241896e9c7f02840c04dd385ee2ff409b8dd29c7738ec23a8489183938ee4b984711305374e17b92031ba538e614082830069384e176807b1c2538ce76c8e0e9c5b058c05d81809c4b188430f8c969c43134c8954e13863245aa6e9c27b063a18146e982bc9c1f0c642974e0d8f5245cc88f467587a219d2565c57d0b0a2b2a6dfc6211d45367e23684831845365e2698e852215361624283ee93fb13fc2c789fd197d335e2be858515911ed626782f70bc6189c3da4cb38b0a2af2652c3d1025d323608e82ea89431e6c6dc8797223212843264675896e187c3d491730cc61aac26a87550d7204742d985ab0aea19d40f58c8c9907108475a4c638c0209ec376c2f70dd92ff613d831d05d527e613d831d05d121ce3108fea8ddb0bac17481370ece21ca338c4d7231512c63a586e122c90d8e370874a85c301f405485e51b0a0b84265839124ce0f640198031003e0d8c1ab8bfd03fe329422382f7029612c2170c2ef079a2d145a784b705c21bb43388b628ddb0bbc1708b570b022d3c5a285db079a1bb2170c2e105de0f640d18ac3169e0f345ab85dd168a1bb625b86210dd91d062c0866685c30f6493380a905c21d021b2cdbf21dd0b861ab858906ca149c1a98e0d0b96087c1704741a4ce10343ea83d906ae16241b285270062365c17a85890bca189c26f87408ddb1ea48b9910b16710e462c4872a85df02a4177839107ab132c24784f887230bbc93383d906ae154c37684b5081a157c2ac8e25079a318c2bd83d513f20e446cf4c639daa0f52376c0a905de499c1ec836306ae110424885590bca335c2bc85531c4a0f346598e0f1b3e1bb44fc839189aa04bc58c837107211bb626084bb1906318c3768c249c1f2e5c1ea4db189aa3a2a6cfcb15169a1bb45994cd7907e1cac79c4cb396b62d2c5aa8cb3166932de18386189967135c09742ef81521794313807d1b0a0bbc265926707b200cc018801f06c60d5c6528bfd088e0bdc0a586410b1207fc258cce922d61cec2e5835285df12c405483cd24ce0f64659883d06a6172c5a38b5116be2cec2be84ff09a61084885874d0d5615d40f582e11b9644aa170c0310bca161c17082ef0e56133c09c4cb389620f345a38b5116ce15f426a812f16be153c6e5809d167532be25d84c1190d32ae26a8990993317d46d8450b8c0e142c2ec47bd817a1692389c4dd09aa31c2258c0a90c4e499c1ec840d00660d8c1ab84b106a6159c2e585e706321c4c2658c01088e052c17b8ce90b12383a389c3d906ae0d8c00f80310066361430f87130af61ef42678eb708c2324464ac4c1190b12ec59f47bd8af6176c30f83cd17e604e464c8c9519d11c4e2f28627079a1c4c26782f70c82161c5a58caf19ae2d02389cbf30cbb176c30f857d254912c61ec836506c6007c018803324ce10346c2914f01520f3465582f30cba1f54652857d03fe213c38984cf1d6e11843de8c850962384c2ed8db51d8d32165a48b53196e1e643a48fda8f7b2d2c5a08b5b15ba250426a8cb3025e4a4c3de8b548e27499c1ec8033081a1f540ff884f0cba15f417983650062453c03e83cd17e604e48b58d9f0602388464288a5169a2d0c26a87129c432d6c4528b5499570f641ab83630066499c05485e50c4e01f46558e049c27155424e4e059a32499a6f5c0a502fd374e3b382e89b6b2d3425b8b429b630c1c33a4d9f99d2172c15d4ce983fe451a657cb41096e2d2a652c4cb02ea2ff23dec2bb0b961ef25d0c5db178a2e825cbc4c119492e3e5cb84b7171d32ae2658c01088e052c17b86410b1207fc7e74ca5897632225fcc4c109762fe264fc5eb0bda31ea64cce7d05dd325631f844108c232462ed8450991b0c0417646ed8be613f42c78f4d072a1de43768534990b2a042ed8ecb03522892637d1230c1530a60268382984f38e47a64c0d8352286a54cc57b15313006052817893e7))) (q (ReplayFast.packedGroup 6 0x31d2642c5db1a8531d65fb8117044e2ffe53c8eb509822ffa5fbc227022e2fda606c0c51b252e1e3e98a188deb11b437a4b09978a21323d5c61f09763832284c5090f551e5621086671d361af41808c8d095d045e08b8eb70f29045e08b8b4f0f2a045c53b8b330bda2e1a3cac11716111d0e027879488bf17cc08189910e86117a5fec4210c161dce3cc87970e9244643b984ae8fa715ec0d487d28f0713f42bd8fe4822f1e0c08b8f068f071e0c25b8621181a177417b8c7514fa160c33386bd096e18845e28ae11672186c6a9811d17fa2d923dbc5e90f6d31d63c18c0d18ea374c2bd85dd190a15ec25b85dd1b7e2cf2642c4b71ab531d63c18c0d0bba31d47108ad698eb15ec25b86210bba2f12607c7fb16251e0e6078643181a177408b8a751e4a13042c18782981f303c7828b48981f303408b8a751e4a13045d14c0d981a045c2ee8b631c422cea606c117168d30262bd87d287c311b41f0436388420d8a602c1a914912b262c1857b15911c0625f84d519c64a6c3804bff8bb6187c2bf8bc515b92fde08b8b589747160c2ee8ee9178a2b6239fc73f0c212e7e05c824f23592e1e2bd8c0d0fa52c2608b8b50955717ec32f4a4b978a2b82344cee908f212fc344498d94fe2d1c1a78b62929f106c7c647ef8b0615ec55547d38c161cfe89188548d13177422843638bf6040c26983628b67392c3e9436386c612ba144c5fb1fc1045e1448117044e2d2a144c11705122d3a2d6c30105dd0d3e30f8b868513045c1448f1316a62cfc59985dd0842137489542ef8be6108426e85ad22f10a2608b82f705120d3c13d8c6306023214177857b0bba2cfc74d8b3285df15ec30f85dd191231cc5cb84210f520f448b982ee869f045c2ee857b05122c0c5a98b3f15b62ccc64283071d350bbe2598fad1abd0a26144811d022e32142bd861f0bba1ea42d98b3e8513384c27e861f0bba045c17b828905de09dc7e282ed06022cfc56d8b33127e10842fd8103069d0bbe2f08e1305ee17f466d84cf1d4610d416042898bc2384c2fe84fd0af6187c2ee811705ee3fbc13b82ef096a2cfc56d8b33164a107414442ef8c4e178417b86410b3a3e3a08bc1171f7e1fbc11382ef16b636c43448b408e6f3f5c67442ef8bba045c7df87ef0bc2089c17b894f0c3a3b3417784cf107e15e426086650e7e26342ee861d098219943dd8a4b0c9a154c5a142ef8c3a17747df82f709822b0c33286610e7e1cdc1778ed91497177433a498d9db22d124a7c5dd0fde2cf45b28b491d9a0272356c6ad0ed11ae636f875a8d132cd45ab8add128210848b2873f0e920f4435c42ef96622c8c2318ee6825f26342b94117844e045c2608ac30fde35140978b4116b636c43448b5707a20bbc71e468985ee199433a87bb18ea26445cf8618825f301c6048bfb07a236c409785531809045e11387ef0d1212dc2ee8ac31a8a0bdc525894f09aa19d433287bb13222ce425b85dd0f5245cc33287bb05ee18648858301022e318c27d85531745253e25b85dd1a8a1ea48b98b6507a23f6a08bc4b70f5245cc33287bb0be6186430d894f022d292e2ee8bf70bba0bdc33a8b08929f0c0408e827705d51a2611387ef1a8a2c045a484c10bba2b0c3328707149632644a7868918c52e1e1e88f6e929f253c8068b869497135c0f6862d14952fde5fb8bff1c42303a7bdc1151ef52e7e1808c63173d247e48f84f0a01b11bc3ec41ed89aa07b2805c5f30bea2b5a804c58f1535401e27e857299b7189c66d8ce8a00b1b143b54fc5850207fa67dc66309fa33ea6cbc1c70a6d0d8e1b1845e9b0b22342b847ef9e26089c3f78b570fde157c11384c1162e2d0420a83d1166a11ac6cb47ef8982157c1138ac30fde2c6c5a285dd0c4210546c289448fdf157c1138ac30fde3f1458047ef95861fbc7e2c61f0bba1994383868911a11fbe57d841507a21fbc2a98b069c3b17741e886210f52357c7d685b28d330f441ba86991c3a1ce408e86ab1f8a451a4c9c4771325400e5a08b3120030dd479c4e21884238827f9cb5710e70dd44394ac38afa2b0a258c42109613fbe3138ce9228e00bc7f744b189a612c430d4fef806610a40d04ecb8bba3b2a2d9d1730d2616ca7ebc01d005e3f5a3d7c7af0e993f8620d865e9f533f84608846f12d9389e7138c1d08d225ca6a5c61f1a950f862f683e0844f15641134d598b1a3562613c5db1ab518b67d4862c894312846134feba2e612ba7f0c46b090a25da3afc4770ebe456a277c47709dd3f6600e802f01f13f5e07c87649fa30c044684fcf8eca01240b14fcd8842134c8b24fcb882a36122d9c3d1223e16cc7e4c5711f8f16347c747b186de1ec27dcc29d05d13ed6017803308513d1610783f29c270c746314ce58632384a627c61d0c3e32d23dac4c11b711e0e6ad8b48844f156c113475189fe1e0c32d81eb1f911aee2628c4e844f3ecc3da8c55044e1d4426086bb163a2cb45a38b63083a0f447a246bb8f6a089c3a88fb318aa3ba46de8fb50d762b642608bc48d7713047d98ee91b7a1aec5e28ad28d7710741b78f450d320f4435d8ce515c113be20e836f082a3d1434c83d10e6a369c2774fb58f6a089c3a884c11f6631547748dbd1f4b4a8c8888ad48ea3315458a8adb16a22c943a88b3e9f3710741e88f7388ee3d161b78415085a0fc435187388ea3) (q (ReplayFast.packedGroup 6 0x11f423c8be092ef310c6308477195125a623e847918692576181895c92c3360c7d4494f9aa24072478c28506b1230602680f890e7180442a40d3899a1c8a068c0d101a6176242ac27f05691d2e26a8c53185610543a5483994b6071c65147ef80a60c8c15947c185963cca3cac5eb18f51dce306879b193d1d46182871089e7176c23384f28e970dbc23b90ec8e6f0c1c3804729899a1902393cdc31b1d1bd6043824284db0bf4043826d048511fe39386f508fe11944b1472797ce2f7423989608ceb19d45f646ed8dda119c376848112c50a0614084670902260237ac95f08d22f7a376cbe708ea2582140c97908ea3112097c281025e11fc2348c208ceb2fd42348968895f2c6c2388b38894b2c7c2388b3c88bf11f4244897688a3114423e8467154111465538471153d0dde60f8c1708e23122141c41d09722312140cc4b12fe11cc60c412f92ea11944c4409d85de117c140812f022e13342eb84af088603c40dd809d0c1209ec16285dd1ffa19d45618451022e13342eb84410c1209ec22182c51bee03c4141828106ee052c71c913b198e3f0c4348b09094a432233ac07b00ee20e4830820f1d8512be22f827b013a04bc08b848d1586114222fc12f1586027425786751dd2177408b82f7091a1bb422f8de70f321d8c35a46ed963e2c4c3a58b10895f045c26684af09f2045c24684508d6b13f43fd44519dbe3ba42ee84510adf3ba42b78b4488a33b7c30587990ec6177427e84510976303a32fc4bb1691027604e867488bf35145a28b390e962d9204ec45f04f60bdc09781170cbe123c56485dd0d6a2cec5a38b6709ba2cec04e8b4688bf04bc08b848f0cbe2c2c59d8ae3128e2d1c5b384dd0842117a35acc4f192e32d43a58c7c8cbf197c33ac117099a13e232fc65f022e172c097848f091a230444385688cbf04bc08b848f091a230417b8f410e520bdc7a0812f022e123424788c10cbe1234266856902e61724301865305c210448cc84468cbf045c246848f11820bdc7a081170ad2052c0b986030ca633a4170841100660eaa32dc4fd0ae10a2626e828885df05d408b412f8cbe0bbc13d812f168a188432d8b2a8cbf19d4177827b04ee04bc30f84fd0bba13141ba86b514ea29a420e85ef0cbd1ad61a78ba28d33040c7c3467585de09ec0978b23097615ec30f85dd1f490bbe1778b2b098a2b0c7f98b4485df0bdc33a82ef0d3229d2177c67505ee1a6409782ef169217a45c3467585de04bc591857b0bba2cbc25d8d5a8adf12ec22842ef825e12bc177856f168a188432dc4b914fa17742c18a4a8adf12bc17b869914ea2b642f7878314310bbe17784af8c0a0c7437642ef964612ec09787ef18ae17745e286612526462441e8b80851310848b1412f825e0a243a8898d16590a2608b8175022e0bdc26686270e46157c1bf82891a8a15e41778b39095e2caa177c55f06fe0a246a2827b04ee177427e82ef0ade131420e865b20160dd432f465b8bba2cf4572837515550bbe08b82f7099a189c391855f06fe0a242bc827b0ade12ec33a428984f609dc2ee81171f8a3ba4268828916722cac5708375098a106c2fd865f09f6154c5ae42898abe0bdc26686270e4615e413d827709fa0bbc26286b5098a17745988ad906ea0a22177c4fd0bba2c8456a8a7116462c3c2fd83d1097610841b8865b20d21d8439382ee8ceb17745908afd15aa2cbc8058e8e85df3d14635412f8cea2b0c1778c4f05ee04bc3a886f5065e313c34c8794825f313c2ee82f7189631843a8812f18a50bbe08b81751586177417b8d4505de1cdc3b984b910e51dce62f8c490e9712ec09747379a8a319c62884af86ea131479c42ef85ee2b0c2b782ef0d322c82177c7371a8a04742ee82f70e961dcc2578c63060212ec17744af89ba10842ee8afd097612bc35e87c11322352c542474b88421cdc08e82f70d321d2a2b7cd4515862c8c262856e8e972ab4602911f0e961b7c42a4737822e0bdc2668736918b3fac3d44773897204ba10ed005043919d638b86748ea312ec2628c528e2f12ec2628b2286170dc41854675958619d42fe8717065e17f471286030bce177417b87950d32316c1e887ab0f5204743a847178bfa389437a8c528ceb19d438b832f0c422b0c3b9879593ce31723b9c6750e2e0bdc34c8b2c8e2f1c5c3b9841d1c9d1dce3108ac313ce2caa38bcac305ee387237ad00118d119d6561867511e223144a788d48ceb0bdc08b8f410ad115be8018b228ad31c5c2b1432f883a0cba113c4cf088504be26e8794822f045c1138b4b044e045c5ab84c1044e1bd433a857d04f6172c13b8bf7022e383c3b985db1682261459a85e91b62182c210861f0f321e5c3a4877725924464885856f0ad204ba33ac4c10ce91dce2368772930b187c563857f17411bd65fb8117044e2ffc63a8bf7022e089c17b86f50cea18ac25b8c8f18ca17a4236860b0f321e5c3bb911913fa186464583010c0e1bb233acc7517ee045c11382f70cea15fc5638ab1157207b42f4846d17f919d663a8bf70bb6187c08b822705ee3214632867518ed1dce24389848deb31d45fb8117044e1dcc5c784b717f6323c37a8c648ee731d45fb861f022e089c17b8b890afe2a1c5638ab11572135c23684210ee644425c4c5db0cca32143dd8c6518ee2fc46558b8897ff09ec5ff4c759e0a) (ReplayFast.packedGroup 6 0xeec01f806692f3238c08b45778bba15da4b4c4bb0cc1252e026915901e9240624d8df4916b0e5486048a5809a0e023e6c6d70c191d7e2cc80aa8e973c8408a8f868e43021c703466f897e1d7a010c2f700f201ec39d80208c630c1457444a188ea122445a4401a3d219e21bbc30512950bae2608c848153128417e80a9099e2632076c4cf171e00d2054c54f09420bf42c385e301da100416584a105fa081c5f185870282133405482eb03621d2c10f919d1c0a097424f85a10e4225e44b48f4d176217a433742eb85fa161c3e640a9899a127c20084b50596128417e8be30b0e02a431882eb0486290c45283771e9a2e8a452c49f12d22eda1bbc49f059636f445283770afa36e2452d0c91d860f9c85b42eb89420bac0548401099a127c165820717c6050410f919d0b423154390d061219240bc76190d504a206242b6872085d718c425084cd093e100416582fd17c6161c12285271486175445282eb1e9a3112175c901060205441754901899a2e82318c4a108022f8c2c385e30a4a0bf412386310d65229624f896912011f362b787958a0e2c22382c035026e3a1232fc7cd0f2915be10282448943153c2f1858708021c1425088e319ae22945b344a18ade12942f18587080215bc38288e30942197c5184a3387a2286210cc1ef0431197e3cd87a30da6197a518ca31145f1e6c257c3050dad128651985850bb62c1c58084a1095d197e5f0865e8e0b15bc3828b671b3e2d4a382c11708022f745c3856e8cbf1f0c517456f8a9e178c2c3870511c615bc56587b516ce176c32f8d4e8adf100438285e30b0e238c2b78cd7114b2c2c57c8305168e2d7c5b183d1114915be20087050bc6161c471856f0e8a1e8c369879722322a5c55e85db0b0a356c25d8aee952f176c2c28d5b09762c022b7c5e90bb628cc2b78a318bb62a4c5468a31152128ce2ed8a9b152a2a74518c57d094115be18287031f663e642b748e38c4e0bdc3944823942a0dbc50947058e0a2d9c08b8acb0f6a176c5cb8d4e8f6b188c30f8bd88e0b153c08b84010f6a2c2c57c830517ea1c1488c8b5f16c63e7c65f47b5822e100441187b50bb62fe479b482391c62a5c4114a2f8bb628cc5188a2f0afe12823dac7450f461b4c3cb91190f6a2af61828be88f6b176c3da8abf179e2f042508bcc91c7176c41188e3060a1c0c55e84d50976300a5eecb0b16a22be41828bdd0e0a446430c8b3a8f6b176c2c287b4978b01e403d91469613161c60b43f189de16920c5c415097e3dcc1f885b103151fe682a87f91fbd2a9e85190b90c9642ea547c07d186929f653e90591d72083c7f84a7d94fa08241098eac94fb3a741058fe691c72a9c5474685814209d2277c0a504e910060ba84010bc6161c17d84cf01d9068e0d18cc688030bec2c385e301da13bc17d8be30b0e1004342826f03621d2e10282428d0b13bc25a86850a4a161c6de8bc51a8a36f424f88e314fa335c5a8874b0fb129f62d2858d1836307a342c40109de05440ae84b502820d0419c8d450d0a0ca45f6468594fa3d347aa868516112fb616a8cb9093e2fdc1438fc320c23c845f690aa97ef46840878fc3205e418479090ab1f0e04546ab440189de054425a82fb17c6161c79e8c0d022e081c1378f1d06860c048d08c55093e10045d1cb5117ee2e8a200c49f08022ede817907f03ca2892200c7031f8640bc761907f2192373c05781e500e205a412c840123591a162ed81a704ba0ddc34281ef22412c265848bb6988b3b0c86783ed216d0b5601782d4988731a41e88c7c89df0bec2c385e309de03b261ac3570069307e55f8db89837128c26a8cb31b71238e6a28dbd11c52ec65848bb108fa2eda584c479161130161ec850506ae149a277cc5517c613bc2c382fb181e36f425a8d4511c72b2c6a788e289df161c5f182fb181e12d42778b51157e36f46ad44ef9b7a301466b8b2d168e13bc58e4c17803a00cc79441078186041a607c26f048d303679e82c6978b25a453e8bc51e992e8e5238ba314c530167d98d5a954f2a9c54684d50e4d300e55f8d5a95572aac53f41f58ada07d25ffd20305712ff62678ed497f7173c3204bad8e2631a426b8c8697431c446e78ba117592fde83f81e5205d2af655e858f15752fb61298bec97eb0c145ee4bed85a63032543ca8715992fa61958ed697cf02f45564a979eda2a5a5f1c58702c2178c0af80ec97c30c141964bdd94fe0cac5114bdb8bb62f161bb857f1b711e1e85590d30c964352197c32f0f0e314a5d6cf95169d238e58f8c9b18c232a44718cb49747295c4718a3e9743369c26a858f16852e3e07781371d452e262f48ce70e89296e51f841514b52da63038a4b0bb128b61828b68945313047e54a27945a289c514494f929e35447ea4b879c8e38ea584c48317592b8615c8ab181b21762556ca850b492aae57c81ef16c52a1e65a81ef17b519be182866e9047208c2514a4b84fa292a3f7c0550fdd208e5438823154f2a442c78a92950f402454e4a85814a166a53ec4511e99253e0f3894e949709fc01a4a2d860e0c3451649e780be207a4c6c5870bc603b24c2c4c1082a13d24c0c205047d24061658a2511ef40bc0f18ffc91c715f47cd46ed920223dc26988e28ceb1bb433a4977899e443c01a80ef088525a64bb8969183525e64bc8be317da11dc601497997d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x170407480df057609bc2f082cb0bc61fcc6b48c7b1bea37c405b80c10062006c01785e506da0e1402e40e981aa008c0148a5907ea09bc2f082cb1a8e37c405b80c10c6e16ec31c827101d2060215dc26f0bc20b2c6438df1016e030401180290c6e16ec31c8271022a346c06a86831a8e0fd468c80e982f205042b48163044636bc39d81f71bc101761fa85e30bc216842b0865500ba19dc5ee92c114620edc6c885491c3501762f085e30ac214a41fa869f0db2017407482bb081615246cc83dd1b210aee29485bf0b760aec1438105013205b40b585930f6e31941db8db281d314a47118da901d2152471a405da3da1a7c0f1805d039e34e46eb82871c2e28d46e246558a5234ec6928c8d1462152433b8d1123da078c69c436d807a0fd40608031003600bc2f185e5040e0ec41e380670cee19e434f91ed070e16842aa81d906da34ec6938d110a6232321b6c36d1b2a02246d2436d8cd200f42f281e3030a06b466f8e1b06ea0db4410865499bf022404f8e50990f17841658cfc98f7118431b84f918f50dae05b836a98f7321c2f085e518f6118c2368b2c98f7178466f8c7a99cf103c1894cdf88ce2d4266dca43233a091266bc37f1c3d2536019801f1a090046008839a86ef0ddc4a646ef8dde26f2516c30714591176210845c997f130458a47ab8afa1eaa279c5ed09e510be20d8467085d2f160f7807d00ee01ec03c80831d563a1c1e881251155202626484bb1011201626484c5100923ee2668ca28f13132c24687889147188431188a291d7232c08b48c989761304475453380ee01ec29948af898a12ec46444ad87a215f46c284ac8d37130c34d484b822a3c5a40bc27b1789203e45788fb1096205c407477b80f601e418e877a997300b400c8382996b01ec03c82f305d90a4e417829303de2072142c03300620a12659c5890e4532ae30f857d09921992651c6250c81327e1ba880a99330dd45964c97876e38ba646cd2f1a4e349405b80e8990f17842f28c871641322e05b80b51ba9322695e8268839f06140f181ce990f35045994c7d94362d2c0d48a7698f717945924c75824a2c4a637c4fb1a0131ae05b8a3098d3178459d4c67832a155a632c5e11639318e2bd8f488f9b17bc3e64c618bf2365a62fc087048d31762f282fd09bd315e0d48dac98a70ae4570920298a30c641a14793803a1e4a627c1a722491b8e1dd908c8523071c14842638bc60d6c2c5810a835702d41248187007a08240f382630dc606aa61ac0330056009400e82f71a912f065e081e71799307e26a8d8e983717b4269915e982f133409c4c0d8c7618fc121475d899e1d72601c5e90e1120ee41d847d18dd2fde186827905ad21f6210887c97eb01340794bed899e111a0f8c40703e12e3e2fc81c7171d2fa60d48b5897c72b740d48a68917f15b445f4895912a02aa5e0c03d17812f7601e806697b306841014bcf833604fa5e6d2bd04c52f060f38064976f00e4033492f810624ba55fc01b157d0b6613c82d8976301cc0388e86957f00c41c148f1806600c447848d587fa084c5cf48bb80e6092410491ae9113066c0eb48798bfe07721aec40b06ba0c4a437c00d002646c2408c5b9233a149a1e9c58907a51e9e26987a68fd3013c0dd47c9899622ea3dfccdf22f11d76887844089c7138c067471f8d4a1efa32cc5db099236e22dbc4fd0d2a1aac55f85128b6b176c2648d4e8aaf013c54744018bba33ea1ffc589107d0d2e12587e8852701ec03b823d10210a3e2a486c6842304c4200806683230ffc1a6839a81cf1cd438f40e390c6038c2db828710de01540298db70fae11bc0818f691f0e0b1c2ab8bc081c716dc2fd82870b6a0a3c43784610eba084426c84d30a5e0c043eb81030f9236dc248885f0bbe12fc20d8879063e2144149862304f21bac964895b0e6a237c46e80e701ca038c1a582d905ae04c40c8865890f30a3c0518e0f03011d763ae87d690d316248a2475d8b6e17ec2da828f020620a444191170f2e1ba4149c52f1c1e0c04428827905251bb6180852e8c3702d4034412383c6048a2dbc5b50146213440381808b6b222443186ed0be60844437888310d211b425b875c8a771304332428f851e20a229bc1ef0ae91156092861a851f218c43784551762235423685e70c161e7c3cb86a50dd214ec5e68605109a180c43c85e7052a0a3c2da83010ace163429b453b8bce180c43c8605109a11645db846d0c161e5c374879f0d4a14ec180831910a20a4613c82908a77159c2c6853a88ab2ec4302884d10c6015c02a8053179a11547b181030fad115643788d517622f34302884d10c611b42f3860b0f2e1ba45e785b708aa0a525e7c8630bce2354437846d17621814426860b0f2e1cf48b287d6979b18144268603178321e45dbc1c710252ec643788631112235423687450f421b0443788631112135c27884b710d12356437888310c608442fe84d711111bb643786ed09ae135446a4ba3899e45825d0c4bf08f21d725cbc05700aa40a422c90308ca3015402985d50b8e0ae2091c03d0ca2048a5c7c27906060a42584c57b0ec61ddc4778abf9536069c0f5823e859f0b3c2934abd8a96076238cc3f90e3108ce0b382328cb715ec32d4a9b8af6401a54bc6251b35202e2bd880a8f6b18743da489180ea22424acc2fb12b120660f188189463) (ReplayFast.packedGroup 6 0x7446c086af0755074673580b7019e39541fa8e6f02da025c2058e6900ea1b7433b81cf0062040c22683ab1cda0f0c5188e64839f033c72a8097018200c428183f5081639bc7348e6b02da01d405b926b089a39b40e783ab07862f2a0e7c5031cde033c72a83f502da39ac05b80c1012e102c734807524d611347369291237a14a41d18e610a92185c72d849d09361f740e881cf09ee109c72e81e51cb2111c3e28e5e8a0700c489f80cf0d9644f433e86a71cb6140c72f8e6b0d5e02d4518828f1cc91a9e365913d0cfa1a9c8de83b1012e20842818e5e80d31f2c034482183ca0e7c3e5c00503951b2e0678e550d961d4e0b68e6e8d97033c72a80c1020a1abe1e38bbe8a07008c0148696883f00bc66441f9998e39a209ac1351cad04fe734852906b904d60b48e6e819f033c73192731cc1033e06a8e5701ae03040178301027e033c90081f9081a04d473741f981aa395c01880d7019e480418080c1005e39bc66381359cd204d416981f8819f035472b816700e2025c17880cf080739bc1fd8e6a827f04fc178c0b71cd507e63478e5c827f39c40fc80d51cae01c404b8167027e396c1789291237a00c420185311cce0d741d58e69078a2f2c7354403860204fc72d80d701aa00bc3478e5d083e1f72178c40708061d4a0fcc1f90c0e49ba0fcc5291ce2035472b8167060204fc72d80d901ae025c00d802f19a233342ec85030d1e3974178818905a61abc36581f9040e15b473487cb0e7606dc72c81a91cde15943258bd28f9700c41fa8cc68d5f01c404b9249199e33c2347c2051a7a07fa09fc68f005e075a04bc097005e075c04b813f1ce2096c410413f812e00bc09f4097804600a40178e5b0496094472f8e5d012e29640ff40979cb6094472e802f040a0964738840d1cd2103c733834d1cde008c1288e5d0496397c12b8e63012e0304018801b00520b3471c82e705be395c09a86af0f9639640c2803d0cad0a7e0b7926f053e398a530c16d02d229824a8d2031ca91b0e019835d075639a41e28c2c8c371b0c731439f83ca186a15dc2bb02de398c4a88cd1199a1aca15dc3b7016e101c12a8073019e1b74323913d0cee1c7457582bb0a62396c8ce81dd1cb20a1c01e8069191a395422c801124090aee0398255080e2bac05b9291237a191c38e83b724820e7c72a8c8d1cb60aec9374aeb816e191c38e83b719a214a4920839f1caa480c937827f01b22e5c57587f31cb107d612a81f499bb01cc10491ac99af30b4734420d876608320d0c1a1040920864108e6299a715240ec4ccf881239ba1cfc459073d00360068e5d074214a45214ccb911201cc72e4cc9850e075a64bc0bf1cbd32368ce81dd172e3962643c64b1cdd0426004800b02112f0672a82ab1cc52ac606b8ab08ea739a41ae8e66827709241048bc10ea604ea632c45912992f76039825324852f3e14b83f907ee0ff47338e691ce215041ae4b9783c639841518e5a96df0d645b74abd8b4239c2530ce55172a395a4b5c2490496093c72e8e5b179e39c2345c16d02d21a2c72a44d989b2105a4aec297076e079c01e877e92a30cd4730494d821e3952480c4051cdd1ede1a08e608eff02dc03440b98172105a36cc4231cb602e436c872d0efe48fc20383b7082e1364294919c8d1f0a8c73044d9876e101c096839f0d1e136473746db84aa1b6a170c275043e0b843db8e5b1cb2174c2e48edb081a102c7388e670a9a39bc1a985310646398c32581e314c1208614e8e608f6f290c2a982cb1cc11cee03992d88de328d472b4423817209640f281f1876e07c2171c24b2362108c8d68183031239641038e5d03fa282c10182e319d11b0e0b78e6e80db0004005806c8d1f001c006824f01720fe4323867b0d1e105c36185910a5214c472d80b9049e467498181e71cb11b0e260834d068e332c667857d1e611a2e5578e568cd30f143ba465586a602aa2e0c37712ba25aa1bbc37712a1152e2a5820f041239e22a5ce7304163d42111c929133e039453840fb985a3cb2074c0cb1e760f9c73540cb87da0f747344085881e2af42a58033062501762f0826f05960214111807701d201742f2826f01f6321c6d792030196346a118c4991be9032e08a8df1016e032a083cc971c85032e6fd83fb020e19dc06541079bf605b406180730d3e1b74083808904a209545cb8de91bfe103c34b40fb82b203ea065c5e30bca2f7451883b106fe3792042c26f0e7608c4042827104de081c06586f0810b195405b82310b1218e4074803d0bc21794138826f040e0b2c39d80cb010a1a1c91f927100d2078c6c585a119b615246ff85290aaa37a41fe8c65073e11d4480423181d2178c2f085e5040e0ec42d085610a5208c472485c11b3a152471583b519ad17060f18d390d8619a466442318bc20ec42f2826f077e0b2c48040e981d209bc39d865501d208c410f894d04de17041f685e10d151cee2f082cb19b9195613786548d170b2c6f246558bc20b2c6f840fb808a03ea2e0c5e30bca0db6027838685770a1c669423184de037a074c26f0462037e2f08e7a80bb178413782cb00ba006c13880df015e368c66e40df804600a452c805d0bc61fcc6b4803d04e209bc103803100360fd42f185e501ee477c0c0814119ba13a40428df10d1619ec20b83b107760e146f2405d804600a413880ab0b86)) (q (ReplayFast.packedGroup 6 0x1403581030395015e0038e5b002607941c5806900ae1d4c72a868300f204d202bc0071cb6062403983f9076e004c12581e5016a003436e92430f2219dc93c806b0396040c4a8403785162542003ce6b0026026c73383f900ae14a42a18e71049e032400381e71cb2398436c898b0b26321c7314007816a066c01b8007007e00f40968e651cb21c6c29281930dce08040db40c987f20edc05a86770d02478433d84d880af004c8ce8e5903ce076408888428027397c0098e6b00ae396c04dc5490211015e7358e5f0026015c095809b07ee032204dce5f157a397c095801300ae026c064ce6900fa02aa04dce5f0196032472e82511cd602dc067812b019239740c48e611cbe004c02b80cb0136186c19a80ab0b4209d403e8e71040e39a42b686da8257032472e82511cc239ac05b8e5f0026032c1fa840b081e39bc7348e71019e0a7c0b68e54819f15b403988808193032473081e31cb2397c1a08844819339ac05b8e5f0026015c0658e61019e0d2406483f50816103c72c8e6f1cd239c40c280751a7209648de812b2361033e7308e6b016e397c00980570196397403982511bae46f406780ab07ea4a44737812b853e33ac72a40cf9cba01f44158e690a8239c42b6882e819339ac72f801300ae0d243e2840b19ad004e0098e671cd6074473480c91cba01ec5ea8e5b0b4239c4616825903e21f140f18e588193399c0658e6b03a239a44cb871b237a07d40648e5b0fba07e4143926f1ca903260fa81eb1cce032c73581d11cd2265c38a83990026015444a80cf17aa213c738807904aa15b41ef8e57019204ac45541f583a239a47338e6b076e004c0fa8e5b1086033c5ea8555117e39c20fac0cb132e1c5492481890b4239c46fc81f483f30fe405b8e61066a398c30d828b17ba49e43ee41d1802601f45ea8e5b1cd6399c2d08e7104b207c40f18e5903a209bc120916883a316847388e6b04b207c40f18e59108a0742009ce670196334466683f503f218ec31f8221048a16847388e6b043e396c2dc8cdb046a151c2aa854f04d239a473782bb1cba0b8400985d884d30edc05b8997247e1cbc20b83dd09d239941bf84cf02fd087e12c81f103c6396410f81d083e302dc0f8424584de088211ac88923420912110c7b709dd07e67338cd1199a088427785a303f108862d18cd1199a16847388e6b0c8208840e8c1d11cb907e62298e6083370edc3bf40cb819639aa093c1270efd032e2d08e710336396c2988e670a52032c3ef8e6907ba466473240cb878a3994294835d019639aa0cdce6b0a52290c72e85a11ce2066c73381d1857639ba0cdc1091cd504de1fc83b30f0101a67338e5b049602dc1fa800d084639c42068e691cde01d41a683b714c24a4436e9243237a19dc91f839b18ca0a1c03441119cde02dc1fa81930336396472e824919ba1a2c0b6816f178104263618cd281bb079412580b5001a49c493c806b10422efc143810e819f150c421409f86aa19a204bc00d2405004e14d8e60801b037473389011cde00bc04f8e5b1992027c72d800d019e39540b680dd1cce11640098e57012e0304178926b00e639741738d6e801b398c06e8e670182033c72a8109240a1aa438e921f013e396c0b68459012e0bc49358bdd0019042604f841f1cb5027e0678e5502120a2c04f8e628213037473381111ce214c40678e5502da116404b80c105e20424935409f813e397c08882871cc20cd41928f8f0591044604f8e5f019e39540b680dd1cce11640098e57012e0304178811124d60a1c1458e63067202fc18f813702f1044601881d0813f02d40678e5502da03747338459012e00c40f2809f0a6239c408881d180ea39a40e7c40d198d04460678e55012e05b473080dd1cce11640608d8124d62efc143828b1cc60cdc965409f822221bc1d0401381ba399c0678e55012e01c40b281d11cb6027c72f81cf016a14a47378459080a191c38e83a10026486a04fc02300520bc434b809f1ce2033c72a816500e20374733809707ea10343238e691cde39ac38e81f8839f027c73880cf1caa059403880dd1cce025c72f80b504d2191c38e81cf081a39a47378e6b03f30d3422c83b70735073e06e8e67019e395404f8e711cbe39bc22c8029004602ac05a8165012e01c413486470d1a00c4542864309ce12a40fc409f85e20374733840703a2396c29880cf1caa059403880972522191c8de871d039e08d472f81e5013e004c00283a10206482211ac0cf1caa074472d81cf1cc20a2c73180dd1cce101c0b2809700e24a4433983130a6208d20e7c0dd039e399a189c0dd1cce101c0e88e5b0a62033c72a816500e2025c060828705e24a443239219074e46f438e81d30026018c1ce41d1805e07440ec426981ba240473341d185e2150c20f80dd1cce39c40e7c407019e395403881650182025c7bb926a81bb033c72a8753019e39540e783a31cb639841458e63062607442948287012e00c400d80230052334466682691cbe0cd47358325063e02dc32186031c7214f42a085d91ce2037472b8071094d09a604b80b50626074429481e50e7639740678e55039e0a2c731828705c609a403883290de109a605a82e304d2002c6e386e4874715240e8431383a239ac1fe85411ce107460188313019e395404b80c100620fd42058e6f1cd239ac0b68075016e) (q (ReplayFast.packedGroup 6 0xa3c58d42b58b12450a152c5dd09f6160489c87fa853f13ec3fd429b8ce6164214bc29b16ca157c5b1829f0d2a1e7c3a28461052d0a7e2aa8b5d0ab62d5c27d8297091a3d0c595429b8abe2d8c14b8b390bda12345958461107a2d742ad8b5709f6182c3cc87631e850a5e2af8b6309f2132c266829b165626e45a28b65107a2d742f582968537157c27c8b45099a26e42658b2b16c617a414bce1912890a562f288a0851f018c510428d9f663242145c55f16362884031894480d70be403542858af6160c54e42838c0a2ffa13ac5dd0bbe3052134c26908e2117a134c26908ea1204608426992da119c4b7426592c2389c609897b08e6311a12cc43d22ad075e0eb854b1ced094605f8180848b0a141b04241838e040c14a4235833a0ae2115c4fb1e8508862f7821f8bb64a9210ec2f318a1085e311827925910806257874483f3121c3a241f5836a06e42c4929483e333547c941d780fe152c7a782131ed5074e03f820b0ff107461ba8b0e839b28dc0e6836f147507361ba8a368397084c1058fd2839326dc59480e51285064e05d808e83130c7c297418386060c345f2416b83360fe41eb40478096011c0b1413f814205fa09ec6610b5e144209dc361075504de26a891e826b1034689412d975a32a2095c479192104a610e8512822315ec20041099682286453a87f71685035679e884f062e035452182bc820b16bc89241018bda2cc2067c031003e03ca065cb2301ca26c204dc351013612042438c46815b18f41a1409b86a231c41a8847b1895025e7c281151e3d01e603c898f12fe118c4c440958e96046408d8ee480f301e4791897a80f311e46b6406d8b92175c15b406b84de0d0a034c2fb05e604f2032c58b0a4d015e8a382e9023a16b201fc30d04f2040c23a8b88806f07bc5fb401388ce0032007c49d0885003620d8375098a10b2005c2f70c4e179426f40098c42177c14140078baa171c15a400587f605bc36e400386ee1704183830d12a500060008007017e25ac72f4001800e2f3c0008e5b0006398414e877c8003000c7308337000239640c28007015a000c00980050cee47b40e5828700161b440048e5f027639740e680971caa00dc51a81c902ca395a005c0011cb2061400980050cee47b40e58e610006001c056809b0dba0cdc00540058002396401e8013012e001c05680a500ca2efc14b80cb0336003c73240018026001c051800d052e00fc33b80cb1cca00048de800500e601d472e8c671cd1001600380971caa02b46758e6e8003004c003809700020a5c01f86770196399402780050006398419b8bbf105a072a002c0cb1cca001c05180a1001a060c002803503360d54733403f8006025c72a80011cc20cdc0098007015a00346688ccd23da002c36e809b02ca072c0a28e57030639746608a0b03fa05441158640801701cc038800b1cba395c13281ca8003004c00380ad0012397c02b83291912004c00380ad00ca01a4000803e80af004c00180971caa00dc3a9803f8012397c00980971caa001c05680a50dba490c9048e010cee49e4002806b039a0ec41ca8529075a399a01bc0971caa001c056807300e2025472e8e5704ca1b22009c00703ca325a007c2d11ccd000e0038c970006003c0f381e500da39640c98e5a801f001c05680971caa398c0b5800f248649e436e8677014a015c73280131cb60a2c14683a7104200fc294805b033600da009c003012e3954731816b000e02b400786dd0cee015c73291a100263962007c0031cc6025c72a800701460034039807500163974734800f1cb206542ab8e6500da015c33b91ed00f2468472d40798516072a036c1e503ae396a02bc00701960a5a007c003012e395473181e7001e396c145881a801f332c001ce630006003c72d4013800e0294009400f801e01d473480731cba001c0528cd1199a290c730853f0c0e0a6c76d85d8801f025c72a816b000e02b436e92430cee48fc01f8009001e397c73280cb03ce3964694919d1cce14a409b403f852e001a007c0971caa05ac00380ad0dba19dc05280a3014200346688ccd0012397c730829b054a003c72c801392ba0a3c733400f83262dba004c0bf000d000e14380971caa398c0b58007015a0294009828d042e079472c8e5f1cd6002436e9243243219dc93c8003001e28c403381d31cca0edc29480378d8e399a004c0071cd6025c72a80ad00e6002472e81050f8a44f4732867d1461004e14380971caa398c0b58007015a02945df8297017e397c0f280131cca0b4473383b700f200040058129073d004e01f80cb07764c0c33b800b23da072a003c0691cd6100c02b8e670026001c72d824b03ca02d401b8e65007e0eec981806d00ea04fa01bc40300ae399c00980071cb6092c0f280b506aa00dc92180751cd2033c294806d01bb0ec427240cf80ae399c03a8e6908161b1a01bc0571cce033c89f80cf0806015c7338013000e396c0f280b5081639a403a83ab0a5200dc1718e62819f004c0038e5b03ca39ac93880cb1cca015c73383b107860372065c03f07761dfa01bc4030026001c72d824b03ca02d40068037074d03262a08cba81370a1c0068101129901a600692030ea6395202bce6b0716004c0038e5b0496079405a8069076e0fe402b8e5d00f602ac0298e550ea61f1c03cc6dd24864c0c3c8867724f2) (ReplayFast.packedGroup 6 0xfb475f43e79d82431c1f390b48f03463c0b1477d947628f42e08a388ee30da4224475f963a24dc23a8b108ebb12dc60d47539e4e2c5239fc73f05151d2e5578e2c8e63084c4ff427384e61cc239dc319196a05c4398c7190acd1cbe2b285cb0c8d1a6e2f6821e80973f4434d4017802e012a147c017051d142600b85088cab005c32a4721802e2da238ec0170e611c6e00b875c8e33005c3af44df802e137a076c01701d91c5600b8a8e8e0b005c4bb4569802e15a237dc01714951bc600b8e848d2f005c34b46ef802e2962188c017062105ce00b81728157005c0554035802e00d236dc017221d1b663b78c608daf171c2b146d187120272364c6c91f451b2e07289368d93185c7c146c7834e3b2a307c7bd011d0bae2c282ea89e7005c3028568865b0c0c196414f898a0dd427985a90b56183c0a746c385c621b210bc481042d086610c8dac84eb13fc13a45b98fee06a4130821984321daa0dbc1b7161d09d613c85f90dee1de47e441b78d1a09d458b8b1306ea160426285b9036e154c61d468d907a15822e0c3d10d1916e61ba845387a23f1c346421785c638da0dbcee918dd06ce60c8375186d047e22c8b10801b3d0c725800c81c717042dc40a3829605e202ac3390d65014e5589202802f005c409402785f20ada00bc0171b6d00962be8d228047106c10b4021a27a1c6200bc0e300a6018401182f904de162414a8017023e008402a81750ff9005e029855b05f2028c00b84cd23ea0dda011c55b0366132c2668d55002e009c1c38025036e008c07a87fd106a3bd477d83ed0001015602a86c303c6079c78041b38d8e1b2400b802301e600940d9805300c2156c2d188350d961ff467784531de51b2e02980610bca1c92364c01700461b1c07980250366156c41a86c30f921ff2363c17500a5047e02982f900c2005c012811f11fd1b0e02a8eef03ca3bc2344cf0103c63bc2335c4cb194515761c4922080bf11a446e405380be4adc2ae80528ca33dec78a405380a6194402f806103ca078c36180df0cd5014e029865100c201546d08fdd0d6635ea029c6890ca201842ae80531b821acc36181e503ce209a029c6890ca2014c449811b0232078c770455d804a36dc00b81b900be157416546c38d12194402a86c302323fc40f190228d87015402986af9ea2078c7ae46898fc2157c344439fa3da19dc1cf46ad8b163172344c2cb00bd194632888310abe279a328c98700bd1676310896889e7160434443df8b0231ba07cc581043d017e3eb805f10ae028c1ef882902f2220c3288053002e008c21580f9012a13dc03088630206347468d8ce110a20bdc320857909e50f7e42f83df1b6e215c029859d0ca20a5c431465180aa014c42688630566445c18086d68b3b123407143df80be220a0e2c43d1181017e02f885b0b3a014c02a83df0ca207143f79131092620a22cec8570abe167419286ad0aa61abc18388c28d5f017c02a88bd1212207a356c55f111d17fe2ff85148b3b038c2fe85e101463e3c2ce817911c60622354c4cb09f11a9e52188988a2f13ec28b4449899e112234cc4c701ca10ba025c5e501a210dc025468d90161a2e3dc865a85bf35bc3b382df048d197e766865f167d086636282188413082474b46738ac60c9a119c06f00ea3a4204dc2f505d101e604d807882cf059c11982d30df647a409941f199aa07c473f83ed1f4119a6039807520e5145e34a86a50a2e078c29c434b876e0d2a32fcb5309ba2cca32ccc6d1941191e18c82f305d11916512861b83522a0230cc4c9098a273a2e8c0730492490a2e0cb87186611bc4ba45bf80e601bc75441298b0609840d481288b732e1c4c48c21090a31c21e0cac9158a15fc65640e788ca456c07383c08b5f0bf44dd45ad8bba318a2c9ca2d176516463778b2e8aaf15f432c454b809e14943b84185830e061480d40cb819624f212bc94713760394596425384ae094c80a41a18b96170c2e885d70341151e18686188a7f2eb464d42e38b020b8a06ac27f01a9138625f84e08a7b180443c42198afe086228cc4bb10f9144617d8720813b143c04e431389960c4a1d3c5bf074d08361fc820c8a170aac18f422984524602281c17511d513be0578bb687a709bc1e94019805a006222fc60908bd110e2c4844289cf01bc5d8418b8bbe062a26fc2f70e09136613f8ae0869f12e41a744af897e264a1fec3fd173d129e2c0851888f718ec27c42898be60a22010cdc11a61006600c802088bf17a432f444385f2303a097c269025d108e1798ce4883f12e4671440b84fa142a1afc35506be111a203c0bb05410d862ed8b46856302ec704404b8096460a154c031021e0aa41588360880701241ab8382880302c46e443df8b921f921ebc16f0c96129a1d9cdd11ae90e9e2e385d50b9a04ea147c0f101de14220fccbe112ce07e2145c28f169e0a2c5b18b3908da17b430587a10d821e9c5a241f583ea091a1d1cc0b0c210e863569108873b162462e439b86060cd21ccc5fb072a13ec0e38538852317e4148438b8b2a0c6a1bbc58904de07d4607435d8c8a09b21a8c5ed17410d163fb83450f850d2623d87f0866b09e43c64313891e110a178c48f2406033406c87d085cf12f409288c485c713143c542e1898a1ec2168c5db1b710aee27d8c60856f178c46c429788ea1a62147c945052e)))) (q (q (ReplayFast.packedGroup 6 0x2e3c29c8a89072a2a2a42dc2710026178c2c388e30e7a153c12085ef0c161e644ad89fb1c06283a120c5ef0c161e5c374879912b6284449a8ae710b62c1c13c82408e7b178c030838884e317bc305879912b6004c2c385e304e225e439e88950b0e178c4bc85ef0c161e644ad86090ab6216c24e886c8e3b03c4077871c8fa7156c24e473d8c3e15f45fc8e8a8d6f156c009432d85fa068626781a084e318240098271096a187c2be8bc68513071c583427185fa06862ad882a8257079483b403f8b1209c40d0823e802717bc2ed860b0f3200fc450803f002617bc30587a30da6287409587c314f104ae2f7860b0f2e1cf459a858905fa21dc4a08b4105123f345ad8b4b11f616ec2b4403f802600fc095857b0c3e20c4745412b8bde182c3cc87631b5a15ec30f85e502fa132c09583910d6e3a2c25e832c866324740d48928865b17bc30587a30da60cc40f38a18825717bc305861f0af61e8c36987970dd21efc74584bd065a2bba01fc0130bde182c3cb86e90f32256c01f88990256226c04e87d29137182c3cf82fd0b1201841c4805d1eea0d8a095c5ef0c161e6444c857b0c3e182424c886d127e04ac49c489985c62c82436c60905920a5a01fc5ef0c161e6400987970dd2256c01f874b013a22643e9c895073629ac3e98a0e8e970bf434cc589117d00fe00985ef0c161e643d186d30f2e1ba44ad803f013a226444a839b14d61f0c507403f8af6187c74585ef0c16133c30482c905fa1f1c3a58699007e130449f46998f2e44645998b3d1d8e264201fc1031a3e0e72009cb050bde182c3cc801315fe1cd401f89a9126a1a6457e403f8bde182c3cc87631186179446c84cb072217bc3058aff0f2e1ba43cf86a510da2bec508893515ce0e6401f8335160e226c58648d98026271c2bd88c58c3e3a2a009c5ef0c161e643b1801311872c146d688bd942206a453640138bde22f4582858905fa182c3cc8735117e2bfc0098afc917f018414a48bd960a17bc30f857b17f2087a0b5c34702d522ae13c8ae6914332ac4da4297a4de0a5a436c609058a21b449a4899813a216a3e3c62507391efe4d789a9121e0e6c4d3475d8c4e1f1a0a7c479029d04162d381048dab11b43ae423380e208ca21dc15d087603da314c61f0da904f62ee813c897f18743df4137896e04da095c4bf0255062e1b7818a82d70edc0b541118c3e0442082c6290209074e12e81d2895b12ec25642638176098a257c57b095d1d2e8e6874a912b24a4701893289032254233848112ad22564aa84751769224e2c48294911f17641ac84371149220e4648e8a910313244e6440180de100243ec7b51d1521e625e822090df132425d89ea906b132441a486d891a0a5c08791cd084e1f42173c42109ba0b9a42bc4c510ad21a626484c513c1218e2f285890c4e238c3e346599b62196242fc5ef0bd62e7242dc28b15fe2bb45398e0315ad20b62f5882c90af13244ef48518b1e0a2a426cb9908f22e02422c5870bc64582421c4c1098a2df2204c2c706850f5e20483d6850b0a1454c8c06906b13044f84831898a13244d6482f928211d459a47cb84f21f2a416c5ed0bde2e2a3f2c7e5047d20ae54b80a8905302ec12148278b0a15f4551482189762c4a40fca271449193e2f4864e8b6316c4216481b8c46187c549481385fa0ada3fec5ed0bd62cda11ac5c70baa17342e985e3242a08d23f8c57d05151fbe26084c913dd1f9612f82428da3189c36847e1860a3a6a3eec57d07a23d622a3c6230a8d01b6036819c8cb31964640437785f20dda3ebc471091224823deccab0b3a27723a9cac30cc916de2db893908ea2c822dbc467090224ea1a8c4d706a1164e30e91928a8f187c5e8430d8df61762181c4c913850b6626484bb13a5080658e820115a60c0c3af87450f32256c2a38ae9061a31d416c45479382244401f89d086072b4c100804b1872276c2f78ee90b02132410f420184020c0c3a981b70e8a1e5c88c85930a8e2ba22c9cb7716ea1d143cb91190f323ba45b987bd183e15dc2c687d51505151e58a854716210d8e2bd85b6860705d4100427583d60f4a100cad315d206dc100895f007e2f7a100c75f040106de0258b1e830713546bb408b81162db404581831751022e2c98303145a2dea025c04b100e1a340258f1301161a342688b17036a1f72045c04b0fc206dc22183d3040a007404541b7836e1a3402587e10b12189417c82950aa62c5c57485dd0b0209d426885e510d212d43f687f3021e1f5c5698b11162624dc76783628fc318940db839d0d1a06d458b84d10c4a0e743eed26f14de284c5698b11162624dc14581a902060f447ab404b80963c143ee47df9c820af23eec04b0d1a17f40db86250582123c3e3817c8faf1f5c4e9404b8d1a012c58b855315f62ba45098a6f035209841a28219187509d67748c2f184a2dd460e8c3107a2108413a404b8c4a06dc346839d162e0f544d58afb162a1774774858100951f5e4eb89bf13b22744488899907a2040c0e38f648f9707bc6f644b38bca2e8a16ec3d10842049416e84b28f8f0e7408b4147828e12ca3e2c1ef15351ef65ba84b716e51ee62c08b1686c704941b147b78ec21a4c54d47b1898632123d3c1ef079d1e4626484c113a91e360d48b168f173e9c7cb83dd1f450f9e1f3878b07c60f7475d478ba166) (ReplayFast.packedGroup 6 0x182445f82b785f60ada45fc587117e1b344a591591ef208042c385e30356080c444c889107d06ae1948609093629f41118f151dfa06ac7864271899209c4244847513a122fe17c8407048d222660b8f3c85d70bec0d0426989820b42100c8c3111209a4100860903420bdc17e8acf14d22b6c56b862305d5222613480130c121e5444483d3117e2272100c269002608042c585e311b245140b08442840309a4009820105f618240d04201918609a408b85ef1f662bdc10048d98c122272462c3c909f1230e1348609056e0bec00948bf8e760812444c54f0c1209a400982fb056e1aec7d9828b0c3e1b6215bc5870bc623ec44e426991120adc2ad826891130adc418828b0afa22b236acedf043d0ade2ad88bf0026182415b83d304de2224163894e856f0adc50d8a13082a286436a8a16917f0adc45f8fb30a9e120c2f58bf30e9d22b62ed8611115a1e6245fc5db056e3ecc308879917e622b677486648e9f3ba410f42b78ab6132c009874f05f2018415b474f8e9e004c2c385e309961c9603087248e9f153c3a747d7966204944d7474f917e132c30482c700c2366c3eb82cf0f9a076c3a783a7115922fe1bc86cd0c120b1c1d581dd115b253c50989fb143e265450b8083072a3af2241cb1909062d32455cee90f223a2a2d8c5b10cc922862648f468fbf1f7c69e489d8ab602a244dca431f7122660478a850c1d22565658e8a90d3018c48d48578b02215a338c46f0ce1215e2c28a06909b168c53e46db8bb2069436d47b79336020c50447658f6e36b2023c0470ec90b8e2c482e28dd719943758b8e8db31b6474544a787a2129a36cc84d043d17ee0d488428bf313f458486d887bf0dd41ef45f78bf22e342fb8ba48bf317e42fd8c788f9715fc3e5453789fa14da425d18f1f9d21260bc80bf080e08f2406cc4b18b60e5460c41b3909606ca1cdc90b101a22b44248bc511e90d661ac85eb10ad0d662ed8c910c1621a4262879925260e6a0cdc03d033507ce1ac81f290f3160443c48818b52210a426c5eb0bde213243cc585158d21de2ee8c6e90db30fc1e88c2a90cf13144fb41f181d204540f841d7822a075a431c59b0b49216e087809490970dc41b78c5890871774764453f8c42188c5e441bf837e323a096cbad025a14fc2698c7e8f9b161c293407780fa01dc1f3473d90963df2371c5250ac11ade3e6873c877b1b8c1de83bf211503ee35b8a6281d303a407d8f2a905700c41c247f5977a3e9a3ebc5870a0e149a399c1151f01038e39980e28ad71f5c2b54733970e1cca3f5c4cb22851f8e81781191ebd1f361df83bd20790cd681483b72059067e305819f06691efe3fa902303ce3f723ded01303ce42823d6c1770e3119463d681e50ca11eb678481151ed11e261bf83b28dc71b8c84f473da07e0eec828468b8d1636b22b5c92708e62942046c08d1ac615aa399c733090a11ac4c44733931e11cc638472b88b2431238dccbb1f1d1ade1e88a568a731a4439940e786de039a250c36f072a039a243c4a10fd611c43f142d985b2121c29c4675884e463a29cc4bb099227b44f18def13d10c0e4408303099227146f789c88a6712ec49e42c989920b22284c4c909762682243c4bb020111b65b585090e4104f6306879925261d8c09e42218c460882233c4670d85106627f858f18c10e6e2be87bc865b162468442e38a661bbc62f80aa859f18fc31e82ce859312ec4d842c589822792100c6bb043d022e30f85db1da1004e1458013011624c2009c013011611d456b408b811616dc009408b8402022c2f785db0c1a4a4c49e8fb30b39080600984890c121d7c3e482008483244c23389148117022c12085ef0bb618341cd8798852f11c449d4271922a11c448842418026122423a808b0c1209042ad875e8483187c59a857b135e21e459842019d6e004a045c0130c120b1404585b70bde182475b8201065a2502100c60d0f321d24230870906d2112444e91cd1276109449e83d90a320f442268f828117004c2db8013091211d412082fd08c21794100858b1d6e23ec431827101161f32138c86706f61e2449280f10ba61c6c0d880648403004c24486091d6e218c3e48200848318240098241052e19d430482c504e217943e383890642000c6f1429780261824431867484e3259423689628483004c30486750026121c23a860904822fbc26782fd0f9220aa120c2711156004c24484750bde182410082410026121c23a8bee84e3004c30486750c4e004c24384750bca0e245f7424197e218343cc861f0bb613f438492c906d20902009c28b04e2004c56886110f461b4c50687c314d109c600982710c221e642ed8cab134909c62be8609002609c439e832d10862312138c01304e22b74308879905c62b52138c0130b1218443d086c105fa22fc3e38adb15ca1eb456c424188322492009c241002617bc30587990bb61adc138839b0bde182c3cc82970bb632ac03189aa852f187c4fd89950afe088425e8a1884e305f42f7860b0f32182416485db04e20a5c1cdccab121d0a5e2f7860b0f32176c655860909360a5c4d742718b0e178c2f7860b0f2e1ba43cc85db09961cac65587be8483004c13885e30b0e238c39e855b0a9e17bc30587970dd21e7c352879912b6090442d839b1c0622540318ae8873714e44968a9107362aca29cc4ff038e)) (q (ReplayFast.packedGroup 6 0x40438442c58b0208d61688234856f0a2c57b82c90b02176c10f85ab0bda2bb459887d70f550a4e00a8012827b176c09e85a90b4e3402141c621054909e6311884284e70a841e542718ebe11c4244893a80ab476c02a40cb83ca032a133c6250965096e30f87dc822718840894147897a051a0cfc25b07ad032e1fc834a80f70504065401580f6201c03d8015033e1624465851104931c643ea422182e21c620cfc19f0056005408b8af71586325436a419f82ea005603d801508860c442cc87d4802b01ec403807b0056099c00a819f17e609c442b8a0f044228320cfcac30516187c0cf8a1b132a1ec450b419f86320a2c211811d0b7a20b43c18a7714e60f8453a401584e209245078015141a17bc1808a17123a11d40cf401580f6092400a42719dbe099c138828a802b00543d6856684e3176c30687830f3232ac4cf42498c12092403d426780f6201c1334269884212b2133c609005601ec1248a7917d626d41458add15e607bc13c8b3505ba2d02124c319196a201c13982c70439053e2308770821b37640f38d7c80f7043403d802b16b609241338b53029e06bc597426782ea092608689bd099200ac5ad8581046b35146ef821e834b0dd41d1410d80f60434145879b0f321ddc3b1879f05f2162413783d306c607ac2c783cf0d6a0f4458985551685043603d810d034a06be030839c834b00ac4da8557051504360158b27021a2d2c1a88b34821b05d40158b27098a1e6c3cc8735108e10bc59a407b8056069403d8879144a186c0868b53098204160828881043d04360ba810c828b36b4145410d8056069403d8a250c36041454088790bb626f4264913911de0c2c5b08555163d01ee0d2807b028a160c3cd87990c3a176c0d6810c828b05d40a241ad8f361e643b18c57051505160d2807b0f361e6430e814480f71e6c949861d0bb6160403d8d0f14ed01ee0ba807a834b00ac5ad802b034a2b0c0ba8269169506960158a790bd218742c28beb043d0616597814f16a50516164857680f7160403d410d8a76286a03dc50905a1014617d84088087131423e836f049100ae2a7855b040206bc015807b008618240288625073a3154312839d0f2a081c143850f03b2127c16588f704ce3ff4817803d040a061483081ad08260512028c587005601ec08b823515ee043429380d5119233b415b8050821b161c03d8235180a00ac08b91bf170e182402182cb06fa0de40d79199085600ac03d81170402181431281410bc6014437d849d0cd23ff4864906121821c1428e803d030e0d340d285d9111e3bb428586751e4202547e180c5021901466768050846b00ac03d81170c12315435d8fb315ee3a2a0d7c1af00f500ae2ad82350402181403d802b090e15a2015c07b046a080430480430c221e644ad85e30b0e238c266862510260b2c279802b00521a140ec82830f82253c13b8301103a0a4c16b423591b201ee021807b02f906ae1ca8ed280f70804021823504e2161c2f186090cd606ac78282ff058a01ec42442c586f20df426582c5086613e2162c6050c4a178c37d851d0bb10ade10f85eb090509c615b855b094a156c15b87f104e20b4215bc55b08be182c3d086c1058a0b3c4fa82b71a8a087c2be83eb09ea329a15bc45f0c161e8436082b713ea1e7c34e865d196231048848ca6859f0b142ad82cf0fe21ed42da89db10d22672167c2c5046a132c2f183911596117c305879f0d4a156c6a282cf043d06ae16581aa858b0b6422f860b0f3e1a942ad87f105a222ac41a87ef099237bc16242d9846a0b64021855b0bc6132c1c887f105a2117c305879f0d4a132422f82eb051626bc4db858f1bde1c4418289c085d70c0c4e542d98ab6117c305879f0d4a3ecc16882cf85b221ba15bcc73130a308a133c60505ea0c7435389f88493176c12487990c16169c7b842498e6a16c211ac8310fe23ba43fe821e81ab174c38e8bec8087156c02140658bc6161c392404380862e1c021806508c21aa2032c609025e010e10080d500ca010a06ac0d5035f182405440d5808609bc021820100ca010c2c382010bc606bc06a8235096a1c9211acfb310f906be2c385e3067635140308641096a0a342f4889481ab0c5c4278f3d0ece390415940658b420c6a021c54f0085014645188828087182402182eb00860804032880700a2162c06a40518b160be412385e30fd6173402840658402201c032858701a906ae3e68235059d03568a0886280cb161c02184cb0bc620fc7d9845f0f6a0b2410f40438086080430488070151010e10080430b160be411f8065048d02c618b820480cb06ac06a85c700a3101c03240438c12080402181af00a2125440380b0835f0bcc18b834280870804021827b05e60c5c4278f3d11362e5415e85c70f9a3de40ff41ab8f2a0812058c7950406161c05840438b0e18240288201093e0ca43ca82030162010c18d86cd0122076400f87bf0eea0ecc50940b186522264021c0f70a1e29f411180011dfa3c3478a8043030e092405882670dca1afc0d740d5909e07ec18b827b03b21f7a028c609056e161c45f82010bc6149c2e3850701aa014417c898080a322fc2f182010a4e171c28380d5040603dc028801b012206aa028c8bf0bc6080429385c701aa201c07b85270a0a141c44c8051006a20146768c27101d035606a8888917f) (q (ReplayFast.packedGroup 6 0xb5421440b181620d0a0c8c311088504be08b815107fd03a686b872b1f1502d641392a2800313e426680e905260e340d98191045204bc00080b51e5e0fb479f412f89f2133435480f6816b03a430480b50d5204ba114c4f9099a03a414980b50d52073a0d9c4f9016a133407482930d52073c05a81b283231aa427c84cd016a0522074c0b509f213343548191045203a40a4c9ab0d962c3a074c0b50322052435484f90c76133431f80e8845306cc0e7c52506fd03a62ac85a106fe1fcc0c281b509061f6c11481cf01d106ce06483b2829305240c881a709f212d43548b47165a06cc20e82d9051505260c880b509f213343548b5913762d1c5968b1d083a0dbc0d9814914fe06c451185a10a4a153c0ec83bd03ca1ada0d9c6a909f2133412b4191832209cc5ac86a9016a064413981b30b1a2d1c2e0828a84e702d41398b11016a168427c80c904e6154c35484cd096a18fc31d836900961634542836d02f246140ee8393889e1efa1b6c1cd0ef90da6901802f03b20da4937918518020c4412387b908fe284a139c0b501921aa43c441918ab21aa43ca854f03b202d42d08b1d03221e1451187bf077210fa0c8c4f90c7602d458e85270a0a1dd41d940b58d5213e4266836d016a064431f863b04e6168425e427389f21aa4266836d016a0f2c8a7819301ee0a4c2af8134832303dc14980a5081e10342af8273026b095c07440b589f204d426684070d5203dc1b68293076218fc31d84e90b42156c123855f013e095c1368ef71de23bec77e8eff1df2101405a844b198a06421b6c6a90ab606142aa836d19ce0f2a1bbc3b123320eac018810f0fe90da62ee842e86cf108423e42a7803a0e4a147c0730df109c607b87870b223c82136ca2317d229fa089c42109ba044a113c1a70029078613d809a83ab0c742b2414f8bba2c5a09ec60d0f3617ac61e40f18c622bea077c2f90905021e12581e11c1501de45e8b04805b16a4303802c807f013c024856e806b133c1138449084e212a016c0350e9600b41b48c950b0204f2016c03505fa162401684cf0bca2fec22340358a1e2b0c01680350516187c01f84bb07d500fe09e814f1d1500d62878ac3005a18242aa803506d2146c34a879f04e2184201ac44908c21cfa016c15b01de03c42d485e50a1e00b421b803f00c2102c38a8555006a0e0c1d28410806b00b4304850f006a0b2c078843d06d2155465c838306aa376c3dc813d02e632fa01fc5e511c100d607885b10b2e021a016c5a9099e143c304802d0882173c01a8015073a06d201ac4cf088210942e780f10bca0b2c1e781d50e0a38fc23d8728805b16a4287860906ee16c4165802d0aaa00d2016c02d00ed00d6078850f086a17942d483770c1216c41658061081606e4077826d08c20a3c01a846d054e00fc56183670a921bf43e0436786ce02341e686110f321ddc1458ae90a6e29ba153c0f10b520ddc304850f086a16c4165806101de1794236840b051e09b4230854d054e334c2de808d0f6a1ee43088e8b0f321d8c65f828b14260e242098dac8a9b179430482cb00c203c42a6914f17fa0e2491083e68b6300543ea81b486ef16a4078850f0c12165c043837684db189c40b826c86ef0b2c21a8077005a165c0b9855517f901de21a807701e2179414780610e41021e00a8cf5036a0ddc04380aa8b57045c8df45a980a2004a2d3c4131425167e6498b93038e295a0dfc1bf0cb231da172c5e9043d096e25d825a81b70b9406d40118d3e478422c8405002202222b5cfb5226d011e11c8046837f19640df444f889e10fc0f381e51171155e08d881902323b8a227c43f089e1aba1a8c10f11ce006c018835088ff3ba48b7847f0f7e2a7c5508469125511fe8b787bf0c5a11fa29dc01b105514464828cc68a1b071c0818ee28a173f041db8fbc8a133af41db8ec08a0f32ec2b144f584fe14321e7c5c9079d13ce0ba807888e3297c53184ff08e106ae51f8a5f14a21edc2b581aa87e30eb465d83f08943105425044bd8622091a1b2c365076e0eec87344ad8b16141c0d88526890f033c695448390521f92186c6050c4a178c28e830c88fb134c256447194a2299c52b826914c510c6300887e86f3177c58740d58a3a03520ddc1bb0fd22952186c37d08660de4186442f8bbe2c9a209c1a914dd102646f917b0ce10fae50c81a914e901b630085e100da0aca1f0c61d1db90f7e48283d88163090c123819501610f5e4398f32879f174c2eb8c5285b316cc16c43a38bba13141ef43a186e20e8414f4351870611121a6c41b08ca1f9a17fc4150cdd09b613d846c83f707ec61a418580663852028c2b70c12143c0c28015069633d413780510e7609b432987d484db162432a91e304d9061615b86090a1e06142f284cf069609bc1ff832700a1061600a81a7069a061417f879a869b05d415b434b836a005219dc5830bf50c5e304856086170b1c03543038aaa45042cd87d485ff1e64175c76302890ade2c082b685bb2fcc10f42b78526069c164810485270adc0158beb00560adc14987f105a22cd42f6821f0c462d6c7828af284d3137413442d986ea10c216bc57b05150b3e04187ce856f0adc14982c5063a0b5c25d85810202341c43782cf0c1a163427e83e50b3d0b5e162858105260adc18e828b0c3e087c2de87fc858b0b2416242cf90de) (ReplayFast.packedGroup 6 0xc8c7d5832480730da4022817b00f6011401c8d8b1b1a49bc1e780210fa240bc781804706d205e49378b951e7a46147d8825704820a04092848080f7011401c801120560084781804706d22e540bd8fb1206212a419a8971122e123403d40458072004481580211e06011c0a0803b01262e547d89031205a0cd40b484a9016e0842020c263070d00e67af902d002240ac1f183dd1d42409c0248407056205047d8816500423c0c0618011205600e435091e9026212a4818403980423c0c0619029008e0222008c041205a00e40238011204e31ac93880b7008a3a8404f8f5f24062e5400d8fb100e202641fc807d06d2490c055840d20660a3c12790151986407204fc093008e00448138c6b0cee1a7c044c0892061024e0108f030182030c12940458022024a01cc0392051004602280111d41011602083c900920da48fa810b06ae36341c086ad08050106818902f00423c0c01d804701ae40b2008c011205e40b40108f030082011c06b9030802340b402383ed204e027c27786770d020f8c33d902b014640a481880b307f2105c0238011008a3d7a051c3c309c9027e816833501ba0db2049c093204d02660b49030808b13a41b480c680730f1c2724021a05a01147508039013240bc01084e9008e059c1b5404586d201143ce4099813240b404f9027087a027c813804506d20a844528ea106ae0db204cc021008a123407b40459b1a362c01080991d420da4022855c8133024c81381410042052c0ba8fb105b202bc037902d014602641fc83f7205240ac1e284e4814740b4023867707c613bc81583b109ca0cd204cc165008e1a7c0de86dd0c662eac1848287059a0c7c812409387da40b2010d031012600847af80cd014623048134021804240bc22680992059028e051902c813313b40238982804340b404c83b10126011c0519027009a0f0c81480b901ea44cc81880c11ebe11640108088817340a402381591d4213bc33b826b1ebe004481840a3812603dc0ac82d2813302640498265205d026624b8093808e40b4051902f01260efc4b9902d014602e48174093814640bc8168093204e0484814809901f904861ee914f205503f60518093204e0ec4817902d0856011c07e8c6a81270ec4051902f205a10ac1e290290126026402384ef01fb19f433680b90915035e1fd84ed06d502e62769030814740b421e9027013f0fb40494099889640c2049c4db1d41011e8168093008e027c1b4817b09ee40bc3ce82728127011c04f80d706d2011c0bc80b9012602641948d8d1b16027c0519029040e085411c8237203a253c5e6819a8173011c04f80b901af280c0488f030036045412940b99b1a362c1b4809f008e02dc19480a320520fe411c82151faa08b411b80b8808f027c1b481591e0604547af8047018f0604818926f100e197a05cd01d129e22ec80a4047813e02dc0a68fb102be0584051902907f20da46c58d8d206219040b48047204e01241d7897d2442066c80e822d24e2174480a4047813e056478184e90076028c19a9029018e02e46c6809f02c2362c0af8641016e0564781814d1f6203140a080a320520fe45d38047202a253c0fb80552049031e05b83f9024d028e04f80a309b63c0a051c11b205e028c81383c709ca02e61ee902a8147027c6c58d8d09b63c0c08a811b1ebe40bc20283c324de0f3c2a29198813f02e43f182d3204e027c05c8f5f1d4202cc1b48d8b1b1a0454781804d00aa409406b8179014605040ad815d1f62190481880c707f60f8c0fb902b202a0d5c11286f1237d035e169902701723d7c08a8f03087a013406b817501f9035e04f80b91ebe362c1b481151e0601548128ea1016636340bd8141029625647d880c720620fec0fb9015044a16aa05cc09f05a6409c75080b306d2362c6c6921524de480c5ca8f03050e00bc01480d71f62050c1e6833502360ff4588902f0242126c24e84cb20620f8c0b4902b0172058c15790250d1e04ca0b1c8550ac60ce48ec817905ee058a090d2030062006c937861307ae1364090851d05e20e121fed2151e060b4c813811b079240ba1e6d2151e063a841699027079a0f0c08d902e879b13941b640b9881a1a0a04fc41105a6409c6c58d8d013e3d7c05c83b1066a0d5420283ab074b49bc1e78544817302e40a08ea1007240741d28fd5129e063c367877e874b0b4c81383a520560d5c1e6409f81720b4c81381151e06052c0ad8fb102ca10f475083c9013e0cd41fe837e813f4074037809f0a9640cc7ea894f11a90ff680e8ea10a4a14847ea894f048e1cc2135c0cd038902e6169902701720f2413540b985a6409c05c826ba05e1f8c08d8f03019a2fd205cc36905a6409c6c58d8d0172253c292817b02f213dc114c2b5036902e681883fb05a6409c80e8ea100de02e419a809f2066093c11483fd0802081c7ea85250e8508a60b48228817300e4059877f133219fc34086e70cf602e4274808302fa0ca41354411a05e1f8c08d92151e05102e27b800085a70fb47504253a4063d7a0b3c3fb206104ce80a825305a601c422b82d300e204cc0b3920109c5101606b9202879b14941dec3c90a550e961f18ea086d340b405d8ea106d20db61f1902a86d340b405283ed1a26409a16cd2151ebd08a60b682288337253c0cd8fd484e7046c78142299f622e547af41b3a32e))))) (q (q (q (ReplayFast.packedGroup 6 0x10e1458169162a05dc5a8857d026a010c592413582ba2d340ac817716a20a2c0ae8b4d005a04d20bbc15d0aa62d320b4c15d0aaa2d320aec16516a2004c3f881310a5205940ae8b510ee61e643bb8b5316060a2c27f858f0ae61d4438881eb15e2059e18081e082bb05740b2c55f162a286c0b1c06300cd05765a885db0bd6057435d860d0f320a2c30f857d0cc9057e2be8d0c82bb04c43e389b316a2176c7c4879919560a2a0acc54f169504c60988b4d02b2154c5a8413182b22d442ac828b169631f40988ecb02ba2bc2098ca7703de143c27f815916a2286c63e87f70b721d943b08b030b1a163c374869116a604c418d8ada82b71fdc453841882b329dc145857f0c3e05640af8b4d0bd60b720acca770b0a057c5a6815902c612d40ad862502be2d342f58a770516045c27f860d15e21e643d181ef0eee1b4c2b9858d108a2c0c0098d0706020cac50d416382be2d342f5874e82b72d4c30e815f169a17ac53b816302b62d2c2c182dc82b7156c0ad416394ee18242c2815f169a22740acc1591695057e2a78b4b0b52153c5a58a77143631f40af838b0b7a2c0c18e826115e20864145415f8a9e286c53b8b4b035a2d4a0aec11717e5056e53b8b530bd2187430485db015226cc45980dc81fb2d44438828b01fa0c6c2c682210526069c34583d1167d03f614584fd0b022d4407e8b5282b331f47d7413597e61b1c149413383ba0042098cc611ab20a42093c3730a2d049612b82b7108d02fe5a380bf167504864788c2881eb44c419b88d0806b0bec177803480cf019c003893f098215644a3855b126e444c94985db0516187c2be866080f703d403d893f000e019e4a0804700ce251a03dc949126e01ec4a081210ab2251a090c937052e011c4a08007127e1d143d0810b8d82261207ac55f128e011c2ad894081d724fc03dc4c10a1e18740758941008e154c4a340678abe154c4a1894101ea252449d85f3126e0a7c3b086911bde0a2a023c609008e250c085806700f62522085c6090b52011c4a1828b09fa15ec1c5894901fb089c6d540f58516157c49b837108a624f2075c2a5128501ee2ca807a80cf251c0238943051613f43cd87990ec615543fd8936808f0a2c27e857b128e16a407a89351f121e643cb87772232019c4a480eb0b1e011a033c28b09fa15ec2f59125034e024c033829306ea1f1c49c40f5928e17ac14584fd0af616a48928f89034e1e643bb80f512920c6c2c6857303d6213c49987c507a624a207ac9471f121e643bb828b09fa15ec2f59125034e03ac2c782750ae503ae4a385e91252160c30e8533043d03363e2828a817f146414540a18ab22272047c62b06b101962d085668077163c20c871f1ca500e62bf82d0804f09ec3ef40218516163c5b34007804e15641658027000e149401084cd071a300493383e6804f00842c384f70002169400384cd0996156c29285590faa0ce41a080f70ace09c40138b1d04ae32f2013c4cb096a12945ed845080430084003817702ea097c03080270b0e01948cb8f0b1b360cf404740218a9e156401080eb0ab2001c01c85e30042189411c803b0596001c047c52507cd00ee2c38f1c8073001c2c380210b4a14942ac85e30072166465181a30eda0b2c1f340398042153c2ac80ea8043001c0308d9b045e45ba003c55900422f5c0038021017e00e401d817880ab142428581431bf900ee01085e300aa159c44e40398b420082003c55b000e008419f81750b0e178c0308641052a13dc01d894b04ae2c7479083bf1e3d001e0108339067e161c13781750a9e149c40885cd0a0a1684003829507b2183c10080f70269008601c808f00560082047c587067a1694205898c8043161c2d280390a9e02842f185870ab6102c41f859b02ea103c2c6817700c2009c04791bf08e2253c0ec801d005e03cc90180cd004225d40eb8aa48143087405087ad100e070a050c5870b4900e62c385a50056153c07585990072221c0b940398b0e05e405d82cb0072149c45483e68073153c075817908160284165855b09f218942f1849b08660c3401c894f144503ae2ad858701522ab40bc40dd8992161433040cd847a142406680630f6d035e00085a4819b24bc48c40c7805a0a4a062cb5f14a20e5451f40c397c6283205cc64516b502ce1988940815f0ab40ce40a3834e1d9204fc5df15a902660728ad481271c2414540898b1a1d92040c6ed11ad01f60e3801080f7116c00940678c1a1e643bb828b09fa15ec38480130c0a187c494857700ce163403d857503de0754499407b85161c2430687991252187c1f2857680cf13f42bd83e50ae1011e32787510ae60c0449981eb03c101161e291988083285c0d48a7280771334149403983ba180c67b40219de6079c787401180f6409c01c8045205a004481583e31d42101c6c683550092011c1d880211e0600ec05b80670cf2470c0a082b11f620314075842b008101ee008902b07ba40b2022d02d002240ac040803906aa44fc3ba91991b1636340498045080a0e92022d031205a02dc81983f50a520084781803b002240ac03a80471ebe05b403d8045203a093c0cf8891241248648128643129e0a1c19383150a4a013c0fe818c80f702dc8198011205601d480a850104aa0a6c6754045a06640c405b8529002240ac03a8045033e4092022c339107a) (ReplayFast.packedGroup 6 0x4c447c7832303330c3c7c78151001201c40378e931d2a3a340cbc64b032a240c26988f882a3381400482330c4e0bf40a88cb2832b22c44728305113d002600481950b8a01c403a8073032e066462e822d09a23eda0ccc6bb10c221ac03880750c420e5c2ee86bd0e81065e2ac8874801306542e2839d032e1564004857d0b02241a004c0090d7601c403a806f033223a4592839706ea1eba0ccc5dd00ea01bc0cc88c706ea0fcc3518b90833301c403a806f0eaa1d3435186ab07e61e941ba88ce801301c447e88ed119a1354004419791e61aec038807511f2234c2ef839722e61ea42be890c832b055c0ca4159899a05640cac7b300de01cc31385c5032e065466c4197a3e217120acc12110b220dc037800710ea154c43d84fb02522052090c121110a056417d80610c92034a0cace8923210566442801708c2056403387ff01ca1d1c43541598242221400b848f10c1050e64e8396824304844424127838e0784033412182ca1564260807500e63b14145410381fa130475b8583115903d62f2849f18aa37d202dc1a30d720a7a02cc05b00b2284a077d295048d03ae2c4826f01dd033e14e8dda817b07ec08b404f89f60cea01ac0b3108e088c0d481e0803f33f467f8640802f154c2ac918524de007c00b855f04ca00d48c28067009e1fb43f9826b175e1942027c06704c6007c00b8265006a46140ac81211eb6040c12a4017817a033c2678017009e1494220404f802e033c2e785230965005e06781b5002e34b42e7839c802f03ac67a8185036a1fcc06782fb099e178402781b9032a065c0cc861500c2005c11c89230f01033e05e80cf009e14940c2855f0705033e2ac9185003e02f4033855f090e1c3c1a89141071a331c0f840bd81ea007e3548175230a49bc2a9855f017a13941d691990756029400f91f500ce03dc0f840bd81ee157c1319185017a07240338b1908e63bac0818ade817b03ac07b855f006a098c8c280cf017a0ecc0a48341071a088205ecf790542076c05e81cf0725033e07b855f230a033c7bc81db00ce03ac01a81cf04c1033e2af8067028603ac07b803504c646143f683b3024e14341a08b7108d2033a0a1c0eb01ee019c01a918503ba0982093c0990392071c0818f611cea0fb47b3412180c61e3453740f584c603ac03380fd08de00d41a080f50cbe1ef2067c65100cd00d61318067006a11cc2af8a12806b048401a80cf04c646148e68067141a040c11383d90d910486093812104e200d4033826304e6040c7758a190abe284c13a81431d06101c3fa427582063d2c258816509d60c4a138c03513290486033803503c203dc131918502422834081926f1dd5049e8c2926e8243019c1318469142900d61318067006a11bc0ba8164806b156413a80350abe0dfa01ac271230a49bc69a839d0bc2133c01a80eb230a18542af8127024109d6138918524de34d42f08f9704ea34b42e485d707be1e2a13ac55f039909ce8c28a0c84e34614131806702062832131c263142d09861a0826084c7157c131422183ba088204cc93101322692135c26f03690846291821084c7019c0318b1084c3155c3df404180822cd2129c6bb1085056e73e8800824f1ecc17740eb824e15640758b35142e461456b9131167a094c539815b0515094e17c826f0b120a2c2c785f881d7157c09380eb0bfe46141308a0d1426094c03342618abe049c2ff918500ce077403e825580c62b4a129c103072a11cc1bb8f9d239a3cd2127c2f9196509062f082b503ab162413780d6824f17fc09385ff02c6287a093c55f163103ae07585ff024e07242ff80eb0abe2c640938b2922622d84120817503aa0592120c0eb0bfe2cda093c5590abe145407085c9230a049c22240eb8a2a03842e4918501d611142af8559024f2afc42d806681d7049c07585ff230a077400881c71429049e09380eb22622cf41208165144a106c2af8559163e2d6c1cc853909c109060939131085605d42c8412781d6145409382410a7a01f2120c175132a08de0728066824f10ac35d81270abe15645888b3506e62cd430e858110ed049e0b2846309ae434a075c2410a2a03842f385ff230a157c2ac8ad715be28345698add072a03ac56a8237083611941b984c7085a049c39c40eb8ab2157c28a85c9230a0c4c22280eb157e216a120d131230a2b9211bc5ff230a2b5c4d28adf02ea05942af855915a60e8456e4159a30a154c13781590f7d089e519828a844b177450e4105800e06d2063ceb7044e0a2c2bd861f0b6e089410f81050bda17ac0d380c7166d08be2628c4c844f001c417422589762cc423a806684431a240f381e51ddd08760a580f6842b1c6c04642118b1206d2100c311029a30020fec6bb0cc5035e27b80d683ef15ec17241e1942a03944ca41d7809a033c0798c290a3a03420eac36f05fd06f62c288a0835b17b441d41a3890a26120cfc82d0bed066e30f87ca831b1884173417b85fa0b8a043c03d073e021a0bcc7f3027105de41c8b9a82d31494150844281fb010c0b28b51143603f456d8051058e2d2c2a78b4d02bb071c09940fd82ca010c07e855b02ba2d3402181690b1a0c6c4288b5282d3059449f8b5102ba2c542448b4d0bd6182c3cc877702ba2d3459f828b004b13fc012415d8a9e059402180fd81fa2d2a0acc7ed03be0f4a09ac43906fd)) (q (ReplayFast.packedGroup 6 0x1ac07740fb800e03ec063828b15ee32542be8e8a81f7033c2ac855b000e14fc07d80e9163a0a2c62a8b2d168e15f409740fb819e001c035854f0ab2024407d86050ab6141c4f9853f16be03f458e828b167610541ca846b0afa38a41f740fb96be1fb407d40ef8586004c07740fb858601c400840cf814203ea062c0cf142102a637785a48123156c2ac854f000e00ac06280fb05fa068405487950122315424a86250c0a141c0ec87bf0b42341c58e85e30766376c28e9159053207ca07dc00700d605f2062c55900d60b0c2a781dd0ab6001c01585590a9e03ec0088177021e296c8cc80c5217d043e0088b5f038e2de420a8dba81f7153c25681db0ab201ac161802b01df00445af80718286288a035c8cb00d602ac2a780fb0b1609bc556406b8b1609bc035807101f6028417c80a50fca081400e91f501dd01ae3ea8559058e01ac07d854f0142166c542840f02d20232035c58d028e153c52185590ab603ec5098ad3021e01ac0088301038e2d7c3888c3c828f03ec13782f90b160f4c121854f01422f9c12f410f8ab20b1a07dc55903a60c642a7826f000e162c2ad8559100e03ec2d282c7093a32ec6ed8b1c81f7153c403860903a60c0400380fd033e156c5c3860b0f2e1ba408787990e9209bc2c581470b4a32ec137860903a6162c2d280070ab603f4321802b0362149407d836515d226ac22a8108828f043c26981a8821f2cdc5768a1705222b5a07dc8cb06ba1c62079c28b14f615fc30480f30516187c0638e8a81e7001c09886bb098626dc037889c81d31f1c03740e7858607c2067c28915a10256403806f0ab6001c2ac8495019e0b540338baf24060b2c04a40cf80de156c00385590a9e1e5401581d90122315424a82cb11ed024635d8a13148e294452d80c501cd01be2ad80910ab2003c2c380070a9e0fc406785a50b1a01bc24e83b280df325403740cf801e161c2a783f10ab2024403e80070dc600ac5af80e901e6169465781dd0b1a01bc067852e81e700ac58e8b3b072a10fc51140e98ab2001c24e409180fa225a037cb111dd2209c34d806f16bd01f600781c10b0e180c2ad83f10c0a17f41618013000e024430185fd16be18142c681dd00de01f40088395028e430a048c5870ab60fc4161801316be001c04887ed05aa01f40088147021e03a429890c281232d7c04890bd219a14c4099409196be310c43680fb072a3fdc0f1813280df2c4461f84ff00dd003e079837b06fa161c13386250bc6153c2ac851d0dc600ac00785c90bae383c8df839b0db6201c0ee400f8ab203cc0338091001e10e440382c724de0252007c0f3000e15641bd800f012303cc1bd854f0ab21b8c01591990b0e099c1be8091000e18942f1843d054e075c0ec860501c606ac16388f681e7001c2c380f30ab6099c2ac8193066e038c24e8c4481e714bc2c38267000e07a4079820f0a9e179c2fe855b19762fcc0ca8b1d000e1f4c1d9420f8c8e172c70740f38b0e07a407983190e5d0656063819481e7001c2c386d70f9a156410f85630b92099c16a80f3041d087e36b831b0ab2161c00388db0442087c3394221800e161c46d85590aca087e2e4820f8fa61112004c5db1a8a1982002c0090009048e004812283f7002432b413d801246b2049c1fb0a1e012c09e8b1f0bd2024c149802d03a104f6287804b027a1e5c88c8b1f05162c643268b1109ba2c4a0fdc1a705d61e6400541618da2045a07ac16100c20d6c3d980f483e301f45af41d3900e0c2a0e8c37103a1073e321810902c7058c50c41b98c2e02320d4cad9168628641488aee8347125c00b82c08333185c0084179891e005a084cb49021205e402581978abe2d1a0bcc55b1625042658981090ab605e20cacaf7051906360038b408317001c31285e5099608a20bcc80700a22d02084c179162604242ad8b4082132bbc31185810a1e0404306821f0f321c5c16487630f8e00b408441799e0a004a0acc1791e79055e3fc81d3041e3fa2034c06902ab18142fe82c700cb01941a1414796be167c0bb84d300f9050e0e38ae280fb2e3403e8a50825f107417041218b02063206dc57d06ea1ebc7c84075911a057a039c9bb010629fa037cc2b187e0d9c6194009851601bc00487a50ef24a4c005406f80ea01cc03787990eee036c43d828b09fe15f42ba40db8a9e21d2038c0070bc63cf4097858704de45042d2854f100e166a037c0090017031c308400980121ffc038807500de21ac4328421028d0026442812100ea056400480db028623a442085850c92002c463818b0abe22da0a1c0db0012059425b8649001618840388075106e21842c2814281b7216406d807100e6214c44582db12b605463838be081b7002406d8f1102a246fc18884e682a300248df80db02a23c442fe86250bc201bc03988d1063e3a9414c851081b70024038807500e6036c8df8fb681b7002406d81518c4a17840aa81570c92190206dc06f00ea01cc8df8eaa801301d403780730012054406d8eab061e08ca06dc15101b63c4420683230332065a06dc1510012178403780730346336427381950bfa234406d8510832b01bc03983231d4e01cc03784e7236a39dc757914f0b7e11640ca41978012139c037807319b205442f08f8f032e0c8406d860107bd065e037800900e63ac47c78eaf02a2065c75341a382a2) (q (ReplayFast.packedGroup 6 0x9c2f6860b0f321d8c3938a4904562972034c16d08b201a2042c40f047501a600f8e2b1b9a365404583fb0496079409e404198f6007c31a85a50b1a178c31c85e10bca0104034805d0a86290c042823f011e09b401380b9094611640f38dcc811f35fc22c8d7280d303fc2f085e5011e024c04e8a4700d22d7a04ec01f0c6a16942c680ff011e024c2f2802708be182c3cf86a5013a291452484fb0946116429a409d8bca009c07f808f08be119c049c5e31439023e00f86350b4a16342f185950b2e15542a18037143a17842f2808f148e20cc531834d0d76131c0b9899a811f16ec2e185e50b520af41808703149206b45324041803e18d42d285e30bc2179402085950aaa150c01b805d149a29445208a4f14a60dcc60140418bc231ec2f185e5008229345288a41004e117c3614041803e17842f1856118f618d42d2863900ba290c042823f011e0f240208d791afe35946b08d731ae2322c0b683fb0ba248fc10640418bc60102047c01f0219022e00f8c8a80fb040c09e405d80ba079c0f28d5c80bb007c6b281e31b0d007e02e83db0682007a01ec03d07620f1c1e4807d1bd237c46f28dfb08b202dc1a38d1b02460304901405d811601748b7408b8bc217941a0817509e608c200fc6370bc618e42f085e50c6a03dc00f407d87920f1c6f48df102d6379200fc125003d01d603a841e809f0394204403b8bbe1354045403780fa154c58c807d0ab20a2c01d80930b1e013c01b8821162e04440f580ea80770a2c0478a130ede00ec049841915a5023e03e8559162e17744108ee9011d00ee04985f1009e208403e8559162e053c27d803b051615ec31480a50b2607ac0b3403b90a2024a01bc09310a2013c01d80930be2208403e8559029e2c5c01b82fd05162c4c2bd809d014e0294137817501ea02c2053c07d0ab22c5c01b85e111c61d740e885c0813b01f42ac814f057e027431380a581e2164a04ec07d006e0bf458980d3073a0594132813680772b4c145809d0126284c01d8afa813b00dc049828b16260184259837904b5022e20e84be809f01f42ac88211dd22c5c509804f14dd020603084b2806f01f42ac81b70516020458c858f09fe00dc57d858914de2c5c7748a130b4e013c34583e9025102062a9807c806f00dc145404b8c2e3fd201bc08b0c7618bc2bc807d01021564127804b162e169c27e8b1f14de2b4c01b88250de5020603e801708c218ec31785e10ab2093c58b81b50b4e2ba40b0809d010206da04ecb1700fa123c1bf814901ee074477a408180fa18ec317824f0af22c4403e8017010201f42ac814f002e11841f08130812701f42ac81b68117022c31e807d0c5e18ec659408b80fa0afc2a985590b46284c0da8b17015a104c7fd894f03b20aac3c98f531fea0f747fc914f1fee047c7ff408180fa1864247879080fb2c7403e8007197e2c7404085db1dd202d400540818102024458b4081963a002c3cc850f0bb63ba43dc8cbf0cc901f60498b1680cb066482240278516009c032800b0f321aec045406580ca01f4048809480cb009c028808101fa11e40324081801e014457e80c70101019600780811609017e03e80650122017a047c2d70cc9019602f82fd065a0144032817b014a1952032c05f05fa0cb4782805123c601941a986ee80cb162417e86f50ca9017e2ed80270d76002c3cc8117012a1d4c40d81030a8d009e013807d00161e6402f805106a6001c17e832d02e5017e2ed805f115e1dec4518d0a80bf01442b480278526041403e800b0f32176c01388090ef6228c02f40278b1201f4028835300161e642ed86ef0b4a1654149919d00ca009c4188af700bd01962ca800b0f32176c18e8af700021184047805f8fe21992028c09d0bfa181403e860316be02ac0328051065e029c6de85e70b962b8c5ac8b47051632640ba805f01b60be43ea826f0b1a17e451140db87a212e453f80730336036c57c811d0dfd017e14583d116b22cec25c8ae300ca162402f409d8bfa181403e860301e5017e53f819b15f2019c02f84690e72027435181bd137503ce5af82c300e204ca055c00700a1029e2fe80a71659014602880a78c0a01f6007801280cb13ec27f8cac80a3014435d85fd165a17f459d80fd0c062d7c0328b5900d313ec00640658ab6128458e40518bfa01e2015c553005615642af88d1066e0854025402b91a2005c1998f8f0bc218942ac83c906fe10e48b340238ff2055c1048eb2801f01440358051000e01440118065001e153c4038af717e63ecc36c400f801e0142011c80700a200ac28f80510056008c291826680470144015806505aa008c2f186250ad606cc40140659c1e008e02880070b96008c18c84230c8e07fc01780688047179c063860b0f32014403e86bb0c0a180c57b80230db101461a580a700a2201c0b882fb00ca0d0c0ad8248814f0c64403805102e2029c0e180aa814f01440b880a704910146097883d021e190c07983b10212201c028885f018e182c07e87990e9226d407d8af2825f20f432180f307620424063880700a2217c149818b00a21824092860b0f321cd442e8b26821f0a4c18c8e0f0fe601a471940658682019207dc455166903ce41e831681df0c6417981550a5d008e41685db051603cc2bf84ff14d229ac539802314e102462ac80cf01f63c14048854f0fda) (ReplayFast.packedGroup 6 0x1c42fe8188805700ac038408d83720272038c83d03ba024c04680910ab600dc03791bf107a04c403d80a306de01c409690170a4a3f4a051c051026202dc07881c70a0e04a424a8c552089024e41e8131011a024403781a70f2a076c2ad91bf00f601c40968c55092a406a046c83d0262002c6e58581012604bc00f808d018e03d407c80fb0c461baa049c00b0b0220f409884fb00f603f407c84c104f1023603d86250d760e7408140899fc63a641058fec80f701ec028856301260024145807b0b1a0f44003800b0cb61de436f8125101501ee04980070f921a32035c415006d0156161807100210006000801f23b600b2000c001003e0b2a000c0910b12007c000800b00aa04fc0bf8deb020602ec054858d051613f40048ecb034e08f416f894f01fa0d9c069405580d6007c02a87c7064501ae00f80550646002c2c4801f00aa00042d2828b023e02d42cc806b034e05ec0be406b89fa094a02ac2f51a06000400f85890302346405d80af0486069c0f5828b01221694044800a802716240fa40018b12007c030807b00d6001c19185a50b32102c8e983110002004c933810d00aa23141f34055806e0324046825900a901ae2c480d70081007e00f806380ce00dc03180c680bb06bc05181210246201c004806b00ba002a090c2f90d31028e00f826f00d6162418585a50ac216542a080a3009e0c9a051c037058e376c21c808c803f007c145405d8bba037406580f90242040200fc7d50b1209bc2aa858d00d6002c17c88cb02761c64030801f03aa0c0c02e8c0d088607ac051413b85f22a140b880bb01de4794241413789fa07ac0af412380d605648a08190817f0a2c0488dcb001615ec0d7828b0c3e040c33386bd024602fa005c00b16b101c6005807081cf002c0734073801601ca05fc00b017d008600580208263002c5af412f801609b2096c00b155504a6005880c824b002c64c4123801604b208fc00b0a7d044600583c0821f002c12b410d801616ba084c00b150d041e0058e24820b002c3894103801627ca080c00b167503fe00589a281f7002c58540f980162be207ac00b15c503ce0058b2c81e3002c5c140eb80162b02074c00b159903960058c7e81bf002c65440dd80162d9a06dc00b1569034e0058a5081a3002c53f40cb801626ea063c00b144502de0058a46816b002c6a640b18c4e09ec00a400b8fe2002400592930bb61672045c5cf011502be34b84bc80cb0ec42fe839508d6141c03240ab8926005a053c465006d029685c90b309523eea049c0930926123c05280931f1e124c01b861701920232052c55906fd02761d983cb006d024e0008f8e800b0014122408f800a02ba045c005079d021e00284f4810b00140ce407d800a04ea029c00500a501ee002838880d30014154405f800a2f6202ec00506b5013e00283fe808f00144714043800a136201ec00501a100e60028728805b0014359401f800a190200ac0050bb1004e0028ca2801f023401b40098012073c50c855f00f6003603180368013007c5a380091692017c0748b41001204245a3800d0bd618343cc8763053d003600f800916922d1c02f802d003e00245a48b4700be03a45a04009968e003c0098b470c86007c00587990f2e4a4c3bb9119051600342bf801500722bbc00482f704f627f438b802d805a2d0a01ccb47001a0054145800b0f321d8c405877700720f943d3400d85162d1c0238043009e00f457884c10019013e5a3800f145e2c02021c28b168e002c3cc8763001e019c0278b010d6a327c0fc803716461f24021404f95de011e023828b168e0244027862b0019013e002827b168e002c3cb91190f321ddc00f82fd051627f42c488e30c86013c6da8234809f001400f858911c62d1c321804f1902130411a404f85162d1c30e801f005a1aec0fb4047800a0a2c5a3800b0f2e44643cc87770ec6007c0238a8d05ee09ec4bc85790b0e27f455c8c9f157600b45544047801e2a545a3800b0f2e44646c481ed168e2adc003806915710056321804f1681003e02e804709f62d1c0078b490bd200542c08c4e808f2d1c02e801f168600b45918217008d01a600587990ec60fac0a2405d96822d1c007804f913a007a013c3710f9200da00fc067004e063400f4027809e009c08481010c3a0b2407c404f804e065c01b4041800a0e4200fc01f02f900f60038bc2803f00f400f8b470016003c5a4861d25260d844d880dd14e900f60358b41003e2d1c00782c4803f007c0b18036804f018c50c401f876204244d880170922124c0338b2301fa013c598400d8afa0b42002c01f1916003463d86370bc616ec2f080051bb237d427c8e431c9a34cc93982c705460fec708852f1b4205bc126812d037e079403e4005803e322c01383b1001a17842f2849909d200f468d8d171a5e34dc16583fb066e105c690872d049a001201ec5e10bca12642aa83b10bc649bc90a9203050e00bc3f981d900ba019c02081e102ea0b2c06f803d0021010600f8cef19f2021c679402798f6007c31a85a5019200dc2f085e50936041a006cc7b0082069c0068c690bc62cd42f280270bd230243618c48804f16042f28027189a08bc0d2400d803e18d42d285e30082061404281b5040e054c63d858d0bc217940348e451bba38c46d281e50196022c2968093001a291a045c5e30bca)))) (q (q (ReplayFast.packedGroup 6 0x16c10882031f9e02b40248b9500aa008c069894f00d62812028c3ab001d012e2a88000807746648518089215100e62a98000804b157c000402189aa2cf200fd0fd011e4412005c5590001001e1ea8001807600240058001005602842ad8007016e007c2c280db01fe03ac2f980a900de1d6c370854f004a04c200fc02b0b0a03a2005c00b012a00ac0008007016e04c4652828a8017153c000c009097602540048101003e012c05a8001001617743f080f8803f00ec068800b0bba014405a80950002187404d400181f6002400f8001000e002c0ba8051051613f409780a300e6129a000c0210aaa018c000805d010601940da812f0516002c01c80571b5a1dac362812d043601fc8df8001093a038c42680808107018c005808d015d018e2a7802080af000402e80d0804300842ad8062806b0034033402580e21172010c021000201740884021804a000402e812f005604c400584fb0a261d8434880c700420aec07a402580020174088812f00160a2c000805d005604c427d85130ec21a4c004815f004a00d404140018056000435d8dbd0fe2015a000c0f30056000204dc0cb0cc612ac04d40df8296037601f800881af3d4c08a8ef281a706d404b80b31ff502fe04887331e3501262018049029a00241c18355017d033e01f80c98112029205fc03f0122430c7de84a9217902ee04480912161024e8518093214902be02880af001502ae7c28119219d020e2c7810880f342d404990be80030004068800700160a2c1a7800880cb00ac44e804a80af037407e810100f20f82025c0950012040414583d10976002c27e85dd05ee019464182770e9a1aac0af81eb00ad00662818018806b00d4427403f8176431a01ac1370515009e0ba80270106018401f8175004e001c0878017006a06d4423810f06fe074402540838156043a013c175000e05e400f81b5025e002c01380d10222032428d87690ed61ac43628179000e002c013801f0222064c14580bf010606f410d856d1d3d03367fb80911ff503262c6817900560374080800700160a2c27e8269001102fe0bc80ca817b3b0483e82131ff502ee86884a91f8102de08280df09a60392054c4d700de462a051c0070016009c092409d89ba002204dc2cf018d025601580dc806f0e3c01b4093876a00da048c3b7006d023e1dc803681130eec01b4075877e00da038c395006d01be235803680cb17cc089403f8482007a00ec01d007d016e2ac807080ab023c0ee403b80560006000801f01f6037407c80cf1b9618743f8803b0cca054201dc4bb001100e600f858501a10006145861f0122002c6e5857b09fa00e402886630d5600040f5815f00110006015801f1b96187c005857b00a2198427e80fb01ba000417a82e904ee09ec07a85f5060e1bdc004802b01ba0bd43138183083a03f444980f28073007c07d802b01ba162400082f50c4e00e407e80bf01e6002401d82ed05d2047413d873701e900ee00080090056007c07d82f50c4e162401c80bf01e602f407e828b0122002c27e80dd03d6015407a85f5060e00ec3808277023a1a3a02ac001001200ac17a86270b1200e405f80f301fa0a2c048800b09fa037469f811d00e9014626480ca80830c1c515402b808200ac028855915850106028855f00821f1c2ac837f107a01ec38d8497013900ae028855f0bfa010403d805500561d740d1405580f603f403780510abe1564020883d00aa1f1c593803700ce016c594405580ca188c028855f006e156402a8225011101560288559012601542af803714f2019c24287c302161c2a049c5dd00ca188c028855f006e0226514806680cb015403780510ab220f4044806515e629ac57a8345141d0226028855f006e1564020883d0c4a1ecc3e38f05096a2ee45dd8283001101be028855f006e024c23b8009083a1884170405180a200ac03780950222047c028802b00de025441e813100f6002c27d812f192a210a037c0410f8e03cc028811f0122002c41e83a302610146020807b05ee1d74028806f0b120244000800b020e159414580b50b1a16841b18dbd03f901be020807b022d015602a80fb008201ec00f811700dd015602080550e7601be403802a80ab015402080090f8e157c01b807b15fa01bc20e80fd095e0a2a037c5591609015603d883d008215642af805500ca201c037809b00ee06d42d58285160a23bc3b0876b0d261b145738a6d051607bc3e282191fbe086c12e829d00fe072c38d85310111026e02a88070ab22c1402a8065100e15641428d070b1a01bc03b88ef0ec21a4c57380cd14d901be41e8b0680cb374c0204055808201ec08b802a80830194054803701460154020883d00f604c42b082c300de01440ee80e70a0e125462a88b480cb02dc05480370136028c41e807b0ab2077407e8add16aa071c0328b34816f02a401b807b17e60dc4057c5ad051502a6051804100aa20f403d855b0abe04440da81310206002c09782c309f635ac421409b8152026c01b855f018d02a606385591439026e03d80fd01360e8450b409b907a287a046c371006d015605180ef0055010641e80410b9618142fe802b000204c400f809b03be0152020c0a30056383c051802b0152157c01b883d0e360104048808d026a0b02054c0010a5d028e03d880702f9024e03d80fc80e3157c3c9402b8056) (q (ReplayFast.packedGroup 5 0xdc001800501ee017400e8014800b164404c8307009e08dc02a4003800600140238045006e0174290837e800b0024022805d001e1394022801500ba0224052807707cd000e00c8015000a00e4022805d233201ec024804500ba0034048800321490016022805d002a02ec03d804900c2016c00283ab0a9200b4008812b001a000a00cc01500860114033806100ba01ec00c80730e7a022401390a28033010c03d8a25008a00dc02e801900523f6474084df0036013403a80bb0756103c02581cd154d00a6021806700f6289439e8d67013a0104014404380f6010a03ac045006e017474088c1227e02ea022c025007200540408091008a01d4860408180ea022485b407f85720acc13d806a803f007c03a8091220101e626980fc8027004c062407780260802039c013103d0006218800080db01b4000406f80260942035c013064501963d980008007004c0014063802601da02fc0131a3100b6009802c80bb124c000405b8c26000202cc6010001015e248800080ab004c57e404f802626a2024c0130641010e0098324807f004c0be403d8c2e000201bc48f000100c600085590b022dfa014c01315fd008e0158a24802b019c6f98025002a025c055802309ca01e4013c1c504b20004309851d0079008e0008015012e02ac011848f043a0372011c013002a025c06f817c802b004c000802500b200346f98b95242a480c9378f1f005e00a400d80310182036413f8601023600548678023091e05f468c82510282133c076913f062241f471690bf1d820bf406a81bb00be3fec05e905f031e28040c38687006e07ea011c0010c0237cc13f8015004a002401f84e500f2147429d4017808a3c640448f1e802700042af8001002e185c0008013004603dc00b8497004e019c0218f19001a004c41140438002004c01180f7002e125c013806706fe15440068a1f2332285c0388f1a80470004009801702ea125a00ec0911e35004e00080170c2e004c02a8023080d004e0218001002e015421c82f90ab216241378013009e0072021c0430002015400b84910aa646642ac843d24de034c05f80668087000400b849100aa154c02280430ab206d405980cc808700042a98055002e201c300849100c210f421981790ab2021402185d5157e2ffa021c001036a18040308043240601240044055800200242a980170c2e008c248800f09ca0eac0188139019d012606b8d670172135463e40238002005c24884cf0c2e154c011800f075600241af80010922003c272814b0192037a011c001099e0bec01180610e45008e000862f002e10f421984cf05f612440bc86170aa61484659875d0b46) (ReplayFast.packedGroup 4 0x1640308005005e00cc13e83ab17fe003c2198084800b0764006800303b2022c03080050a1e01640439202801b000c02c807e800b002c012806716aa06fc02f83ad001a430c0388a4c800749bc01c80130006001400a80fd008a015c35d8011141a011423084f10eae44644c880228023000c002801501fa011402b86bb0022005c0ae8b28802f011402b8461013e006430e80310fb1004600b8011166d005e0018005002a03f402280570d76019c1a487590e6a34540708d66802b000c07e8015002e008a009c0130265005e00b802b02ba2d8200cc02b1709005e0158ae4802b135c59b8a170023057456b4005800a000c015800b00220894512861d002a005c42b801900361aec0e686651fea1eec63e80c300c632dc50b401b80561d7402480730076024a00cc00b00560014001804506fe1d7421e8067009201cc39e401780160184022839d00ca0dfc0e6843b1efe3c6408a8066802b0044002800b00c2050402281b5030a1fcc1038589073a0ef40e68f7f002e1e3c75d870d022a2ebc78c4011801600440c28014802f003c1d485a4802b011400583bd00a1004600181dd00de253a002c03f000700e402280370006001404c81c9024e04ca002c045006e000c07b800500863c5a002c045006e000c07b805d00f6001400b807b008a))) (q (ReplayFast.packedGroup 2 0x7a000c02b000a011402e800b00060004006837f001d0036002804500ba00e403083ab074e00340348010801f0114002805d001d00360018005008a017401c806100b2003403e40118006016400880b100d6004a002c0390009004e02982b28023022c001400d84f6000c035806c800b00940018045092e) (q (ReplayFast.packedGroup 1 0x2874512861d142e029c20d88668007009401a400180560094000800701f90006274803900be0eb40008009003e000c0104001807a0002001c00700f2) (ReplayFast.packedGroup 0 0x10056002c0128003142a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35469 : (runProg 6 (evenMask 217) (s35469,get4 s35469 0) p35469).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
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
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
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
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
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
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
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
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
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
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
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
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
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
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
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
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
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
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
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
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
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
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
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
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h4 h26 h28 h30 h38 h64 h68 h76 h79 h80 h84 h87 h90 h102 h104 h107 h109 h111 h116 h117 h120 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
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
  have u16 := (R u80 Z758 80)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have good : Claims4 f s35469 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4060 u26 26) u90 90),(R Z7530 u28 28),(R u1 Z4 1)⟩,⟨(R (R Z1073 u87 87) u117 117),(R (R Z5064 u84 84) u107 107),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R u7 Z1992 7),(R Z5634 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3048 121),(R Z6568 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z261,(R (R (R Z4300 u26 26) u90 90) u117 117),(R (R Z7694 u28 28) u111 111),Z261⟩,⟨(R u121 Z1279 121),(R (R Z5207 u26 26) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2258,(R Z5817 u109 109),Z2258,Z2258⟩,⟨Z3359,(R Z6912 u104 104),Z3359,Z3359⟩⟩,⟨⟨Z499,Z4670,(R Z7827 u111 111),Z499⟩,⟨Z1553,(R (R (R Z5344 u26 26) u90 90) u109 109),Z1553,Z1553⟩,⟨(R u57 Z2521 57),Z6136,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3611,Z7096,Z3611,Z3611⟩⟩,⟨⟨(R u80 (R (R Z809 u76 76) u79 79) 80),(R (R (R Z4868 u76 76) u107 107) u109 109),(R u80 (R (R Z809 u76 76) u79 79) 80),(R u80 (R (R Z809 u76 76) u79 79) 80)⟩,⟨(R Z1760 u102 102),Z5468,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u62 (R u38 Z2789 38) 62),(R Z6392 u111 111),(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,⟨Z3823,(R Z7250 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4151 u84 84),Z7582,(R u65 Z24 65)⟩,⟨Z1104,(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),Z1104,Z1104⟩,⟨(R u57 Z2095 57),(R Z5678 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6620 u111 111),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4390 u109 109),(R Z7727 u111 111),(R u71 Z318 71)⟩,⟨Z1374,(R Z5249 u107 107),Z1374,Z1374⟩,⟨Z2297,Z5842,Z2297,Z2297⟩,⟨Z3424,(R Z6961 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z603,(R (R (R Z4759 u76 76) u84 84) u107 107),Z603,Z603⟩,⟨(R Z1601 u87 87),(R (R (R Z5373 u26 26) u90 90) u107 107),(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨(R u116 Z2598 116),Z6198,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3656,(R Z7133 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R u65 Z854 65),(R Z4929 u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1791 u3 3),Z5498,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6434,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,⟨Z3863,(R Z7278 u104 104),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4223 u109 109),Z7612,(R u1 Z40 1)⟩,⟨Z1125,(R (R Z5148 u84 84) u107 107),Z1125,Z1125⟩,⟨Z2183,(R Z5704 u117 117),Z2183,Z2183⟩,⟨(R (R u126 Z3210 126) u128 128),Z6672,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z387,Z4506,(R Z7750 u28 28),Z387⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5296,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u62 (R u38 Z2362 38) 62),Z5922,(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨Z3498,(R (R Z6996 u28 28) u104 104),Z3498,Z3498⟩⟩,⟨⟨Z652,(R (R (R Z4793 u26 26) u76 76) u90 90),Z652,Z652⟩,⟨(R u80 Z1649 80),(R (R (R Z5391 u26 26) u90 90) u109 109),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u116 Z2645 116),Z6244,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3719,(R (R Z7164 u104 104) u111 111),Z3719,Z3719⟩⟩,⟨⟨Z921,Z4967,Z921,Z921⟩,⟨(R Z1839 u52 52),(R Z5559 u109 109),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u121 Z2952 121),Z6480,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z3885,(R (R Z7357 u28 28) u104 104),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u4 Z160 4),(R (R Z4275 u26 26) u90 90),(R Z7648 u28 28),(R u4 Z160 4)⟩,⟨Z1193,(R Z5186 u84 84),Z1193,Z1193⟩,⟨Z2242,Z5788,Z2242,Z2242⟩,⟨Z3319,(R Z6891 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z440,(R (R Z4608 u107 107) u117 117),Z7797,Z440⟩,⟨Z1476,(R (R (R Z5323 u26 26) u90 90) u117 117),Z1476,Z1476⟩,⟨Z2417,Z6076,Z2417,Z2417⟩,⟨Z3545,Z7039,Z3545,Z3545⟩⟩,⟨⟨(R u80 Z693 80),(R Z4828 u76 76),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u65 Z1701 65),(R (R Z5411 u26 26) u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6354,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3775,Z7219,Z3775,Z3775⟩⟩,⟨⟨Z971,(R Z5017 u117 117),Z971,Z971⟩,⟨(R u38 Z1927 38),Z5591,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6534 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4002 u76 76),Z7503,(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4092 u109 109),(R Z7547 u104 104),(R u1 Z12 1)⟩,⟨Z1077,(R Z5071 u84 84),Z1077,Z1077⟩,⟨(R u7 Z1997 7),Z5642,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3071,Z6578,Z3071,Z3071⟩⟩,⟨⟨Z294,(R (R Z4310 u26 26) u90 90),Z7706,Z294⟩,⟨Z1352,Z5223,Z1352,Z1352⟩,⟨Z2262,(R Z5822 u109 109),Z2262,Z2262⟩,⟨Z3378,Z6921,Z3378,Z3378⟩⟩,⟨⟨(R Z519 u3 3),Z4707,(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1564,(R (R (R Z5348 u26 26) u90 90) u117 117),Z1564,Z1564⟩,⟨(R u121 Z2547 121),(R Z6152 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3616,Z7103,Z3616,Z3616⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4874 u76 76) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1764 u102 102),(R Z5475 u107 107),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6408,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3833,(R (R Z7254 u28 28) u111 111),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4170 u84 84),(R Z7590 u28 28),(R u65 Z28 65)⟩,⟨Z1108,(R Z5089 u84 84),Z1108,Z1108⟩,⟨(R (R Z2131 u107 107) u109 109),(R (R Z5683 u109 109) u117 117),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R u62 Z3181 62),(R Z6633 u104 104),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z329 71),Z4404,(R (R Z7736 u28 28) u104 104),(R u71 Z329 71)⟩,⟨Z1381,(R Z5269 u109 109),Z1381,Z1381⟩,⟨Z2310,Z5852,Z2310,Z2310⟩,⟨Z3430,Z6975,Z3430,Z3430⟩⟩,⟨⟨Z612,(R (R (R Z4768 u26 26) u76 76) u90 90),Z612,Z612⟩,⟨Z1606,(R (R Z5377 u26 26) u90 90),Z1606,Z1606⟩,⟨Z2613,Z6208,Z2613,Z2613⟩,⟨Z3675,Z7145,Z3675,Z3675⟩⟩,⟨⟨Z877,(R (R Z4939 u26 26) u90 90),Z877,Z877⟩,⟨Z1814,Z5509,Z1814,Z1814⟩,⟨(R u57 Z2939 57),Z6446,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3873,Z7308,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4248,(R Z7618 u104 104),(R u65 Z68 65)⟩,⟨(R u7 Z1132 7),(R Z5156 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2188,(R (R Z5757 u107 107) u117 117),Z2188,Z2188⟩,⟨Z3230,(R Z6686 u104 104),Z3230,Z3230⟩⟩,⟨⟨(R u1 Z404 1),(R Z4560 u109 109),(R Z7755 u28 28),(R u1 Z404 1)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5308 u117 117),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u62 (R u38 Z2368 38) 62),Z5950,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨Z3505,Z7009,Z3505,Z3505⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R (R (R Z4798 u26 26) u76 76) u90 90),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨(R u1 Z1666 1),(R (R (R Z5396 u26 26) u90 90) u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2649 116),(R Z6256 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3735,Z7182,Z3735,Z3735⟩⟩,⟨⟨Z935,Z4986,Z935,Z935⟩,⟨(R u116 Z1858 116),(R Z5564 u109 109),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u121 Z2956 121),(R Z6496 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R (R Z3911 u26 26) u90 90),Z7371,(R (R Z3911 u26 26) u90 90),(R (R Z3911 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),(R (R (R Z4282 u26 26) u90 90) u109 109),Z7661,(R u4 (R Z164 u3 3) 4)⟩,⟨(R Z1207 u56 56),(R (R Z5193 u26 26) u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2246,(R (R Z5794 u107 107) u109 109),Z2246,Z2246⟩,⟨Z3325,Z6895,Z3325,Z3325⟩⟩,⟨⟨(R Z461 u26 26),(R Z4623 u109 109),Z7802,(R Z461 u26 26)⟩,⟨Z1495,(R (R Z5328 u26 26) u90 90),Z1495,Z1495⟩,⟨Z2454,Z6100,Z2454,Z2454⟩,⟨Z3572,Z7047,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z720 7),(R Z4836 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1712,Z5419,Z1712,Z1712⟩,⟨Z2731,(R Z6362 u28 28),Z2731,Z2731⟩,⟨Z3782,Z7223,Z3782,Z3782⟩⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5031 u109 109),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u38 Z1933 38),Z5610,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u57 Z3019 57),(R Z6542 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R (R Z4014 u76 76) u107 107),(R Z7512 u28 28),(R (R Z4014 u76 76) u107 107),(R (R Z4014 u76 76) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4124 u84 84),(R Z7557 u104 104),(R u1 Z16 1)⟩,⟨Z1086,(R (R (R Z5075 u26 26) u84 84) u90 90),Z1086,Z1086⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z5663 u107 107),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6586,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z298 u102 102),Z4332,(R Z7713 u104 104),(R Z298 u102 102)⟩,⟨(R Z1363 u28 28),Z5230,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2282,(R (R Z5828 u109 109) u117 117),Z2282,Z2282⟩,⟨Z3385,Z6926,Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),(R Z4739 u76 76),(R (R (R Z544 u76 76) u79 79) u107 107),(R (R (R Z544 u76 76) u79 79) u107 107)⟩,⟨Z1574,(R (R (R Z5354 u26 26) u90 90) u107 107),Z1574,Z1574⟩,⟨(R Z2581 u52 52),Z6182,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3627,Z7121,Z3627,Z3627⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z4900 u76 76) u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1770,(R (R Z5484 u109 109) u117 117),Z1770,Z1770⟩,⟨(R Z2848 u56 56),Z6418,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3840,Z7265,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4182 u84 84),(R (R Z7594 u28 28) u111 111),(R u65 Z32 65)⟩,⟨Z1114,(R Z5110 u84 84),Z1114,Z1114⟩,⟨Z2161,(R Z5689 u117 117),Z2161,Z2161⟩,⟨(R u126 Z3198 126),(R Z6642 u111 111),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4435 u107 107),(R Z7741 u28 28),(R u7 Z337 7)⟩,⟨Z1387,(R Z5279 u107 107),Z1387,Z1387⟩,⟨Z2319,(R Z5865 u117 117),Z2319,Z2319⟩,⟨Z3446,Z6981,Z3446,Z3446⟩⟩,⟨⟨Z621,(R (R (R Z4784 u26 26) u76 76) u90 90),Z621,Z621⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z5382 u26 26) u90 90) u107 107) u109 109),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2632,(R Z6216 u104 104),Z2632,Z2632⟩,⟨Z3696,Z7152,Z3696,Z3696⟩⟩,⟨⟨Z897,(R (R (R Z4944 u26 26) u90 90) u109 109),Z897,Z897⟩,⟨Z1818,Z5525,Z1818,Z1818⟩,⟨(R u57 Z2943 57),(R Z6456 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3877,(R Z7322 u28 28),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z4258 u26 26) u90 90),(R Z7623 u104 104),(R Z87 u68 68)⟩,⟨(R u7 Z1141 7),(R (R Z5163 u84 84) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2200,(R (R Z5764 u109 109) u117 117),Z2200,Z2200⟩,⟨(R Z3234 u64 64),(R Z6706 u111 111),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4576 u117 117),(R (R (R Z7760 u28 28) u104 104) u111 111),(R u65 Z421 65)⟩,⟨Z1459,(R (R Z5314 u26 26) u90 90),Z1459,Z1459⟩,⟨(R (R Z2396 u102 102) u109 109),Z6032,(R (R Z2396 u102 102) u109 109),(R (R Z2396 u102 102) u109 109)⟩,⟨Z3517,(R Z7017 u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u80 Z682 80),(R Z4812 u76 76),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u1 Z1678 1),(R (R Z5401 u26 26) u90 90),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u116 Z2694 116),Z6270,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3754,Z7204,Z3754,Z3754⟩⟩,⟨⟨(R Z942 u3 3),(R Z4993 u107 107),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R u38 Z1879 38),(R Z5573 u117 117),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u121 Z2960 121),Z6510,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R Z3978 u76 76) u84 84),(R Z7385 u111 111),(R (R Z3978 u76 76) u84 84),(R (R Z3978 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4288 u26 26) u90 90),(R Z7673 u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u120 Z1224 120),(R (R Z5198 u26 26) u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2250,(R Z5800 u107 107),Z2250,Z2250⟩,⟨Z3337,Z6900,Z3337,Z3337⟩⟩,⟨⟨Z484,(R (R Z4634 u109 109) u117 117),(R Z7811 u104 104),Z484⟩,⟨Z1499,(R (R Z5333 u26 26) u90 90),Z1499,Z1499⟩,⟨(R (R Z2477 u16 16) u64 64),Z6116,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3591,Z7084,Z3591,Z3591⟩⟩,⟨⟨(R u80 Z798 80),(R (R Z4841 u76 76) u109 109),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u38 Z1724 38),Z5444,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2740,Z6370,Z2740,Z2740⟩,⟨Z3787,Z7232,Z3787,Z3787⟩⟩,⟨⟨Z1038,(R Z5038 u117 117),Z1038,Z1038⟩,⟨(R u38 Z1945 38),(R Z5619 u107 107),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u57 Z3029 57),(R (R Z6550 u28 28) u104 104),(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R Z4022 u76 76),Z7518,(R Z4022 u76 76),(R Z4022 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4130 u84 84),Z7572,(R u65 Z20 65)⟩,⟨(R Z1098 u30 30),(R (R (R (R Z5080 u26 26) u84 84) u90 90) u109 109),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2083,Z5670,Z2083,Z2083⟩,⟨(R Z3120 u128 128),Z6600,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z314 7),Z4342,Z7719,(R u7 Z314 7)⟩,⟨Z1368,Z5241,Z1368,Z1368⟩,⟨(R (R Z2291 u76 76) u107 107),(R (R Z5834 u109 109) u117 117),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3412,Z6952,Z3412,Z3412⟩⟩,⟨⟨(R u4 Z555 4),(R Z4749 u76 76),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1583,(R (R Z5358 u26 26) u90 90),Z1583,Z1583⟩,⟨Z2585,Z6192,Z2585,Z2585⟩,⟨Z3647,(R Z7129 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u65 Z847 65),(R Z4909 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1779,Z5489,Z1779,Z1779⟩,⟨(R u120 Z2859 120),Z6426,(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨Z3859,Z7272,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4192 u26 26) u90 90),Z7605,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1119,(R (R Z5130 u84 84) u109 109),Z1119,Z1119⟩,⟨Z2173,Z5697,Z2173,Z2173⟩,⟨(R u126 Z3206 126),(R Z6654 u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4486,(R (R Z7745 u28 28) u111 111),(R u7 Z344 7)⟩,⟨Z1391,(R Z5286 u109 109),Z1391,Z1391⟩,⟨(R u62 Z2354 62),Z5898,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3454,Z6988,Z3454,Z3454⟩⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R (R (R Z4789 u26 26) u76 76) u90 90),(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨(R u80 Z1640 80),(R (R (R (R Z5386 u26 26) u90 90) u107 107) u117 117),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R Z2637 u52 52),(R Z6224 u111 111),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3712,Z7157,Z3712,Z3712⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z4948 u26 26) u90 90) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u4 Z1827 4),Z5545,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u57 Z2948 57),Z6469,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z3881,Z7347,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4263 u26 26) u90 90),Z7639,(R u4 Z155 4)⟩,⟨(R u7 Z1148 7),(R (R Z5171 u84 84) u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2207,Z5777,Z2207,Z2207⟩,⟨(R (R Z3260 u111 111) u128 128),Z6887,(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4594 u107 107),Z7770,(R u65 Z428 65)⟩,⟨(R Z1470 u30 30),(R (R (R Z5319 u26 26) u90 90) u109 109),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2408,Z6056,Z2408,Z2408⟩,⟨Z3524,(R Z7024 u111 111),Z3524,Z3524⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z4818 u76 76) u109 109),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u65 Z1694 65),(R (R Z5406 u26 26) u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6284 u111 111),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3759,(R Z7210 u104 104),Z3759,Z3759⟩⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R Z4998 u117 117),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R Z5583 u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R u121 Z2964 121),Z6518,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R (R (R Z3988 u26 26) u76 76) u90 90),Z7494,(R (R (R Z3988 u26 26) u76 76) u90 90),(R (R (R Z3988 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4294 u26 26) u90 90),(R Z7690 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1248 57),(R (R Z5202 u26 26) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2254,(R Z5809 u107 107),Z2254,Z2254⟩,⟨Z3352,Z6906,Z3352,Z3352⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4647 u109 109),Z7819,(R (R Z490 u76 76) u90 90)⟩,⟨(R u126 Z1541 126),(R (R Z5338 u26 26) u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),Z6126,(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩,⟨Z3606,Z7089,Z3606,Z3606⟩⟩,⟨⟨(R u80 (R (R Z805 u76 76) u79 79) 80),(R (R Z4860 u76 76) u109 109),(R u80 (R (R Z805 u76 76) u79 79) 80),(R u80 (R (R Z805 u76 76) u79 79) 80)⟩,⟨Z1746,Z5452,Z1746,Z1746⟩,⟨Z2772,(R Z6382 u104 104),Z2772,Z2772⟩,⟨Z3805,(R Z7243 u104 104),Z3805,Z3805⟩⟩,⟨⟨Z1049,Z5046,Z1049,Z1049⟩,⟨(R u7 Z1984 7),(R Z5625 u109 109),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3033 57),(R Z6556 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R Z4048 u76 76),(R Z7525 u28 28),(R Z4048 u76 76),(R Z4048 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4064,Z7533,(R u1 Z5 1)⟩,⟨(R Z1074 u117 117),(R (R Z5065 u84 84) u109 109),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1993 7),Z5636,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3055 121),Z6572,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u38 Z267 38),(R (R Z4306 u26 26) u90 90),Z7698,(R u38 Z267 38)⟩,⟨(R u121 Z1280 121),Z5210,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2259,(R Z5818 u109 109),Z2259,Z2259⟩,⟨Z3372,Z6913,Z3372,Z3372⟩⟩,⟨⟨Z503,Z4671,(R Z7833 u104 104),Z503⟩,⟨Z1554,(R (R Z5345 u26 26) u90 90),Z1554,Z1554⟩,⟨(R u121 Z2535 121),Z6144,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3613,(R Z7097 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z811,(R (R Z4869 u76 76) u107 107),Z811,Z811⟩,⟨(R Z1761 u102 102),Z5471,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u62 Z2790 62),Z6400,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3824,(R Z7251 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4154 u84 84) u107 107),Z7584,(R u65 Z25 65)⟩,⟨Z1105,(R (R (R Z5086 u26 26) u84 84) u90 90),Z1105,Z1105⟩,⟨(R u57 Z2100 57),(R Z5679 u107 107),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6626,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4392 u109 109),(R Z7733 u28 28),(R u71 Z319 71)⟩,⟨Z1375,(R Z5254 u117 117),Z1375,Z1375⟩,⟨Z2299,Z5845,Z2299,Z2299⟩,⟨Z3425,Z6965,Z3425,Z3425⟩⟩,⟨⟨Z606,(R (R (R Z4760 u76 76) u84 84) u109 109),Z606,Z606⟩,⟨(R (R Z1603 u79 79) u87 87),(R (R (R Z5374 u26 26) u90 90) u109 109),(R (R Z1603 u79 79) u87 87),(R (R Z1603 u79 79) u87 87)⟩,⟨(R u116 Z2599 116),Z6200,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3658,(R (R Z7134 u28 28) u111 111),Z3658,Z3658⟩⟩,⟨⟨(R u65 Z856 65),Z4935,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1797,(R Z5499 u117 117),Z1797,Z1797⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6436,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,⟨Z3864,Z7279,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4224 u109 109),(R Z7613 u104 104),(R u1 Z41 1)⟩,⟨Z1126,(R Z5151 u84 84),Z1126,Z1126⟩,⟨Z2185,Z5707,Z2185,Z2185⟩,⟨Z3211,(R Z6674 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u1 Z389 1),Z4510,(R (R Z7751 u28 28) u111 111),(R u1 Z389 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5299 u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u62 Z2364 62),Z5926,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3500,(R Z6997 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z657,(R (R (R Z4794 u26 26) u76 76) u90 90),Z657,Z657⟩,⟨(R Z1654 u128 128),(R (R (R Z5392 u26 26) u90 90) u109 109),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u116 Z2646 116),Z6248,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3722,Z7175,Z3722,Z3722⟩⟩,⟨⟨Z922,Z4979,Z922,Z922⟩,⟨Z1846,(R Z5560 u109 109),Z1846,Z1846⟩,⟨(R u121 Z2953 121),(R Z6484 u111 111),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z3886,(R Z7358 u28 28),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),(R (R (R Z4278 u26 26) u90 90) u107 107),(R (R Z7649 u28 28) u111 111),(R u4 Z161 4)⟩,⟨Z1203,(R (R Z5188 u84 84) u117 117),Z1203,Z1203⟩,⟨Z2243,(R (R Z5789 u107 107) u109 109),Z2243,Z2243⟩,⟨Z3321,Z6892,Z3321,Z3321⟩⟩,⟨⟨Z444,(R Z4618 u107 107),(R Z7798 u104 104),Z444⟩,⟨Z1484,(R (R Z5325 u26 26) u90 90),Z1484,Z1484⟩,⟨Z2418,Z6080,Z2418,Z2418⟩,⟨Z3546,Z7040,Z3546,Z3546⟩⟩,⟨⟨Z703,(R (R Z4829 u76 76) u107 107),Z703,Z703⟩,⟨(R u65 Z1703 65),(R (R (R Z5413 u26 26) u90 90) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2722,Z6356,Z2722,Z2722⟩,⟨Z3776,Z7220,Z3776,Z3776⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z5021 u107 107) u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u38 Z1928 38),Z5596,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6536 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4004 u76 76),Z7505,(R Z4004 u76 76),(R Z4004 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4108 u117 117),Z7548,(R u1 Z13 1)⟩,⟨Z1079,(R Z5072 u84 84),Z1079,Z1079⟩,⟨(R u71 Z2016 71),(R Z5643 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3092 u52 52) u64 64),Z6579,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4311 u26 26) u90 90),(R Z7707 u104 104),(R Z295 u102 102)⟩,⟨Z1358,(R Z5226 u107 107),Z1358,Z1358⟩,⟨Z2264,(R Z5823 u109 109),Z2264,Z2264⟩,⟨Z3380,(R Z6922 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z4716 u117 117),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1565,(R (R Z5350 u26 26) u90 90),Z1565,Z1565⟩,⟨(R u121 Z2548 121),Z6168,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3618,Z7112,Z3618,Z3618⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z4879 u76 76) u109 109) u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1765,(R Z5476 u107 107),Z1765,Z1765⟩,⟨(R u126 Z2816 126),(R Z6410 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3835,(R Z7256 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4172 u84 84),(R Z7591 u28 28),(R u65 Z29 65)⟩,⟨Z1109,(R (R Z5093 u84 84) u107 107),Z1109,Z1109⟩,⟨Z2136,(R Z5685 u109 109),Z2136,Z2136⟩,⟨(R u62 Z3191 62),(R Z6634 u104 104),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),(R Z4408 u117 117),(R Z7737 u28 28),(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨Z1384,(R Z5273 u117 117),Z1384,Z1384⟩,⟨Z2313,Z5856,Z2313,Z2313⟩,⟨Z3441,Z6976,Z3441,Z3441⟩⟩,⟨⟨Z615,(R Z4772 u76 76),Z615,Z615⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5378 u26 26) u90 90) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2626,Z6210,Z2626,Z2626⟩,⟨Z3677,Z7146,Z3677,Z3677⟩⟩,⟨⟨(R Z885 u26 26),(R (R Z4940 u26 26) u90 90),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1815 u107 107),(R Z5513 u109 109),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u57 Z2940 57),Z6448,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3874,Z7309,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4252,Z7619,(R u65 Z69 65)⟩,⟨(R u7 Z1135 7),(R (R (R Z5157 u84 84) u107 107) u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2194,(R Z5759 u107 107),Z2194,Z2194⟩,⟨Z3231,(R Z6688 u104 104),Z3231,Z3231⟩⟩,⟨⟨(R u1 Z405 1),Z4564,(R (R Z7756 u28 28) u111 111),(R u1 Z405 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5309 u117 117),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2386 126),Z6029,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3510,Z7010,Z3510,Z3510⟩⟩,⟨⟨(R u80 Z679 80),(R Z4799 u76 76),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u1 Z1669 1),(R (R Z5397 u26 26) u90 90),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2658,Z6260,Z2658,Z2658⟩,⟨Z3737,Z7184,Z3737,Z3737⟩⟩,⟨⟨(R Z938 u3 3),(R Z4987 u117 117),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5565 u109 109),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u121 Z2957 121),Z6500,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z3915,Z7377,Z3915,Z3915⟩⟩⟩,⟨⟨⟨(R u4 (R Z166 u3 3) 4),(R (R (R Z4283 u26 26) u90 90) u109 109),(R Z7662 u104 104),(R u4 (R Z166 u3 3) 4)⟩,⟨(R Z1208 u56 56),(R (R Z5194 u26 26) u90 90),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2247,(R (R Z5795 u107 107) u109 109),Z2247,Z2247⟩,⟨Z3326,(R Z6896 u104 104),Z3326,Z3326⟩⟩,⟨⟨Z462,(R Z4624 u109 109),(R Z7803 u104 104),Z462⟩,⟨Z1496,(R (R Z5330 u26 26) u90 90),Z1496,Z1496⟩,⟨Z2456,Z6104,Z2456,Z2456⟩,⟨Z3574,Z7049,Z3574,Z3574⟩⟩,⟨⟨(R u7 Z722 7),(R Z4837 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u38 Z1717 38),(R Z5423 u109 109),(R u38 Z1717 38),(R u38 Z1717 38)⟩,⟨Z2732,(R Z6363 u28 28),Z2732,Z2732⟩,⟨Z3783,Z7227,Z3783,Z3783⟩⟩,⟨⟨Z1023,(R (R Z5032 u109 109) u117 117),Z1023,Z1023⟩,⟨(R u38 Z1936 38),(R Z5613 u117 117),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u57 Z3020 57),(R Z6544 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R (R Z4016 u76 76) u107 107),Z7513,(R (R Z4016 u76 76) u107 107),(R (R Z4016 u76 76) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4126 u26 26) u84 84) u90 90),(R Z7561 u111 111),(R u1 Z17 1)⟩,⟨Z1088,(R (R (R Z5076 u26 26) u84 84) u90 90),Z1088,Z1088⟩,⟨(R u38 Z2031 38),Z5665,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u116 Z3105 116),Z6588,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4334 u107 107),Z7714,(R u7 Z304 7)⟩,⟨(R Z1364 u28 28),(R Z5231 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2285,(R Z5830 u109 109),Z2285,Z2285⟩,⟨Z3386,(R Z6929 u111 111),Z3386,Z3386⟩⟩,⟨⟨(R (R Z545 u79 79) u107 107),(R Z4741 u76 76),(R (R Z545 u79 79) u107 107),(R (R Z545 u79 79) u107 107)⟩,⟨Z1578,(R (R (R Z5355 u26 26) u90 90) u109 109),Z1578,Z1578⟩,⟨(R Z2582 u52 52),Z6184,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3642,Z7122,Z3642,Z3642⟩⟩,⟨⟨(R u65 Z840 65),(R Z4904 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1771,(R Z5486 u109 109),Z1771,Z1771⟩,⟨(R Z2850 u56 56),Z6420,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3841,Z7266,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4184 u84 84),(R Z7596 u28 28),(R u65 Z33 65)⟩,⟨Z1115,(R (R Z5111 u84 84) u117 117),Z1115,Z1115⟩,⟨Z2164,Z5691,Z2164,Z2164⟩,⟨(R u126 Z3199 126),(R Z6644 u111 111),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4478 u107 107),(R Z7742 u28 28),(R u7 Z338 7)⟩,⟨Z1388,(R Z5280 u107 107),Z1388,Z1388⟩,⟨Z2320,Z5868,Z2320,Z2320⟩,⟨Z3447,(R Z6982 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z623,(R (R (R Z4785 u26 26) u76 76) u90 90),Z623,Z623⟩,⟨(R u80 Z1635 80),(R (R (R Z5383 u26 26) u90 90) u107 107),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2633,Z6218,Z2633,Z2633⟩,⟨Z3707,(R Z7153 u104 104),Z3707,Z3707⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4945 u26 26) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1819,Z5531,Z1819,Z1819⟩,⟨(R u57 Z2945 57),Z6460,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3878,Z7326,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4259 u26 26) u90 90),(R (R Z7624 u104 104) u111 111),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5164 u84 84) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2202,(R Z5766 u109 109),Z2202,Z2202⟩,⟨Z3255,(R Z6708 u111 111),Z3255,Z3255⟩⟩,⟨⟨(R u65 Z422 65),Z4587,(R (R Z7763 u28 28) u111 111),(R u65 Z422 65)⟩,⟨Z1461,(R (R Z5315 u26 26) u90 90),Z1461,Z1461⟩,⟨Z2402,Z6040,Z2402,Z2402⟩,⟨Z3519,Z7018,Z3519,Z3519⟩⟩,⟨⟨Z683,(R Z4813 u76 76),Z683,Z683⟩,⟨Z1680,(R (R Z5402 u26 26) u90 90),Z1680,Z1680⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6272,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3756,(R Z7205 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R Z943 u3 3),(R Z4994 u109 109),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1888,Z5576,Z1888,Z1888⟩,⟨(R u121 Z2961 121),Z6512,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z3982 u76 76),Z7489,(R Z3982 u76 76),(R Z3982 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4290 u26 26) u90 90),Z7674,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u120 Z1228 120),(R (R (R Z5199 u26 26) u90 90) u107 107),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2251,(R Z5801 u107 107),Z2251,Z2251⟩,⟨Z3339,Z6903,Z3339,Z3339⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4636 u109 109) u117 117),(R Z7812 u111 111),(R (R Z487 u76 76) u90 90)⟩,⟨(R u126 Z1530 126),(R (R Z5334 u26 26) u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2478 u16 16) u64 64),Z6118,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3593,(R Z7085 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u80 Z799 80),(R Z4842 u76 76),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1726,(R Z5446 u109 109),Z1726,Z1726⟩,⟨Z2741,Z6374,Z2741,Z2741⟩,⟨Z3789,(R Z7235 u111 111),Z3789,Z3789⟩⟩,⟨⟨Z1044,Z5040,Z1044,Z1044⟩,⟨(R u38 Z1949 38),(R (R Z5621 u107 107) u117 117),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u57 Z3030 57),(R (R Z6552 u28 28) u104 104),(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R Z4026 u76 76),(R Z7522 u28 28),(R Z4026 u76 76),(R Z4026 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4131 u84 84),Z7574,(R u65 Z21 65)⟩,⟨(R Z1101 u30 30),(R (R (R Z5081 u26 26) u84 84) u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u57 Z2086 57),Z5671,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3124,Z6602,Z3124,Z3124⟩⟩,⟨⟨(R u7 Z315 7),(R Z4356 u117 117),(R Z7720 u111 111),(R u7 Z315 7)⟩,⟨Z1369,Z5242,Z1369,Z1369⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z5837 u109 109),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3413,Z6953,Z3413,Z3413⟩⟩,⟨⟨(R u4 Z561 4),(R Z4750 u76 76),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1586,(R (R (R Z5359 u26 26) u90 90) u117 117),Z1586,Z1586⟩,⟨(R Z2586 u52 52),(R Z6194 u28 28),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3649,(R Z7130 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u65 Z849 65),(R Z4919 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1787 u3 3),Z5492,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R (R Z2877 u87 87) u117 117),Z6428,(R (R Z2877 u87 87) u117 117),(R (R Z2877 u87 87) u117 117)⟩,⟨Z3860,(R Z7273 u104 104),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4200,Z7606,(R u4 (R u1 Z37 1) 4)⟩,⟨Z1121,(R Z5132 u84 84),Z1121,Z1121⟩,⟨Z2175,(R Z5698 u117 117),Z2175,Z2175⟩,⟨(R u126 Z3207 126),(R Z6656 u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4490,(R Z7747 u28 28),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1392,(R Z5287 u109 109),Z1392,Z1392⟩,⟨(R u62 (R u38 Z2356 38) 62),Z5902,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3488,(R Z6993 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R (R Z649 u79 79) u109 109),(R (R (R (R Z4790 u26 26) u76 76) u90 90) u107 107),(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,⟨Z1643,(R (R (R Z5388 u26 26) u90 90) u107 107),Z1643,Z1643⟩,⟨(R Z2638 u52 52),Z6230,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3713,(R Z7158 u104 104),Z3713,Z3713⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z4950 u26 26) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u4 Z1831 4),Z5546,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u121 Z2949 121),Z6471,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3882,(R Z7354 u28 28),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4266 u26 26) u90 90),(R Z7643 u28 28),(R u4 Z156 4)⟩,⟨(R u7 Z1149 7),(R Z5176 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2208,Z5781,Z2208,Z2208⟩,⟨(R (R Z3261 u111 111) u128 128),Z6888,(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4596 u107 107),Z7776,(R u65 Z430 65)⟩,⟨(R Z1471 u30 30),(R (R Z5320 u26 26) u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2412,Z6060,Z2412,Z2412⟩,⟨Z3525,Z7026,Z3525,Z3525⟩⟩,⟨⟨(R u80 Z690 80),(R (R Z4822 u76 76) u117 117),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R u65 Z1695 65),(R (R Z5407 u26 26) u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6292,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3760,Z7211,Z3760,Z3760⟩⟩,⟨⟨(R Z967 u84 84),Z5001,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1923 u109 109) u117 117),Z5586,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6520,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R Z3990 u76 76),Z7495,(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4295 u26 26) u90 90),(R Z7691 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1274 121),(R (R Z5203 u26 26) u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2255,(R Z5810 u107 107),Z2255,Z2255⟩,⟨Z3353,Z6909,Z3353,Z3353⟩⟩,⟨⟨(R Z491 u90 90),(R Z4648 u109 109),(R Z7823 u104 104),(R Z491 u90 90)⟩,⟨(R u126 Z1542 126),(R (R Z5340 u26 26) u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2509 57),Z6128,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3608,(R Z7090 u104 104),Z3608,Z3608⟩⟩,⟨⟨(R u80 (R (R Z806 u76 76) u79 79) 80),(R Z4861 u76 76),(R u80 (R (R Z806 u76 76) u79 79) 80),(R u80 (R (R Z806 u76 76) u79 79) 80)⟩,⟨Z1752,Z5453,Z1752,Z1752⟩,⟨(R u62 Z2777 62),(R Z6384 u104 104),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3806,Z7244,Z3806,Z3806⟩⟩,⟨⟨Z1054,(R (R (R Z5057 u26 26) u84 84) u90 90),Z1054,Z1054⟩,⟨(R u7 Z1986 7),(R Z5626 u109 109),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3034 57),(R (R Z6558 u28 28) u111 111),(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨Z4056,(R (R Z7526 u28 28) u104 104),Z4056,Z4056⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4084,Z7540,(R u1 Z6 1)⟩,⟨(R (R Z1075 u87 87) u117 117),(R Z5066 u84 84),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R u7 Z1995 7),Z5638,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3057 121),Z6576,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z268,(R (R Z4307 u26 26) u90 90),Z7699,Z268⟩,⟨(R Z1282 u90 90),Z5212,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2260,(R (R Z5819 u109 109) u117 117),Z2260,Z2260⟩,⟨Z3373,Z6918,Z3373,Z3373⟩⟩,⟨⟨(R Z514 u3 3),Z4672,(R (R Z7843 u104 104) u111 111),(R Z514 u3 3)⟩,⟨Z1557,(R (R Z5346 u26 26) u90 90),Z1557,Z1557⟩,⟨(R u121 Z2541 121),Z6146,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3614,Z7100,Z3614,Z3614⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4870 u76 76) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1762,Z5472,Z1762,Z1762⟩,⟨(R u62 (R u38 Z2792 38) 62),Z6404,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,⟨Z3825,(R (R Z7252 u28 28) u104 104),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4158 u84 84) u109 109),(R Z7588 u28 28),(R u65 Z26 65)⟩,⟨Z1106,(R (R (R Z5087 u26 26) u84 84) u90 90),Z1106,Z1106⟩,⟨(R u121 Z2117 121),(R Z5680 u109 109),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6628,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4400,(R Z7734 u28 28),(R u71 Z322 71)⟩,⟨Z1376,Z5256,Z1376,Z1376⟩,⟨Z2304,(R Z5848 u117 117),Z2304,Z2304⟩,⟨Z3427,(R Z6972 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z609,(R (R (R Z4764 u76 76) u84 84) u117 117),Z609,Z609⟩,⟨(R (R Z1604 u79 79) u87 87),(R (R Z5375 u26 26) u90 90),(R (R Z1604 u79 79) u87 87),(R (R Z1604 u79 79) u87 87)⟩,⟨(R u116 Z2602 116),Z6202,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3663,Z7138,Z3663,Z3663⟩⟩,⟨⟨Z859,(R (R Z4937 u26 26) u90 90),Z859,Z859⟩,⟨Z1803,Z5501,Z1803,Z1803⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),(R Z6438 u111 111),(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩,⟨Z3866,(R Z7280 u111 111),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4236,Z7614,(R u65 Z66 65)⟩,⟨Z1127,(R Z5152 u84 84),Z1127,Z1127⟩,⟨Z2186,(R (R Z5753 u107 107) u109 109),Z2186,Z2186⟩,⟨Z3228,(R (R Z6678 u104 104) u111 111),Z3228,Z3228⟩⟩,⟨⟨(R u1 Z392 1),(R Z4558 u109 109),(R Z7753 u28 28),(R u1 Z392 1)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5301,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u62 (R u38 Z2365 38) 62),Z5930,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3501,(R (R Z6998 u28 28) u111 111),Z3501,Z3501⟩⟩,⟨⟨Z661,(R (R (R (R Z4795 u26 26) u76 76) u90 90) u117 117),Z661,Z661⟩,⟨Z1659,(R (R (R (R Z5393 u26 26) u90 90) u109 109) u117 117),Z1659,Z1659⟩,⟨(R u116 Z2647 116),Z6252,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3729,(R Z7178 u28 28),Z3729,Z3729⟩⟩,⟨⟨Z924,(R Z4982 u107 107),Z924,Z924⟩,⟨(R u116 Z1847 116),(R Z5561 u109 109),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u121 Z2954 121),Z6490,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z3895 u76 76),(R (R Z7359 u28 28) u111 111),(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),(R (R (R Z4279 u26 26) u90 90) u107 107),Z7654,(R u4 (R Z162 u3 3) 4)⟩,⟨(R Z1205 u56 56),(R (R Z5189 u84 84) u117 117),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2244,(R (R Z5790 u107 107) u109 109),Z2244,Z2244⟩,⟨Z3322,Z6893,Z3322,Z3322⟩⟩,⟨⟨Z453,(R Z4619 u107 107),Z7799,Z453⟩,⟨Z1485,(R (R Z5326 u26 26) u90 90),Z1485,Z1485⟩,⟨Z2425,(R Z6084 u104 104),Z2425,Z2425⟩,⟨Z3547,(R Z7043 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z716 7),(R Z4831 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1704 65),(R (R (R Z5414 u26 26) u90 90) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2723,Z6358,Z2723,Z2723⟩,⟨Z3778,Z7221,Z3778,Z3778⟩⟩,⟨⟨(R u4 Z976 4),(R Z5022 u107 107),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u38 Z1929 38),Z5597,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6538 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R Z4010 u76 76),Z7506,(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4116,(R Z7552 u104 104),(R u1 Z14 1)⟩,⟨Z1080,(R (R (R Z5073 u26 26) u84 84) u90 90),Z1080,Z1080⟩,⟨(R u71 Z2019 71),(R Z5648 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6580,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z296 u102 102),Z4316,Z7708,(R Z296 u102 102)⟩,⟨Z1359,(R Z5227 u109 109),Z1359,Z1359⟩,⟨Z2279,(R (R Z5824 u109 109) u117 117),Z2279,Z2279⟩,⟨Z3382,Z6923,Z3382,Z3382⟩⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),(R Z4719 u117 117),(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨Z1566,(R (R Z5351 u26 26) u90 90),Z1566,Z1566⟩,⟨(R Z2556 u117 117),Z6172,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3619,Z7114,Z3619,Z3619⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4885 u76 76) u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1766,(R Z5479 u107 107),Z1766,Z1766⟩,⟨Z2825,(R Z6412 u28 28),Z2825,Z2825⟩,⟨Z3837,Z7258,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4174 u84 84) u117 117),(R (R Z7592 u28 28) u104 104),(R u65 Z30 65)⟩,⟨Z1112,(R Z5102 u84 84),Z1112,Z1112⟩,⟨Z2157,(R Z5686 u109 109),Z2157,Z2157⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6636 u104 104),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z334,Z4416,(R (R Z7738 u28 28) u111 111),Z334⟩,⟨Z1385,Z5276,Z1385,Z1385⟩,⟨Z2316,(R Z5858 u117 117),Z2316,Z2316⟩,⟨Z3443,Z6978,Z3443,Z3443⟩⟩,⟨⟨Z618,(R Z4779 u76 76),Z618,Z618⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5380 u26 26) u90 90),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2629,Z6212,Z2629,Z2629⟩,⟨Z3689,(R Z7147 u104 104),Z3689,Z3689⟩⟩,⟨⟨Z887,(R (R Z4942 u26 26) u90 90),Z887,Z887⟩,⟨(R Z1816 u107 107),Z5522,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u57 Z2941 57),Z6452,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3875,(R Z7310 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4254 u26 26) u90 90),(R Z7620 u111 111),(R u65 Z70 65)⟩,⟨(R u7 Z1137 7),(R (R Z5159 u84 84) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2196,(R Z5760 u107 107),Z2196,Z2196⟩,⟨(R Z3232 u64 64),(R Z6690 u111 111),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4567,(R Z7758 u28 28),(R u65 Z415 65)⟩,⟨Z1447,Z5312,Z1447,Z1447⟩,⟨(R u126 Z2390 126),Z6030,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3512,(R Z7011 u104 104),Z3512,Z3512⟩⟩,⟨⟨(R u80 Z680 80),(R Z4800 u76 76),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u1 Z1672 1),(R (R Z5398 u26 26) u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2665,Z6264,Z2665,Z2665⟩,⟨Z3738,Z7202,Z3738,Z3738⟩⟩,⟨⟨(R Z940 u3 3),Z4990,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1871,Z5567,Z1871,Z1871⟩,⟨(R u121 Z2958 121),Z6506,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z3974 u76 76),(R Z7378 u104 104),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨Z194,(R (R (R Z4284 u26 26) u90 90) u109 109),Z7667,Z194⟩,⟨Z1222,(R (R Z5195 u26 26) u90 90),Z1222,Z1222⟩,⟨Z2248,(R Z5796 u107 107),Z2248,Z2248⟩,⟨Z3328,Z6897,Z3328,Z3328⟩⟩,⟨⟨(R Z465 u26 26),(R Z4627 u109 109),(R Z7808 u104 104),(R Z465 u26 26)⟩,⟨Z1497,(R (R (R Z5331 u26 26) u90 90) u107 107),Z1497,Z1497⟩,⟨Z2459,Z6108,Z2459,Z2459⟩,⟨Z3579,Z7062,Z3579,Z3579⟩⟩,⟨⟨(R u7 Z723 7),(R Z4839 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u38 Z1718 38),Z5431,(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨Z2735,(R Z6364 u28 28),Z2735,Z2735⟩,⟨Z3784,(R Z7228 u28 28),Z3784,Z3784⟩⟩,⟨⟨Z1027,(R Z5035 u109 109),Z1027,Z1027⟩,⟨(R u38 Z1937 38),Z5615,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u57 Z3021 57),(R Z6546 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R (R Z4018 u76 76) u109 109),Z7515,(R (R Z4018 u76 76) u109 109),(R (R Z4018 u76 76) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R (R (R Z4127 u26 26) u84 84) u90 90),(R Z7568 u28 28),(R (R u1 Z18 1) u3 3)⟩,⟨Z1089,(R (R (R Z5078 u26 26) u84 84) u90 90),Z1089,Z1089⟩,⟨(R u38 Z2041 38),Z5666,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u116 Z3106 116),(R Z6592 u111 111),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4336 u107 107),(R Z7715 u111 111),(R u7 Z308 7)⟩,⟨(R Z1365 u28 28),(R Z5239 u109 109),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2289 u107 107),(R Z5831 u109 109),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3388,Z6931,Z3388,Z3388⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4742 u76 76) u107 107),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1579,(R (R Z5356 u26 26) u90 90),Z1579,Z1579⟩,⟨(R Z2583 u52 52),Z6188,(R Z2583 u52 52),(R Z2583 u52 52)⟩,⟨Z3644,Z7124,Z3644,Z3644⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4905 u26 26) u84 84) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1773,(R Z5487 u109 109),Z1773,Z1773⟩,⟨(R u120 Z2856 120),Z6422,(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3854,(R Z7267 u104 104),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4190 u26 26) u90 90),Z7598,(R u65 Z34 65)⟩,⟨Z1116,(R Z5114 u84 84),Z1116,Z1116⟩,⟨Z2166,Z5692,Z2166,Z2166⟩,⟨(R u126 Z3204 126),Z6650,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R Z4480 u107 107),(R (R Z7743 u28 28) u104 104),(R u7 (R u4 Z340 4) 7)⟩,⟨Z1389,(R Z5283 u107 107),Z1389,Z1389⟩,⟨Z2348,(R Z5871 u117 117),Z2348,Z2348⟩,⟨Z3449,Z6986,Z3449,Z3449⟩⟩,⟨⟨Z625,(R (R (R Z4786 u26 26) u76 76) u90 90),Z625,Z625⟩,⟨Z1637,(R (R (R Z5384 u26 26) u90 90) u107 107),Z1637,Z1637⟩,⟨(R Z2634 u52 52),Z6220,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3708,Z7154,Z3708,Z3708⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z4946 u26 26) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u4 Z1822 4),(R Z5542 u107 107),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u57 Z2946 57),Z6464,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3879,(R Z7333 u28 28),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4260 u26 26) u90 90),(R Z7633 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2204,Z5772,Z2204,Z2204⟩,⟨(R (R Z3258 u111 111) u128 128),Z6884,(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4590 u107 107) u109 109),(R Z7765 u28 28),(R u65 Z424 65)⟩,⟨Z1464,(R (R Z5317 u26 26) u90 90),Z1464,Z1464⟩,⟨Z2404,Z6048,Z2404,Z2404⟩,⟨Z3521,(R Z7022 u104 104),Z3521,Z3521⟩⟩,⟨⟨Z686,(R Z4816 u76 76),Z686,Z686⟩,⟨(R u65 Z1689 65),(R (R Z5403 u26 26) u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6276 u104 104),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3757,Z7208,Z3757,Z3757⟩⟩,⟨⟨Z958,Z4995,Z958,Z958⟩,⟨Z1897,Z5580,Z1897,Z1897⟩,⟨(R u121 Z2962 121),(R Z6514 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z3984 u76 76),(R Z7491 u28 28),(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4291 u26 26) u90 90),(R Z7675 u111 111),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R (R Z5200 u26 26) u90 90) u109 109),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2252,(R (R Z5803 u107 107) u117 117),Z2252,Z2252⟩,⟨Z3341,Z6904,Z3341,Z3341⟩⟩,⟨⟨(R Z488 u76 76),(R Z4644 u109 109),(R Z7816 u111 111),(R Z488 u76 76)⟩,⟨(R u126 Z1535 126),(R (R Z5335 u26 26) u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2480 u16 16) u64 64),Z6120,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3595,Z7087,Z3595,Z3595⟩⟩,⟨⟨(R u80 Z800 80),(R Z4847 u76 76),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u38 Z1729 38),Z5447,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2744,Z6376,Z2744,Z2744⟩,⟨Z3801,Z7241,Z3801,Z3801⟩⟩,⟨⟨Z1046,Z5041,Z1046,Z1046⟩,⟨Z1977,(R Z5623 u107 107),Z1977,Z1977⟩,⟨(R u57 Z3031 57),(R Z6554 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R Z4030 u76 76),(R Z7523 u28 28),(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4136 u84 84),(R Z7578 u28 28),(R u65 Z22 65)⟩,⟨(R Z1102 u30 30),(R (R (R Z5082 u26 26) u84 84) u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u57 Z2089 57),(R Z5673 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6604,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z316 7),Z4366,Z7722,(R u7 Z316 7)⟩,⟨Z1372,(R Z5243 u117 117),Z1372,Z1372⟩,⟨(R (R Z2293 u76 76) u107 107),Z5838,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3417,Z6955,Z3417,Z3417⟩⟩,⟨⟨Z599,(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),Z599,Z599⟩,⟨Z1592,(R (R Z5361 u26 26) u90 90),Z1592,Z1592⟩,⟨(R u116 Z2589 116),(R Z6195 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3651,(R Z7131 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z851 65),(R Z4920 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1788 u3 3),Z5494,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R u120 (R u116 Z2905 116) 120),(R Z6430 u104 104),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,⟨Z3861,Z7274,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4216,(R Z7607 u104 104),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1123,(R (R Z5134 u84 84) u117 117),Z1123,Z1123⟩,⟨Z2177,Z5701,Z2177,Z2177⟩,⟨(R u126 Z3208 126),(R Z6661 u111 111),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4494,(R Z7748 u28 28),(R u71 Z363 71)⟩,⟨Z1393,(R (R Z5288 u109 109) u117 117),Z1393,Z1393⟩,⟨(R u62 Z2358 62),Z5906,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3489,(R Z6994 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R Z650 u109 109),(R (R (R (R Z4791 u26 26) u76 76) u90 90) u109 109),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u80 Z1644 80),(R (R (R Z5389 u26 26) u90 90) u107 107),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u116 Z2642 116),Z6232,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3716,(R Z7160 u111 111),Z3716,Z3716⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z4951 u26 26) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u4 Z1833 4),(R (R Z5551 u107 107) u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u121 Z2950 121),Z6472,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z3883,(R Z7355 u28 28),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4268 u26 26) u90 90),(R Z7646 u28 28),(R u4 Z158 4)⟩,⟨Z1182,(R Z5182 u84 84),Z1182,Z1182⟩,⟨Z2210,(R Z5784 u117 117),Z2210,Z2210⟩,⟨Z3317,Z6889,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z431 65),(R Z4602 u107 107),(R Z7782 u104 104),(R u65 Z431 65)⟩,⟨(R Z1472 u30 30),(R (R Z5321 u26 26) u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2413,(R Z6062 u28 28),Z2413,Z2413⟩,⟨Z3531,(R Z7027 u104 104),Z3531,Z3531⟩⟩,⟨⟨(R u80 Z691 80),(R Z4825 u76 76),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u65 Z1698 65),(R (R (R Z5408 u26 26) u90 90) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2706 116),Z6350,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3762,Z7216,Z3762,Z3762⟩⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R Z5013 u109 109),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u38 Z1925 38),Z5588,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6522 u111 111),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R Z3994 u76 76),Z7497,(R Z3994 u76 76),(R Z3994 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4296 u26 26) u90 90),(R (R Z7692 u28 28) u104 104),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1276 121),(R (R (R Z5204 u26 26) u90 90) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2256,(R (R Z5812 u107 107) u117 117),Z2256,Z2256⟩,⟨Z3355,Z6910,Z3355,Z3355⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4651,(R (R Z7824 u104 104) u111 111),(R (R Z492 u76 76) u90 90)⟩,⟨(R u126 Z1546 126),(R (R Z5342 u26 26) u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2512 57),(R Z6130 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3609,Z7091,Z3609,Z3609⟩⟩,⟨⟨(R u80 (R (R Z807 u76 76) u79 79) 80),(R (R Z4864 u76 76) u117 117),(R u80 (R (R Z807 u76 76) u79 79) 80),(R u80 (R (R Z807 u76 76) u79 79) 80)⟩,⟨Z1758,Z5466,Z1758,Z1758⟩,⟨(R u62 (R u38 Z2780 38) 62),Z6386,(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,⟨Z3818,(R Z7248 u28 28),Z3818,Z3818⟩⟩,⟨⟨(R Z1070 u87 87),(R Z5059 u84 84),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u7 Z1987 7),(R (R Z5628 u109 109) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3045 121),(R (R Z6560 u28 28) u111 111),(R u121 Z3045 121),(R u121 Z3045 121)⟩,⟨(R (R Z4058 u26 26) u90 90),(R Z7527 u28 28),(R (R Z4058 u26 26) u90 90),(R (R Z4058 u26 26) u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4088 u107 107),Z7546,(R u1 Z7 1)⟩,⟨Z1076,(R Z5067 u84 84),Z1076,Z1076⟩,⟨(R u7 Z1996 7),(R Z5639 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3059 121),Z6577,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z287,(R (R Z4308 u26 26) u90 90),Z7705,Z287⟩,⟨Z1341,Z5216,Z1341,Z1341⟩,⟨Z2261,(R Z5821 u109 109),Z2261,Z2261⟩,⟨Z3375,Z6920,Z3375,Z3375⟩⟩,⟨⟨(R Z515 u3 3),(R Z4679 u117 117),(R (R Z7847 u104 104) u111 111),(R Z515 u3 3)⟩,⟨Z1560,(R (R Z5347 u26 26) u90 90),Z1560,Z1560⟩,⟨(R u121 Z2542 121),Z6148,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3615,Z7101,Z3615,Z3615⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4872 u76 76) u107 107) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1763 u102 102),(R (R Z5473 u107 107) u109 109),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6406,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3830,(R Z7253 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4162 u84 84),(R Z7589 u28 28),(R u65 Z27 65)⟩,⟨Z1107,(R Z5088 u84 84),Z1107,Z1107⟩,⟨(R u121 Z2119 121),(R Z5681 u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6632,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4402,(R Z7735 u28 28),(R u71 Z326 71)⟩,⟨Z1378,(R Z5268 u107 107),Z1378,Z1378⟩,⟨Z2308,(R Z5849 u117 117),Z2308,Z2308⟩,⟨Z3428,Z6973,Z3428,Z3428⟩⟩,⟨⟨Z611,(R (R Z4766 u76 76) u84 84),Z611,Z611⟩,⟨(R (R Z1605 u79 79) u87 87),(R (R Z5376 u26 26) u90 90),(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨Z2611,Z6206,Z2611,Z2611⟩,⟨Z3671,Z7139,Z3671,Z3671⟩⟩,⟨⟨Z864,(R (R Z4938 u26 26) u90 90),Z864,Z864⟩,⟨(R Z1813 u107 107),Z5502,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u57 Z2938 57),(R Z6440 u111 111),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3868,(R Z7283 u104 104),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4240 u117 117),(R Z7615 u111 111),(R u65 Z67 65)⟩,⟨Z1128,(R Z5155 u84 84),Z1128,Z1128⟩,⟨Z2187,(R Z5754 u107 107),Z2187,Z2187⟩,⟨Z3229,(R (R Z6680 u104 104) u111 111),Z3229,Z3229⟩⟩,⟨⟨(R u1 Z398 1),(R Z4559 u109 109),(R (R Z7754 u28 28) u104 104),(R u1 Z398 1)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5302,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u62 Z2367 62),(R Z5942 u111 111),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3503,Z7003,Z3503,Z3503⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R (R (R Z4797 u26 26) u76 76) u90 90),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨(R u1 Z1663 1),(R (R (R Z5395 u26 26) u90 90) u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2648 116),(R Z6254 u28 28),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3733,Z7181,Z3733,Z3733⟩⟩,⟨⟨Z926,Z4984,Z926,Z926⟩,⟨(R u116 Z1852 116),(R (R Z5562 u109 109) u117 117),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u121 Z2955 121),Z6492,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z3903 u84 84),Z7364,(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),(R (R (R Z4280 u26 26) u90 90) u107 107),Z7660,(R u4 (R Z163 u3 3) 4)⟩,⟨(R Z1206 u56 56),(R Z5192 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2245,(R (R (R Z5792 u107 107) u109 109) u117 117),Z2245,Z2245⟩,⟨Z3323,Z6894,Z3323,Z3323⟩⟩,⟨⟨Z455,(R Z4620 u107 107),(R Z7800 u111 111),Z455⟩,⟨Z1487,(R (R Z5327 u26 26) u90 90),Z1487,Z1487⟩,⟨Z2427,(R Z6092 u111 111),Z2427,Z2427⟩,⟨Z3550,Z7046,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4834 u76 76) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1706,(R (R Z5417 u26 26) u90 90),Z1706,Z1706⟩,⟨Z2729,Z6360,Z2729,Z2729⟩,⟨Z3780,(R Z7222 u104 104),Z3780,Z3780⟩⟩,⟨⟨(R u4 Z982 4),(R Z5030 u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u38 Z1931 38),(R Z5608 u107 107),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z3018,(R Z6540 u28 28),Z3018,Z3018⟩,⟨(R Z4012 u76 76),Z7508,(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4120,Z7556,(R u1 Z15 1)⟩,⟨Z1082,(R (R (R Z5074 u26 26) u84 84) u90 90),Z1082,Z1082⟩,⟨(R u71 Z2022 71),(R Z5649 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6584 u104 104),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R Z297 u102 102),Z4322,Z7712,(R Z297 u102 102)⟩,⟨(R Z1362 u28 28),Z5228,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2280,(R Z5827 u109 109),Z2280,Z2280⟩,⟨Z3384,Z6925,Z3384,Z3384⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R (R Z4735 u26 26) u76 76) u90 90),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1568,(R (R Z5353 u26 26) u90 90),Z1568,Z1568⟩,⟨Z2560,Z6180,Z2560,Z2560⟩,⟨Z3620,(R Z7118 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u1 Z828 1),(R Z4887 u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1767,(R Z5482 u109 109),Z1767,Z1767⟩,⟨Z2836,Z6416,Z2836,Z2836⟩,⟨Z3839,Z7259,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4176 u84 84) u117 117),(R Z7593 u28 28),(R u65 Z31 65)⟩,⟨Z1113,(R (R Z5107 u84 84) u109 109),Z1113,Z1113⟩,⟨Z2159,Z5688,Z2159,Z2159⟩,⟨(R u126 Z3197 126),Z6638,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),Z4420,(R Z7740 u28 28),(R u7 (R u4 Z335 4) 7)⟩,⟨Z1386,(R (R Z5277 u107 107) u109 109),Z1386,Z1386⟩,⟨Z2318,(R Z5859 u117 117),Z2318,Z2318⟩,⟨Z3445,(R Z6979 u111 111),Z3445,Z3445⟩⟩,⟨⟨Z620,(R Z4782 u76 76),Z620,Z620⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R Z5381 u26 26) u90 90),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2631,(R Z6214 u104 104),Z2631,Z2631⟩,⟨Z3691,Z7148,Z3691,Z3691⟩⟩,⟨⟨(R Z889 u26 26),(R (R (R Z4943 u26 26) u90 90) u107 107),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R Z1817 u107 107),(R Z5524 u109 109),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z2942 57),(R Z6454 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3876,Z7314,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4256 u26 26) u90 90),Z7622,(R u65 Z71 65)⟩,⟨(R u7 Z1139 7),(R (R (R Z5161 u84 84) u107 107) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2198,(R Z5761 u109 109),Z2198,Z2198⟩,⟨(R Z3233 u64 64),Z6700,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4575 u117 117),(R (R Z7759 u28 28) u104 104),(R u65 Z418 65)⟩,⟨Z1458,(R (R Z5313 u26 26) u90 90),Z1458,Z1458⟩,⟨(R u126 Z2393 126),Z6031,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3515,Z7016,Z3515,Z3515⟩⟩,⟨⟨(R u80 Z681 80),(R (R Z4805 u76 76) u109 109),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R u1 Z1677 1),(R (R (R Z5399 u26 26) u90 90) u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6268,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3739,Z7203,Z3739,Z3739⟩⟩,⟨⟨(R Z941 u3 3),Z4992,(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R u38 Z1876 38),(R Z5568 u117 117),(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R u121 Z2959 121),Z6508,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z3976 u76 76),(R Z7383 u104 104),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4286 u26 26) u90 90),(R Z7668 u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u120 Z1223 120),(R (R Z5196 u26 26) u90 90),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2249,(R (R Z5798 u107 107) u117 117),Z2249,Z2249⟩,⟨Z3333,(R Z6898 u111 111),Z3333,Z3333⟩⟩,⟨⟨Z473,(R Z4630 u109 109),(R (R Z7809 u104 104) u111 111),Z473⟩,⟨Z1498,(R (R (R Z5332 u26 26) u90 90) u109 109),Z1498,Z1498⟩,⟨(R Z2475 u64 64),Z6114,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3589,Z7082,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4840 u76 76) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u38 Z1723 38),(R Z5435 u109 109),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2738,Z6368,Z2738,Z2738⟩,⟨Z3786,Z7231,Z3786,Z3786⟩⟩,⟨⟨Z1032,Z5037,Z1032,Z1032⟩,⟨(R u38 Z1939 38),(R Z5618 u107 107),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u57 Z3022 57),(R Z6548 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R (R Z4020 u76 76) u109 109),Z7516,(R (R Z4020 u76 76) u109 109),(R (R Z4020 u76 76) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4128 u26 26) u84 84) u90 90),Z7570,(R u65 Z19 65)⟩,⟨Z1092,(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),Z1092,Z1092⟩,⟨(R Z2055 u56 56),(R Z5668 u117 117),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u116 Z3117 116),Z6598,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4340 u109 109),(R Z7718 u104 104),(R u7 Z309 7)⟩,⟨(R Z1366 u28 28),Z5240,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2290 u76 76) u107 107),(R (R Z5833 u109 109) u117 117),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3390,(R Z6949 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z550,(R (R Z4743 u76 76) u109 109),Z550,Z550⟩,⟨Z1580,(R (R Z5357 u26 26) u90 90),Z1580,Z1580⟩,⟨(R Z2584 u52 52),Z6190,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3645,(R Z7128 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z845 65),(R Z4907 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1777,Z5488,Z1777,Z1777⟩,⟨(R u120 Z2857 120),Z6424,(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3858,Z7268,Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4191 u26 26) u90 90),Z7599,Z35⟩,⟨Z1118,(R Z5128 u84 84),Z1118,Z1118⟩,⟨Z2171,Z5696,Z2171,Z2171⟩,⟨(R u126 Z3205 126),Z6652,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R Z4483 u109 109),(R Z7744 u28 28),(R u7 (R u4 Z341 4) 7)⟩,⟨Z1390,(R Z5285 u109 109),Z1390,Z1390⟩,⟨(R u62 Z2351 62),Z5890,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3451,(R Z6987 u104 104),Z3451,Z3451⟩⟩,⟨⟨Z631,(R (R (R Z4787 u26 26) u76 76) u90 90),Z631,Z631⟩,⟨(R u80 Z1638 80),(R (R (R Z5385 u26 26) u90 90) u107 107),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2635 u52 52),(R Z6222 u111 111),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3710,(R Z7155 u111 111),Z3710,Z3710⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z4947 u26 26) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u4 Z1825 4),Z5544,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u57 Z2947 57),Z6468,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3880,Z7337,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4262 u26 26) u90 90),Z7637,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5170 u84 84) u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2206,Z5773,Z2206,Z2206⟩,⟨(R Z3259 u128 128),Z6885,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4592 u107 107) u109 109),(R (R Z7767 u28 28) u111 111),(R u65 Z427 65)⟩,⟨(R Z1469 u30 30),(R (R (R Z5318 u26 26) u90 90) u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2407,Z6052,Z2407,Z2407⟩,⟨Z3522,Z7023,Z3522,Z3522⟩⟩,⟨⟨Z687,(R (R Z4817 u76 76) u107 107),Z687,Z687⟩,⟨(R u65 Z1692 65),(R (R (R Z5404 u26 26) u90 90) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2700 116),Z6280,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3758,Z7209,Z3758,Z3758⟩⟩,⟨⟨(R (R Z964 u84 84) u87 87),Z4997,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R Z5582 u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u121 Z2963 121),(R Z6516 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R (R Z3986 u26 26) u76 76) u90 90),Z7492,(R (R (R Z3986 u26 26) u76 76) u90 90),(R (R (R Z3986 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4292 u26 26) u90 90),(R Z7688 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1235,(R (R Z5201 u26 26) u90 90),Z1235,Z1235⟩,⟨Z2253,(R Z5806 u107 107),Z2253,Z2253⟩,⟨Z3351,Z6905,Z3351,Z3351⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4646 u109 109),(R Z7818 u104 104),(R (R Z489 u76 76) u90 90)⟩,⟨(R u126 Z1536 126),(R (R (R Z5336 u26 26) u90 90) u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u80 Z2493 80),Z6124,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3596,Z7088,Z3596,Z3596⟩⟩,⟨⟨(R u80 Z804 80),(R (R Z4859 u76 76) u107 107),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1740,Z5448,Z1740,Z1740⟩,⟨Z2745,Z6380,Z2745,Z2745⟩,⟨Z3803,Z7242,Z3803,Z3803⟩⟩,⟨⟨Z1047,Z5042,Z1047,Z1047⟩,⟨(R u7 Z1981 7),(R Z5624 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3032 57),(R Z6555 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R Z4042 u76 76),(R Z7524 u28 28),(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4142 u84 84),Z7581,(R u65 Z23 65)⟩,⟨Z1103,(R (R (R Z5083 u26 26) u84 84) u90 90),Z1103,Z1103⟩,⟨(R u57 Z2091 57),(R (R Z5676 u107 107) u117 117),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6610 u104 104),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R Z4387 u107 107),(R Z7723 u104 104),(R u7 (R Z317 u3 3) 7)⟩,⟨Z1373,Z5248,Z1373,Z1373⟩,⟨(R Z2294 u76 76),(R Z5839 u117 117),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3422,Z6958,Z3422,Z3422⟩⟩,⟨⟨Z602,(R (R Z4755 u76 76) u84 84),Z602,Z602⟩,⟨(R (R Z1600 u79 79) u87 87),(R (R Z5362 u26 26) u90 90),(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,⟨(R u116 Z2590 116),(R Z6196 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3653,(R (R Z7132 u28 28) u104 104),Z3653,Z3653⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4921 u26 26) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1790 u3 3),(R Z5495 u117 117),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨(R u120 Z2908 120),(R Z6432 u104 104),(R u120 Z2908 120),(R u120 Z2908 120)⟩,⟨Z3862,(R Z7275 u111 111),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4220 u107 107),Z7608,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1124,(R Z5136 u84 84),Z1124,Z1124⟩,⟨Z2180,(R Z5703 u117 117),Z2180,Z2180⟩,⟨(R u126 Z3209 126),(R Z6664 u111 111),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4500 u117 117),(R (R Z7749 u28 28) u104 104),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1427,(R Z5294 u117 117),Z1427,Z1427⟩,⟨(R u62 Z2360 62),Z5918,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3491,(R Z6995 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R (R Z4792 u26 26) u76 76) u90 90),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u80 Z1646 80),(R (R (R Z5390 u26 26) u90 90) u109 109),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u116 Z2643 116),Z6240,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3718,(R Z7163 u104 104),Z3718,Z3718⟩⟩,⟨⟨Z917,Z4954,Z917,Z917⟩,⟨(R u4 Z1836 4),(R Z5558 u107 107),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u121 Z2951 121),(R Z6476 u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3884,(R Z7356 u28 28),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u4 Z159 4),(R (R Z4274 u26 26) u90 90),(R (R Z7647 u28 28) u104 104),(R u4 Z159 4)⟩,⟨Z1183,(R Z5185 u84 84),Z1183,Z1183⟩,⟨Z2212,(R Z5785 u117 117),Z2212,Z2212⟩,⟨Z3318,Z6890,Z3318,Z3318⟩⟩,⟨⟨Z436,(R Z4603 u107 107),(R Z7784 u111 111),Z436⟩,⟨Z1475,(R (R Z5322 u26 26) u90 90),Z1475,Z1475⟩,⟨Z2415,Z6068,Z2415,Z2415⟩,⟨Z3534,Z7037,Z3534,Z3534⟩⟩,⟨⟨(R u80 Z692 80),(R Z4826 u76 76),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u65 Z1700 65),(R (R Z5410 u26 26) u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6352,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3763,(R Z7217 u28 28),Z3763,Z3763⟩⟩,⟨⟨(R Z969 u87 87),Z5016,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u38 Z1926 38),(R Z5589 u107 107),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6524 u111 111),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R Z3996 u76 76),(R Z7502 u28 28),(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩⟩,⟨⟨⟨Z247,(R (R (R Z4299 u26 26) u90 90) u117 117),(R Z7693 u28 28),Z247⟩,⟨(R u121 Z1277 121),(R (R Z5206 u26 26) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2257,(R Z5816 u107 107),Z2257,Z2257⟩,⟨Z3357,Z6911,Z3357,Z3357⟩⟩,⟨⟨Z493,Z4654,(R Z7826 u104 104),Z493⟩,⟨(R Z1547 u90 90),(R (R (R Z5343 u26 26) u90 90) u107 107),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u57 Z2518 57),(R Z6132 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3610,(R Z7092 u111 111),Z3610,Z3610⟩⟩,⟨⟨(R u80 (R Z808 u79 79) 80),(R Z4866 u76 76),(R u80 (R Z808 u79 79) 80),(R u80 (R Z808 u79 79) 80)⟩,⟨(R Z1759 u102 102),Z5467,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u62 Z2781 62),(R Z6390 u111 111),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3821,(R Z7249 u28 28),Z3821,Z3821⟩⟩,⟨⟨(R (R Z1072 u87 87) u117 117),(R Z5061 u84 84),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u7 Z1990 7),(R Z5631 u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3046 121),(R Z6566 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R (R Z4059 u26 26) u90 90),(R (R Z7528 u28 28) u111 111),(R (R Z4059 u26 26) u90 90),(R (R Z4059 u26 26) u90 90)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35469 ok35469)
