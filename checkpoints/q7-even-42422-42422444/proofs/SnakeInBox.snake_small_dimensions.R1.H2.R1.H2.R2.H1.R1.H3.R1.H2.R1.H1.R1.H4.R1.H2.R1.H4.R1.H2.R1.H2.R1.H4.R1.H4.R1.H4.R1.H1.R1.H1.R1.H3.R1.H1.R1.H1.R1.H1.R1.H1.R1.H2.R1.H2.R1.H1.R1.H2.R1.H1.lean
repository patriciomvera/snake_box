import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s36272 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3252619) (lf 8191264172823892541452) (lf 90117)) (node (lf 12148056197) (lf 9150620974244193681436) (lf 999906876395864132) (lf 12148056197)) (node (lf 48933166948361) (lf 119860458373196) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030076604459) (lf 137999715991588) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1155211) (lf 1026919680415924276) (lf 130849266532372) (lf 1155211)) (node (lf 1062944631225090188) (lf 131952938975276) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14966972619) (lf 9150666049822886068324) (lf 14966972619) (lf 14966972619)) (node (lf 958549) (lf 1130514569895690302) (lf 958549) (lf 958549))) (node (node (lf 1812111379) (lf 13422878792) (lf 1071939182069088278) (lf 1812111379)) (node (lf 101716973740197) (lf 1035930175722176566) (lf 101716973740197) (lf 101716973740197)) (node (lf 5973385289) (lf 1103473177566429196) (lf 5973385289) (lf 5973385289)) (node (lf 3408153) (lf 6124994647185017716744) (lf 3408153) (lf 3408153))) (node (node (lf 1279039888305635348) (lf 8412490002516081475612) (lf 855785095410728998) (lf 1279039888305635348)) (node (lf 5033730115) (lf 126456320278586) (lf 5033730115) (lf 5033730115)) (node (lf 15101313240) (lf 1130512368188047382) (lf 15101313240) (lf 15101313240)) (node (lf 3359043) (lf 7453367386077380771848) (lf 3359043) (lf 3359043)))) (node (node (node (lf 1597573) (lf 3539325) (lf 84664543035412) (lf 1597573)) (node (lf 11208532105) (lf 94565113970732) (lf 11208532105) (lf 11208532105)) (node (lf 50033081294923) (lf 119860995244116) (lf 50033081294923) (lf 50033081294923)) (node (lf 61030076833871) (lf 1103512761730449446) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 112711552868493) (lf 109955995058187) (lf 6272631657866327261206) (lf 112711552868493)) (node (lf 16040468655) (lf 7379562419573154644020) (lf 16040468655) (lf 16040468655)) (node (lf 16174915729) (lf 138000118751274) (lf 16174915729) (lf 16174915729)) (node (lf 13872496543863466164312) (lf 138001863475268) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 83418980840616371454885892) (lf 14228217940) (lf 8191210137324945391642) (lf 83418980840616371454885892)) (node (lf 136902151184565) (lf 13690830902) (lf 136902151184565) (lf 136902151184565)) (node (lf 6510288969) (lf 134699570495500) (lf 6510288969) (lf 6510288969)) (node (lf 3178789) (lf 7305604282303086018568) (lf 3178789) (lf 3178789))) (node (node (lf 6375596059) (lf 918820090991263772) (lf 7305766430581369323562) (lf 6375596059)) (node (lf 55530236715075) (lf 9150593972437638709312) (lf 55530236715075) (lf 55530236715075)) (node (lf 13134604253569890156580) (lf 1103489671180615706) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3424597) (lf 76967961591820) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4630585349) (lf 85771235967004) (lf 104457765650452) (lf 4630585349)) (node (lf 58827831877675) (lf 9150485875051465343020) (lf 58827831877675) (lf 58827831877675)) (node (lf 981897982156300426) (lf 14227947604) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16175194349) (lf 138000118644778) (lf 16175194349) (lf 16175194349))) (node (node (lf 647215) (lf 1138742) (lf 7305703369191469744150) (lf 647215)) (node (lf 12953460911) (lf 8043735278220454035508) (lf 12953460911) (lf 12953460911)) (node (lf 6107586579) (lf 1103473177297993736) (lf 6107586579) (lf 6107586579)) (node (lf 3162371) (lf 1130534361910591562) (lf 3162371) (lf 3162371))) (node (node (lf 5972959241) (lf 125353386131556) (lf 122058139484192) (lf 5972959241)) (node (lf 1126004372998013082) (lf 1117018059967332406) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 50033349713947) (lf 16443179028) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244337) (lf 6493992579054663139336) (lf 3244337) (lf 3244337))) (node (node (lf 6510092321) (lf 8412580074508629049372) (lf 8781623053369664536624) (lf 6510092321)) (node (lf 125908377215173) (lf 9150503904843137646664) (lf 125908377215173) (lf 125908377215173)) (node (lf 56631493189671) (lf 134702925594656) (lf 56631493189671) (lf 56631493189671)) (node (lf 3318163) (lf 6051207673089068548108) (lf 3318163) (lf 3318163)))) (node (node (node (lf 319495) (lf 1116987274648551468) (lf 107764488110100) (lf 319495)) (node (lf 26941055131661) (lf 8486511174787770613804) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758931085) (lf 1026943867457142880) (lf 13758931085) (lf 13758931085)) (node (lf 2007251) (lf 1103512762401538096) (lf 2007251) (lf 2007251))) (node (node (lf 7600842271574581133446) (lf 1008911878976176192) (lf 855766399552307222) (lf 7600842271574581133446)) (node (lf 3959857203) (lf 8486529193584326639668) (lf 3959857203) (lf 3959857203)) (node (lf 1098997070630109380) (lf 1103500665089097736) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3178761) (lf 6493884492663606050824) (lf 3178761) (lf 3178761))) (node (node (lf 102814874558611) (lf 1106026) (lf 999917870841004064) (lf 102814874558611)) (node (lf 864796144299262110) (lf 9150503897146556252218) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 12913153249393756454942) (lf 134700240994326) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3440955) (lf 7305703361494888349704) (lf 3440955) (lf 3440955))) (node (node (lf 15235113123) (lf 116558702215196) (lf 882809987549134910) (lf 15235113123)) (node (lf 6912860231) (lf 125357748158536) (lf 6912860231) (lf 6912860231)) (node (lf 62129454243941) (lf 1103475378200330276) (lf 62129454243941) (lf 62129454243941)) (node (lf 3359083) (lf 999876089398689804) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 286727) (lf 3449251) (lf 738672804676943892) (lf 286727)) (node (lf 125906229436549) (lf 9150666010240467468316) (lf 8781560015069509140550) (lf 125906229436549)) (node (lf 13490512069) (lf 1026932872340865100) (lf 13490512069) (lf 13490512069)) (node (lf 1630361895557480490) (lf 1130500274633703462) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1155085) (lf 1080962875944468532) (lf 8191048005539336503318) (lf 1155085)) (node (lf 3288719399) (lf 954862082686631988) (lf 3288719399) (lf 3288719399)) (node (lf 16040845519) (lf 1117019159479009382) (lf 16040845519) (lf 16040845519)) (node (lf 2007253) (lf 1130525565012131902) (lf 2007253) (lf 2007253))) (node (node (lf 12013723795) (lf 1080976070084001868) (lf 792718200034033690) (lf 12013723795)) (node (lf 134152768102564) (lf 900825483422728246) (lf 134152768102564) (lf 134152768102564)) (node (lf 8120967257) (lf 1103478675124649996) (lf 8120967257) (lf 8120967257)) (node (lf 3162395) (lf 7010438362724686807048) (lf 3162395) (lf 3162395))) (node (node (lf 10537353356) (lf 9150359765465805717532) (lf 8191210143922015158310) (lf 10537353356)) (node (lf 97322144410151951708749891) (lf 109964048269376) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 7181492323) (lf 1130522263792844822) (lf 7181492323) (lf 7181492323)) (node (lf 3227975) (lf 7453376393276635529224) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597575) (lf 810733703893778460) (lf 792718200033984532) (lf 1597575)) (node (lf 12416589989) (lf 7084387488397454164012) (lf 12416589989) (lf 12416589989)) (node (lf 58829174300739) (lf 8855446078252865290324) (lf 58829174300739) (lf 58829174300739)) (node (lf 131957436235982) (lf 138001058709546) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 112711552966797) (lf 119855827861558) (lf 828753600967917590) (lf 112711552966797)) (node (lf 12819226791) (lf 7822320306140008218676) (lf 12819226791) (lf 12819226791)) (node (lf 16175079569) (lf 138003608412254) (lf 16175079569) (lf 16175079569)) (node (lf 136905775325369) (lf 1103500669249847366) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 86871553228934) (lf 119853881704459) (lf 972868784883023904) (lf 86871553228934)) (node (lf 1531963) (lf 1080980466318344246) (lf 1531963) (lf 1531963)) (node (lf 136903762026697) (lf 134700240912404) (lf 136903762026697) (lf 136903762026697)) (node (lf 3211559) (lf 747672307484590088) (lf 3211559) (lf 3211559))) (node (node (lf 10671579287) (lf 1026906483658768412) (lf 855777394668585002) (lf 10671579287)) (node (lf 55531042054213) (lf 125357211287616) (lf 55531042054213) (lf 55531042054213)) (node (lf 1099008066820260036) (lf 1130525562596212762) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3359063) (lf 792710503452540940) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2483200005) (lf 10470121500) (lf 118753161642004) (lf 2483200005)) (node (lf 90068884532267570048622602) (lf 112161729380396) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 42336231399437) (lf 9150593986731289870426) (lf 42336231399437) (lf 42336231399437)) (node (lf 958563) (lf 138001058758704) (lf 958563) (lf 958563))) (node (node (lf 1302673) (lf 981886982408585274) (lf 882806692101259286) (lf 1302673)) (node (lf 11879686289) (lf 954862084163272756) (lf 11879686289) (lf 11879686289)) (node (lf 14698569923) (lf 1103478674856214536) (lf 14698569923) (lf 14698569923)) (node (lf 3227907) (lf 1130534362850115672) (lf 3227907) (lf 3227907))) (node (node (lf 1261056276323008520) (lf 15301927012) (lf 104460584468512) (lf 1261056276323008520)) (node (lf 35738356244535) (lf 15435874358) (lf 35738356244535) (lf 35738356244535)) (node (lf 1558295504352788506) (lf 134703328296980) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3391797) (lf 828753600028393480) (lf 3391797) (lf 3391797))) (node (node (lf 2885984291) (lf 105563585773596) (lf 1071961177267748926) (lf 2885984291)) (node (lf 117111747289221) (lf 954873079279550536) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407143526599) (lf 134703462531104) (lf 131407143526599) (lf 131407143526599)) (node (lf 3490145) (lf 7453160222693544607756) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1368199) (lf 98965106638900) (lf 891817184522125332) (lf 1368199)) (node (lf 1351104630041640972) (lf 123156845821996) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1695823) (lf 1117015860944126048) (lf 1695823) (lf 1695823)) (node (lf 2023635) (lf 134703463465030) (lf 2023635) (lf 2023635))) (node (node (lf 3288473613) (lf 1116998269764829248) (lf 7453376400973216923670) (lf 3288473613)) (node (lf 3691405331) (lf 125356405981236) (lf 3691405331) (lf 3691405331)) (node (lf 5973368903) (lf 134699302060040) (lf 5973368903) (lf 5973368903)) (node (lf 3326217) (lf 693629111150739464) (lf 3326217) (lf 3326217))) (node (node (lf 120409073901723) (lf 16107266160) (lf 7010528450110397169700) (lf 120409073901723)) (node (lf 35738356162593) (lf 9150539925943575281722) (lf 35738356162593) (lf 35738356162593)) (node (lf 1008928926708908190) (lf 1130494776001740822) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211583) (lf 855785093397463048) (lf 3211583) (lf 3211583))) (node (node (lf 29140078338053) (lf 8412724189696705167388) (lf 8781541996272953114686) (lf 29140078338053)) (node (lf 8486430125394151096454) (lf 1080973869248757832) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454243913) (lf 134702523777060) (lf 62129454243913) (lf 62129454243913)) (node (lf 3309935) (lf 7010528436916257636364) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 286739) (lf 3187075) (lf 101165136265236) (lf 286739)) (node (lf 10847144907794593103878) (lf 7822230229749414133804) (lf 1071965570348154950) (lf 10847144907794593103878)) (node (lf 13490512009) (lf 126457528238156) (lf 13490512009) (lf 13490512009)) (node (lf 15906676941) (lf 1130511269750145062) (lf 15906676941) (lf 15906676941))) (node (node (lf 42334217805837) (lf 12080021511) (lf 855766396733489174) (lf 42334217805837)) (node (lf 4228243499) (lf 98963160481844) (lf 4228243499) (lf 4228243499)) (node (lf 15101190345) (lf 136354877866086) (lf 15101190345) (lf 15101190345)) (node (lf 991351) (lf 1103490773510832196) (lf 991351) (lf 991351))) (node (node (lf 945853788618670227) (lf 981901273039798283) (lf 84669374922778) (lf 945853788618670227)) (node (lf 34638307581975) (lf 954873077803057206) (lf 34638307581975) (lf 34638307581975)) (node (lf 991321) (lf 1103489670241091596) (lf 991321) (lf 991321)) (node (lf 3293467) (lf 7969669054559328321544) (lf 3293467) (lf 3293467))) (node (node (lf 1286284) (lf 8264952078723155656732) (lf 909818391173873702) (lf 1286284)) (node (lf 15235326147) (lf 8855392024062220468288) (lf 15235326147) (lf 15235326147)) (node (lf 15369789603) (lf 1130534358420930582) (lf 15369789603) (lf 15369789603)) (node (lf 3244363) (lf 8781541966586139164680) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1335443) (lf 837755301926486044) (lf 909811792090447892) (lf 1335443)) (node (lf 101166882275492) (lf 102266124582956) (lf 101166882275492) (lf 101166882275492)) (node (lf 99740291179273090748661770) (lf 1026937270387376212) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1080995317645164718) (lf 1130511270018580522) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 7527046286980976582794) (lf 126452897726518) (lf 747680008495218710) (lf 7527046286980976582794)) (node (lf 1450033) (lf 900818888634728500) (lf 1450033) (lf 1450033)) (node (lf 1080987069697327248) (lf 137997836255240) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 1121531563521802424) (lf 138001997692998) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1543675913) (lf 14630469643) (lf 93465468026912) (lf 1543675913)) (node (lf 1414164371814629418) (lf 1117012562409111606) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 136354476007636) (lf 16844587028) (lf 136354476007636) (lf 136354476007636)) (node (lf 3162411) (lf 882780298318970888) (lf 3162411) (lf 3162411))) (node (node (lf 14966579351) (lf 10469425180) (lf 8781541985277836836906) (lf 14966579351)) (node (lf 112713432342723) (lf 1116998268758081600) (lf 112713432342723) (lf 112713432342723)) (node (lf 1099008066820014244) (lf 137999715434528) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3359067) (lf 891789696731086860) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221568645) (lf 900814492534374444) (lf 792723697592205332) (lf 13221568645)) (node (lf 102816082649251) (lf 954857686116761644) (lf 102816082649251) (lf 102816082649251)) (node (lf 1495237412451287052) (lf 8855473103149164445786) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 974899) (lf 1130512369932877872) (lf 974899) (lf 974899))) (node (node (lf 1433739) (lf 1035930177937129530) (lf 999900282413105174) (lf 1433739)) (node (lf 132503030833297) (lf 8412697181293080428596) (lf 132503030833297) (lf 132503030833297)) (node (lf 46734814781461) (lf 1103486371437723656) (lf 46734814781461) (lf 46734814781461)) (node (lf 3293443) (lf 134706147213416) (lf 3293443) (lf 3293443))) (node (node (lf 50031738740763) (lf 1080990363466727526) (lf 107759119400992) (lf 50031738740763)) (node (lf 96111964126363120197550110) (lf 16643981366) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1126021967331868826) (lf 134704670638100) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3522869) (lf 7969741112153366380552) (lf 3522869) (lf 3522869))) (node (node (lf 11208532131) (lf 109961632350236) (lf 111063023288394) (lf 11208532131)) (node (lf 7822338331541218279556) (lf 9150566955237920948296) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407143297191) (lf 134704670638112) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424613) (lf 828747003226963980) (lf 3424613) (lf 3424613)))) (node (node (node (lf 13490004101) (lf 864790093830291508) (lf 909835981346619412) (lf 13490004101)) (node (lf 95119232770189) (lf 125355869110316) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989319) (lf 136354475212896) (lf 6375989319) (lf 6375989319)) (node (lf 2056371) (lf 138003608961118) (lf 2056371) (lf 2056371))) (node (node (lf 9731940489) (lf 12886007872) (lf 8781541974282720559126) (lf 9731940489)) (node (lf 12550824099) (lf 1116991671688314932) (lf 12550824099) (lf 12550824099)) (node (lf 6376022087) (lf 134699569807372) (lf 6376022087) (lf 6376022087)) (node (lf 3293453) (lf 855758700151996424) (lf 3293453) (lf 3293453))) (node (node (lf 8043618172539944263818) (lf 16644137080) (lf 792723701350400036) (lf 8043618172539944263818)) (node (lf 175926222913568) (lf 119859250413626) (lf 175926222913568) (lf 175926222913568)) (node (lf 122610177917086) (lf 101165137043478) (lf 122610177917086) (lf 122610177917086)) (node (lf 3350935) (lf 101164197412872) (lf 3350935) (lf 3350935))) (node (node (lf 11611185315) (lf 9150593952646429409308) (lf 8781623061066245931070) (lf 11611185315)) (node (lf 1646665) (lf 131954818023496) (lf 1646665) (lf 1646665)) (node (lf 66527500738633) (lf 1103489671851704356) (lf 66527500738633) (lf 66527500738633)) (node (lf 3441009) (lf 7305703363693911605260) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 909809593067159572) (lf 1106053)) (node (lf 15503581351) (lf 9150395803058917769260) (lf 1071967769371410506) (lf 15503581351)) (node (lf 119310502109321) (lf 136353133035596) (lf 119310502109321) (lf 119310502109321)) (node (lf 1957999) (lf 1103500667102363686) (lf 1957999) (lf 1957999))) (node (node (lf 81000834017453136398098442) (lf 102263909990454) (lf 972859988789952534) (lf 81000834017453136398098442)) (node (lf 7449600047) (lf 8412553066105004310580) (lf 7449600047) (lf 7449600047)) (node (lf 16174915785) (lf 136355548954736) (lf 16174915785) (lf 16174915785)) (node (lf 974903) (lf 1103500669115629636) (lf 974903) (lf 974903))) (node (node (lf 5704491029) (lf 1080980468130512980) (lf 7010528444612839030810) (lf 5704491029)) (node (lf 11437512784544503578662) (lf 13422362678) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426865737) (lf 1103492968776024076) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178785) (lf 693629111553441800) (lf 3178785) (lf 3178785))) (node (node (lf 4228128799) (lf 9150395794262824747036) (lf 7305703380186586021930) (lf 4228128799)) (node (lf 14161633475) (lf 119859653066816) (lf 14161633475) (lf 14161633475)) (node (lf 57731139264549) (lf 1130496975293464602) (lf 57731139264549) (lf 57731139264549)) (node (lf 3457357) (lf 999873891047030792) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1089541) (lf 954848892238331932) (lf 91262015504404) (lf 1089541)) (node (lf 101166882259080) (lf 8855301941074556616748) (lf 101166882259080) (lf 101166882259080)) (node (lf 120410282221763) (lf 8855473099850629562452) (lf 120410282221763) (lf 120410282221763)) (node (lf 202317723713640) (lf 1103500667370799146) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 385041) (lf 131950724382774) (lf 7453250300183650320406) (lf 385041)) (node (lf 11216124826914795126800) (lf 8412634130898297126964) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 696403) (lf 134699301470216) (lf 696403) (lf 696403)) (node (lf 3113076) (lf 1130522267282505802) (lf 3113076) (lf 3113076))) (node (node (lf 5972877321) (lf 15033491552) (lf 999895880608120864) (lf 5972877321)) (node (lf 105015911276699) (lf 1117015860944044086) (lf 105015911276699) (lf 105015911276699)) (node (lf 1794139) (lf 137999849668628) (lf 1794139) (lf 1794139)) (node (lf 3457325) (lf 999873890375434248) (lf 3457325) (lf 3457325))) (node (node (lf 6509830173) (lf 837755299711893532) (lf 7969849220534656024624) (lf 6509830173)) (node (lf 125907840311491) (lf 136352327729216) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029942616103) (lf 134701985955872) (lf 61029942616103) (lf 61029942616103)) (node (lf 3490139) (lf 76972793430028) (lf 3490139) (lf 3490139)))) (node (node (node (lf 882795696314450053) (lf 1026915282369413164) (lf 792726996127137812) (lf 882795696314450053)) (node (lf 837764100167843978) (lf 981879283881033772) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 13758980237) (lf 1117012562409242714) (lf 13758980237) (lf 13758980237)) (node (lf 13651122103079349665842) (lf 1103503966308384816) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1695879) (lf 12483387450) (lf 7305766419586253045782) (lf 1695879)) (node (lf 132504104607889) (lf 8412724202890844700724) (lf 132504104607889) (lf 132504104607889)) (node (lf 102762974708232082422267924) (lf 1103490769484300296) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3482023) (lf 5682227753418909384712) (lf 3482023) (lf 3482023))) (node (node (lf 85232590957989897410068490) (lf 15435874315) (lf 108858631045152) (lf 85232590957989897410068490)) (node (lf 106115691405471) (lf 864793390150582330) (lf 106115691405471) (lf 106115691405471)) (node (lf 6510338139) (lf 16442523668) (lf 6510338139) (lf 6510338139)) (node (lf 3506487) (lf 7305676339897124077576) (lf 3506487) (lf 3506487))) (node (node (lf 11476983971) (lf 112160655638556) (lf 122058139566174) (lf 11476983971)) (node (lf 8412670172896167501956) (lf 8486529204579442917448) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1071983720075411622) (lf 16442523680) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3359079) (lf 101164465258508) (lf 3359079) (lf 3359079)))) (node (node (node (lf 106507) (lf 954862086377865268) (lf 972888576092618772) (lf 106507)) (node (lf 130303739076749) (lf 1080958476085968940) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695943) (lf 126459138850916) (lf 1695943) (lf 1695943)) (node (lf 9224480056518695862450) (lf 138004682702958) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1187977) (lf 981894679258415176) (lf 8781559988681230073878) (lf 1187977)) (node (lf 1387172460461703204) (lf 136351522422836) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 12618104422856315781142) (lf 1130488178260787212) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 3260687) (lf 999873890375335944) (lf 3260687) (lf 3260687))) (node (node (lf 18143888236565) (lf 7527046286976412385308) (lf 8781541981979301953572) (lf 18143888236565)) (node (lf 12953567408) (lf 9150611983537613340730) (lf 12953567408) (lf 12953567408)) (node (lf 1585320401457315872) (lf 1130507970141470742) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3473729) (lf 7969849198544423469064) (lf 3473729) (lf 3473729))) (node (node (lf 125906229436579) (lf 9150611967044938924060) (lf 7969885260326791331908) (lf 125906229436579)) (node (lf 57730333745223) (lf 8486457149184428113996) (lf 57730333745223) (lf 57730333745223)) (node (lf 13282196226605860044872) (lf 1103500666968145956) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3391859) (lf 7453340366678639755276) (lf 3391859) (lf 3391859)))))) (node (node (node (node (node (lf 155653) (lf 3375481) (lf 8781623033578455236620) (lf 155653)) (node (lf 15369412773) (lf 126454307012636) (lf 7969903275824812474438) (lf 15369412773)) (node (lf 57729259970569) (lf 9150593979034708475980) (lf 57729259970569) (lf 57729259970569)) (node (lf 58830516477995) (lf 1103512761596231716) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1269899) (lf 1035926879402246196) (lf 693636808134836246) (lf 1269899)) (node (lf 1062946280693858444) (lf 136350985551916) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040714443) (lf 131956697071716) (lf 16040714443) (lf 16040714443)) (node (lf 958517) (lf 1103500668712976446) (lf 958517) (lf 958517))) (node (node (lf 1812127763) (lf 981896874993221643) (lf 738675003700281370) (lf 1812127763)) (node (lf 1098979476296319140) (lf 102261695397942) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8120901717) (lf 1130494775330652172) (lf 8120901717) (lf 8120901717)) (node (lf 3424537) (lf 6272568599774962565128) (lf 3424537) (lf 3424537))) (node (node (lf 1279039888305635340) (lf 8486276978811053899804) (lf 972878685722574886) (lf 1279039888305635340)) (node (lf 5033746499) (lf 12483117114) (lf 5033746499) (lf 5033746499)) (node (lf 1859683) (lf 1103492969447112726) (lf 1859683) (lf 1859683)) (node (lf 3178821) (lf 7969876220142187741192) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1138823) (lf 3383707) (lf 738675003700232212) (lf 1138823)) (node (lf 12416589991) (lf 1080958476085542956) (lf 12416589991) (lf 12416589991)) (node (lf 58829174317131) (lf 8412724220483030745172) (lf 58829174317131) (lf 58829174317131)) (node (lf 110620845065368920025317422) (lf 1130534359494672422) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 95118293049477) (lf 112159246352438) (lf 6493992586751244533782) (lf 95118293049477)) (node (lf 11745452199) (lf 9150449850652492824628) (lf 11745452199) (lf 11745452199)) (node (lf 16175079625) (lf 138000521404464) (lf 16175079625) (lf 16175079625)) (node (lf 1693419988264583272) (lf 1103512763743715396) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1237015) (lf 1026940570868416602) (lf 8781541976481743814682) (lf 1237015)) (node (lf 16711622837) (lf 981901273039798326) (lf 16711622837) (lf 16711622837)) (node (lf 8120967257) (lf 137998105378828) (lf 8120967257) (lf 8120967257)) (node (lf 3195173) (lf 7453178234893030866952) (lf 3195173) (lf 3195173))) (node (node (lf 4228112407) (lf 954848888547098652) (lf 7453340383171314171946) (lf 4228112407)) (node (lf 55531042021443) (lf 123158187999296) (lf 55531042021443) (lf 55531042021443)) (node (lf 13134604255219358924836) (lf 1130511268944838682) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3473749) (lf 738667307118788620) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1409392645) (lf 1116978478555529244) (lf 107756703186964) (lf 1409392645)) (node (lf 58827831894059) (lf 109962706092076) (lf 58827831894059) (lf 58827831894059)) (node (lf 981896882577490058) (lf 9150666041026793046100) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16175194289) (lf 1103512761998884906) (lf 16175194289) (lf 16175194289))) (node (node (lf 81605370723245044590002182) (lf 864793387331960839) (lf 7453277321781414592534) (lf 81605370723245044590002182)) (node (lf 16174686383) (lf 8265096207105371308084) (lf 16174686383) (lf 16174686383)) (node (lf 14698586323) (lf 1130494775062216712) (lf 14698586323) (lf 14698586323)) (node (lf 3187075) (lf 1103503968992739416) (lf 3187075) (lf 3187075))) (node (node (lf 1261056276323024916) (lf 1080989264223535204) (lf 12348882976) (lf 1261056276323024916)) (node (lf 1126002723126591642) (lf 15301640246) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1558297154224275530) (lf 16845832212) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260721) (lf 7305649318299359805448) (lf 3260721) (lf 3260721))) (node (node (lf 87046201075363972919820304) (lf 8486367050803601473564) (lf 891817192172601406) (lf 87046201075363972919820304)) (node (lf 117111478853765) (lf 112163608428616) (lf 117111478853765) (lf 117111478853765)) (node (lf 65428391780391) (lf 138001460477984) (lf 65428391780391) (lf 65428391780391)) (node (lf 3375457) (lf 6272568601973985820684) (lf 3375457) (lf 3375457)))) (node (node (node (lf 581639) (lf 1116987274916986924) (lf 108863999754260) (lf 581639)) (node (lf 24741897609229) (lf 1008900881645305900) (lf 24741897609229) (lf 24741897609229)) (node (lf 15906480269) (lf 9150612004428334268512) (lf 15906480269) (lf 15906480269)) (node (lf 2007219) (lf 1130534360165761072) (lf 2007219) (lf 2007219))) (node (node (lf 1187857) (lf 1035933476740448320) (lf 7305793441184017317910) (lf 1187857)) (node (lf 3557187619) (lf 1026919678201331764) (lf 3557187619) (lf 3557187619)) (node (lf 134154915848402) (lf 1130522262853320712) (lf 134154915848402) (lf 134154915848402)) (node (lf 3211529) (lf 7305541231908302716936) (lf 3211529) (lf 3211529))) (node (node (lf 120407060603027) (lf 1138794) (lf 118754235842592) (lf 120407060603027)) (node (lf 105565935485086) (lf 8412670162993851039802) (lf 105565935485086) (lf 105565935485086)) (node (lf 123710025195727) (lf 137998775877654) (lf 123710025195727) (lf 123710025195727)) (node (lf 3473723) (lf 7453277314084833198088) (lf 3473723) (lf 3473723))) (node (node (lf 8338730055520019054755) (lf 981870487788011548) (lf 7453376422963449479230) (lf 8338730055520019054755)) (node (lf 98531217785703672605851654) (lf 8855473093253559795784) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755045) (lf 1130496975964553252) (lf 66527500755045) (lf 66527500755045)) (node (lf 3441003) (lf 76972793528332) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 548871) (lf 3473785) (lf 747680004065902612) (lf 548871)) (node (lf 8412526040113556504708) (lf 136349911810076) (lf 972886378143219782) (lf 8412526040113556504708)) (node (lf 119310502125765) (lf 9150611993433217990732) (lf 119310502125765) (lf 119310502125765)) (node (lf 16175177957) (lf 138001058676774) (lf 16175177957) (lf 16175177957))) (node (node (lf 24740957921293) (lf 1116991672695062580) (lf 765694402843901974) (lf 24740957921293)) (node (lf 4228259887) (lf 981883680853508148) (lf 4228259887) (lf 4228259887)) (node (lf 13893214409) (lf 15435907174) (lf 13893214409) (lf 13893214409)) (node (lf 2007221) (lf 138001460822078) (lf 2007221) (lf 2007221))) (node (node (lf 14161207443) (lf 1117004866834595916) (lf 101165404782618) (lf 14161207443)) (node (lf 34638307680295) (lf 954868679756480566) (lf 34638307680295) (lf 34638307680295)) (node (lf 794713) (lf 1130500272888872972) (lf 794713) (lf 794713)) (node (lf 3195163) (lf 7231799291609604079624) (lf 3195163) (lf 3195163))) (node (node (lf 1286298) (lf 94568469331996) (lf 855775195645329446) (lf 1286298)) (node (lf 13356277955) (lf 9150503900445091135552) (lf 13356277955) (lf 13356277955)) (node (lf 7181459523) (lf 1130525562327777302) (lf 7181459523) (lf 7181459523)) (node (lf 3293511) (lf 7969885227341442498568) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1204363) (lf 810733704162213916) (lf 101165404733460) (lf 1204363)) (node (lf 11879620745) (lf 7379535393577343860780) (lf 11879620745) (lf 11879620745)) (node (lf 58829979639883) (lf 9150593983432754987092) (lf 58829979639883) (lf 58829979639883)) (node (lf 131957436235950) (lf 855777395541000234) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 6346382602072256233604) (lf 119852807667723) (lf 7305658333195195957270) (lf 6346382602072256233604)) (node (lf 16040452263) (lf 8043681235024925491252) (lf 16040452263) (lf 16040452263)) (node (lf 1080987069697327304) (lf 1103458883646619656) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 136905708437720) (lf 1130522267014070342) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10134634630) (lf 119856096428122) (lf 91266444738592) (lf 10134634630)) (node (lf 34638576115739) (lf 1117009263874179126) (lf 34638576115739) (lf 34638576115739)) (node (lf 136904298930377) (lf 137998775795732) (lf 136904298930377) (lf 136904298930377)) (node (lf 3227943) (lf 765686706262507528) (lf 3227943) (lf 3227943))) (node (node (lf 12819095707) (lf 1035913683047727132) (lf 8781505956480817807402) (lf 12819095707)) (node (lf 55531042086981) (lf 1035933474525855808) (lf 55531042086981) (lf 55531042086981)) (node (lf 1099008066820260004) (lf 134700510019610) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3408215) (lf 101164465160204) (lf 3408215) (lf 3408215)))) (node (node (node (lf 4630814725) (lf 810742500255236140) (lf 122052099178516) (lf 4630814725)) (node (lf 90068884532267569981440010) (lf 8043735273822407524396) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 182524098199620) (lf 123159932829786) (lf 182524098199620) (lf 182524098199620)) (node (lf 958547) (lf 1130507971886301232) (lf 958547) (lf 958547))) (node (node (lf 1433745) (lf 981886979388424203) (lf 891813891356016662) (lf 1433745)) (node (lf 16174686381) (lf 9150539922645040398388) (lf 16174686381) (lf 16174686381)) (node (lf 14698569875) (lf 1130500272620437512) (lf 14698569875) (lf 14698569875)) (node (lf 3252619) (lf 134705073422430) (lf 3252619) (lf 3252619))) (node (node (lf 1269787) (lf 15301640203) (lf 1071961172301299744) (lf 1269787)) (node (lf 35738356211759) (lf 868406) (lf 35738356211759) (lf 35738356211759)) (node (lf 122610245066907) (lf 134703462531092) (lf 122610245066907) (lf 122610245066907)) (node (lf 3424565) (lf 7231871349203642138632) (lf 3424565) (lf 3424565))) (node (node (lf 2886000675) (lf 8043681221830785957916) (lf 972886383511928902) (lf 2886000675)) (node (lf 125907840311429) (lf 9150539933640156676168) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407143526567) (lf 138001997414432) (lf 131407143526567) (lf 131407143526567)) (node (lf 3514795) (lf 693631310576697356) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1630343) (lf 98959670804491) (lf 999903577189629972) (lf 1630343)) (node (lf 1351106279510409228) (lf 8486529189186280128556) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5302214727) (lf 15033253984) (lf 5302214727) (lf 5302214727)) (node (lf 2023603) (lf 138001998348358) (lf 2023603) (lf 2023603))) (node (node (lf 2214731785) (lf 1116998268757737483) (lf 7969885235038023893014) (lf 2214731785)) (node (lf 12550840499) (lf 8855473082258443518004) (lf 12550840499) (lf 12550840499)) (node (lf 6376071239) (lf 137997836943368) (lf 6376071239) (lf 6376071239)) (node (lf 3178765) (lf 74768938336264) (lf 3178765) (lf 3178765))) (node (node (lf 120409073868947) (lf 16643981319) (lf 7305676355290286866468) (lf 120409073868947)) (node (lf 1441187619047604256) (lf 116560715481146) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123160269373598) (lf 1130496975025029142) (lf 123160269373598) (lf 123160269373598)) (node (lf 3244351) (lf 882806691161735176) (lf 3244351) (lf 3244351))) (node (node (lf 55528894341157) (lf 8486511165991677591580) (lf 909831585313407038) (lf 55528894341157)) (node (lf 1035937878814244998) (lf 1117002666804592712) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 66527500755017) (lf 138001058660388) (lf 66527500755017) (lf 66527500755017)) (node (lf 3342703) (lf 7305676342096147333132) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 548883) (lf 3219847) (lf 855766396733407252) (lf 548883)) (node (lf 10847144912193109417990) (lf 8043591158634331406380) (lf 8191327257303536304202) (lf 10847144912193109417990)) (node (lf 119310502125705) (lf 1117004865827848268) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906676909) (lf 1103490771497566246) (lf 15906676909) (lf 15906676909))) (node (node (lf 80999653353768227677749252) (lf 12080701492) (lf 882787994900365334) (lf 80999653353768227677749252)) (node (lf 7449468971) (lf 1080962874132054068) (lf 7449468971) (lf 7449468971)) (node (lf 16174932169) (lf 1117024657037197418) (lf 16174932169) (lf 16174932169)) (node (lf 8121147447) (lf 1130512371275055172) (lf 8121147447) (lf 8121147447))) (node (node (lf 29139004465171) (lf 1008922871206674439) (lf 7010501423015074758682) (lf 29139004465171)) (node (lf 65425170161703) (lf 981894675969933366) (lf 65425170161703) (lf 65425170161703)) (node (lf 53332287332425) (lf 1130511268005314572) (lf 53332287332425) (lf 53332287332425)) (node (lf 3391773) (lf 8191029983444245594120) (lf 3391773) (lf 3391773))) (node (node (lf 1302559) (lf 8412526031313100505116) (lf 8781559997477323096102) (lf 1302559)) (node (lf 13624729795) (lf 9150539929242110165056) (lf 13624729795) (lf 13624729795)) (node (lf 15504007363) (lf 137999044313114) (lf 15504007363) (lf 15504007363)) (node (lf 3260747) (lf 8191264170624869285896) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1597587) (lf 900805696441352220) (lf 972862187813158932) (lf 1597587)) (node (lf 96768164659336) (lf 8265006130714777223212) (lf 96768164659336) (lf 96768164659336)) (node (lf 99740291233317385855918090) (lf 8855464092651374805076) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407076245678) (lf 1103490771766001706) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 7527046286980775231620) (lf 126453166161974) (lf 6494019608349008805910) (lf 7527046286980775231620)) (node (lf 62126769446957) (lf 9150485879449511854132) (lf 62126769446957) (lf 62126769446957)) (node (lf 1080987069697294480) (lf 1103464381204840456) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 136905573990584) (lf 1103512763877933126) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 5972877333) (lf 14630871130) (lf 855780690384781344) (lf 5972877333)) (node (lf 1414164371814629402) (lf 14630469686) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 136354006204616) (lf 134701180551188) (lf 136354006204616) (lf 136354006204616)) (node (lf 3195179) (lf 891787497707929608) (lf 3195179) (lf 3195179))) (node (node (lf 14966841503) (lf 7379535384781250838556) (lf 8781623050071129653290) (lf 14966841503)) (node (lf 117111478853827) (lf 12885770304) (lf 117111478853827) (lf 117111478853827)) (node (lf 1892455) (lf 134701314785312) (lf 1892455) (lf 1892455)) (node (lf 3391835) (lf 909804095509004300) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11074117765) (lf 954857688331354156) (lf 90166933094420) (lf 11074117765)) (node (lf 6862972516324592599178) (lf 9150539918246993887276) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 182524098150412) (lf 9150621008329054142554) (lf 182524098150412) (lf 182524098150412)) (node (lf 811091) (lf 1103492971191943216) (lf 811091) (lf 811091))) (node (node (lf 1695883) (lf 1080966174479351866) (lf 101165136936982) (lf 1695883)) (node (lf 12953460881) (lf 981883681927544884) (lf 12953460881) (lf 12953460881)) (node (lf 48933972254741) (lf 1130507969201946632) (lf 48933972254741) (lf 48933972254741)) (node (lf 3318163) (lf 138004682096744) (lf 3318163) (lf 3318163))) (node (node (lf 85231410240267290920763402) (lf 1117019160485757030) (lf 909835981346619424) (lf 85231410240267290920763402)) (node (lf 11732417495893935505438) (lf 7379562422871689527354) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1126021967331803290) (lf 138003205521428) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3359031) (lf 747672311913824264) (lf 3359031) (lf 3359031))) (node (node (lf 11476967587) (lf 8412634117704157593628) (lf 999917876880851032) (lf 11476967587)) (node (lf 8412634141899923931268) (lf 119860189937736) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805189808295) (lf 138003205521440) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457381) (lf 7010456379322219577356) (lf 3457381) (lf 3457381)))) (node (node (node (lf 13490069641) (lf 900818890580885556) (lf 972886377069330452) (lf 13490069641)) (node (lf 130303739125901) (lf 8855473077860397006892) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449731143) (lf 1035953265735155812) (lf 7449731143) (lf 7449731143)) (node (lf 1859795) (lf 16443179112) (lf 1859795) (lf 1859795))) (node (node (lf 11879456909) (lf 12885426187) (lf 7969903249436533407766) (lf 11879456909)) (node (lf 12550824083) (lf 12080463924) (lf 12550824083) (lf 12550824083)) (node (lf 7986733127) (lf 137998104690700) (lf 7986733127) (lf 7986733127)) (node (lf 3162383) (lf 891787497707831304) (lf 3162383) (lf 3162383))) (node (node (lf 8043618171440365453450) (lf 6641602571436743295004) (lf 8191237164420267802660) (lf 8043618171440365453450)) (node (lf 106115691389105) (lf 8412724206189379584058) (lf 106115691389105) (lf 106115691389105)) (node (lf 1843297) (lf 134702523662358) (lf 1843297) (lf 1843297)) (node (lf 3375425) (lf 7231979435594699227144) (lf 3375425) (lf 3375425))) (node (node (lf 12148056227) (lf 123155772080156) (lf 999903577860980798) (lf 12148056227)) (node (lf 48933166964805) (lf 136352864600136) (lf 48933166964805) (lf 48933166964805)) (node (lf 66528037642313) (lf 1103490771363348516) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457393) (lf 792710507210866700) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1138821) (lf 3441021) (lf 972859988789870612) (lf 1138821)) (node (lf 1035923583015338118) (lf 98967589650476) (lf 1071975465952804952) (lf 1035923583015338118)) (node (lf 14564270217) (lf 8265123246295321624660) (lf 14564270217) (lf 14564270217)) (node (lf 62129856929895) (lf 1130525563401519142) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 95117487743109) (lf 105557411676171) (lf 999881586956828694) (lf 95117487743109)) (node (lf 11879702699) (lf 837768493851426868) (lf 11879702699) (lf 11879702699)) (node (lf 13758963857) (lf 137998105485324) (lf 13758963857) (lf 13758963857)) (node (lf 16712130791) (lf 1103503967650562116) (lf 16712130791) (lf 16712130791))) (node (node (lf 3556941829) (lf 1117009264881107028) (lf 7969759136447480545306) (lf 3556941829)) (node (lf 11437512784544503578646) (lf 954875276826345526) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5973385289) (lf 1130514566540247052) (lf 5973385289) (lf 5973385289)) (node (lf 3211553) (lf 6051225685288554807304) (lf 3211553) (lf 3211553))) (node (node (lf 6375612447) (lf 98966515908636) (lf 792726999885283370) (lf 6375612447)) (node (lf 15235375299) (lf 8412724209487914467392) (lf 15235375299) (lf 15235375299)) (node (lf 57731139018789) (lf 1130500273828397082) (lf 57731139018789) (lf 57731139018789)) (node (lf 3490125) (lf 1071931485487693832) (lf 3490125) (lf 3490125)))) (node (node (node (lf 872488965) (lf 981870486713761803) (lf 93461307195412) (lf 872488965)) (node (lf 1400875) (lf 105564659515436) (lf 1400875) (lf 1400875)) (node (lf 120410416439491) (lf 9150621005030519259220) (lf 120410416439491) (lf 120410416439491)) (node (lf 1657386792662138928) (lf 1130522265135022122) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 647185) (lf 136348502523958) (lf 7969759134248457289750) (lf 647185)) (node (lf 91882494649641645491191824) (lf 918833287144243252) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 6107603027) (lf 137997836353544) (lf 6107603027) (lf 6107603027)) (node (lf 2056429) (lf 1130525565817438282) (lf 2056429) (lf 2056429))) (node (node (lf 2214764553) (lf 15033171979) (lf 96764002959392) (lf 2214764553)) (node (lf 105015911211163) (lf 15033172022) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232909905995) (lf 138000118136852) (lf 52232909905995) (lf 52232909905995)) (node (lf 3522861) (lf 74773770272776) (lf 3522861) (lf 3522861))) (node (node (lf 53330676293661) (lf 102265050841116) (lf 8191210149419573297200) (lf 53330676293661)) (node (lf 125908377182403) (lf 8043699260418551283784) (lf 125908377182403) (lf 125908377182403)) (node (lf 65427989127207) (lf 138000520839200) (lf 65427989127207) (lf 65427989127207)) (node (lf 3539291) (lf 1071933684510261260) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1105927) (lf 1035922481624170540) (lf 972870983906312212) (lf 1105927)) (node (lf 837765199679471754) (lf 9150566939844758159404) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 112713566560397) (lf 14630600794) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023669) (lf 1130525564072607792) (lf 2023669) (lf 2023669))) (node (node (lf 1433759) (lf 900825487919087680) (lf 7453340372176197894166) (lf 1433759)) (node (lf 8855301943827497320592) (lf 1008905279691817012) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 12544308434414017740820) (lf 1130512367248523272) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3514795) (lf 630578716770140168) (lf 3514795) (lf 3514795))) (node (node (lf 87421711769747) (lf 15436177510) (lf 1071965570347876384) (lf 87421711769747)) (node (lf 864796144299262110) (lf 105565599039546) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 53332690034719) (lf 16845176852) (lf 53332690034719) (lf 53332690034719)) (node (lf 3522871) (lf 7453250292487068925960) (lf 3522871) (lf 3522871))) (node (node (lf 12013854883) (lf 8412670146501176623132) (lf 130854232637544) (lf 12013854883)) (node (lf 1630279) (lf 1026930673317609544) (lf 1630279) (lf 1630279)) (node (lf 1108012517094375590) (lf 16845176864) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3228009) (lf 855760899175350284) (lf 3228009) (lf 3228009)))) (node (node (node (lf 221195) (lf 981883680853491723) (lf 111057654333460) (lf 221195)) (node (lf 792728653582860428) (lf 1116987273641803820) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1827023) (lf 1080989262411546724) (lf 1827023) (lf 1827023)) (node (lf 2007157) (lf 1130511271360757822) (lf 2007157) (lf 2007157))) (node (node (lf 1450129) (lf 1026930675263766600) (lf 8191327228716233981974) (lf 1450129)) (node (lf 1387172460461703188) (lf 864793387331960886) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 12618104419557378146326) (lf 137998104789004) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 3293455) (lf 74773770174472) (lf 3293455) (lf 3293455))) (node (node (lf 18143888236557) (lf 7822194192156302082076) (lf 8781623046772594769956) (lf 18143888236557)) (node (lf 12953518256) (lf 125356808634426) (lf 12953518256) (lf 12953518256)) (node (lf 193520556818464) (lf 1103489670912180246) (lf 193520556818464) (lf 193520556818464)) (node (lf 3506497) (lf 8191210127429340741640) (lf 3506497) (lf 3506497))) (node (node (lf 12148121765) (lf 125354795368476) (lf 891820485338775620) (lf 12148121765)) (node (lf 48933166964745) (lf 9150539935839179931724) (lf 48933166964745) (lf 48933166964745)) (node (lf 13282196226605860028488) (lf 1103503965503078436) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3424627) (lf 8191210129628363997196) (lf 3424627) (lf 3424627)))))) (node (node (node (node (node (lf 286725) (lf 3408249) (lf 693636807732150292) (lf 286725)) (node (lf 15369281669) (lf 1116978477548781596) (lf 8191264204709729747014) (lf 15369281669)) (node (lf 57730333745161) (lf 123158993305676) (lf 57730333745161) (lf 57730333745161)) (node (lf 1630363545429098570) (lf 1130534359360454692) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1400971) (lf 98965375500340) (lf 6272586621870053474326) (lf 1400971)) (node (lf 1433647) (lf 900818886352879668) (lf 1433647) (lf 1433647)) (node (lf 14966972615) (lf 136354743648356) (lf 14966972615) (lf 14966972615)) (node (lf 2040053) (lf 1130522266477199422) (lf 2040053) (lf 2040053))) (node (node (lf 5570256915) (lf 1026932874287022156) (lf 747682203089240090) (lf 5570256915)) (node (lf 134152768102578) (lf 1116994970222805046) (lf 134152768102578) (lf 134152768102578)) (node (lf 729173) (lf 1103475376589717516) (lf 729173) (lf 729173)) (node (lf 3490073) (lf 6493929528659879837704) (lf 3490073) (lf 3490073))) (node (node (lf 1279038238836817932) (lf 774704904928591900) (lf 1071957877524906022) (lf 1279038238836817932)) (node (lf 5570650179) (lf 131953878499386) (lf 5570650179) (lf 5570650179)) (node (lf 6913040483) (lf 1130514567211335702) (lf 6913040483) (lf 6913040483)) (node (lf 3162439) (lf 8191237149027105013768) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1204359) (lf 136348770959367) (lf 747682203089190932) (lf 1204359)) (node (lf 11879637129) (lf 1116987273641377836) (lf 11879637129) (lf 11879637129)) (node (lf 50032947060803) (lf 8486511196778003169364) (lf 50032947060803) (lf 50032947060803)) (node (lf 13503521126143398363182) (lf 1103478677137915946) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 112710479093893) (lf 116557292929078) (lf 7305649325995941199894) (lf 112710479093893)) (node (lf 12819226795) (lf 105565196386356) (lf 12819226795) (lf 12819226795)) (node (lf 15101141137) (lf 138001460928574) (lf 15101141137) (lf 15101141137)) (node (lf 1693419988264583256) (lf 1130534361507938372) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 450583) (lf 1026940568519524363) (lf 90166933094432) (lf 450583)) (node (lf 16711688377) (lf 1008922871206674486) (lf 16711688377) (lf 16711688377)) (node (lf 123709622493385) (lf 1103512759985618956) (lf 123709622493385) (lf 123709622493385)) (node (lf 3227941) (lf 8191047997842755108872) (lf 3227941) (lf 3227941))) (node (node (lf 6375596055) (lf 981870486713974812) (lf 7969849217236121141290) (lf 6375596055)) (node (lf 46734412161093) (lf 1026926275271098432) (lf 46734412161093) (lf 46734412161093)) (node (lf 125909316706469) (lf 1130512368456482842) (lf 125909316706469) (lf 125909316706469)) (node (lf 3490133) (lf 747674506507747340) (lf 3490133) (lf 3490133)))) (node (node (node (lf 2483134469) (lf 1116978477548142603) (lf 108856349032468) (lf 2483134469)) (node (lf 90067113590792198824411146) (lf 918828889097732140) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 981897982089117834) (lf 131955623329876) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175177905) (lf 1130534359763107882) (lf 16175177905) (lf 16175177905))) (node (node (lf 1187979) (lf 864793392365174842) (lf 7969786155846221561878) (lf 1187979)) (node (lf 132504104607919) (lf 8412670159695316156468) (lf 132504104607919) (lf 132504104607919)) (node (lf 14295916739) (lf 1103475376321282056) (lf 14295916739) (lf 14295916739)) (node (lf 3195139) (lf 134704670769240) (lf 3195139) (lf 3195139))) (node (node (lf 1261056275651919880) (lf 1117018060974129252) (lf 882809985133166624) (lf 1261056275651919880)) (node (lf 9224227823600260169882) (lf 126450951569462) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1558297154224275482) (lf 134702925594644) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3309873) (lf 8191093033839028895752) (lf 3309873) (lf 3309873))) (node (node (lf 1335331) (lf 8855301932278463594524) (lf 972881985465417790) (lf 1335331)) (node (lf 125907571875973) (lf 8043735289215570313288) (lf 125907571875973) (lf 125907571875973)) (node (lf 61029808136231) (lf 134703328296992) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408225) (lf 6493929530858903093260) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1122439) (lf 11543085063) (lf 118759604551700) (lf 1122439)) (node (lf 26941055082509) (lf 8855446056262632734764) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886822541) (lf 125359358771296) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056439) (lf 138001461477438) (lf 2056439) (lf 2056439))) (node (node (lf 1140957193) (lf 105560230330375) (lf 7453367393773962166294) (lf 1140957193)) (node (lf 3557187603) (lf 8855464075059188760628) (lf 3557187603) (lf 3557187603)) (node (lf 134154714497220) (lf 1103503963624030216) (lf 134154714497220) (lf 134154714497220)) (node (lf 3227913) (lf 8190984947447971807240) (lf 3227913) (lf 3227913))) (node (node (lf 120409073885339) (lf 1117024658043895920) (lf 122052770775072) (lf 120409073885339)) (node (lf 105015844126878) (lf 954865382698156090) (lf 105015844126878) (lf 105015844126878)) (node (lf 123710025195679) (lf 1130493676490096662) (lf 123710025195679) (lf 123710025195679)) (node (lf 3506491) (lf 7969786148149640167432) (lf 3506491) (lf 3506491))) (node (node (lf 1351717) (lf 9150566931048665137180) (lf 8191246185913173721150) (lf 1351717)) (node (lf 127007083520195) (lf 9150620998433449492552) (lf 127007083520195) (lf 127007083520195)) (node (lf 57731273498697) (lf 1103478676735262756) (lf 57731273498697) (lf 57731273498697)) (node (lf 3457387) (lf 7305649320498383061004) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 286731) (lf 3506553) (lf 765694402843820052) (lf 286731)) (node (lf 1368103) (lf 810742494550982700) (lf 999907975907491910) (lf 1368103)) (node (lf 110514274869385) (lf 125358016593996) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175177933) (lf 1130507971215212582) (lf 16175177933) (lf 16175177933))) (node (node (lf 42333143965709) (lf 1116991671687872523) (lf 792716001010778134) (lf 42333143965709)) (node (lf 7449485359) (lf 1008905279020384308) (lf 7449485359) (lf 7449485359)) (node (lf 15101190349) (lf 9150666050922397696102) (lf 15101190349) (lf 15101190349)) (node (lf 2023543) (lf 1071961172771455038) (lf 2023543) (lf 2023543))) (node (node (lf 12013756563) (lf 1117004867103031372) (lf 855768595756744730) (lf 12013756563)) (node (lf 34638307680279) (lf 1080969471201902646) (lf 34638307680279) (lf 34638307680279)) (node (lf 8120901705) (lf 1103486371706159116) (lf 8120901705) (lf 8120901705)) (node (lf 3244315) (lf 7305586267904576503816) (lf 3244315) (lf 3244315))) (node (node (lf 10537353356) (lf 7084360458003596869660) (lf 8781505954281794551846) (lf 10537353356)) (node (lf 13624713411) (lf 112163071557696) (lf 13624713411) (lf 13624713411)) (node (lf 15504023779) (lf 134700241584150) (lf 15504023779) (lf 15504023779)) (node (lf 3457353) (lf 8191246156226359771144) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1335435) (lf 85770967105564) (lf 855768595756695572) (lf 1335435)) (node (lf 12416491657) (lf 8043618180232095678508) (lf 12416491657) (lf 12416491657)) (node (lf 58829979607107) (lf 123159530176596) (lf 58829979607107) (lf 58829979607107)) (node (lf 1080995317645164718) (lf 1130507971483648042) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 7526974222789667537028) (lf 125353386082358) (lf 7453232285785140805654) (lf 7526974222789667537028)) (node (lf 16040583343) (lf 8265042163909842763828) (lf 16040583343) (lf 16040583343)) (node (lf 1008919579920498832) (lf 1130480481410842632) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 136905708437688) (lf 1130525565549002822) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10604437638) (lf 1117012563684425818) (lf 891806189405683744) (lf 10604437638)) (node (lf 34638576050203) (lf 14227767350) (lf 34638576050203) (lf 34638576050203)) (node (lf 1117015867454554312) (lf 137999044263956) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3309863) (lf 792708304429383688) (lf 3309863) (lf 3309863))) (node (node (lf 14966579355) (lf 85769020948508) (lf 7969876238833885413418) (lf 14966579355)) (node (lf 55531042021381) (lf 126456722931776) (lf 55531042021381) (lf 55531042021381)) (node (lf 1099004218327990436) (lf 137999044902938) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3424599) (lf 855760899175251980) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9463472261) (lf 94567328563244) (lf 6979584020) (lf 9463472261)) (node (lf 102816082665643) (lf 8265096202707324796972) (lf 102816082665643) (lf 102816082665643)) (node (lf 1495237412451287052) (lf 9150612001129799385178) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 974947) (lf 1130511270421233712) (lf 974947) (lf 974947))) (node (node (lf 1695889) (lf 981886982677020730) (lf 909828289865531414) (lf 1695889)) (node (lf 106114751766673) (lf 116560312827956) (lf 106114751766673) (lf 106114751766673)) (node (lf 981901281160872082) (lf 134702523547656) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3260675) (lf 138003608305758) (lf 3260675) (lf 3260675))) (node (node (lf 50029725442067) (lf 15301959780) (lf 891820483057057824) (lf 50029725442067)) (node (lf 34638576148527) (lf 1117024657037197366) (lf 34638576148527) (lf 34638576148527)) (node (lf 122610245001371) (lf 138001997414420) (lf 122610245001371) (lf 122610245001371)) (node (lf 3473717) (lf 7305658325498614562824) (lf 3473717) (lf 3473717))) (node (node (lf 3422871587) (lf 900805694495195164) (lf 108864000032838) (lf 3422871587)) (node (lf 125908377182341) (lf 116561655005256) (lf 125908377182341) (lf 125908377182341)) (node (lf 135805726941383) (lf 134703730999328) (lf 135805726941383) (lf 135805726941383)) (node (lf 3375461) (lf 6125012663782550487052) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1122313) (lf 98965375074356) (lf 104460584468500) (lf 1122313)) (node (lf 97318390292645) (lf 1026915280154820652) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989323) (lf 9150666047623862812768) (lf 6375989323) (lf 6375989323)) (node (lf 2056419) (lf 138002266783818) (lf 2056419) (lf 2056419))) (node (node (lf 3288473609) (lf 1116998270033264704) (lf 8191246163922941165590) (lf 3288473609)) (node (lf 12148170915) (lf 9150620987438333214772) (lf 12148170915) (lf 12148170915)) (node (lf 6376071191) (lf 1103512759717183496) (lf 6376071191) (lf 6376071191)) (node (lf 3195149) (lf 792708304429285384) (lf 3195149) (lf 3195149))) (node (node (lf 6862900449933387776138) (lf 16644104312) (lf 765702103586127908) (lf 6862900449933387776138)) (node (lf 175926223028272) (lf 8412697184591615311930) (lf 175926223028272) (lf 175926223028272)) (node (lf 1008928926708908190) (lf 1103478675795738646) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3277119) (lf 891813890416492552) (lf 3277119) (lf 3277119))) (node (node (lf 10773132750418740527108) (lf 1008892085552283676) (lf 8191327250706466537534) (lf 10773132750418740527108)) (node (lf 1035941177416278150) (lf 13422641224) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 66528037642341) (lf 1103486373316771876) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375473) (lf 8191120057635816423436) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 548899) (lf 3375485) (lf 882787994900283412) (lf 548899)) (node (lf 88859811120685952352403462) (lf 8412526040109193527340) (lf 8781623067663315697738) (lf 88859811120685952352403462)) (node (lf 14564270277) (lf 13691076684) (lf 14564270277) (lf 14564270277)) (node (lf 15906480301) (lf 1130512369261789222) (lf 15906480301) (lf 15906480301))) (node (node (lf 81000833945388945089052676) (lf 12080021515) (lf 891795194289324054) (lf 81000833945388945089052676)) (node (lf 4228243495) (lf 1116991671687888948) (lf 4228243495) (lf 4228243495)) (node (lf 16175079631) (lf 16107044970) (lf 16175079631) (lf 16175079631)) (node (lf 974951) (lf 1103492972534120516) (lf 974951) (lf 974951))) (node (node (lf 46732801122323) (lf 1008922871206674443) (lf 7010510430214329516058) (lf 46732801122323)) (node (lf 65425170161687) (lf 109958276907062) (lf 65425170161687) (lf 65425170161687)) (node (lf 66526963769429) (lf 1103490769752735756) (lf 66526963769429) (lf 66526963769429)) (node (lf 3440925) (lf 675614717875765256) (lf 3440925) (lf 3440925))) (node (node (lf 2214846491) (lf 8486313007608072929308) (lf 972868785957175334) (lf 2214846491)) (node (lf 14161600707) (lf 116561118134336) (lf 14161600707) (lf 14161600707)) (node (lf 15504007331) (lf 1130493676758532122) (lf 15504007331) (lf 15504007331)) (node (lf 3293515) (lf 909801898499457032) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1597603) (lf 954848891969896476) (lf 999883785980035092) (lf 1597603)) (node (lf 101166211170440) (lf 8412580083304722071596) (lf 101166211170440) (lf 101166211170440)) (node (lf 99740291233317385788735498) (lf 9150611997831264501844) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974385) (lf 1130512369530224682) (lf 1974385) (lf 1974385))) (node (node (lf 139275) (lf 9329000502) (lf 828755799991205910) (lf 139275)) (node (lf 62125695672337) (lf 109963242962996) (lf 62125695672337) (lf 62125695672337)) (node (lf 1080987069563076752) (lf 1130485978969063432) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 2056411) (lf 1130534361642156102) (lf 2056411) (lf 2056411))) (node (node (lf 2214780937) (lf 1080987065200279648) (lf 891809487940616224) (lf 2214780937)) (node (lf 1414162721943142426) (lf 1035951066443415606) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 136354476007624) (lf 137999715434516) (lf 136354476007624) (lf 136354476007624)) (node (lf 3244331) (lf 909801896485847048) (lf 3244331) (lf 3244331))) (node (node (lf 999903581552459926) (lf 7527109337371195686940) (lf 972878686393663536) (lf 999903581552459926)) (node (lf 125907571876035) (lf 9150666030031676768320) (lf 125907571876035) (lf 125907571876035)) (node (lf 57731273482279) (lf 137999849668640) (lf 57731273482279) (lf 57731273482279)) (node (lf 3440987) (lf 972854491231715340) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13221601413) (lf 981879282806915079) (lf 101166210138132) (lf 13221601413)) (node (lf 783720904639398026) (lf 116559775957036) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13758980293) (lf 126458467762266) (lf 13758980293) (lf 13758980293)) (node (lf 811059) (lf 1130514568956166192) (lf 811059) (lf 811059))) (node (node (lf 1302663) (lf 1116994971498381370) (lf 1071957876451164182) (lf 1302663)) (node (lf 16174817457) (lf 9150566944242804670516) (lf 16174817457) (lf 16174817457)) (node (lf 12544308436063486623812) (lf 1103489669972656136) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3416479) (lf 630578715964833800) (lf 3416479) (lf 3416479))) (node (node (lf 85232590831888008332066826) (lf 1117019160754192486) (lf 972886377069330464) (lf 85232590831888008332066826)) (node (lf 11732412989545260630046) (lf 7527136375461634375738) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1126020317460381850) (lf 134705073340436) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3408183) (lf 8781397851398063046664) (lf 3408183) (lf 3408183))) (node (node (lf 12013838499) (lf 918820093004709916) (lf 118759604682840) (lf 12013838499)) (node (lf 8412670170696942895236) (lf 9150593976835685220424) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1108016365720846534) (lf 134705073340448) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3506533) (lf 7305604284502109274124) (lf 3506533) (lf 3506533)))) (node (node (node (lf 900799099506311300) (lf 954862086109429812) (lf 999907975236206612) (lf 900799099506311300)) (node (lf 97318390243469) (lf 9150620983040286703660) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449862223) (lf 8855473108646722584676) (lf 7449862223) (lf 7449862223)) (node (lf 1859763) (lf 16845832296) (lf 1859763) (lf 1859763))) (node (node (lf 1187981) (lf 12886040640) (lf 8191264178321450680342) (lf 1187981)) (node (lf 837768498751226002) (lf 9150666023434607001652) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 6375923735) (lf 1103464381473275916) (lf 6375923735) (lf 6375923735)) (node (lf 3211535) (lf 909801896485748744) (lf 3211535) (lf 3211535))) (node (node (lf 8043618172539877081226) (lf 7084324429206577840156) (lf 7969885242734605287460) (lf 8043618172539877081226)) (node (lf 106115624272048) (lf 1008908578226700346) (lf 106115624272048) (lf 106115624272048)) (node (lf 53332690018337) (lf 138001058545686) (lf 53332690018337) (lf 53332690018337)) (node (lf 3408193) (lf 7305766411889671651336) (lf 3408193) (lf 3408193))) (node (node (lf 15369281699) (lf 8486529180390187106332) (lf 8781650082664010203198) (lf 15369281699)) (node (lf 57729259987013) (lf 8043735291414593568844) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282160193960349040712) (lf 1103492970386636836) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3482023) (lf 891813890684928012) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204357) (lf 3473789) (lf 999881586956746772) (lf 1204357)) (node (lf 11879637157) (lf 900814488306368556) (lf 11879637157) (lf 11879637157)) (node (lf 972888033719779464) (lf 981901274113589332) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 62129856929871) (lf 134701315325990) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 95118293082253) (lf 105562444922934) (lf 82470351667222) (lf 95118293082253)) (node (lf 11879702695) (lf 9150422829054728552500) (lf 11879702695) (lf 11879702695)) (node (lf 16175079629) (lf 137999045009434) (lf 16175079629) (lf 16175079629)) (node (lf 16645021926) (lf 1130525565414785092) (lf 16645021926) (lf 16645021926))) (node (node (lf 5704687637) (lf 1117009265149542484) (lf 7010555466210603302938) (lf 5704687637)) (node (lf 11437512780695877238806) (lf 112157300195382) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8120901717) (lf 1103500665357533196) (lf 8120901717) (lf 8120901717)) (node (lf 3244321) (lf 6272586614173472079880) (lf 3244321) (lf 3244321))) (node (node (lf 2080595991) (lf 837755296490635292) (lf 101166479114282) (lf 2080595991)) (node (lf 8338874188302428700867) (lf 8486511185782886891584) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13134604255219359170628) (lf 138001058578458) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3375445) (lf 675616911396077580) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1409359877) (lf 981870490002604060) (lf 96760244731924) (lf 1409359877)) (node (lf 25841543503907) (lf 7822320301741961707564) (lf 25841543503907) (lf 25841543503907)) (node (lf 8043708269824413548682) (lf 126458065109076) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 202317723713584) (lf 1130525563669954602) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 647175) (lf 136348770959414) (lf 8191120063133374562326) (lf 647175)) (node (lf 11216124835161333678096) (lf 9150503893848021368884) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 745555) (lf 1103472077786349576) (lf 745555) (lf 745555)) (node (lf 2007277) (lf 134703731245130) (lf 2007277) (lf 2007277))) (node (node (lf 5972959253) (lf 15033524320) (lf 104465953177632) (lf 5972959253)) (node (lf 1126004372998078634) (lf 1035953265466703926) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 52232909905947) (lf 134701985955860) (lf 52232909905947) (lf 52232909905947)) (node (lf 3178801) (lf 1071931485487104008) (lf 3178801) (lf 3178801))) (node (node (lf 4362346513) (lf 7379562406379015110684) (lf 7969885249331675054128) (lf 4362346513)) (node (lf 117111747322053) (lf 8486421118188385828936) (lf 117111747322053) (lf 117111747322053)) (node (lf 57731273252903) (lf 16443179040) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162463) (lf 5682272791614206427148) (lf 3162463) (lf 3162463)))) (node (node (node (lf 73735) (lf 94565113888779) (lf 972874282441244692) (lf 73735)) (node (lf 1417261) (lf 119858310889516) (lf 1417261) (lf 1417261)) (node (lf 130305886871693) (lf 131956025983066) (lf 130305886871693) (lf 130305886871693)) (node (lf 2056437) (lf 134701986414640) (lf 2056437) (lf 2056437))) (node (node (lf 1695903) (lf 954868683447631936) (lf 7969849206241004863510) (lf 1695903)) (node (lf 1466419) (lf 9150593965840568942644) (lf 1466419) (lf 1466419)) (node (lf 12544308436063486509076) (lf 1103492968507588616) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3547567) (lf 6051162634893771505672) (lf 3547567) (lf 3547567))) (node (node (lf 102815008792731) (lf 131950724382826) (lf 972888576092618784) (lf 102815008792731)) (node (lf 105565935583406) (lf 109963645616186) (lf 105565935583406) (lf 105565935583406)) (node (lf 6510338127) (lf 138004682096660) (lf 6510338127) (lf 6510338127)) (node (lf 3359035) (lf 8191120055436793167880) (lf 3359035) (lf 3359035))) (node (node (lf 15235080355) (lf 8486457122796149047324) (lf 7969876249829001691198) (lf 15235080355)) (node (lf 4899528771) (lf 8855464086054305038408) (lf 4899528771) (lf 4899528771)) (node (lf 1108016365720617126) (lf 138004682096672) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3309929) (lf 891789696731185164) (lf 3309929) (lf 3309929)))) (node (node (node (lf 352267) (lf 1008905281906409524) (lf 118754235842580) (lf 352267)) (node (lf 1062946280693907620) (lf 11543593004) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1958095) (lf 1117018059967381604) (lf 1958095) (lf 1958095)) (node (lf 991349) (lf 1103490773108179006) (lf 991349) (lf 991349))) (node (node (lf 1204243) (lf 1080973871060746312) (lf 972859989864153110) (lf 1204243)) (node (lf 11363716796102272647188) (lf 981886979388424246) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1777753) (lf 1103472078054785036) (lf 1777753) (lf 1777753)) (node (lf 3326223) (lf 5682272789415183171592) (lf 3326223) (lf 3326223))) (node (node (lf 15944730714125) (lf 8043555121041219354652) (lf 7305676356389798494246) (lf 15944730714125)) (node (lf 1597507) (lf 1035930175990972474) (lf 1597507) (lf 1597507)) (node (lf 193520556769312) (lf 1130511268676403222) (lf 193520556769312) (lf 193520556769312)) (node (lf 3522881) (lf 8781505937789120135176) (lf 3522881) (lf 3522881))) (node (node (lf 11611185285) (lf 1035913683316555804) (lf 8781541999571487998020) (lf 11611185285)) (node (lf 57729259986953) (lf 116561923440716) (lf 57729259986953) (lf 57729259986953)) (node (lf 61030076801099) (lf 1130525563267301412) (lf 61030076801099) (lf 61030076801099)) (node (lf 3506547) (lf 7969885229540465754124) (lf 3506547) (lf 3506547)))))) (node (node (node (node (node (lf 548869) (lf 3424633) (lf 82465519747092) (lf 548869)) (node (lf 125905692565637) (lf 10469851164) (lf 909835983359918150) (lf 125905692565637)) (node (lf 12101532535098123534404) (lf 8486529206778466173004) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1630363545429098538) (lf 1130496976098770982) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1663115) (lf 1080962875676033076) (lf 7010456384819777716246) (lf 1663115)) (node (lf 3288719403) (lf 918833285130797108) (lf 3288719403) (lf 3288719403)) (node (lf 16040714439) (lf 1080990361923174502) (lf 16040714439) (lf 16040714439)) (node (lf 2007269) (lf 1103503967247908926) (lf 2007269) (lf 2007269))) (node (node (lf 10403111059) (lf 112157300195339) (lf 765696601867157530) (lf 10403111059)) (node (lf 134152566751396) (lf 12482723894) (lf 134152566751396) (lf 134152566751396)) (node (lf 6510288969) (lf 1130496974353940492) (lf 6510288969) (lf 6510288969)) (node (lf 3522841) (lf 828744803935240200) (lf 3522841) (lf 3522841))) (node (node (lf 1279039888305586188) (lf 8855211860285916020764) (lf 7305766428382346068006) (lf 1279039888305586188)) (node (lf 6644392003) (lf 136351925076026) (lf 6644392003) (lf 6644392003)) (node (lf 7181475939) (lf 1103500666028621846) (lf 7181475939) (lf 7181475939)) (node (lf 3211591) (lf 882780300735184904) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1335431) (lf 774704907143184412) (lf 765696601867108372) (lf 1335431)) (node (lf 12416508041) (lf 11543167020) (lf 12416508041) (lf 12416508041)) (node (lf 58829979623499) (lf 1008922871877861460) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507192058031) (lf 1130500274902138922) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 112711552835717) (lf 116553870131211) (lf 7453223278585886048278) (lf 112711552835717)) (node (lf 16040452267) (lf 7527172400960118521908) (lf 16040452267) (lf 16040452267)) (node (lf 16174882961) (lf 138002266234954) (lf 16174882961) (lf 16174882961)) (node (lf 1693419988130267224) (lf 1130514570432561222) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 86871553228934) (lf 119855827992666) (lf 101166210138144) (lf 86871553228934)) (node (lf 136352328261812) (lf 116555346772022) (lf 136352328261812) (lf 136352328261812)) (node (lf 136904298930389) (lf 1130534357749841932) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162407) (lf 693629116385280008) (lf 3162407) (lf 3162407))) (node (node (lf 6375858207) (lf 1008892084880850972) (lf 8191210146121038413866) (lf 6375858207)) (node (lf 55530505183301) (lf 9150611986836148224064) (lf 55530505183301) (lf 55530505183301)) (node (lf 130307497435301) (lf 1130514567479771162) (lf 130307497435301) (lf 130307497435301)) (node (lf 3539285) (lf 765688905285664780) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4630618117) (lf 1116978478823964700) (lf 111055640723476) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 9150503889449974857772) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1679437) (lf 136353669906516) (lf 1679437) (lf 1679437)) (node (lf 132507124990128) (lf 134702523875376) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1187975) (lf 954865384912748602) (lf 855785094336987158) (lf 1187975)) (node (lf 12953460909) (lf 8486457135990288580660) (lf 12953460909) (lf 12953460909)) (node (lf 14295916691) (lf 1130496974085505032) (lf 14295916691) (lf 14295916691)) (node (lf 3219847) (lf 1103512765085892696) (lf 3219847) (lf 3219847))) (node (node (lf 1261056276323024904) (lf 1117018061242564708) (lf 999903577189629984) (lf 1261056276323024904)) (node (lf 1564735) (lf 1080990361923141686) (lf 1564735) (lf 1564735)) (node (lf 1558297154224209946) (lf 138001460477972) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3375413) (lf 6272640657369000624136) (lf 3375413) (lf 3375413))) (node (node (lf 2617548835) (lf 9150449837458353291292) (lf 999903583229689918) (lf 2617548835)) (node (lf 125908377247941) (lf 8265096218100487585864) (lf 125908377247941) (lf 125908377247941)) (node (lf 108203214782563847118798918) (lf 138001863180320) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3440993) (lf 7305586270103599759372) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1237127) (lf 11543863340) (lf 12348882964) (lf 1237127)) (node (lf 1351106279510458404) (lf 9150593961442522431532) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1062962225558880396) (lf 126458870415456) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023651) (lf 134703329247300) (lf 2023651) (lf 2023651))) (node (node (lf 2214731789) (lf 1080969471201902599) (lf 882787997316579350) (lf 2214731789)) (node (lf 3959873587) (lf 9150611980239078457396) (lf 3959873587) (lf 3959873587)) (node (lf 134154915848388) (lf 1130525561388253192) (lf 134154915848388) (lf 134154915848388)) (node (lf 3293449) (lf 675614712372822024) (lf 3293449) (lf 3293449))) (node (node (lf 102815008776339) (lf 16107233392) (lf 130849266532384) (lf 102815008776339)) (node (lf 1581121) (lf 8855392020763685584954) (lf 1581121) (lf 1581121)) (node (lf 123160269373646) (lf 1103473178237517846) (lf 123160269373646) (lf 123160269373646)) (node (lf 3522875) (lf 792708308187611144) (lf 3522875) (lf 3522875))) (node (node (lf 29140078338083) (lf 119857237147676) (lf 891817186803892286) (lf 29140078338083)) (node (lf 927851487757353094) (lf 126457259802696) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 66528037642343) (lf 1130500274499485732) (lf 66528037642343) (lf 66528037642343)) (node (lf 3285391) (lf 738667311682322444) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548875) (lf 3539321) (lf 792716001010696212) (lf 548875)) (node (lf 10846928735012479320070) (lf 7527082324569524437036) (lf 8781650087062056714310) (lf 10846928735012479320070)) (node (lf 14564270279) (lf 8855473095452583051340) (lf 14564270279) (lf 14564270279)) (node (lf 16175177901) (lf 1103489671985922086) (lf 16175177901) (lf 16175177901))) (node (node (lf 42333143932933) (lf 1116991672963498036) (lf 101165136347158) (lf 42333143932933)) (node (lf 3154468903) (lf 1035926877187260468) (lf 3154468903) (lf 3154468903)) (node (lf 16174932173) (lf 131956831289446) (lf 16174932173) (lf 16174932173)) (node (lf 8121147495) (lf 1130534361105285182) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161240211) (lf 13690830859) (lf 891797393312579610) (lf 14161240211)) (node (lf 30239992635415) (lf 12885426230) (lf 30239992635415) (lf 30239992635415)) (node (lf 729161) (lf 1130507969470382092) (lf 729161) (lf 729161)) (node (lf 3277083) (lf 7453160220494521352200) (lf 3277083) (lf 3277083))) (node (node (lf 10537353356) (lf 7527082315773431414812) (lf 7453376409769309945894) (lf 10537353356)) (node (lf 14161584323) (lf 8043735284817523802176) (lf 14161584323) (lf 14161584323)) (node (lf 15369789635) (lf 137998776467478) (lf 15369789635) (lf 15369789635)) (node (lf 3195211) (lf 891787499989942280) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597579) (lf 85771235541020) (lf 891797393312530452) (lf 1597579)) (node (lf 12416589961) (lf 8855274919476792344620) (lf 12416589961) (lf 12416589961)) (node (lf 99739700883462732043010058) (lf 8486529211176512684116) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131957436039342) (lf 1103489672254357546) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 7527046280383705464964) (lf 125353654517814) (lf 7969741119849947774998) (lf 7527046280383705464964)) (node (lf 8781505959783715651750) (lf 8412616116499787612212) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1080977173958426768) (lf 134699301371912) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 1121531563521802424) (lf 134703462809670) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 2214780949) (lf 14630838362) (lf 999892582073188384) (lf 2214780949)) (node (lf 32439015923739) (lf 1035947767908483126) (lf 32439015923739) (lf 32439015923739)) (node (lf 123159866671304) (lf 16441933844) (lf 123159866671304) (lf 123159866671304)) (node (lf 3326247) (lf 101164196823048) (lf 3326247) (lf 3326247))) (node (node (lf 12819095703) (lf 1116978477548355612) (lf 7969885246033140170794) (lf 12819095703)) (node (lf 97926681115941660810297348) (lf 1080969471202246720) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074083391570215076) (lf 1130534358689366042) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3490135) (lf 882782497342128140) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11074084997) (lf 837764098019508268) (lf 765702099425329172) (lf 11074084997)) (node (lf 102815948431523) (lf 8412670155297269645356) (lf 102815948431523) (lf 102815948431523)) (node (lf 182524098199564) (lf 125358956118106) (lf 182524098199564) (lf 182524098199564)) (node (lf 974931) (lf 1103490772168654896) (lf 974931) (lf 974931))) (node (node (lf 1302667) (lf 1026922978950807610) (lf 972878684648833046) (lf 1302667)) (node (lf 132504104607917) (lf 8265123228703135580212) (lf 132504104607917) (lf 132504104607917)) (node (lf 1744981) (lf 138001058430984) (lf 1744981) (lf 1744981)) (node (lf 3285391) (lf 1130534363252768862) (lf 3285391) (lf 3285391))) (node (node (lf 50031738724379) (lf 126453166194790) (lf 999906875724562464) (lf 50031738724379)) (node (lf 34638576148511) (lf 16107044918) (lf 34638576148511) (lf 34638576148511)) (node (lf 1126021967331868874) (lf 134703730999316) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3506485) (lf 7453232278088559411208) (lf 3506485) (lf 3506485))) (node (node (lf 6644097059) (lf 9150485866255372320796) (lf 1071965575314260038) (lf 6644097059)) (node (lf 8412670172896167502018) (lf 8265123239698251857992) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 135805726941351) (lf 138002265882656) (lf 135805726941351) (lf 135805726941351)) (node (lf 3391845) (lf 6272586616372495335436) (lf 3391845) (lf 3391845)))) (node (node (node (lf 9740205138888510980100) (lf 837768496066019380) (lf 107759119400980) (lf 9740205138888510980100)) (node (lf 97318390292621) (lf 9150611975841031946284) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731147) (lf 131956428636256) (lf 7449731147) (lf 7449731147)) (node (lf 2056403) (lf 134704671424600) (lf 2056403) (lf 2056403))) (node (node (lf 3288604689) (lf 12885426183) (lf 891795196571336726) (lf 3288604689)) (node (lf 12148170899) (lf 126455917625396) (lf 12148170899) (lf 12148170899)) (node (lf 5973270551) (lf 1130534357481406472) (lf 5973270551) (lf 5973270551)) (node (lf 3244301) (lf 101164196724744) (lf 3244301) (lf 3244301))) (node (node (lf 8043492070650799079562) (lf 16643981323) (lf 7305703376888051138596) (lf 8043492070650799079562)) (node (lf 175926223028256) (lf 981886980462428218) (lf 175926223028256) (lf 175926223028256)) (node (lf 123160269275294) (lf 1130500273559961622) (lf 123160269275294) (lf 123160269275294)) (node (lf 3309887) (lf 972878683709308936) (lf 3309887) (lf 3309887))) (node (node (lf 10773348923200854310916) (lf 8855446047466539712540) (lf 972881980096708670) (lf 10773348923200854310916)) (node (lf 1035941177349128326) (lf 9150666034429723279432) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129454227529) (lf 1130507971080994852) (lf 62129454227529) (lf 62129454227529)) (node (lf 3408241) (lf 765688909446594572) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391869) (lf 891795194289242132) (lf 77978150488493595035746308)) (node (lf 15503515811) (lf 810742498040643628) (lf 8781650089261079969866) (lf 15503515811)) (node (lf 13490495625) (lf 9150666036628746534988) (lf 13490495625) (lf 13490495625)) (node (lf 1080994217999302828) (lf 1130514568285077542) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 81000834017446539126980612) (lf 12080734260) (lf 909809593067241494) (lf 81000834017446539126980612)) (node (lf 7449468967) (lf 12080037940) (lf 7449468967) (lf 7449468967)) (node (lf 15101173961) (lf 16643981418) (lf 15101173961) (lf 15101173961)) (node (lf 7986798647) (lf 1130514570298343492) (lf 7986798647) (lf 7986798647))) (node (node (lf 3557007381) (lf 116557561544788) (lf 828755800259641370) (lf 3557007381)) (node (lf 65424633159703) (lf 1117002666804314166) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510288981) (lf 1130512367516958732) (lf 6510288981) (lf 6510288981)) (node (lf 3522845) (lf 8781325793804024987656) (lf 3522845) (lf 3522845))) (node (node (lf 2214846487) (lf 810733701947621404) (lf 7010555475006696325162) (lf 2214846487)) (node (lf 15235342531) (lf 9150566950839874437184) (lf 15235342531) (lf 15235342531)) (node (lf 1876069) (lf 1130494776270176282) (lf 1876069) (lf 1876069)) (node (lf 3342667) (lf 972852293282758664) (lf 3342667) (lf 3342667)))) (node (node (node (lf 7158066364012550996100) (lf 954848888546885643) (lf 84669374873620) (lf 7158066364012550996100)) (node (lf 101166882275464) (lf 864785693569187884) (lf 101166882275464) (lf 101166882275464)) (node (lf 120410416455883) (lf 125358553464916) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856913457) (lf 1130514568553513002) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 139271) (lf 131950455947318) (lf 7305676347593705472022) (lf 139271)) (node (lf 11215908654132681342992) (lf 7822338320538517733428) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1728595) (lf 1130488177992351752) (lf 1728595) (lf 1728595)) (node (lf 2056379) (lf 1103500669518282826) (lf 2056379) (lf 2056379))) (node (node (lf 5972959255) (lf 1117015861950873696) (lf 972874282441244704) (lf 5972959255)) (node (lf 105015911276715) (lf 123152416636982) (lf 105015911276715) (lf 105015911276715)) (node (lf 1117015867454554312) (lf 134701314785300) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3309867) (lf 972852292208558088) (lf 3309867) (lf 3309867))) (node (node (lf 4362346525) (lf 8043618171436002656284) (lf 7453340386469849055280) (lf 4362346525)) (node (lf 117111747289283) (lf 131954281152576) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029942616135) (lf 138000118136864) (lf 61029942616135) (lf 61029942616135)) (node (lf 3473755) (lf 999876089398591500) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13221798021) (lf 981879286095626284) (lf 91266444738580) (lf 13221798021)) (node (lf 837765199746654346) (lf 8265123224305089069100) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 15906480331) (lf 1080983764853407834) (lf 15906480331) (lf 15906480331)) (node (lf 679987) (lf 1103500667773452336) (lf 679987) (lf 679987))) (node (node (lf 1433735) (lf 12483354682) (lf 7231979443291280621590) (lf 1433735)) (node (lf 16174686353) (lf 119858847760436) (lf 16174686353) (lf 16174686353)) (node (lf 12544308436063486623764) (lf 1130511267736879112) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3449251) (lf 5534653800828964536328) (lf 3449251) (lf 3449251))) (node (node (lf 85232590957989897477251082) (lf 15436144742) (lf 999907975236206624) (lf 85232590957989897477251082)) (node (lf 106115691405487) (lf 8043645209526441345082) (lf 106115691405487) (lf 106115691405487)) (node (lf 1826911) (lf 138003608223764) (lf 1826911) (lf 1826911)) (node (lf 3424567) (lf 6494019600652427411464) (lf 3424567) (lf 3424567))) (node (node (lf 15235063971) (lf 9150503880653881835548) (lf 1071975470918910040) (lf 15235063971)) (node (lf 8412670172895966150788) (lf 123158724870216) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1108016365720846502) (lf 138003608223776) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3539301) (lf 765688905285763084) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1138699) (lf 954862082686615563) (lf 108858631045140) (lf 1138699)) (node (lf 130304007577741) (lf 126455380754476) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695947) (lf 9150621013826612281444) (lf 1695947) (lf 1695947)) (node (lf 1728691) (lf 134706147819630) (lf 1728691) (lf 1728691))) (node (node (lf 11879456905) (lf 954873081225707592) (lf 909809595080851478) (lf 11879456905)) (node (lf 1482805) (lf 131953475846196) (lf 1482805) (lf 1482805)) (node (lf 12618104422856315781190) (lf 1130485979237498892) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 3244303) (lf 972852292208459784) (lf 3244303) (lf 3244303))) (node (node (lf 1286173) (lf 7379472334386467536924) (lf 8191246171619522560036) (lf 1286173)) (node (lf 12953567416) (lf 123157785346106) (lf 12953567416) (lf 12953567416)) (node (lf 193520556818520) (lf 1103486372377247766) (lf 193520556818520) (lf 193520556818520)) (node (lf 3440961) (lf 7453340364479616499720) (lf 3440961) (lf 3440961))) (node (node (lf 125905692565667) (lf 1026906484061798428) (lf 1071961172301643838) (lf 125905692565667)) (node (lf 40136939708425) (lf 8265096220299510841420) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282196222757368004680) (lf 1130514568150859812) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3359091) (lf 7305766414088694906892) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1335429) (lf 3506557) (lf 82470351585300) (lf 1335429)) (node (lf 12416508069) (lf 1008900880973873196) (lf 12416508069) (lf 12416508069)) (node (lf 1663051) (lf 9150566961834990714964) (lf 1663051) (lf 1663051)) (node (lf 62129856929839) (lf 137999850209318) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 112710479126669) (lf 109960223064118) (lf 1071939182068498454) (lf 112710479126669)) (node (lf 12819243183) (lf 102266661453876) (lf 12819243183) (lf 12819243183)) (node (lf 15101173905) (lf 137999850315814) (lf 15101173905) (lf 15101173905)) (node (lf 2039929) (lf 134703328591940) (lf 2039929) (lf 2039929))) (node (node (lf 46732801187861) (lf 14228185172) (lf 7305766421785276301338) (lf 46732801187861)) (node (lf 12953526453) (lf 1117004865827602486) (lf 12953526453) (lf 12953526453)) (node (lf 66526963769417) (lf 1130525561656688652) (lf 66526963769417) (lf 66526963769417)) (node (lf 3277089) (lf 7231817306008113594376) (lf 3277089) (lf 3277089))) (node (node (lf 4228112411) (lf 864776894657511452) (lf 7231979454286396899370) (lf 4228112411)) (node (lf 1613893) (lf 8855446067257749012544) (lf 1613893) (lf 1613893)) (node (lf 13134604255219359170596) (lf 1130507970409906202) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3391829) (lf 693631310173995020) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2483101701) (lf 1026906486276390940) (lf 12348293140) (lf 2483101701)) (node (lf 32438747504683) (lf 900814490588217388) (lf 32438747504683) (lf 32438747504683)) (node (lf 927853687049044106) (lf 1117009263874359380) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 202317723664432) (lf 134701583761450) (lf 202317723664432) (lf 202317723664432))) (node (node (lf 647199) (lf 1105974) (lf 7010555464011580047382) (lf 647199)) (node (lf 11879702701) (lf 112162266251316) (lf 11879702701) (lf 11879702701)) (node (lf 6107586627) (lf 1130493675550572552) (lf 6107586627) (lf 6107586627)) (node (lf 16779215084) (lf 138002266128458) (lf 16779215084) (lf 16779215084))) (node (node (lf 5972860937) (lf 1035953267681312868) (lf 118759604551712) (lf 5972860937)) (node (lf 1126004372998078618) (lf 1080989262411497526) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 52232909840411) (lf 138000520839188) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211569) (lf 6272631650169745866760) (lf 3211569) (lf 3211569))) (node (node (lf 6509830161) (lf 8043645193033766928412) (lf 8781541988576371720240) (lf 6509830161)) (node (lf 125907840344261) (lf 918844282260521032) (lf 125907840344261) (lf 125907840344261)) (node (lf 61029808365607) (lf 16845832224) (lf 61029808365607) (lf 61029808365607)) (node (lf 3277151) (lf 675616912067182604) (lf 3277151) (lf 3277151)))) (node (node (node (lf 188423) (lf 94567328989228) (lf 104465953177620) (lf 188423)) (node (lf 26941055131685) (lf 8412724198492798189612) (lf 26941055131685) (lf 26941055131685)) (node (lf 15906480325) (lf 136354072559706) (lf 15906480325) (lf 15906480325)) (node (lf 2007267) (lf 138000521297968) (lf 2007267) (lf 2007267))) (node (node (lf 1695919) (lf 981890277923356679) (lf 8191210135125922136086) (lf 1695919)) (node (lf 3691421747) (lf 123157382692916) (lf 3691421747) (lf 3691421747)) (node (lf 119311307530437) (lf 1130514566271811592) (lf 119311307530437) (lf 119311307530437)) (node (lf 3383707) (lf 6272523563778688778248) (lf 3383707) (lf 3383707))) (node (node (lf 120407194837147) (lf 136348770959466) (lf 111057654333472) (lf 120407194837147)) (node (lf 105565935583390) (lf 918836585679126586) (lf 105565935583390) (lf 105565935583390)) (node (lf 6510338079) (lf 1130488178931875862) (lf 6510338079) (lf 6510338079)) (node (lf 3391803) (lf 7010555456314998652936) (lf 3391803) (lf 3391803))) (node (node (lf 12013887651) (lf 9150539909450900865052) (lf 8191237178713918963774) (lf 12013887651)) (node (lf 6912811079) (lf 9150611991234194735176) (lf 6912811079) (lf 6912811079)) (node (lf 9076870067985174806694) (lf 1130494776941264932) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342697) (lf 909804095509102604) (lf 3342697) (lf 3342697)))) (node (node (node (lf 614411) (lf 1026919680147488820) (lf 122052770775060) (lf 614411)) (node (lf 1062946280693907596) (lf 9150666019036560490540) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 13893198023) (lf 15301689444) (lf 13893198023) (lf 13893198023)) (node (lf 958565) (lf 1130512370872401982) (lf 958565) (lf 958565))) (node (node (lf 1543675923) (lf 1117002667811340360) (lf 8781623039076013375510) (lf 1543675923)) (node (lf 1387172460461588500) (lf 1008908577555300406) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6510288981) (lf 1130493675819008012) (lf 6510288981) (lf 6510288981)) (node (lf 3227925) (lf 675614713043927048) (lf 3227925) (lf 3227925))) (node (node (lf 18143888187405) (lf 8264916049926136627228) (lf 8781415882289246978086) (lf 18143888187405)) (node (lf 4765294659) (lf 8855473085556978401338) (lf 4765294659) (lf 4765294659)) (node (lf 15101321433) (lf 1103490770423824406) (lf 15101321433) (lf 15101321433)) (node (lf 3547567) (lf 7305793433487435923464) (lf 3547567) (lf 3547567))) (node (node (lf 15369347237) (lf 8855473069064303984668) (lf 972885278631592004) (lf 15369347237)) (node (lf 57730333745221) (lf 981896876067078220) (lf 57730333745221) (lf 57730333745221)) (node (lf 61030076801067) (lf 134701181108260) (lf 61030076801067) (lf 61030076801067)) (node (lf 3539315) (lf 8781541968785162420236) (lf 3539315) (lf 3539315)))))))
set_option maxRecDepth 524288 in
private def p36272 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa4c03e86b508de180452c82470e661b1c37a80c301de364c29f8dd6801700c49748035003e1aec15480811aba09f442a86b70d6a0d7495f836506ce02bc05580dd032606cc0d7844702ee11141bd82270c8e002c62b8d6f1aca357c6c28d8b04be180429f8a5898af017c96a860114fa180435a92d704be36546fe8e010a7e18dc62b52d79b7604d4665400b801635aa96ac29300fa39546fb8dcf1d76097c0778475259d002e6db8e271b3238f471b80ef051a01ec08184750a7e002a6aec6b72601215635d86b710aa4b540408d5d25ae0aa4975827d2603076412d52c98d6e4b2296bd2d726014c161528364a60749c415b5301a602398c975c6b725d60d72980cd5d1c464b54040885504ba1aec35b82b104fa0a9412d803125d236bc03d930125fe03bc6ee53018d6e0a9496a808104b6009c95f8469258a03840d98ecea5ff0a2403086b7259e0d9c1ae52fd85520d924bec97d0e4d35766ee8d5d19de08b473c52fb90221c9a96ad2d5019e4bea96ac85525ee377435d92d505024bec0d78d91026a4bf297dc85525ee0a7c35b92faa5fb08ac67752fba5d60d8297cc8130e154b56693885525ee377407392d5053e01e412e86b70d6a09b412d8e05006200d402292e91b5e05ec04986eb0d861c2497c836101ba06cc0d784451d9e364476081030a7e055297cc85525d64bde35d86b704fe0a0c04282a525e54bd614192f383a6096a3c2c4810ae11b3e408878480170554385870f0d8e1b3c37a87930186002c217485590aa39e2978c6b70d6a4bbe041817090ab1adc42a8e6325930dcc1ae4855a5ce391442a825f1c0a4b246ee822d19de4b8c0d792ed826a3642974c1ab25714b2642a92e71c8a0a7c731825f1c0a37746ae822d19dd357609d8d5c92fb204437048558d6e25f442a835c92fb1ad40d981af03563b3c6c8897d25d92196223842e90ab1adc1b2836725ce391435a86b710ca28b452c824310ae215496b807d2591219696b92e71c8a01f435b886510ce28c453e824325de4b6c1b392e92593037c14f8e6325923772977c6b5036606bc0d58ecf1b2236bc29f92ed9d8249dc27a8eb4a5d34ba4975c3731cf14ba61b392e71c8a1adc5188a7d0486219496b807d1cc64b8c0d98ecf1bba4b1407792cea5cf1adc96cc08525b14b9622c8440a5c71adc1b252e18da61cb296fc5870c0a1b7e36f87e0a5bb1cb406186d30df54b6e35b835ca5a31adc35a92d0a5b30a9412b52d79bba4b560c986b70d6a06540cb8daf1b22020c96852d38396083a968c10702e94b3e15b92cd81864b2e39e88110de54b2635b86b501de0adc39e87430d861b3c379871f01864b14767856d0ae6070c0bb92c702e236ba4becdaf1bba4b1c35a853f031625f2963c1791ab94b1635a847108da4b0e75a92771d814b0635b80d501ae0d9295fc6b7257b032406583648fe718ec36cc6d90fe54aee1019274a5731adc35a92b7810605d295ac4850ae10d7e33686650bad0d761af80db06b94a8635b82ad0c6603741b0475b8d120ef427046dd8dba1d6a0eed2a10eb9076e0ed81dd0cf14ace9578576a15743c485585b921dd1ab634283250d591aae34285290d551a9626b87a50d4a1b6e36d880ca497201436ac6d5102e492a958c8050e9320643a444f78d2a0f7c27b52a381be15ba2bdc6b90af64a8c40b46df8dbe205640a86b8a55f4a6c3e252ad8d0a1ab23b9c6df0ee54aae3e486db0ef60dba954c1c106dd4a9e36f877306dd4a963b9875390461d4a3d0c6810daf1e8436b881b90361ae2951c8190f894a8641187468e970bec0ebc6b903ae1d2a94fc36f253b1dd494dc6d5102e1ae294cc67d0d494a5e092831a8ff71fec32c47158e2a4a5640487a08e0b1b6c38252938f3a1ec641187b0a5231a14355528f8f3a1ea641187a8a51b1adc19f834105e20952945c71505b320243a542c585b20b14070528983c20a9c12a409f813e0632943c6990a16049427c52858cda197c35f5283854a094a940c2a304a912d6333865f0a4e1aaa255c4ab019a12d293fc6810a0212e426a527d803a00cc1e8527b867e0d0c93cc08503a60a9412a5277810e11fc1c98444a4eb1a2c18f8302a4e70ae4938c72724df204439e43438d6e0d0a1f3c06b07cd49b61758302a4d7034c06c8036a4d319fc2d192678d721f440ebc809103507560ea81d70cf14996035847f07cd498e20d8074a4c3122407046b18d361ac23dec8110f791ace29586b2a4bf1a14359525d8d6e2e0a92dc2a10c61496666f853f19cd495e34582030b6110f6043838d087915ae23c806b08120e2c1f445678ad603742b3525580ca11e420883e8a4a7019407c841700e910f622a84770879494623c841107cd493e35c836d102e20643ba524d841207e401b522790361b5c3a588170daa201491345238d26148c352524b8cfa1ae2924c66f248f198435f5245884e150c921c6b90f6249064118814a47f0a9c12b523d8cfa1a8c2cf923b900a1f3e40c87cea47319bc33092378c2a1afa91ac4270a9148ce24884a501c148c633e86910a221a92917c10f02dd30a62848503185148b633e86930d4948ae26284c7006d48a633e92278d4a194417c461f8c3a187c0615225856618fa911c2e706920cc28c4d1f523ca17148c4522183b20a8c10d521f8ab212f42a1521d8566099a350c67d0d41) (ReplayFast.packedGroup 6 0x13474b840d00e92d1612e825f25ce38da365c9ff25ca1adc35a86cb168a36146b5808726d92d1636589ff016a002c42a86b70d6a19b43328c0f010e49dc2ef8b451c0e4db6152825b006a11149a6c0dd06c92d1635a9277269a0a9471a85c5024a2d129a6c6b524ee021c35b836501ba06cc222803504b638d4958c4f51c79303e35b8e371c2e0214152825704b609740188dcf25d203bc0cb8da706ca01ec0d992ff08ea3aea365c9ff0d9639b400586cb10aa02d470586650cda1ad493b85df051a39ac2e2934d26b11b2e03e89ff25ca02d400588550d761ad433686650c8e175c958936f26da303c0cb8ebf01de1b2c93b84731d614dae35a808724ee110422c8d16a5631ad470b8e1f24ee18dc70a85b7190d314607780ed197527fe05a800b10aa4dac4ff860118a203bc6074c5190aa27fc3009373261e4dac237807f016a002c3658197181f1aec33686650c8e175c9b68dda8d97018414686b725fe030c12f86f70d961cac99192d30b8616e4187835d064a0c7c5798c970d060be495886a293ff4dcc987936b00c22154237807f016a0a344ff92e7181e36dc0cb80c30dee1b2c3958135198e08b47208de30b72071c1084c0fa5ce03bc6db49ffa6e64c3c9b5806110aa11bc03f80b5051a1aec12e89ff04fa08b47208cc70c6e03b496681971b6d27fe97b808104ba4dcc9b5885508de01fc05a800b0d761adc35a866d0cca0a9412d803125d24dd497f80ef1b26191c2eb8ddb0c6e16e462889ff190e109c0548c0ea6eb065c0ce8d92a6e74dac42a846f00fe4b9405a800b0d6e4dcc6b58085054a095c12d825d0062358c97480ef1abe065497f53738c024dba9b8d31505714dbe35d866d0cca191c2eb8d8f26db18dc2dc8c8699ff097c67f536b8016382c0058db510aa002c05a92e526d6381c6b4805f08de01fc14680ef032e387c31b92cd04be377c116813519854dae6b4805f08de01fc14686b7010a0a9412b825b04ba00c49748d97033a36d407792cd0c6e387a9b4ce170b8a3a9a376c8130dd94b3696682b8a6cf38549b2c5b71c3d4d8e07486c71a054d862e285b91d614d7e35a8d971b4e171493b8da4a483196435c92410fed4d76933859ea6b703d402980aaa6b301f403081cb2646091c394935790261cca9aac04d26a7104403a530ba6161caa9a8c06126454d3e24292d4a69b4d041208c8aa6971adc6398c86a69306540bd9347818602549a2c6f310221baa9a1c0e904ca0ae24fac081009a02aa4c1c983132a07ac4fa53418d6e2e024ffc6b70d6a31445bf814f13fd4cfe0338075267b01340c746c788ee1b1a99dc46f08e63a9a369c7270e5a1b0c36986e10f164c0299cc6cb266f1bdc061533581861bcc37b86c30d961b843c49301a60201ba999c8010f114cc60d792e2a65f1cb43e0878aa65b01840318e14a6570844994c1c504b54c8e0e58210816b02d4972c1af25a3019c09646c781021ad497240b5a5a202d466580eb1b7502d60058855264602d498292d101c639240268e091c4e020435d866d0cca197411685d71cbe379c2d5827d0b721b1c0574c7384822dfa363c46108b2393472a859b0c0231ca05acd6f25a2038c05a932310aa002c70482970cda199406d81b30356396c6cd8dbb020603ac665930f045a175c72f85b9009a020403086bb0d6e379c0e382110e521b1c3629329006a0df412d801704fa012c05784611c994ca692a932589ea3942968d32301022154990800b1c120a5c03086b725a2036c0c981ab1b3601ec06186f70d961cac72f85b9042207140e5825b1c4d4b4699180810016382442a932925a24c92982c6b726094ca635b807b00fa366c71392b9054a00c412d5325a6420a5c03086b701861bdc365872b06ca0a9471381cb26514b4604092d0a6472154990800b1c120a5c03086b725ee342c97380791c4e4c8c995932501860d9406892d19b7606540cb8d9b25a235ba995c1cb052e018437b86cb0e564ca610893278b72397a991d3231a154c9603c819301864c8e0738dbaa6431ad42378473263f395493b8e50a63b03840158128a61b18041c1853f08694b5e04192d0a5ab1ad42b8400b8d6e0aa400580bd83260d92005c85525ae002c35b930d25ee4b9c15486b7043e089c1ae836506ce06cc0d780bd263a4b5467d8cf7026a32b298ecdbb199604d46b752d580fa09840748008817b1ad405e846f08ea11cc96a931ba4ee3ab296bc00b25ee4b9c15488550d6e4b5c1b253199b4a49dc6d35309a612030a98bc6ed262b204c39f5313810e4c4623b80e08017002c10f930f8d6e4c361bd835ca617200437b53098df60aec983c6d30e894c0600383e280130a3435a82b7259e1cf4004805f00c61b0c6b58d810e6249dc12392eb8c0236126f5c07b00fa3662005c2a90d6e002c1b24a599bd6097c714400b835e002c6b28db1026a37ac1138cbe816f05e469a400b835e002c6dd8d6f026a332c1138e488017215415480811aba002c96b81c9052601f40d581af0366064c06e86bb04fa01a435b86b50cda199412f80b706ba086c1b382b70baa1cf493b86c30e62091c3008d8500be4b5205bc0810d6a02dc0778a5925ca373a96bc1ab035e06cc0c98e271b3235ac71e8db7051a01ec02f847501de030c37986c30e7a0a3435b835d06ce0af462bc6371c811c3e3f3870e94b3)) (q (ReplayFast.packedGroup 6 0x4eee37a80c2a773389c1968e4aa76f02149d253b5876a49329d4c6b7010a09b412c4d8982624ea2671cd8919c54ece1968152a7630cb412253af897a15642a253ad80fa09129d2c6b727491d7e40c875ea75304ec6b153a78e6e1f0437853a583b20a8c12d53718e6e005c9b6c7c10da14cc635188178d72201440c8816a61f007402692a7832205ca6e9c7e70df136266c48d63028232d26c4c139026e32ea671cd891ba604d4671526f8c8618ba352c67d0976147435246db8db61e92700c68326d91ece40c87b28ebb4a9c3ae48079012201a6aec6fb01852e966cf92d71af11e7e40c879e946f0b8417d41718d6a1adc7008a37174a4c3c93792d72662392c6bc805f1b8603bc0cb817101b603740d68e8926e238b412d8d5d006a383422282891d0201fc23692cd0c6a18bc9d1d3a31d1d4dc6077807d050e4dc4747862f0c6618d42d992cd26b211c470685d11cfd4dc623a93a482e34b5c9988d791b86065c02f8e4b261e1ad435b817502e200c4012803303224ea47169371274e3a3c9d2846908de111474053a5850e01f407793a4a74f35e49d38489090e3a249d5c4f51cfd4e9e07a80e0a6e3392c716828700fa03bc98786b501be111474093a7055638349ac81cb0b66091c31487330c6a4dc29d3ce4b1c5a0a1c03e80ef274e3a3a9d4d2d71af2065c077805f0d6a1adc9cb825b0152037c14282a708823a3c740807f274f11bc9d2d2cd274718dc7455399843e39929c9c25b1c594cc653c9330a4df2e946cf939314f30d9c53c925c8e631cc493782b6a72728dc5d28d9f26630de45d5c6b717554c3e35d8085010209fc42f4bab94f22d625d2c6b706ba28dc70080b51b362e94004836717552ebe395820e9757365c1448061271a1ad497180dd032606cc6c993831b5203bc93b8da700fe11b49674ba5817a4bdc040938d0d763574987821f04f928de7008a37016a38049988a37a4ba28dc9d18a7996960d245d94a37a7320ac46528e8b249e19b432e82290d7616ac53c82230cca28dc5d282cb057e2ebc2f0939317551dce1b687730eb929e6163832505aa29e453685ed14f54e669cc93a3858e29f29cccbb324ba39941a48b4aa727175c2ed84870c5d4cc66ce8d93271a08bc99893929c03380492e5393a732357a9c7c2e105f31a0c17c4e019c024e3c9c953a19cca087c1118def04be392a9c7c0b504ba4e5c71692d71af239949c7825f1c9608bc9c88cd2a73f4dac740539d9d0211bc747539781061adc9cb538f9cca37bc116938f19a54e6e0d58364a727380412e86b71b3e4b9c9c683651b3206bc6af8d931b3a4e4c9ccc135196d4e5e12c82570062036c95c5275880601040374e01868e1974338866d0d762d2c1a48bb3272e49d45798377064a325c1bc82d5192a16ac63f81eb0bda38029cbc37704520de2913d2270d714e562f1923ca72708bc1168d9b04be36529c7d38f1b854e460988d46a71f4b5c9c4c1351af14b5e0d492d6816b4e3435b81ab271202d41b0538d855a4e2e14f8008816b06ac35b80b505820d9205ac1ab016a0ab4971538983561adc1588009055a0d929c3cd990c02369a9c2c4bb2481496692c8cb6817b02f498753838cda19949bfc5db0c654df623e80e0a61f0ac498740bda5ce0ac405e8009055a4cc497180dd032606ac0d986330c5e37ac31a937d044e174462893831ad632d46b18d8b050e01749bf92cca707314402f93831b6e375c6e5828708e24b329c1c05f27020a1c966937f026a339a9c0c135198d4dfe238846d19b64dcc753537d8d6a19b43328d691c0e36d470d85db00be0a1c0779277259a11b470b46cb88e211b4365537b81e227d29bcd37926f633cc0bc8cf8a6f705fc0bd8d2ca6f334c46c9817d19f54bfe0778cfa817b4de403280bd26ea0ab410692e70cda199497192ff0192037407480ef0c6633ec9aad3550bb534d669a812f1ac94de605e937525ce314497fc2ad05120834030866d0cca4b8c06e81b30c6618bc31a81ab0bb637ac1ed92ff259a4d8c2368e3ca6ef019c0d78126a5ff0ab4144806125fe11a4319862f0b6618d49399322817b4dd415686b701794dd61588008a6db0b849b64cff90221cc25a2cb4519fe341a9b9c6b524ee4dbe09a8d80a6c71ad471b92771c69378e35a844126d6111c01d8094981f072c2e2821496ff20043954b4584ca09846f14a7790021b924ffc6b508de11cc365ce1724ee3852361c6b50d85002635b800906b91b0e27a85711c350026361800b13fe385c42a80b525ca2d14703807d0d6a49dc70a84730cca19b42ef93631ad21b2c35d86b706ce36d40cb80090c8e387c12086370b6e2dfa361d30f0d9627fc9728855016a002c35d866d0cca1b0c11686470bae29dc6c28cdf026a373a53bc6b524ee4d846078a770d8e4bda9b6c2f903ba0cca9a5c8230eb9303e35a927726c22d1464786372682090472046c38d9627fc05a800b10aa1aec33686650c8e175c3618df71c022d1431b85b904fa378c9a58a768d8719b432e86bb0b5608cc60786c3168a09f49b686370c36390412f8a76a6db021c540825f04ca38d46838e410b8a03c40268c75015e166c22d8e30968b021c35b86b526d91b0e0e38061051a4da475f8b45042218dc39386c30e7a0ae40778dce981f019435a92771d7e2d1431b85b9150231d497b859b01e2) (q (ReplayFast.packedGroup 6 0x36c067805d0d6a1adc20f8445006a0df41c6825b1c62381c9e89362a65311d49b9819300ba01ec06186f90fce1db437b88010e561e2437988110dd618840d780dd019e1ad4994927708821114223837d071a1b1c9eb93fd27f6345c0bd8de2a7fb01ec7088d03008205ec04a53fb80ba4f8e2e29322a7af01746da8dcb1b8e4f462e29300a653064c35a93d126523a029e8c6b50d6e0cb45b88355170614fc29e85ff1c2e329c18993cf86164902378c6b50d6e1bc46e153738c4206bc30f889b01b61ad435b80eb01da03946c98dc31bae37746dd8cfb277a1b1c6db86f19b9e0cb4300853f16dd188630f830f1136064c06d80cf00ba1adc6af8d691b1601ec37893cf0c4235ac12d803526e6364414b93d725ba03b407293d11add4f5e06e80d50b6617141f78d80a6e70c3c44d8d5f0c3e362c06780dd0d6e036c3108d6b1ad2095c9e786f100f6064c02e86330c5e16cc9b992dd05120b2c6b752dda5ba0842310c30f0c3e362c9e78d690de2226c6af807b0326037406d805d051e18846c886330c5e16cc108872d0f821bec061937381da190c6b74621861e35a4147861f1b164f3c44d8d5f0d6a18846c293298a7e338e3008c5a8c43226c6af807b03260374067805d0d6a49dc2228d8106fa0e342e28d7d07ee0f8c3c488010dee030c0758d628c3f0c3c0d88d69036635e46b180dd01b6187c1b48a7927ba35bc9eb86f11136357c03d829501d6064c02e86210e5a1f0437d80c3085611cc9b98d848c430a5410885b91b1d187e18781b11ad21bc444d8d5f00f606cc6bc82951ac603ac0c980dd01b6017435a861f042216cc31086331ade36442e28d8124ee361423780c30de61bd440888130dd61ccc9948d6b065a180412546218de2226c6af807b1ac603ac6bc819300ba0ac41bc8bab194a364431092708de3036c06786b7038a072c12d8d6a8c3f017418781b1036635e444d8d5f1ad2358c0758ce300f60a540c980dd01b61cb439387c110221bec39e86f127960de415e8bab0c6a187c3178d908de306c4187889b1abe35a40d98d79052a064c39687c10e5620043b586f1265235ac1968352a653226c0d88d5f00f6358c07580db019e1adc12b93bd04ba4fe467b4ce380f60a540c980dd01b6033c35a86b726521cb4393872b0f82204440086fb0e7a1dac0618351065a35ac12d8257006a097422282b71b0a35bc23793d6861f338c18753ab8d6a11bc23993da870b037406d86330c5e16cc31a838504250c3e1879390a5cf18047165271852e017407680c30de61bdc40888010e7a1cac15e82110c362eca652c28901ba036c319862f0b6618d41088385a4e20af2187c0db026a0c3c9f780dd25b60e14144828f052e36ec6db8ddd25ce0b3c317438581ba036c067805d0d6e36fc1b98dbb01da0e146ee86330c5e16cc31a82bd0e822004395821126464f8a1c3c25b1b6d0e1630c8008861f04d444d8ce306d60c3c6c9436b8366370a187c0db024604d46718dd706ce4fbc06e80cf0d6e4b6ca02830f05120a3c14b93fd27950c5e1f483f100dd0c3ea028317061e4e4c081805d070a084439687c1070e3a04236853f06d50e1e35a93aa870b037406d85b30c663a3c2dc8e8a86d7329403d819300ba1bec368871101860554076817727f60dac00b8775070a0e1c3fcc8190ff21962a02c6b509ea39fc93b8e810a7e2cca9fece2d1d1e095c165862e99c7048c44d8347036a048c0368ce30d6a4ff25d7c801175d4f7635a86b727ba0d245b854038d6a2e62a00c32d06a14ffe53b8740a7f7032406780390076010468793fb1cf54e4e06d80cf0d6e07140e59392a7fb15fc2b353fb88c202b29fcc03b02f6024a9fbce45275238129fac6331cc54fa603e807f27d1362614882871c95226e6c481ad11364f829f9c0dd01b611ac2378ead1d9e4fc62e88632a7a7180475d489b9b12226c9e993ef826a36d2365c6b50d954fb614c8e44a7d70da415e53e989ea4d8a9d5d27727554f4e9e98d890d6a04d46e7927709ea372a9e9d3b71b12052c0b893d327cf180409a8db6a7a7362406e80db279a18cc27a85d1026a372a9e6c1351bb9362644d814b02e206b40d592d7032601746b48d631af2362c9db80eb279e35ac03e829101861bcc37b881110021b843c493cd1b0a18046c48d90a79b037406d80d5019e017435a9277088a360401a837d071a086c6be85b326030fdc1f14d8981ba036c02e86330ba216cc6c08d8f07fa4c0244dc1ad03564b5c0c980db00ba4f346c48d631af2362c0758295279e226c9e980c30dee2004395932981b6033c35b92d3041e4ca46b5489ba5ae06ac6c48d79052a358c07593cd029605c402e83791ade0da444d93d89b134b5c6c481351a614f9606d80cf0d6e4b4c10793e3a65236da9f0c1351bad4f7e23a92c4a6174c2c10953dd8d6a2cca9edcdcf24ee372a9eac7e70ed94f369e693d4a7b34b5c6b181ab1af20da40d68d8b279e064c35b92cf04ba4e5c6b5824116b54f5e9378d90a7ab4b5c6b1813b1a554f4e03e80791ad64f469de8cf6a79f1ad423684711b0a49dc6c053cd83560c449c853cb9c960c446b753c9853e4e6a39bc7c10e6d4f1e35b8de71c4e021497953c3a78636ba9d4c1d327514f1606f84b2a7870cb472253c1888a39529dfc29b1c0d4ef604086b704de095a9a2d3450185) (ReplayFast.packedGroup 6 0x4e8c1598bab05661adc5ad80dd01b618bc44d830f276e4f0c1208c568e7f0c3c06e80db057618bc00583790e7e261c5db53298362187a4c3d3b706d24e84716473f861e4edc06e80db057618bc005872106f2226c35d8bb706d21cfc6cf808902f6063413f89868e7f03741b48e8f0e7e11bc239939e8e7f226c18793b71bd6064c02e92cc85771aec15d86468dcb4cec75a846b1d81188674481b11af10aee31082bb0dca097c39f52db8de6030a39fc30f0e7e06c46fe821f1ce14b2e3638e808e7f04d46b2821f1ae91b961878621276e01b471e81b1270235aa15dc6bb061e037406d86330ba2188431a889b276e37ac0c9805d259609fc36382bb1c7a38d471b81b308d61c8496642bb8d760c3c9db92cb04fe1b1c06e80db0c6617443108635113637ac0c9805d050e1b940d992c505760da46d28da708d64c22372c30f01ba036c31985d111364edc6f5819300ba3ab475d846b25990aee14386bb061e4edc965827f0d8e037406d86330ba2188431a889b1bd6064c02e86b50d6e0de49628369065a4c2415d8b5716b21d0439f842b1002204c75f8ea70dca1ccc1fe8245000a01ba965c621017a0de4962836914754b1674481b1271128a61b4832d1451188618793b71136037406d80cf0d6a1aec310847508da11c498c92c526c618cc2e88ea71d621104363843d26d612640c6827f1d2605ec130840312ed188631a889b061e4edc6f5819300ba188439080c30d961bcc408873d27d64e62390cd89051638b2365c0c3259a1bcc408873d27d638b412f8dee8c430c3c44d93b71bd6064c02e92db06ce188414392cb0185188618781af276e187e09a8d6a861f226c0c980dd01b6017430f8621035e1c84317863526520c3c6cb8db51c1a386c365807b01d6030c37988110e7a4f5c9f58e08a7af037406d926f0e410c3e06d87210c3e033c02e86b7061e4f5c6eb80eb281a396c1b48ca5038a072ca05540d81ba036c937540b84b638f29ebd32901ba036c39086330b66226c0c980cf00ba1ad435b93d71b2603ac98c940904b600d40e2844525ba01fc6d354099bd636649edc1cb25b94c6635a846d08e24c629ebd32901ba036c39086330b6618bc0c9805d0d6a01ec9eb8387280e4b74236847127b5501e07686431b750e1e06d80cf0d6e07140e58386a7af01ec187932901ba036c39086330b6618bc0c980cf00ba1ad433686650d6e03ac2ed83db24ee4f5c0e280110396096c9b1846d0a7e030c37a86f910261f9c38587bf02aa4ff60dc8560a7af18d496e821108da1c9c40886430e7a4fac72a539381860da4965d2cb05790c3e99480dd01b61c8431985b30c4206bc30f830f032601745d28dc327263a2403d80eb25ba4dce35a846d08e23a04995d2771cfd4ca606e80db0e4218bc31081af019e1adc994829505120a3c71693011c954ca606e80db0e4218bc31081af019e1adc70682910516381c70493018596095a390c621035e1c84479c8f3052e0a6470648f39c460a547474721a6e618840d7861f1136064c06d80cf00ba1adc4798e231b5e37747478ecf258a01ec06186f310221b8439093011c8a096c12b81c503a60974702803f25ba01bc0f785e51da54c0644d8daf00f6064c02e92c501861bd4409870b01ba033c35a832d258e054c0ab80030a7e3b042208447269249c63638d2691e74dcc31081af0c3e226c35a88f31c363a246d492711c7a0cb4980846f08e64c6e98d8ebaa60349c471e81cb113636a403d819301ba033c02e86b501861bd437b881310021ccc3c4824b0c023aec93b84451d5a0df41c685c526023a72938c89b1b5201ec0c980dd01b60354067805d0d6a1adc12d8035038a074c2228dfd1d7600fc23792dd018616cc2e286f31d5a204418b48f3a6e618840d7819300ba1ad423a932b06f24ca4479807b01861bdc400878927ae49c46da8e0d1c2e4ff470453c786d22e62938d271035e0de406d80cf0d6a1adc0e281c72726096c9e38db71c6e4ff61b4853f173149c623a819300ba01ec0d7837925ba1714a0393fd24e2373c29f93dca80f16cc06e80db01aa033c35b8e7f1c5a096c01a83eea7fb49c41b493f927b949c603d84750d6a2e6493893f98a7e3952479c621035e0de423a889b0326036c06786b71b2e367c6c98d9b1b320da412d88f3038a49c2994c621035e4cac1bc84751136064c03e93291b2e367c6c98d9b03960da4938532b88ea4dcc44d819301ba033c02e86b5265605c46cb93f91bd636649c380c30c0249dc22286f726be36941be838d1002368c3c49300a7f3226c0c980dd01b60354067805d0d6e096c9de8035038a33e403c803b01864b7437985b30b8a20446d283178dc20c5a995c62101b6035406786b726524cac6db825b006204aa995c47526e6064c02e807b01861bdc400878926524f5c37c87e70f7e1bcc40886eb01b6033c35b932b27fa14fc71b8257277a09749fc8d1aa7fb064c06e80d50cda19942b0857527fa38d471d840f280b175c1f653fd9136036c35a93bd031a06e44f3532b88ea4dcc0c9805d00f6030c37b88010f124ca49eb86f510261e3c31081af0d6a19b433286b707b6177c9958c9f1c1a385c29f8383086a2dc462a8589065613cc2789240a65711d40c9805d00f6030c37b88010e56036c06786b70b8a4cac9fdc6b51c6e14fc62a53d781ba)))) (q (q (ReplayFast.packedGroup 6 0x4d46ba4ca18df21f9c3df86f510261e3c3858deb0326037406486b51942055c0aa801325d60cb473f8e8f24ee4f0474052eb8df21f9c3df86f510261e3c71a93631b6e38f421784470ac215cc2ba8e3b081e12b2650c19325d632849d0c6b50d6e4dbe1968b70a58f4b1c6ee52eb9b6e4ff471e46fd8dfa030a962c32d0d6e4cd2689cd8b0a7e3612124c0b7061e037406d86b51a2606cc0d892c3049239d493b93f1258a04d49d052c59b2211bc6c24e75836239d2961d2c305220a4c73f93f11d1d4b0e9db8e2d1c6a4fc49cf42498492344c0d881b3016e226c18793b71bd6064c06e80db00ba1ad406186f510261c2c39992c324ee4fc499492c502a60044081824b25d63642962cd13265206cc2ab832d258a370a994c30f276e4ca46db52c39b0238d473f81032765092668981b104924dbc96193a1a7563772961c0b701ba05ec963846f26d64b0a1b5c8010d91092668981b103660c3c9db936f04924e7ca0642499a2606c49b7814f02ee02dc44d830f276e37ac0c980c9019e017435a80c30dea204c38587330f1e4e846a6927727a637741b58dcf145618042188249088e024412e80b119f54f4e0d88179026a34aa6a6cdcb02f235329d0c30f276e187e30f8db6a6df02dc18780dd01b64fc46be4d139a264dbc9c0d3e11b154dbe68986b50a7e39d493b930d9b9e4b0e09a8d849ceb02dc6bed36f1b95344e18782bb016e355c9db8435113637ac0c9805d0d6a06bc310832d0522030c68986f510261c2c399933b02a6000c0088245049609746be8ead1d9e49dc9e94d7d91360c3c9db8deb0326017406186fb0f821fa437c87e70eda1bcc40886e1016e0aec06480db0cba19b435d86b70a7e261c1a9836705b6087473a863500de16ac31285e516f5355e06e80db0d6a49bc9ef8ead27e61872689c30f276e02dc21a81af0c420a4444d8deb0326017406186f90fce1db499d8d131bae05e46ab4d138c420a4419686b50a7e261c1a981b71b9649dc37849878d6a4b0a310c6b51cfe3a2493b853f1d0110d69b1853f1c7902de44d830f276e37ac0c9805d26764e0405b8daf1b3210d414980c2816f344c31080b727024cec44d830f276e37ac0c9805d1afa261c061940f2619261e31080b70576226c18793b71bd6064c37a88130e16055408189871af135f631080b727024cec44d830f276e37ac0c9805d1afa030c9d0940f8366503671682931d1d4e8618793b711364c360da93a110a935f605b8d7d0aae06cc962836a9afb188415d889b036a4b246df81350c42037406786b51b1614fc6c2844527320e346be4621816e4e0499d889b061e4edc6f5819300ba048c0d786211c5a3a3c14980c30dea204c3c7940d261a3a02a06c89b061e4edc6f593810326017405b933b1d1e38b414980c301ba033c35a844527320e3473d4d139a2606cca0653a185264e82a06cd13035e0aec9648d7509ea39c2689c0b71943370c0bc8d4689e7030c37988110dc201ba21ad33b1136037406786b527da11149cc838d1b4504162238440816f226c18793b71bd64e040c9805d26764e7c06186f510261e3c38586b50d6e344c9f680b71c8a328471b83831b6e50349948e3d0a7e10d45b881550bfa0cac08284f32481503618793b702f234ea05bd33b1a264fb4196830f057602dc1fe8e75844639d205bc89b061e4edc6f593810326017499d939f01861bd4409870b0de6204437082bb043a01bc001803f02a602dc6d8540b89ea36429fac4f51b094fb618793b711364f5e0b893871b5d4f063008434a6530c3c9db9328a7471ad429f89e6a7434ac46b5539f85224fb2689d3812676226c18793b71bd6064c06e80cf00ba1ad422084550d8e111c6898e451c620a649cc80c29a274e0444d830f276e37ac0c9805d0522030c9cc8da31a2600ec9a48dc6a7331bcc40886e100ba4e2602083f700dd4e0699d847308e23b3c0d892eda5da377299dd40d05754c962228e3693674b247384987a59235d215dc30f01ba036c15d89871c9606bc0d9800b1ade396c9f89324930f0c3c9db82bb1c4e226c6cd80dd01b6033c35a86b7065a261c9908e630c5e4fc472f8e5107fa11ac72a84410d8e36ec24c818d1a1605ec4d94987861e4edc15d8e271136366c19680dd01b61ad435b89871ca249dc72a93f11cc64cd63008b8294570a441968013002a0564216824a930f226c18793b71bd60aec71382910326017406186f710021e2406e80cf0d6a397c1fe898707c60df41c193c0930f037406d85b30b6e4fd218ac3fd18ad0aee4c3828b01ba036c18a862f0d760c3c31985d10b660aec44d93b71bd6064c06786b50d6e364c6db8ddb1b960cb41fe8c5708d6373c22086c7093209fc67d82611455315e02e9334930f0c5418780dd01b618cc2e882bb06d6370c6e58dd7035e13d46b1473f865a2d6a18ac89b061e0aec00593b71b8636dc6c9832d05760c3c9db86bb0d6e36fc10f8db104fa097c518430d862a0c34920461da4ee3aea15dc30f01ba036c15d862f00161cfc30e83692745187615d830f01ba036c317800b06f21cfc4c393b70e42226c6f5819300ba1ad435d86b718ae18746d78e45278628a45ab8b5904fe4b3c21586c71d81187644d830f276e37ac0c9805d0c39315e44d830f276e37ac0c9805d1d1e1876967861d1765261e06e80db0c5e) (ReplayFast.packedGroup 6 0x344a5d7c05d06aa2ebc3b548d784920a140a8853f27be068403d805d054a0a6c7408e5501da030c37c87e70eda235c1a983691b9d235e0a893df00f60684124828500ba14fc14d8e5501da03449d28e171d820a947408ca70a7a0cac18985b91d7d0c4e06186f710021cac96e8213039e0c4c92042498a7e02dc35b82491d424c9471b86b7065a236446b80e101f64baa750c1510a7e3b041248e3705264f7c0d0807b00ba3a8406180eb1b9d3a860a8853f049238dc05b86b7264a1bec3e087e91d820a4c9ef832d08f23a9c7608ea10c6a18942db8ebe9d431adc5c1866d0cca2e1430d85d517010c5e760866d0cca1adc750424982a214fc76093df034201ec99c8249062d4ce607680e51caa4ef468d5329a71a3a02750c5df26d22e0218bc05d0d6e02149d2825b1c2e009c01a81c503a60a5c6fb80c3007e1bcc96e88110b660c5c9b4424981b2034c0a8853f1d824f7c0d0807b016e017435b93a504b6385c01881c5052e030c37b88010e56083c09383651a260c44740415180f602dc02e86b502a20924750808724ee120c96184451d5a38f41c68e9d00820fdc3638d1f01ca497414282a10556396c70d82610396091403792c994ee1cd292ec08709061ad42228029259218ba750c24902a201ec02e8ebb1d420a1415082ab055a0a9c72d8e1b1d1238f407681cb033e4ca475693390856497299cc05d01864b7437985b3102215ac3708e9d24ea3b32994c46b25ba16f47664ea188fa092475d815100f602dc35b862f0c86396c44d8ecd1c7a3a8414380ed0c6616cc02e8eb11d5a4fc470d81cb26464b74395842b10021cd41254eb181da11ac18a4ea1833e4ca2708c3731ce116d605b92e2849301ec0d08249050a0a8415582ad0b6a18847258e0d27c23a2a2dac249054e0aac150828501be034429e853f0342054403d86b50b6a49dc22086c708aa11141be85bb1d2e384424c93ab1d423a4c2018eb09d430ff41fb8ea09c23017431485b31c2238549e98e509c23017423893391c213a5e07680e51a15384602e87890e560f8c1fb93231c2116ee29f81a100f601745af93631c62039401d8471276516d615382ab05420a1406f805d194e38dc72a8e1701da072c9e986271d7e4f84753856b1d2e0104201806f0dc220443939323041e16ec2da93cea7c303b423885bd06294f4e0e586b70c5216cc108872b10022e1439a876b048a0acc1a953b387ee13ca3a2c3f718ad092629f81a100f602dc02e86b7049211f431786330c6a190c2d9889b26e23a0471b8e5506c203b41438367057a1d043a288010f821cac37d93230186385c23893f11d4d4dc635a9370a7571adc5ae42498a7e054405b86b508fa18bc31986430b66226c124936b26e3021c222802925914dae05b847d0c5e190c44d92eb26d60384034806b27054dae72a86bb0d6e4daa124c53f034201ec9b18b5f0492390423880e505160c5244dc6b7010a096c013889aa6d7020468d827f04c2213a975ce551c6e0d1c35d86b701ea373c1bc8d1b04fe4b2e1308a28a5931ad404392eb0881226e35d86b7010a095c12d80e103a64b220a8c1511136035c15692cb1d11226e05b86b711364ca61b28e8891371adc19692cb1c7a009c011825a82a3053c0a8807b00ba226c994828505420ab41538ca11c5a4dcc72580e5007609849a28092a65311f405b86b50c5e4ca40438441088a128499dc02901c14ca644d853f016e1adc992c3651d0102f612f80bc913714fc35a86b7065a226c01380230052035c06c825b26494b2e05b86bb0d6e0cb471e8085054e095c12d81d308fa4b2a975c4a101c1226e29f80b70d761adc196889b086a0214153825704b6074c9618ea708f24b2e31780e10c864b2607a8282a5871adc04282a704b600d435a8483088939d62d992dc91370cb423883db0a7e01ec02e86b508fa02e471b8db716be021c22080eb0076111c9a482850516092431740b988fa19b43328085274a0a9c9bf40b781b6037444d80b701da039405c8d9b19f21b1c93793ec9aaf502c7674d4d8d8e347a650ce891a1e14fc9654b5f9c7a341c29f86f18d8e38da187c6431a16396c36393f88493190c71340b9816e03b40758dbb01724b246df40b9816e03ac0728cfb0d8e373c18793b71b6e09246ee86010d6a1adc6e180b9065a0e045b78dc7084a11845af40b9816e03ac0728cfb0d8e373c18793b71b6e09246ee860101da36ec05c889b1bd6370c378832d1bae06c46b18103194208746d84ca180ba00fc0e493710495092605b80eb01ba036ca03862e816f0c3c44d80dd01b61ad405b82491b4a49dc9f893ec8577338c7404249849202dc44d830f276e37ac0c980dd01b6017435a86b7057606cc0d892c31942353473a92772652355c38588130dea4bac0614d5782aa055c081832d1af1353665082bb0366092405b80dd0d6a1adc6ab8d4d258e49dc975d36f27394b1e6e586e502f64daa6a6cd571942036c06e830f016e0aec0d992c30362092444d93b71bd6064c02e86b501861bd4409870b0e661e3c9638d4d24ee4bac0818159065a4e42975cd791b0a28ae51593c09aaf4ca415d4ca181b6037418782bb27e239d215dc30f276e328499d80db01ba02dc961885505260aec9648e2899434cec18782bb016e355c124889b276e37ac0c9805d0186328496481af1b7e)) (q (ReplayFast.packedGroup 6 0x38b22dac2ad0b6939463368665050a4dfa718c6b51c23021c2224de3a58203826e5c3111a9b18045814ca980d20a740704ca19b6e0c4c67d49b38cda19944d94c9b85564fc262bc3470d6e39446e58379175f0da45ac4b7d96fa15c25c2c05d1ce92df624284891d6926f69b493da93670a849bf48d7810e1ad42408445071a02dc2b68441083e0d1c0a593631c6211cc1fb8e450d8e497424b8d07031a0a846db837902f6389c1b489bc91a302dc96a400b90aa002a44dc1c525b9170e02e85c290ab02dc3a2c6b50c4311ec2b845ff8dee20043958e45010a4e94711834711e602dc02e86b727ee0a6c0e3825b041e009c0188311024e36422dfc249017238d2124c3db08d602e471b415185160a54704414d854e226a04cc6b5016e12242b8400b8d6a054404c814d24ee3ab412485bf06a63a2400581951bad002e767800b052611cc03d805d0396170e2e292dc86a716fc03d819f065a0d4a2dfc0e51a990d4e76782930d6a49dc7568473010e017406186f310221bac1a98e5b0d8e11dc0828d1e86a71ad493b8ecf1d5a11cc149805d01861bdc400872b06a63b3c1498ead016e017433686650d6e386c2ef81cb0b8a08544688311025a362a124c15101323b3c35a814d24ee3ab4239808700f638f49d28e1b052e17142e182491d12067c2df45c3813238f40a680ed1d7e0a6c72d45bf8b7e1ad493b8c571d5916fe35a92771d5a0fdc21e8e9c829b02640a680eb1bad10962db8b7c865717145be431385364ef20a6c0991d7605341898e888017386c4d9800a8627054404c8009016e1adc14f8e1106c1092605b9304829b054404c8ecf029a4edc9628e3c829b054404c8ecf08de01ec0cf805d0532030c37a88130e66386c0a68e3d0c020cb40e5824a829b026470d81511d9e11bc03d819f00ba0a640618541029a396c12486371d990abe34c92408493021414c80c30dee20043958ca90d6e4b3412e8259038a4b7410785c30b7e4f3a0a6c0850dea204c36286f310221bac04c807b00ba1adc14d93bd04ae096c68f825d038a00ec5d78093084a053400b409982a202dc1248099055e0c4c19580e519420aa42dd800a865702640a88249055e0c4c29e8293010e4f7c0d0807b00ba1ad406186f310221bac2ff800b1c960cac650410584c204122ffc249055e0d4e05b829d0b750c4e0d0807b065a188414e8313010e1ad431080df088a0e341be829d052208ec93b93df00ba1aec35b80c30bfe1bdc37c86fb10021f9c3e087890eda1fa41a986c704fe28c442a86250e8a0acc72848558d6e1aec5c1861b0c8e2e123a2c05d0c4a0f8c15983f71c99188631080b7010e01a407193108c430a44034823b0d6a49dc04393df016e017435d86b701861be43f3876d10aa0d4c363843d08ee1d1413f844101c22e14518849b056639345ae83f71ca117fe9ef829100ba030c37988110dd6398c04386b524e20cae1308477020b04145d742af813209240a885ff055e0cac0728ca1053e0c4a195c151049202642ff82af010e1ad406f8445071a0df414293df034201ec02e80c30dee20043c4938b02a214f402e86211c1a4f4473d42af8d6a49dc11d8347065a0abc332866d0bbe1adc1958b811706186c1618b848657199433685df0656388a2ffc249016e17fc2dd83128bff02640a885ff0d6a092493b88d719364f7c03d81a10a7a0a4c02e80c30dee200439593e30012383264dc0091cfd235e1248855816e16ee04386b50b7517fe0a8824901320cb42ff86b71706199435a92770cda177c5c0861b170a02dc3a2c47726e117fe71186650d6a49dc33685df0d6a49dc195c32b1d6916ee23b80fb26761112195c6b7170216f47694099816e1adc04c832b276e4bf4716432b82a2026429e8249010e4f7c0d0807b0d6a0cac2dd80df050a0a9414d84450c423834725838d0b8a03b43a28e7a8b770cac12486b5010e1adc750453d90aa3a3a195c0991c5a16d40a88e451c0e0a5c12480870d6a037c222838d0b750266124808702a24f7c0d0807b00ba1ad42ff80df050a11141c68099276e0a7421a8e311c4e01041fb80ed09e5026612480870d6a17fc06f8445006a0a1435b88d70536096404c83138d8e3a5a04cc25d02a2199435a824924ee19b42ef8087088a0e34220853d27be068403d805d0d6e030c37988110dc23a94363809917062e0430d8b85093a15645bb409980f6017406186f310221bac04386b50882111c0a7832b0132378c6818c9b0b8a0c4a752c05d1d6a4e2475248d782a2391446b80e516bd17fe124815127be068403d805d0d6a3afc2ff93b7086a4e7c061843d273238c275fc087016e1adc07180e516be096c01393108bff05441a388f30d6a092404393df034201ec02e86b701861bcc40886eb0bfe235c750c25b006a329e23b8444975f00ec04b48d782a24f7c03d81a1068e23cc02e80c30de6204437586650d6a092493b866d0bbe021c35b84351c0e17145c0814f16be11dc01d8105012917fe043807b0d6a1adc722825704b6097401a81d3088638142238459007e025c69342498a7e0924994853f11ae38dc124828501ae05447608ca70a7a4f7c0d0807b016e017435b832d170617fc5d7829d1caa03b406186f90fce1db41aa830d1d412ebe29f88d71c6e0cb4124828501ae068405b8e1703962ebc1888ea1825a) (q (ReplayFast.packedGroup 6 0x235c71e401388d20532003c14d1c4d000e1688003001216d4001c00705a2002c03d805d0d6a394400193b70e42030c37a88130e161ccc3c7835311a204149d0853d1cfe49dc7408e3b0c024f042198013002a111c0aa824702ee09741308d0f01ea02c2082c8d106a6394403d805d000e0b4400193b70e42030c37a88130f1e1bcc40886eb00161ad44c3853d1d563a0404386c708ee041468749879d3a23461a9800705a2000c9db800b0d6a1aec72286471c82219631b8c5c86a7394403d805d000e0b4400193b70e42030c37a88130e661c2c155835310ca11f43198c9b0b6639fc18a8e8a90cb0aac034800b00f602dc35a86b7065a23340ac8011048a098423e925d0c6603849b585b301ea348c64d8eb11a2d0d4e15593b708fa18cc64d85b31c6a0c5472040039ca2002c03d805d0d6a219447980c30dea1bdc40988010f1e1cac1a980031d3a39fc706853d24ee3a0499193c10b660e042b58e7a80070d4c728807b00ba219447980c30de6204437080031cfe4b1c035835f0ad639ec0208ea480072194168800b0d76000c9928e2280070d4c728807b00ba2194479800705a2002c35a86bb1d2602144688a2b01ae037c2d9800318b6186c3238c5c8007001c03d805d01861bcc40886e1130e3ad40018ea580de0fc41f64e93800e0b4400586b506f24f1c6db4a2b810a030c37988110e7a1adc96e81c527ba096412e82b691a3021400386b7269d0d4e728807b00ba219447980c30dee2004395835311a20cb470693e30a7923460058e9286a71994432866d07b6177c00586b51d4a002c43286650cda0f6c2ef86b5260a219472888f306a6199433683db0bbe002c35a8e8f00f6001c4688ecf27c23b4a1a9c8650cca19b41ed85df1ca201ec02e88f301861bd4409878f000e1adc06980df08f611dc9a78e4506a617149fd48659ca20b4403d805d145621946c480c30de620443708e9d1cfe38340e58b850ad639ec93a8e8a90cb11f416880b710ca053471648659ca228ac23e800705a201ec02e828b01861bcc408873d26724d8c703932907e2219431a93eb1b6d219603d805d01861bd4409878f08fa002c317862901962e14257801510c939460cf81951b8528ae51582d11b12001c005807b00ba1ad435b80c30dea204c38587331ca2383419688cd02b2055c0088177048a0974130825f1a064d6c6ef4e518dee200439586f310221cf423e805d264616cc2de86290c6a0af49ee8e8a94570f6c003847d01723944716819f26520ff4720400785a2001c00485b5000f0b44005807b00ba392c0cf931f1cc60a6406186f510261c2c399878f25ce001c99593b71456389a995ce6300161aec992c6470d6a316c336866518ba186c2eb8c54a5cf0b44725819f263e002c99593b725cd4c7e168847d001602dc35a86b7029a4c92973d2e71c4d001e35a931e800701ec02e80c30dea204c3c7870b001600e40038003007610bc0aa933b1a4e111c0bb825d01654d9612b8e2ca69f095c12e933b80f6017400593dd259d4ce605b814ca6570f6c332866d0bbe1ad47048e8f1cc54b9e03d805d05a2362406186f510261c2c11d800b016e1ad435b93b91192056407e810325cd4ca603d805d01861bdc400872b0dea204c38586f310221cf4370800b1c0e38b4766806f0b66000c002862902b2083c31a834905794c969dc8b70a617396c27a8d6ea5cf04a46b74441a69e1102963c4791cfd3afe23e84791d6938a623c8e3486a7002c03d8ecf1c7a0d4c7558eba85a30b4414e80b70d6e0d947144eab87064f02749c6b50d6e2dc2714ce9305a24edc7148e651d3b002c9d04e9384460b42671c0b7053e1adc1b083731b7d187698580c28bff0a3c96942d185a202dc14f92e285a3002c35a82d10bfe11a4937939d0c3a4caa2ffc2d1016e1ad42ff86211d1117fe16880fb001602dc35a81a10bfe49bc29e861d1cfe01ac93b8e811c76038414d8ce29c771ad404292e71255187629e8e0d0d6a19b433283db1d3917fe1688e0d00f6017423b847908fa3a0473f88f30a7a0e0c2e280c30dee20043c483e307fa3a2a168c00b016e1ad42ff84690ae20b42220c6b508d202dc2b6800b02961b9404384410d8e10f42bf8497031a3a4c9638eab0802272a168c4690d6a38ec9ef8ecf08e611bc30e82d09c7711a493745ff90aa002c05b86b50d6e3afc2ff80fb16e224bc49980e1065a4efa2ffc19f00f6017475f926f11e6030c37c87e70f7e002c35a86b70bfe4dbc03580b71c7638f4988c0fb258138ee035819f24de002c05b86b50cda1994499856101f6038414d8e3b07e2501271dc00b0d6a19945e9840f1c764a442848c5ea60305ec9d145ff801602dc35a866d0cca177c1688e8f0bfd49be150926e9d7f11f4479930108f23afa980c00b0d6a19b433283db0bbe4c04982ce2326ca3152980c00b0d6a3a3c0cf807b00ba030c2ffc00b0d6a1adc9b785fea5fb1e1c975c8130f1d4b06042829b01c149c6043844085a31ad433686650d6e3ad42ef8c5516e2316c497861b065a317471a829b05a13b3602e80c30de62044370806f000a4b72168c6b7010a095c16880e099c7338c7164ebf81be034c00586b50cda199435b8eb50bbe2dc462d8c55065a186c71a930118b93a967068e8f0a793a8670383131a053a762ef8e8f8b8a315273acd0f0626) (ReplayFast.packedGroup 6 0x382168c2c301c10aee19686b7266a3b3c29f93a0829b32dc1178d9c820b14fc73840b78a7e0922003c2450022072c0ac8e170a7e386a001c003271a1adc05b83650007000c2228105000e01a435a9277010e000c05b86b7029a0c2c6d2414d8d6a021c05b86b7029a0c2c00180b70d6a357c23b84f50ae236a20a6c0b708ee38c40198128800f1ad40828003016e05343c28006829b1ad4082927700060b4415d81050d6a021c05b86b7029a0c2e0ba8033194d05360a8814d083e000c02e8daf1b36365c9af847301da11dc718838d1b460fdc76686d3001a08420a6c6b524ee000c05b805d09064b0c7188033071a4ae46d18d9b1b4a365c6cc804107ee03b403786e110221c9c1af9322820b053408293b70b864b5c986814d020a4edc2e192d7000605c49db86c327ce4f32082c30b000602dc35a872125ae04140d18007256a3602082c72125ae4c340a688f305761c8404192d70d6a1adc05b81750062180c3c4853b08da11bc082453ba72e343c96b92ed0f1e14ec03f805d01861bdc400872b0de6204439e86eb04ba000c0b882b9259e186c9ee92dd0426109c00281c70622025c6b2827119ed1e3e6b781311a7d1e2696b8ce325d91c860018d2d0276364a185c14d06164edc42a85c325ae000c0b88a2b0d864ac43008d568d871e3c6c8461f9caa389c3008e628617000c185800708f6345a185c2bb029a23cc18586b50d6e020c05b817500624b5c3018571029a23cc15d830b01064b5c35a86b7016e05d401886030d86053415d88f306164b5c3c48d0f07b61b9430f930b272e0974390478980fe28aa390c3db0cca19b42ef805d130e4b3c2e293410692187230fc30b01064b5c68786b50d6e02dc0ba80310c060f6c372805d11ae1104650807d1379180e35b80df11a10c2e1ed86e5000636bc6d38d971192171403f80031b3603b418a8dac829b000c05b847d0e42053403482ab193636940418d2325e1053623e8d1708fa02dc35a8571057611f40a692d7061614ee9f78d6886170aec23e8721029a020c96b80b725e2343c35a86b702ea009418582a70066054430f8d7d07de4c340e5807d170a11b49c0430b816e348a0a6c151000602dc35a8da71b2e15c400180b7029a36640e581710c0601fc6cd80ed193a017435a86b7000e36a498c92dd01862e1437b8629100218d439592cd25a6090434b830b16e214ec920472188fa02dc35a86b70f12020c9788175004a1c841558d2381c203d40c8472188fa1e2496b8d170576343c39082a711ae4c3268bc003016e1ad42b880069a1f03ac0768dba91af0e0c235807f02a202dc96b805d01861bd437b881310021b1439588d71a1e1b0e3618d689a1f1ad435b8083016e05d407e92d700ba072c00b803d1a560c4496948d7a5ae187a3c4c47d0576000c6cd8da7051601fc3c482ab0c6616cc6d68eb1119306646c947898576000c6cd80b70d6a15c40018d9700fe0a2c0038da927c236b2390c3db270516ee6c487211c4d0aee00182bb088b4e445d242bb801602dc2dd8445276e0a7415d88c8888b16ec00180b70d6a1adc3c488d7010e49dc2228da5006605d246bc789001616ec05b88d705760a6c96b8ca1261a338e96b800302e2180430f4ca1a5ae4bb246bc003016e1adc6d285c300d6021414d8257059203823c4c5bb016e1ad42b88665001619b41ed85df11e616ec00180b700ba1ad400388d7083e021c222803306fa0e3495c8da31b5e4d7c1fb847307c625643c488010dee030c07286c719f1235e00585bb000605c405b88d725ae0aec14d8441130e1804515d3f51d75261e96b8d5691af199433683db0bbe000c05b8daf1b2e170c07d85c5010a0a6c4ab80e085771ad435b82ba8b87000c9eb45bb800605c405b80df0b864edc46b8ebf1c5218042dd84791d4d235e06f80d900164edc46486b50d6e034c05b81750062086c336866507b61752464c00302e202dc6d785bb270d170e001847b01be034c00580b70d6a1adc2e188d725ae05d4018825b0b76232246bc4791b49170e06f80b70b76000c003800b11e6037c06980b70d6a1adc2e192d702ea00c4468c25b11911106332866d07b6177c2da84408b8711a406f80d3000605c435b8daf1b2e369c9c3807f0626096c67c81c501ca170a464c00302e2187c976860126191e3e3008d6a8b6b39142e28e068883381c6b5843386222d221afc5bd1b590aee04192f102ea009415d80e085a3369496b8d7c857703cc0c8412d8d9e1b82005c47d24dd001e0d181a71b164b5c6d44003816e000c071800700163a5c0408009055a11f46f1400b800e000c0758ce2800f04b4005800301ca001c35a82d11a1e14f436382ba85a31adc35a800b26de04b6005800301da001c35a812d1d2e398c7138081274a3824168932718a90b4600180ed025a001c74b80811c4e4e941af412d800603940758ca0800f11f4937800301da02dc0718e9701021adc35a800b000e392c19688c901c20aac7048afd025a4f2a001c2d1000600242da800281330da45ab4003800611a405b86b501324dcc2b88e8881333a7404c4249a7ba500a04cc00308d202dc04c93df020a11cc237844104910d4e1b4940284931ad498d4105816e1ad4767856d0afe37740a08ec881634c84731409980060b4405b80131c5a02c49b1846d013238f2058c4710492))))) (q (q (q (ReplayFast.packedGroup 6 0x375c29f864710ca376a222c0f1009a0de4222806108de0de40de836900ca4d4c33686650bbe3ab42e28bac888b3b3c29f83528497000c35a8cbb24b24f1a05bc379031a02dc1b488ef049502de1bc80b71bad092e1b4844508de06f41258d1e888b1ad47678d270a7e05ec4df442586f21ad47048dbb016201840de86211cb50e16030821086d7021435d86b725ea095a0dec151033e01ec35a853f173207040de85610186374c3df424b82f62722122c0030d6e33bc6638cbb0c020cb45d740138d6e187c9dc8b82800f04140038085054e1adc12d81c5006a009c336866500260374319824b048a000c6618cbb18a201841b48ca4849700d401380030cda19946658245a4a2176a009c6bb010a0a9c35b825704b6074c141802704ba004c0a8819f00f6092c1228003198632ec628806106d24b3a125c00319960916078937c800f041429d80071c2e38dc0e580611caa373c1b480ef1949001e29d80dd01b618cc06480d5020a19b43328379000e06c4122824b065a4d5400186b71986332c65d8cb506d20c4457d424b83620daa122c10506f214ec06e80db0c66001c0d882490b6605440cf807b0d761adc13f818d06d60cb41c282451b6a4b2c681424580c24c8c0e580610e5a1cac3e088010df61cd412582450856098497f80c2870b1adc7048dbb27961094685436b82a2389c7038db71ad601841b480ef06220e120a6c6bb04fe000c663836b1995001e082837901320c5c372832d000e111470d853f02991b960038e068a77041429d86039c6e0cb472a83791b9e0da435b8b5a8a7711f40828151033e01ec35a86b706f214ec7038e091b6a0cb41b480ef11862d645ab842b0a7e030c70d86f30ada20442b98719038605e469c453b88fa1ad42b8800686d7000c35b8cbb259632b2195c6f90185001e030810506f205440cf807b0d6e026418b832b065a11140a6853f1bae0da40778b590856030c37a88130e161ccc003825f1bfa08b4738414d809a0de432e86b50cda1aec35b814d16ae0da4929822d0b5e371c6d8836b1bb51116026865d0d6a19b435d86b71cb614fc0a69253045a39342d78de71cbe0dae2cd8b6c865702241bc8e271b6e2d7c1a943178d761adc13f818d062e0cb4195836b0a7e375c9658d1e86d71ad435b8b57145a0da41308cfa86571ad435b8dbb1a16396c0bd853f136d0c5e35a8e271a0e36dc71e817b06d214fc4df409980061ad435b8cc7199632ec92c832d013105361ba8248820b1adc0a680cf01b6032406e8193020a367c6d38d9700fe018414a800b27ae36bc9d4831304ae11bc6ca8cf904ba011418b843501ce364a18bc003196e111c2248da3082e0aee16584ae820b0c5c082800319be08bc7364105801623cc082814d01b6033c33686650d6e0cac15d93a90626096c0c6803506d601ec00186b5198632d46778cbb197e32b4030831108de01140bd80e7135a4d2421389a485770534332832b0016041406e80d50cda0aec2089404884b05ec4ce436b8bae4952195c00b020a05340d8832b0822037406a866d0cca5012195c00324b2339c65d93a1198e0c4c0c6930119590416082831780060d7a082c14d020a03744d98ec126d2199433685df0d6a0c5c62a832d029e38dc5018313031904160a680dd136623cc332866d0bbe1b94996807b0326036c06786b7020a14ec195823b27520c4c12b825b031a09740e28425088a38546b48db51d42377c1c1810302f60114073801706d6024a222c3111b02358c67b85c501ce4b72212c42526ce4d84212c6b50d6e2c04597814f13550cae332866d0bbe1adc222832b1c2a381c70f832d0c02109229dc6650cda177c35a86b71c46364475a83111da616f45808b2f2786053c189818d135504160a680dd136606c4301822f06ee0414124432b86220cac1968d6a888b1adc2228433865a353215dc003198e0cb429d414d8576000c0a642bb8d6e0aec042829b04b6009c2e182bb047610cc73a93a91bde0114706806100164e74740807b11e61adc042829b04b6071473f83830e4235e4081819d002e1b1440986f50186039c6e144338d6e0aec042829b04b6009c2e184328f1f16e464745c381f611e407044338d6e0aec042829b04b6009c3c484328b6b12f492244338cca1c84005866d0bbe16d470b8d851d824da421945b58d6e0aec042829b04ae002c390878f0b8616d23c7c6650cda177c35a878f1c46385470d8e1f0a7e16dc597478f8d6a1e3c59793611aae3ad23c7c53f1d9e4d845a4478981f61d1623d80e08e431adc15d80850536049c12d46038cca19b42ef80030d6a330c6778cdb24b23a3a2dac2c704910dae1b586ee824f00c40138126886b4d1404b42bb80064b4400593d7086a0aec1af86b7065a16d470b8d8506222c1a2dac32d07b61ad435b85b50c061c845b786c30c020c44711472187b616d435a85710b85180e24293a10b8714fc68983111c3516d619686b50d6e2bf4581853f0c022df476742bb80060aec1afc35f19a50aee332800b0cda177c21a93d725a21adc19682bb1c2e3614760936906222c0215dc43500164f5c3a282ba86571adc1888d811b221b0c195453b80061adc6618cb51b9633ba21ac00b27ae4b4435a8e2d1c0e35ac188844507b64ad435a84351665111633686651c6a177c2da8b4886bf08bc732430b8582) (ReplayFast.packedGroup 6 0x39940038013042206d403f814b02e20dd4124842b01864edc11085bb01fe16ec7248dbf0346017c077836914b24b3a07fc07f25ae358c6b7830d06d2095a061c00702964b5c108817100260dd4124842b036a01fc04186b7018604140a880ff029a036c0c981751c9236fc97986b701de0da49678afb048204bc69d4175a5ae358c6b780ef27b1053696b814b02e205340de80650106197435a86710cda1aec35b92f102ea00c40c8830501e202a410585a9077e01d2122c07901d2099402280928423001c00982110006337c1138e17045a37dc0e38e8102a24b5c6c2805f0622083c39388110e7a39540a581710d6e0de46e780ef06d22bec15b824104ba4e5c71b42118496089c11692d70186092c03f814b01fe2e947068dc31c963a2c6f78197051203bc0e382112572036c06e81ad1d124dcc96e85b30b7218cc29e4211838e0a2403f814b02e200cc07e8d470092091496e821108520c4a122c5b30b7a495473f40ff86f24b5c061807f029605c40a88249085610b41868317061e36d46d88311070e4f9439687c10da234c407f8244862f4b5c0618151061a020c35a86b702ea03f41878db51b6234c418881c70092083c189c01726da1cb2187c1a302a24b5c061830f01de0da4967825d272e04bc69a825f1a750c3e0978d3e861b4b5c6b18d6f1aca06640778369259e097412f93971ad5095e9db806311ca360405b86c284974b5c0018cb5197604bc65840138006004c1118225199d09160248016820b04146ba41b58006333a009c00306be001c04186b50d6e004c189829b04b600c4953414d829a0922009c0070016004c11780f7037a01940a5817125ae01d42088e6d036a180473c41bd81061ad435b930e836b110471a414d884e35d459081058622382a061c05f00c235a2009c14b02e24b5c00186b51986337c65d8cb500c20a5403f81990622002c677846f0c02331c9cb93a90626097465f8cad01ce011421a84271665001e0018007002632dc1138d9c813300d41eb40138026001c0018cd3044e3992009c10506f2001c9db86b7002639546e78e3706d21cfa009c10506f2001c9db86bb0d6e0264061814d044209f400992c51bba381412f8a28829b067c1bc93b70b7637ac35d8e271c8a36dc23780ef06d208843238e410c6e239c36540c3800e04141bc8099033e4edc2dd8deb0d760aac05b847d0c5e18d40a681b5065a06f41138221049209f41258257048a030c1868dbb01d233ea186c0ef01ce342a12bc46b0856315a125c0631cd5091607c86b5010202bc24e85668187030c37988110dd609146dd8de71a1605ec0228263012509165a292cc837b1ad435d86b7009a4cf4028937908ce26dc4dc8427136906d67138db70b7e38d4077806327250536155847d0c5e18d407c80b7033e0de49db85bb1bd601a435b83170112020407081b5049214fc5af830f1bae3ab49f9832d06d203bc0318b592612109c12e8b5513ea126499f4099a76e000c35a86b7198e332c65d8099029a0cb412283690556122405b8b5916ae18bc66d842716aa33ac24c846116a60fd466b4105800e000c0de8007000604140058007044a000c6778003276e4b1466341bd844a334a082c22519bd02de2438c9a800f001c6cb80611b4e01fc0828d9f02a2366c0b886b706f2364c0cc836901de02dc0de93d71b5e021423780c30de6204439e92cf27d6097430d889b04b106f66cf8d9702e206f42158352837b01fc0de80ef033201849c940b9810a48fa05bc105000e367c6cb81511b36364c0778da700fe06640308da92632030c37988110e7a4fac31a80b71b5e18dc6d640b780c211f43178629054e16cca0440b180a2494a003c007020a3a0405b853d1c96383433686650d76191c2eb80b11d1502de7328e4b1b8603bc706828900c2000c66986b7016e12241168def038e02e431a92d5019e036c31985b304221c9c408873d0572097412f93648173122435a80b8837b122435a8635017318bc06d8570816f370c0ca800319a6019403d86b71d1211b407c80b7010a0a9c05c825b0822007c03a40b78006334c23e8e4b01de018414480c30dee20043958e2d016e08b436540b78512018431a86290b664c8a058c6370f1d001e003810502a20de412580b11c2e39546e7806106d203bc2228ebb036206f46c240b18496036c067810506f2001c35b80b10aae06c412480b704ae0dac1868db51ac60c445878a79084e1092186c25d049215040a8819f00f610cc1b480ef175610ac30185fd0a76327c6b4830d161d180e711853b80c24b3a219c2490a821adc7048ca327962c3c53c9245084b2c1c124814f136202a459040b786f2054435b8013016e36d46db8ddd1ac60c4421940b78492067c03d836901de2eac21586c300be030c37c87e70eda02dc3008e07037b0c4458740b7833e388c7228311280102c60828379000e02dc7048dbb0162396c03081bc849704141bc800702a2067c03d86b5084a385c72a8dcf00c20da40778603088a3aec2b88469049511160018cdf00ca373c0cf807b0d6a1adc9ef80c317322d6c379814f1022272438c933d031a070c078857524c63ae2212c105000e1ad42128621016d092e03080850d6e037c12b825d259d02de0828379000e1ad405b824b0a760da42228e2313fe386c29f88df037914ee35a86bb1bba)) (q (ReplayFast.packedGroup 6 0x7042bc4d23854a0d8a68fc563087d345e2938cde9a271c5c0c24d0f8d02342e36b84d69a071a0436b927e99f71b5c26e43d98d061baa1e7c3cf00420f6267cc66d0d7d33de07a80ae99df0e341e84ceba522199c2d54ce785be338e3a882f899bf130c27147cb8f96114266dc6550b39335e175834299a7130c2724ccf878e1392665c2d50c8d331e28a92989987080c1844cbf8dd61cb43044cbb878e16ba656c503195a135a65bc7c50aed32d60b285509963164401b4cad8e66203494c4ca780f601fc58084bb0f6a4a5426b4ca585aa0dea651c805253132860e0857c993f19342ce4c9d8b22163c01b4c9b8f96113a62bc4c30a9d314632086be981f201c9184baf823e06125d5c20306052e961e084e0970b1a1c35f4b7d8e2e1ae25b6c81505c24d2c19a4b5f902e1a825adc2e106692d661538b5783a609525aac07f00fa2c0a346c5090cfa1a345a2c81725312cbe1638374960f06ec0c14b038b0e1822580c4bb0a912bf6152833b27352bee030878b26664b8499b800d070929e602a80ac834b06940ce8a78834b2bec84381a522412bee0d1819f034e422253cc1a1033e437a52cc38307fa04b61f1812d00dd0d4602080ed080601ba082c28b06d235740828350946f0a843218a2d88fa18b2515c61508cd152e2a585fc94530334065862e93ff0434175816c83ab19e40ea80370b1e082a4fac16d25de043c2a749bf81be12ba4dec0030d7d26e600e812a936f48dc25749b58a7215a24d9c47b0add26ae2e485cd0cf1269634486be933b0a7c16d4987872e0e5433c497d92fa0e12479c7d907a123be20783ec91cf075c17e48e580ce06bc07048df8b0a168246bc0df0959234632286be9193183435f48c386b203823c4c29f03661e2244dc1b311350c4e0d7806706252006244880091370ab49304865890a0fb242ac38b090a0f9a411d21508ea484a410c2e10661207e23c8818903b11e41f3481987160f9a409c03507a5204634286be90130a242dc863724e60e12400c2ad0c611ffe0eb82f88ffb075410547fb94ee01ba3fbc68b0d0a0c9a3fac6cd0e8d1fae93385a08fd300c4084830504151f9e1df86110fcb4a142d446598dba19623f0c0f508c202ba3efc38b07a91f7694d8754861f01f412f81c9061d1f6e964806e8fb30e441c786788fa7014c13c8465015d1cd613c86be83db07b439287348fa3112c3e5c7310de51f2699783e280270184009430f850e0c3a21ac07908691f0603092dc8c3b018430e47bf81ce4d223dcc07f1d611b4e03186d28f5f01f49d847ad85164faa3d2c07f1d551e6e0318c0e8f331adc93d45c380d6170a3cbc28f26b11e3e00192588d671a14359406f80ba01ba2d0c67f0b41054e03d8152841f0184107409780f2025a123c07d048d055603d815482b301ec0ac43e380c60f8a049c079012510c603f843082af01ec0ab421580c20852109c061042510be03f842e812b01e404a42fd8d060bf217dc68305f50bfe34182fe89b31a0426c44dd8d02137226dc68109b5135e34084d68d4719f435146a78cfa1a9a26ac68109a9168e33f85a28b3b19fc2ce459f8cfe167a3c6c8090ff51e0640487ac8eaf20243ab470390121c0a3bfc8090fa11c4e40c87128d932004364477d90021f6a392c8010e491bfe40086fe8ee3204496d46c190221b023b7c77f0ef91d9e3bf87668ea31dfc3a8473b8efe1cea38bc77f0e2d1c1e3bf87068edb1f2c3e4473f8f961ee239cc7cb0f5d1cce3e587a48e631f2c3cd472d8fea1f92395c7f50f311c9e3fa878c8e471fd43e946cd90461b321c4c82307111c8641187e08e3f208c3ec470b8ee21faa384c7710fbd1bee3e087e88df31f043ee46f78fce1c7a362c8130d891bd640987228d73208435c46f3903e1ae2375c81d0d7119663ff86588dcb1ff432c46cd8fee19621c4c7810711005e36680168d931b2400b46c58d8a005a360c6c1002d17fe03085fe84af065412b46d18d0628da365d38d25c51b0e34d86aa8d63021494446af810a4a0232ec0852505187e34286b08167020405940af810202ba2d5c6870b550c1e3458306887f021c21f4443810e110a10dc0690435096e042825a84a702141294255810a095212cc08504b10cfe35b833e89c71a2427145518d6a15422a9c6b50aa5155635a85548a9f1ad42a743e980d60fa203ac06500e902b604080ac81570204055412980ce04a22d4c6870b5116c634385b08b5b1a1c2d645af8d0e16ba273c68909cd138634484e089cb1a2427243058d160c12184c68b06110c0e34583028c071a1435743458d6e0d121a0c6b706810cf635b833c8bfb020c917416f810605ba0b6c08302d905ce041817287d701ac1f543ed80d60fb22dfc69b252116ee345926c8a830e4c932453d80d2488229dc00319cd11160018cde8883000c66d44338006335a216c003199510a60018cc6884b000c65f43ef800632ea1c3c00319690dae0018cb086bf000c6564353800632da18bc00319a50c4e156937c861f1cc4123430d8c221afa12bc07b020205e40a9412b80ce04aa125c2690e9a09263fa87388423118c35f41b5836a05ec0bc8fb2836b3f7c0be904682eb0a2c0778369056d05c698a873282a3490c90f414d80d60fba082c7c10edd03fe3b887968187204438440078422001c7364013a5a6090498140078422) (q (ReplayFast.packedGroup 6 0xa3c10a4623853a09bc0ec8254856b01fc30081cb0f820e143cb872f056a1c2c3114eb989060e6c21f4eb58e5a1eda758ceb1022e04744ed4eb1932604645624ead9d5a20a408e88349d5b046408b88749d57019c98e4ea7900a1f3c2ce471581221c52752c6b70d7d3a8634786a09d3b14a43ad4e9787523a4e2c3859c9c6b193c3288e349d1f0e9c2f8859c89a3194c26885a09d1716342d44cef8b5616a402b8cee9d130244740c6eb0e56114a66dc2d90efe336c17d4e7f85de0c1a73dc61b0b1218121e2c3b5078a00da38ac1870e2a136a735c6831cd51fc63bf87f09cb7161c2cf8ce399c61f5a71dc841010202141638e0d83f609ea4bec1fb061125764be806e9083210446c49218ab23832420c95d10ce02341a68deb124221041208085024a42d2490c08d1242053c72d80850106445a490ce7b1266021c04185530aaa24842ab84b71c7539ee1a789329cf304647204e758d2e16249204e71911e047c4234e6d8b0a19fc9204e5f810e020c2a94e298d364ab2706c12521a1382e95785789ba71b5c6a3495d909a0d3472f882e92871b9449ac73309a9246630586be9213109c90f48fd829e4eba469c509245922e633e8889902a1ec49d748858a2a220633e884ba536201441ec691253120c694c8dd31009148e81f902b02f63eaa046cdeb064a023441e88310a46213418f884b05ce1a4c44088530a3a04744074881869a0d3c42b831f1096020c4138117029e0494802480f85f61d4440792988a470b1c291474d9c3e382c1968e288a47389c33e8081010a09fc13d86150c26079444088b912862574484869305ce161c18f8889271e1d343a387510e461b34407859f0b4212dc29185f1073e0eac49a88fd12321494270488183ca0c7c91888050f9e1d249c788851c1a220244cc59f109f1c8c3a64831907a0c940468081010a226442786931c4e234c41888050d4617b416388cf1c2b07fc13d483191320d3441887491c29389e0408085059e389a70ac31f10de245e16f811705f522d616f82fa907b0c940468deb107a22643498087010a0c7c43782df069a20c408b82fb0e8e1d3c3d487331c82231c1a788cd0a22049425e84f9201a406429f8e6c907b0d3418f8deb116a20bc48b883d0482210241ec085107a0494806483d81a6033c06280870036021441c834f107a3854092908a9c2b04bc09d813d21723c0c85d853f00ea42f42928568922f0214041884104824214813812f220d22d66f580810106387c45a8e6d1ce23ef40978fca916b387c1208e15010e020c2aa8553069e12dc2ab89171c7622d270ace1f04823852738c26104c605fc8848229220539b604080831f3e098413190290452408a689cd130d7138a604080831c52382a735c1d7271d398e2c3859e9cbf387c72dc24112c5387e0428e1f1cb605ec0be903a9cb7387c04080851f4e05e47eb4e159c2a210272ac8170a45394621385429c9b145c725c4bb09ad0d3e0438083069d20e641c8119022e21e241cc82b023a20e2724d0051f3a05ec8034e458d324a5a720c4b90a0a135a046c8d5011a0d34423814f125a22f404380830aa615542ab84b70986247471dc699024a141408c84f9251e135a71ac4d71c5b0bec486c7510f4d02360408083011a06344234825868e0de21a7c4c30aa90d36040808303190236046834d01020214041831f111e045c7cf902304c6409a1a6c081010a020c114831f111e045c7cf902904c2409a046c8bd05ce218c71a834d069e0232211c4bd246902364318081010a38b4431882506ce021c0408077010a020c11481fb04fe223c30a811712be24347cf90312052023421192ce9c5338a41889005210605fc7de4e3581020214199876105b20b1c13d81e5271e0c7c4474e2d858e09ea714c08101064414812817f1f99389e307827e8fe71fcc3754e238dd61c8c2ce4e1f810202140418fcf220e05fc8134e1b91820d2447a4a5988d6296270bc6df0c0d18f637586d90c7938560a7892a9c1b161c2f6859e9c1702040418ddd9bba376e6ed904102fa3f6a704c75f0ea937766ee910c9c0f08ac1bd4e058d161afa6fec80d245937de170874a9bdf0d2494f4deb8056033c0944de78a2a36726f1c6d90dd5377e36b84d496bf19f45af4ddda05a05fc7e94ddb82f205ec7d64dd780aa02ba6e9c68325350cc6120881526960cc26e7c1df03c219e26e5c7b30f8a15e26e3c0fb0961370e03f846d0ee136fe14a81a7266d36ee07480ef1db536de2a8843c9b6b121c1f6426d853609b40e98252809f013c03a4be38be217b45f14bdd8bce17ac2f18bdc9b63486c8ca85c52415151625d85449b5b17b42d1923b0d4536a62c385a09b47362407080830685367e33e8d9d902e48b26cdc2b3249d202e36c880a9b2b3ed409c8f9c9b27097c9d64d918ba2086a218c6010861362e0ce810302a5362604282a501c1361623180af0c1e12c26c0c261057135f602b8036856f072413193ac82e30a1c15b81712759091e14381c904be091a6bac4730b6e0f8a6b7d317057135a60d48107025135960d5833b054a0d6a32ec33b0cb909de13b8d6381e602ba6afc2d90eed357605481909aaf122492d4d4d8b0a167a6a3c4b909fe135a69fc2c706f534ee19183049a730c9492f4d3583f60c0a698c7130f8934b62708d2b8ce616a2693c7b30f8a) (ReplayFast.packedGroup 6 0x1eba3d6c0ef0f591e9623587a48f370a4c3cd4d9781da36ea6c8c2ab1b21330e18f8cc2929701ec35a807f1b4e49dc6d2807d1b324edc6cb92c31b5e19b4332894a88831ad435b817300664bbc06e8e110356001a06ac0d500ca01ac22086b501b24a142b8853aa6130bac19e454b835a152a97fc45d04e64b8e97192ff015d4c16029820aa60749c421f84c326030e3427252ff803e008412a80df087d4bf63298548a5eb0084979c477087d4bc60b292ed8aa219dc1a152e780f601f45ad52e38196033412a8035087d252e2e285df12b1243e94582fa8dbf1b7c44a46db90ba1b6c918490782ca4a0236fc6df0d0601fc03c8c9a8dbf1b7c308890e8dbf252c34192e30dbe185448352e380fa01e40f5826925c31cec34186b88dbf1a0c36f485d823a390236fc6df10b9241e48386df8dbe2d5296ec69b0d594b6e29492d589c24b4e3349290a59b19d42ed480b8c7e202c353400581da0012965c2eb067d4b2612f81748da7120c153862c800b001436951d1891206cc2b64215839608528ced1d123b618048ce52c5875636a263bc5ef0bd217cc63b52b597ce186c5f64be58b1a17525eec5e10bde17b45f24bd997be2f745ec498192f226041d5897aa503130c2a852758cf21f6490dc595006d445e1a183648d5f07643574107820e4dda315c1d1043518a631480df0c5530ae282850b0a2230aa753c68f0b0a3a9a767c2df24813a9e75386a28c8b171476741cfa43619140e7911707fa019c09d909ca22f019c032921b070e191465991170d7d492629f8f0ea22f0fc488b9248a437191495a92c50c8a0ff41fb921b24ea15fc94052c58c8a4ad490d92750c8a01942bf84f51f0a0fd47cc52b18976135290dd2b107e2445c1f8921b258a1afa963c5511c214b1603283eea56b13d481452b1825e073a957c72907094a9e957857ca52f15fc4da4f6781de3d9a947c68925131a14296528189ea480293ad2750262073a93ad27509de19123bdc3710afa1db43bd527580ca073c0978f36a4bb119435f50e385660dc27edc4031d2119168718fdb0c89438e322813b039d1b1603e81cb0d893e5e33484e29eff19cc2724f6b878e3d2e69584e48c8b073c032806b00ce0ad6786812f1e65073e871925d00d601940e78f3300ca3cc403283f51e75073e871925d00d601940e78f6b1ed9073e7a590e324ba073c0358065250249d47bf8f8f00d6019422083f1056a3b8c7cb86be856b0194035844103360fc407380470d7e035c0358065004e4a24322860f0c8244247b082551f223e241448f5908ea16e415a528981b2035c063806b00ca016c01384af088e185422b82551f123d64236828f086a09841318f6104523d0a7cbc0d9018e118c7cb84aea50b019c032928389ea0e1a940c065195d49d60e7925d21c613d4924c06700ca3c2c1fa8f149e97438c92e806b00d201947a68f4b07ea3d4a91bd24909c9438e871840324ea48da890c265012d438e035925d24ea019c89090e2a4f7182c745527587fa0fdc0e7925d00ce13d4873525d80ca49740e7806709ea49ce773926d87fa407a932c2412445498e7799261202d49761f8921b222e4972930c13520894976035806508821afa8fdc3f907fe3dfa8fccef707f23bea83ec3fd07f641f281dd03b23f210148fd503b880240ea92cd1ff1d52100474851ff87ee0ff41fd91fea4a7072c3e05251851e0ada921c84f0b4548fe1479350a46f01ac8ac806700d604d4877511781b2031c22f9117095d48be4b282b311d13e1e7c783f31f0d3e5e00c8cf71f17183c35f4f839f163e0c1fa8f96a4430d6c7ba521b80520064344868707a902f605e8428a32b1a1c1864f6b9ee20fd47b5503b8806482a0e7c1cf00ca01ac779907501b2035483b840520e615fc2b741cf80ca0dac1f881cf07ee0ff41fd919520fa41fc2bf903a839f019477c902900ca019c77384ef0afe3bda0e6c1cf039a1b3290ac58d0b551efe03d87bea4274bac39445dd8e920bfa2ecc5dd0cce17628cac02900321a2434383d51a913f567ea910f02fa3f727eac17f02f23f52890c13522993f6e03580671fb6425288bc0290032183430583d2a21b4bf4217510981b200a4096510790c2222c0f58944a20b20143a482f89db33b647758ed502f63ba276cced91db605f478c4ed982fe05e476c510383d6168a096c60d087d001600a80050259437e16f8e74a1a3182c2d450bd859e0dea820c06700ca410285ac6130d7d422608e84dca10f12e426a508599c63532825d3ff05713d46034806700ca3d44857813522513dbe06c80d50add3c1e7b781371e0d410680890411dde019c0329047825e3c1a820c067202201947975011a08204d409d9010a08340fc098908ea0771afc06c80c709661834256502d9e2640ec79c502981b203542b7902d01aa03642b7806700ca40a4789903b825e3be2814c067205204ec80e502d80ce019479c9029213540ae22b86bea05304c409a904aa04f006401386110c2a082a811c683256540360b2818a9fbf1d2417d4fcd9f9a4a1a7edc13120893f5e03580691f9f16342ed4fcd8f521f0a7e5c4b91f7a4a3c9434fbd823a351a369c6d307093b4e952836e9d9f0a5c1c24ec9809a03c403a4ec1804200a401780352456138275fc0cd019618ca75dc10102fa05523cbc53f02b11c2e1cd8678842b)))) (q (q (ReplayFast.packedGroup 6 0x3034971c1eb05fd0ade3408a71056e29220f6c1ed19cf2a6c97942b787561f42047c681011e4a120f6c49f0652107c6738ae9157e023e1d586810de6206c96f87310efe0a4c22892c50122023c0e481ed056d339e34092850de62ae450a8731089f02442274b1da5c64c8a571cce70d71239e5228b1d03d60b7c4734a99893e11dc21f8035142f2a6412a47cb8d02285c5718abb075602443e5536980a602b29b3c84f05f94d8e3ea87d70ea21ccc9b182fca4530ac413e4ea18bc63a8224fc05b26b2127c914535585964d529b2c6f303ae0bec39993638cae136a914c2cb0d4f09f413f81fd01ea02b2327c6810d721bcc94d8b450ea21ccc402864f0d4e48a426a859b13f533be39984dc893f016c24f824f08ee10fc0148033073633bc04383c50b5216c41cd8207006d49fe265816b0aa1369e2f186a293c70eac6d3449f8476107c24f8c37261a310224fc6b7102249fc341823b00b64d6420f849f261a278c2818a051826047c995c3ab1c6b12e499549e3a61a1a0c503811f1c6a304c1d58cfa893f49fc9ac841f13c6127c27e8580893f1a0c9ad811f093e27e29adc683198f12e468549e3998e278c281930f89fe318a663cc7d12c227da4f1c23b198e047c4f18e358d0638d2663ccc713d138d671a8b44a4ff1adc408841f00b608ec987935b0d0249fc5718abb0a0612e41d58ddea4ff1a0493f5361872611fc21f535f8aa20e6497949e393c6325a9adcae7261a2bc29acc1651aa94d560ff827ca6a70d0c3318ea480b7016c22c82cb04fd4d462c3935ca20b0b7c882534f80ea08ca2eec5dd25314d263448ea4a68b11dc708534183724a9a99fc1b913814ce606e8362a5fb14d427151ff8bda17bc5f55121879213926fbc67d0cfe2b9a686c6b513492e0e0e788fe96eb2fc464785e519052dce018803304b6037c7084b6f81b6037499f47b38f6632da5b2c4b90f192d6e16f82fc8d4b047428e86a48937126c07041518d060542568c23b25091a9671a86a493c71a0c5ba405b9aba016a4c9c14b16011d964088c968cf70794325c2cb0505053e0ae818c80b7016c33d823b083e264c325876515a21a0c94293390c12053c5bd47658d0608ec20f8ad1250a313a325c67b1326192c503823b083e2e0c0a78b5b0eca1cfc5808b648c97016c33d899316de278c60e811f0c931a0c6fb460996e6192432586091d6a15225b9c815197e1ec497e499380b619ec4c98ad183c2096c06f8e1115370e6c5b94a99853634320f0c1e123fd264e11d841f261e1a0440a87b115364a148908a9915a2053c4c94a9b95362b4c4cb814f16014cfe12d80351c214cee2f38ea08cf74b0c33d530b8e921e7c98552c38d6e2e125b9c38d0b5119ee992805b0476107c5b9933b0d064b0c34193390d0619ea99dcad924fd2dce5798b7318814ce694289fa998f1a0c942929b197e27e4402864d198d4cd62c692c0a65f06ec0c3532d8b0a1784711532b8dae136a993c7b1243d34c61638d30a64b1a1475253198a5e497a960c69b0ba9435609290d48bbb1774402529389762c0494984d496e7316c25d8b729abf22d46af837092c312e44b0405b80b602a40c79325086e10e40b1815f01524c649608282a633021c98c52c1a64e0b2496053298bda48f2993c02701ae096a98cc1d326310b361668282a63307f498c532581524c8e0b2818ca1bf1a0c86f41dd96b607749c75247a48e1542990c61b1879212e284884a8b8f0f7c2e3527fa50a2ba291cc3a924fd016e02d92390aa12dce503811f16e54c7e34086f3263b1ccc42e531984b6035c01b4961823e25826e9c6811ba547fe0e985aa9aab15443308d018d6a1afa656c50310952dd69428c8496e7325c4b0c6911959127e6ce89a880b7127c02d467b823e1ae465f87510caa0bea24fc67b093e1ad420f823b0296258435f4b6d85b20bea4b0c6870d062584942868316da2dea4b0c68316da2e0a24fc67b086e1ad411d8087083e1afc24f86870d0635544b04ad98cfa1a04565467b883e08ec35a86bf15b21a1c33d814b23fd2b6621b80871126127e24f931880b7340435a805b170a107c11d814b15b22dcc3418b6d16e92dce341928516da2dca890c6b90dd61d9c3969120a637073c439531583ae0bfa961d285186d355694289489a6307fc14148f7839e23da680c05b1a02052c11d93151599340602d8d009a1b0a9c3234d018d6a34020c0c1bb0afa34c40c04d01970a052c11d841f1a1a052c11d8d009a8f0764151825a9a1b1a048ff4d018d024b0c379811f0e66351a67ac40f0bb110d625c8dde80b7116421b84390d6a021c12e816b0676093c35f805b263200dc07d81fd0505016e22384551126247c035806900ca016c67a8ead1aaa35146a48d371a9632bc0d38047052a11c4072843499eb01a40338d0d19e233d4680811f062220b256ccad9261a2b6a98cc24d02d2038298ac68316da2daa5b2c68316da2d92987cac515924c3633f9284a617135c32b82faa5872db44dd52858b0e32fa689c681023e344a8ffc81526961c8457991218c1219542c383351531421694d8805207748b454b4ea78a2614545594dbf83764a9a6ddc5e1210936be06a86be9b4f178c753406180c236fa6d2c675067d011602291208d8b01843624d99a3fe40ea3cbc1a10f2d361607a8d8497c7178c5f147af8522) (q (ReplayFast.packedGroup 6 0x16440fa85aa8ca320c440d865116d9303e3058ce6981316440fb85aa977f15042ec4097a74e025a58ecad119092c0e6638da895a319f4607881a95570e7c2724aa180ae1392528ca5103d6261459349a38d0630dc4d18a54951f0b649af46fb8a123092047c3630679016e37d805b151e023c610841f02a230b2547c05b159929b67498935926a1f52522c60d102127de340929a93ab499c749405b811e016c30689728e23161c3408ecf143d016e992805a8d4b0eac1d48bbe80b7023c02d8c5b15e61a9464b405ba64a016c37dc08f0c4b12744b941d580ae0f5202dc08f03aa016a26dc14b04760d0a227c3a50527144c0f6c4bb0d45045616f87f91945016e02d81ed011e107c4ea89f70d0204546428a8303d6206c16c935f16a1045625d86810c6a0ca452292df261a136c40d88150526045440387b10a862c0423a81a102a61c4437d844f0c4929166328a158a2a2846348883093ef1a046258c5f189e297428a89db83d6489a4eacde715f107b604781d503d9264e01a825483db07b402d8af3023e1a0463f8d1314f9016e047805b12e5258612a833c83db023c0ea89611326016c0f686b7248e047c340881b05b2126455081eb15a20bf41d482df1631268e0f5935092c325840f644db8d02136a4c9c08f12e507b60f6923892f7196c32f85d483db023c93b841f12e607b4340928525be206c40a823b0c321dfc3d88a1112f612644738aab13260d0a4bdc6811036201c547497388ee49c2473c66b0cea17520f6c08f15d2075654d9344811f25cc0ea860f0c1a268c04788e70c16276c307897b03d61a0c40d82d903d9265e27a8fb6930b0b7c4c0c6830ffd239e4b9808f03aa1a0c306841f1302239c5fe49818c1e29524b9c08f15991f2e11d8b02811f0754306860b0c1e107c4d1808f0f9627dc4cb8985130227523e5c60d0c16183c34089730f96047c689811f148925ce3408c0911ce29b2047c41f12e6285415b808e935338b426e408f83aa182c307860d13462c74047868110360b644d482df1d620bea58eca15163a25ca3c5c6f90f152c760488681083e326a50ac973011e0754307860d13462854305860d2112274a50ac08f12e60754306860b14292b4608f93631b51285608f9322941f33bc3ea498b8d024d924b9c1d50c1e18344d1808f0c1e25cc507898b0756047c3408e34941f18343078a4892e7182c3078a70811f075420f808f141e0adc4b94a0f8c1a2afa4b9c60b15d1023e0ea860f0c1a268c0ea860f083e0ca4305860d12e628540478a0e93472c74978449f8b0a1a3c9ca42c585be1a5c36641eda6be268a0eacad1058a021c24f81ed24fe126447b868708721adc65884550b5219cc33a8667040a0752658c5b10b560f2c6584ad1893e07b41628ad0984714246114cc7909e0bfa568cacd1882295461b868303d64d445689325188d2b462f88499179927660e092a6939b19d43cc497783ca16aa3b2c681198d0b1696181ed093a0b12351c6811bbd193e16f89a8858b193c35181ed093e1d944bb82c526b22732162c9770d02107c1628ad125e10b164bb8437264a1a04043841f1086271c752866125be154430c82c492ef4d6499289f88ecb193c35b89770ec927364cb8985140a07ac4ec83a9093227324bbc64f0d4607b424f841f25da4c744bb536d96724dac5334977883e4db44bb908983d61a0435c8751023a0bfa4bbc68112fe1bcc39989770752144c844536d8d02264496f86b90c321dbc32382b1265707041b852ed8d6e491e4088c848c9f1a8c0f6924725da1274806864ea20b07ac4f6d1052459193e4f685150c9d25de24c8976a5db491c351841f25da4cac98ed2f104764c32976d00d13f5491e35186b7133605949234de78d022a5c6f38ade95334c743a746a3893e07b454c811f0d021a8c40d82d925c62a8608f88b5144d1a8e08f868110360b6445a8b4289b7206c16c8807252a0bfc17d86570ca2136c2cd86a295332bcc20f8a9915422ba291cc6b710222be2750c2a706792a8634084370d6e021c20f8ea1250a4b7c40d823b0c324a5424c8aa110224bb444582c582d20b143234aa1a4722a82750c6811036201c3bf849914222a14750922c951f2a3c750c515093a2b7a547cea1245a2a3a54cca9915d11c1e09287a70e0e050a54cc68125be127454c4da78cee0d1254cc6810d721dbc30c864705620dc40dd8ade85a30b5c1684a118be23a5a4fec1eb0b0a0b7c67185a092f314ac948444f8d1e369a0f6ca9925e207b44f08ce703da127c22740b380a602ca227c41f12f21a0c227497994222adc56280910cfe326a227c6f30e622ff42278a5483db2a64978849f03da266c4bc89d5130a260467389f6930307ac1d58981140a276634086f310361ccc3bf85a10ca6161426a89fd09fa16fa4c0c6810de6206c399877f0b42194c28184d492f3339c24f8a9925e207b44bc841f13b20adc4fd49798d02107c4bc89810fa14dae0f5935f85be0be2995c5030c9d1c2e2698da8856f0eac34086f310364a14398877f08a2098c96241ed99ce127c0f682b7023e1a0420f8a450e16239e0488c9a8e17239c604439987321c2a522c681148a4cac5364d1383d64c5215bc41f19ce1f2a0f6cce703da127c15b811f26460244689814b26bd4c8e34086b90ea24c8a15bc41f056d135e28184d6a647) (ReplayFast.packedGroup 6 0x108a559d21515664ab258dc4bd0ab24a1a211d00d084606fc58d8b33164f1e0c6104b1b8d061bcc39f818b02964eba56cc14b03152b060528611275a4e92559c0570b1a0f441c58a93843e176a544c66b255928561a18d23067d273630d82b30c751fb608e87648f070b7c3c1471f8e3e1fb2211c423031524560f287fe8f0704743a5442382ca052c34181bf0f061bcc39f8c6b263e108a489cc0527a6312a484c29b0679108e60d842317ed1e0e3c186b70c22204240bce5515111e0e80680168d83120421f4017837e005c56c86c115aa06fc6568ac08d8306fc00b86c115964d9455e8add15b212ec9c88af08db7367454946c1802e06fc56c86c1159a145484246c1837e32b4561458b823a3932260c60b2676273417882f30789005e0df9365002e130460f8c4909fe06fc2608c59183e2cc425c82df0d06206c16c86a31cea0e7c9a28c528a3f085c2ed44c18d061bcc39f8c9718e2242460c4017802e130450a81bf1841130634181bf195a306a00bd3650a3e1b6c00b44bf90622cea1d7c503106107a63059214802f06fc00b83af03d2109c0a844518c1616c20f4c1e9164d0ebe00b81bf163607a62848830802f06fc34183f102ee165c1948915122629346138bf7084e1bcc40d87310e7e0b6459282df0d260bec17c81e903ce005c32984bf098232fc36082630f060ebc2284017a48a1e3491a81a10b16040400b451fa6ca147c0df8ea7102e2af45598acb15aa2bc425d84272799205e28f9365037e3a9c56c8817196e2a2e6ce8a8a996f2b645438cb71b3a2a1265bc4bb074a4f3495884270e6637f45484ad389760e949e692b1084e1e7c5698cb6950f367454348178a3e06fc7538ad9102e48b4544451fa6ca147a9e6c3a509aa112c39587a2a68b16349a2451f837e147c9e693d918be30642278bf2a7b314544188b330a2a20c40f68b21074a2c629e6c1bf0a3e054e9e68c70802f054c38780168a3f30b4623851f10622cb29e1d3c30f32377c00f803507a216b29ebcb011832109c64b53d3897648d29e8c01f006a0f429e7c05104654f365eb8c4b278e14640f653cb840a16c29e3cc05074a2f5a9d2c5a9079716442c793a48497092c17c40a58c22008405283cb1231147e28f8bcca78719d42c88dde9d4f3a9c5598add0a262b2a753d3c31d4e147c55453c3955a146456153c1819e4de29dfc0c501a612ca9ded31b039e284447f53b989721a8a011c08300464ea29dbd39f067907860f08f4b9e964e929d9c083019e03441b193a8a763020c0168ddea75b031c06c84b2837f06fc1e383c10d6e157c255539995e22af42138ad4a677377c0f08342a5e3142456a52db8ab24e642bb84270f8e1e0496d47b3a75e15643d952db95222b4c25e928695a71564569524d890215ba696c5db0baa086431741bf837e4b6c0df86b7271234b4255524b8ab22b5a842c67d21093f5e06380d909613d2e06b8254910f2be4918924b15f106fe27384e5098e1314339834d1a5a3d2c0df85ad110e07e4104924d24d6031c258488795f219a427e867d253620144438fd703ea4bc2443c88726762bba978c2052455221e102888725e13d2e3058f4aa75702bc0c853a9867e0d04042939ea74f020c0428340a74b4e7c01b93a382c2377a9d0c2df0e954e7e17882f3006d48be9178860a72b4a6c3ba92a8a72315649225345a6c64d7a498c427273124669a28466900f0acc1b646dd902a1ec491a455f8d0e24620dfc1bf0abb130c1a7890702ca155424093790add07361c6843e837f201c35b9301037e0f1c1e081cd18be4e2425541cd8d064e540e683c1078e156425e8507248a2f0a0e6c3c10a0e2fb20dfd39f0a16316c34186f30eda1ae436e881512624a9c2bb855d0abe06fc59982df0d32049418d831d27220a540e68e750f814e7e28593958d061bcc3b69394a73b087c9565327902a109c99353998ab21ecc90f53958ab215da9c9c52113b14e4625b84e4900f1a0c6358c4b100e0e7c1e38c05271f1bac9c5c4270e56112a403cc6b18961a0c35b880718e212f49c48c6f1a5a301437586b9102a109c39687510f62152473d814b18ce16342d681e50f320b7417c53898c162042403cc6b18961a0c4038c6f26ca301437584270e5a39ec633858d18d61a0c40a87b109ca12dc33b923502961e642d648078d06182c93d8c6710361a3c40353878cd2137c94849cd8b5227342d84d2d8c223d2a403c8071a594b0e30592c29a5b4a6427e8d2ca703176c2eb937f890e0f9a9bcc0db03664a329b9c611078e3a2a124c6830dd609241348089031d4dc663f83ab18294dbe33985d690631a4c41853658d0e1844752536383ca16b2991c347249d4a7694e8370a4eb1adc01b82f124e94c7613282fe98f71d243d54be98f6a1e049434bdb8f021ed22f9cbe90bda17cc5ed4be998f617c45f453018d06212a978c1f524554bb61e392df8c2216a259bc1eb130a2cda630c68314c631845718b369bcf06ec2bc4ae383d62b8a689c60f1d49016e02d8de6993707ac64d405b80b6130c9808d1325e5491e08b874b8d061d2a91dc6270bb20a743235239967238d60f589849bcf344c4b94ddf86860cfc15282548ca319f43284d1380b633be3448ca38c1a3a9264dc81b15571dfc487caab0b41061616f8117121e0612612d23b0d412c1e0488b0696db))) (q (ReplayFast.packedGroup 6 0x92457c42b795f24dac5a842698cfe206c94a8af90b16317a133c6771969011e1748c71008e0bac18f8304808f0ba454182e91c5a2d4464b8dcb1caa4b2c984814b04760bac33f817712d625bc5dc8c5f0de60adc30486b90dd61cfc215873b0e4615142ad8e4d06960c1c0f2826904ce36a40748047268d393633f8e4c9cab19fc1a38e4da72a2ee26e5c2eb276205949658343142a0d1c11d93790aa6107c33f930d1b9538b61748c468e1719fc0f592e30e16489a545c67f13b62a2a326c64d0b3d18ee33f929b102a4d443f787210c76097c6914dcba72a2ec26cec201060d04563498114911319fc63d85871112316263dc81b0de60eb439f93af166118f633f8b390c7a4db23c8c4b90b0e19fc3c84c0d8d32250a5c6cda909a60bfa5b2c6910cfe2d123d4d2870f52200a555c67f1b392a3e30b86be8dcb1a6416f86e4926b1ce494347f3926a4b12174c7f305d2248600b8c6491230bec63d84f88fe71fcc1748c6a89b719fc6258c05097a205421387b109b51fce1748e2d201a312c3f98a688feb00c49d144db8a92136c94247f38b0e19fc59d8adf03d60b7c25e87bb8d321fd49af4791875a206a31ec69905be1fd2227c2df023a0bea174c01705d2113c8068c4f15d22d0c25e85590d064a6c2bdc7ab250d15de33f83ad096e2aaa174c2e9201a19fc94d881b0f8a15ec2ac850b0aed15ee52e8b3303d62a3a1d6c2df0d321e321d1cb3318420b7c34c8b6485d319fc2bd8a9705d22b5c25e929b0f5618f2174c69915e6161c44a88910cfe14e40b28cb5096e19dc26183431bbe2b3411d81c509fe1a8c986881524820eac1d183ad0e420ba469186c908de1e44217457b8fe615ea227c57b002e0c8422787bb02ca159c627892116851eee6b4812b00620bcc6ef457b802e40343dd857b1752313c6068c7f084e15640e08dca8af71eec8068e4d0af619fc5c64e4d9c5a403433f8a5d15ae07ac35c875126be2cca15bc427056d372e2858dcb243d15ee33f85590af538b61758d3a971b2e345cc93271765382e0e08d278a164a9a301c3230c050a4e33f86b90e764874300829294e34a6c3ba90e28f77062c0a586b7148a403400b8d271752320c5388c4f275e1eec3b78e4c8af707042bd4d27831619fc0a586b7148a40346938e2d1c15349e52e8a3b0a164ebc2ac8d269c5b4a6c40a87750f6238b4726c1c121c538b69d78c5c9c1722245cc424983d60922125c1eb049537f633f929a9b773b241194d238b0e181a65ac165196a15549e0924c88bb11740c64d03a2420edc9cf4cbf8bde32de16f8c5383d6396a613c7c70f022c6a60dc7490e01126e245849a97d33ad430247ff83d61ffa58ac9070a16155c3d94ab1884e112a51fcb15147e2b8c5584bdb875207b23e5c42707564ac494987a302961cb43e58342979f0b7c6dd4bab87564ee2560c67f15812b4e16f84bd055d2b0639c86f2955b15642bc49d9897a2762266c6b71bbe0d0c01884cc93b315645f493ae899b00d42668dce92271a0493392c4889f0bac190844e898313049484807823a38b231eca9724964a1a289c11d1351130620a90d0802f403400b442381ba12b21e5c51b155908263ba932a83f3042c09541bf81ba12c2052cbdb243d005e9b281f908461a7c00b80a5037e24e428941bf837e07e4211869f002e0bac33e8c2d18de082495d8ba2841329a463582b3102a1ec4489814b26464b2a0fcd36508461a7c00b81bf03f20bac620851504124aec5d941f9837e108c34f801705d607e4610851504124aec5cc42098cfa27620fcc1bf08461a7c00b82eb04124ec42608bfd123e109c1e5867d03f21f42260c5150cfa13046ce8b20898314544984423898231ac9b284c1192e316c0df84230c7a2aec564851725b513062608c5f084618f456b44c1898231c4211863d15bd13069b284c1100e005c17592ba900f130421181bf0fe6492c56684bb157e2a5c2138c1a8fe70bac190830489834d9405281bf0fe6005c4b88bb912da2a0c6238681102a1ae43d8876f27ae052c96584c1068e201c64c47f3884606fc3f9863d15991fce2118681097618f455f924b248918f6175863c8a270bac9d882090796182c26090d10a2616aa31ec3231755144e0b093b483f30e7c0a9c2030b590296052801705d64aec9b281bf03f230b40fc80a502a5113e3cc830283f306fc05281f9188e2f345ca867d272507e6340851317324e4c5e941e185661fca052c4230d6e309c22780a527124efc56083b903c22b7c613844f014a1adc9c493bf15820ee40f08423037e2b34613844f014a1adc9c493bf15820ee40f0839f084607e456b4293856618f20fcc29308462ad20f0c61103c20bac9848343035605840fc8cb1004e32b20fcc1f91959113e2278c05037e113c5fe844f1802309c289c44f1786144c3408b8d0ab21ece0e08e0a889f06fc2278c2d0f662f3c1d28d028f6712ec5eb83a50a021a8a227c447037e108c56982eb2786052c629844f179a141c3d9444f837e111c2118ad305d64f0c0a58c530d02113a656c2eb276200dc7a580d706c64c22227c44f102a1ec49e94c53837e30846298bd2841308241834c53874a144c9dc4ad395a62b7a613c423037e4d946138adf157e2b4e56b8ab5159a144c5694c2786424c6260dcbe9243d113e2278bec97ef0c94652442385ee) (q (ReplayFast.packedGroup 6 0x1f2e25e86cc8b8f186c2e345498b0e1524588463b9652152625e857689ab1adc408867702ca11742aa44bf959a32dc59642fd8cfe1a8c1d48a3e85270a4c17e84bf201a325c62f87cb183112fe1498c4705fb062c0b284d5097e1524620937114fa2bcc95881eb0f461e9c39187510b42195408e82fc8a932ffc5d58c1c897f13540c5815d002e1fd431d8129079e31043528b4b024a12fa174cc1d05d24ee226ac18b02ca1adc408861709aa1ea425e85870316052c00b85490f96292455f857716411ea66008a5d18422b5c1d584b903d61fca31dc3230d6513563fa818b02ba04a40b284d50316052c00b86b71022185c25e85490f962c8409284a3079e2f0c1d484be8a9329545fe87a9246a1ed43bf8da9074e128c5e644d5980230841d584b909aa1e8c391863b25890a4e00b8293093a152239dc15d2781152664b8017188e326425c8549092e2fca31dc1e50e7512fe19190c887471a6c4bc42938d6e005c5228811031635a41498497188232545a58bed075217bc092845f21cd0a4e00b83a30526125c35b8a45097d13362468570897f1fe425d84cd0d3612fc2a48a43008e2f9a266c4cd0a9218ec98f8ab48ff32f3462287ff0bde1a6c4d1863b15990a4e1d18293002e310424b8bdb17d912fe5f884bf191d13362c38a8117e20ea426a87a3255a1c8c19185a103d62bda149c6b7002e29141d187f90526125c5ed8bf085271fe425d80170a920a4c34d84cd092e290a266c047092e2f9a149c7f90a721a1400b84cd029625e425d8549148612ec2a48497052515261d485ef14d90a4e25d867f17121bcc39f8549052607940f5830715691fe635b8a45188a1fe434d87ff94aa011c61e47f98a721a14266814b0cfe29545ca86f3097a1cfc2a482930f5307940f58acd0e770c8c1814711819a15c231dc32125590e8e8068c5b0b0e403433f863b0746206a31dcd3b15ad15de33f85768af70ea45e0455b983a292c5918bf5178a14560f582df074e22e2174c3ab05d112fe1d485e514d90ba61d48bba808f178430d863a802f011c490801704cf19f44254017802e011c1748c84822b340c27240478a2a0454175804715b62cdc5314047822a19dc023873b0ab6099c28a84be84cf0ba428a811505d62b7433b80470af6299a023c7f90f52011c28a82670ffe293450f8a570d2612ec38847ff91d2234a3fcc0470b0e145408a82eb05ba19fc5468ac30d26099c9c28ace8f53011c28a84bf0ab7145408a82eb15bd145608a86770a2a156c39dc4fd09c5156e08a855b0f521fe416e867f0d721d4417c81eb0e751eee3dd8a7a8ff31ea42ad82e914f6145408a86770f751ea62ad811505d60ba43d48af08a2b156c08a82eb008e1fe428a8a5115911fe6023855b0ff229f40f589ed16951fe608a82eb0ab6011c3d4caab15211c2e0f593671b511b6e55a8e8f157d162e16e863c8abb12f42c5455b8e160454175855d04ce156c50985090f51156e2ad82670aba045417582e91112142436d455b8ab61c2e980855c8c7b19fc3ff455b8aba0454175867f0a12156c40b426784ce04522bdc587049115762c3811505ba19dc33f82e9196a15745128a5b04d31a64134455d85d219fc08a82dd05d6161c0238677196a326c54a869915aa09a62ac84bd0ff215ea124c67f193504561348249022a005c63044db8ce613149c041158c7a09a412485870e16157433f84db14ae287c25e85110229136e31e85870e161574134824903d6136c348923d265217c4637849917ad243e2c9921a8c7b0924174870b0aba31241348587097a18f2474c67f03d6206c16c877f1719234e71a8b248e171c2c28880468a3f165428f470b808e09a4124867f13b629a2134c70b0a2209a2454d22b10630edc272470b96ca09a612482e915ba09241748047060e24dc3fa93b10e150926124850904d11cee4188a2084d309a4508824884d30924284873b15e622a4124873b0db609a23d4ca0d0ab212f43d4922c8db71a24348867f0ab212f45af92450bda2a1c65186da915322a498082489173338c6d448a984d2092439d82e90aba284c444d2f115151eee33f81eb10361dfc16c82f90caa243a2bbc1eb05be1eea124c57705d21cec454888902960922444c5390cfe222425e8c7a9113194c444424985d21cec2bb88a90cfe0d0c11d82490b0e22e40f58ad3144909261248a7a917322a4174867f10360b64124935f144922a6174867f152a1bcc2ac84bd126915de02382e90e76157452d8c5915aa07ac59885870cfe15dc40d473b84d20c1418f873a910b07cc1008cac8e770c1c3cc814b0e7622e439d8509060e1e640b287f527620ba40f98201110a1a4c45489270e1522a694c88050f9e0c1c3cc815d03ca1fd46d4839f09ca1314656488591521c2a2a3cda9084e1f343d885468e770c1418f867f060e08040f982e90fea4ec438593b1005223a47a581c1067a0d1c94f470b840207cc304922b09ca138c1d985348c1307cc10080368b1719f450d8115144d09a613480468ab719f437587230d721d4494d8805207620c43858a2684d32214134454586c610ae15682a90bb109a633e929b100a234c596404785d2005c64282e904d2299c023923915b909a6174826915050d2e3da92950b1509a6023826905d20b7433f87ff15f109a6716804705d209a40b283430476) (ReplayFast.packedGroup 6 0xf048684b45826204bc79d4b3785c21b32598c60f059e191a591c0ad05052c8603580690bb12c4e3098f7f0b5d28ae0548a2a9623182c9e54aff8c2232ea022c0e900892bc63098c0891531a0c6fb47c98d6e22a2121c6831d9d04160cc81048027090c00946458b8a1f243224aeba536206c3ba82d9263a0dc256ec68119f5201e42e82e1100d2b6e08c8d0a95a707fc90a4acf8d1214cc7374ac98a4a160255dc5a916da0f122d1c1e50b452aae33e85111689203e08b880e859b02741664a9180aa0622547c0db01ba18ba546c081010e119a545c083010e1552543cd991f052a16635855918b52a06334866b022129f623081908047033c06883630045295e305868714ae07fc67c85aa81e303c40574a6d8b1e0eec2d44a67827604bc7824a638c16296e1e693ca842314441084a578c1629343f24a51819e15ba526c7a90321173e2e786789497073c4804a498986131c95b47f98ff200da51fc62704b5212e4258bb8947b49c40034a21806e05849d44a1f85ba0c1250ed0111e5e411c7774a1384be0db2508c60b0b5524d60438934884b06cc19f40bd885a001c05e8424941b0d2454b49db8cd24e022bdc1630af527562b785528847032421149a39d7e191a4b5c0570b5124de1758304926b0e3401b492f9242412477b81352035249e1678282924323a4788813b213123a609781311e6d234e1988c8891870a9412d40bda5b202f2454c03500621ad495b92e901ba222671880068e2303243884885893a33da428c2ad0c651fce3f98a8290972e1c1a48b50902f153c2a8843f02c649aa3ffc4bd0972307a0afc15f0aa11fe60b0818a8eb71d6c32347b9850e1ee23fac38b0f751fce64b8241170d1f862d58675060d1eee17682ef006d1ea602a87e08f2329a42ac8a5c8eb711f4256473b8d7e191c95080068e17057c4d946db8556086a352c9390ab224ba2aec5110ab9193691584e28c7747148da8369227d162e17082df15fd15ee265855086af0d5c461455d8a0a2e4a246c09f09fa005c2c0873b091a40342b842518a0a094228ac505188512fe281850d14790abe1d489d48423141410842518a1e2f22108c50f179507b62828a52813f1adc0f68689097e027c35f82510422185c8068515002e0abc292855d182a2d2c53e8bed074e0b7c0f585f124860be22aec5870aba2c842bd8b188abb161c882855d14b9145600b86890c9a14943488af3156a161c2f88c250db508460f686890d6e08440c842518d6e07b434486bf0b16094430b8515031605941574515802e149c2928c9715062d445f985151831094600b82510a4e325c2938a830d12328c292852717e6326465f8b508b171adc0f68689013e1afc25f863b0c2e162c326c017069a1adc2c084a3092a12a4468873b06f20d5c98d80e08b17005c0f684bf0b1518ee31d82518d6e005c34486bf0b02117c39d84e10986094231dc0170b17149c57c457b8d2217c46128e8e813f2d9404f44cd87ee0512125c5e30bda2baa08ac1cf10a1027e0f6809f022a19dc2714115813e092c0f6868919460454157c0170b021cec24a8570822b005c26181651bbe00d408a4251899a1602125c6b703da1a2425f809f04a22a3c00b82af0af6092c39d84cc8497005c1578327091a125c57c824b1ad2162c1f384c509c5162e86791d309ea472a125c343031a08ec125457b82ca241c39d8a14855f19dc270875b22420edc5c193b3273d094600b81ed0d6e204404f86170d120abc2c0816502ba133208ac9071a3e155204fc01703da149c25f809f0cee0b74272839f15f215ec45c87ba813f12fc0f680170a4e0c9c04f8525022a0cf435781ed0d12005c35b84a911a2152208ac1ed097e005c29383270a4a09440c5409f83da1a2435b8a8f03da005c2938525013e2e0c08a409f83da005c293809f097e2be419e823b0322092e0448a8304960b7c5a8409f83da1a2435b809f151d0ce606580c906c5027e04f81ed06721a24157457b83d62a0a128c15d04a10abe35b82ae813f1adc00b81ed0d121afc30b85270a4a12fc04f815d064e09461b180cb053e0aa42a4409f8f32377c1a1809f003e094435782db269d15de1c583ea8ab712542548da2822b19dc1a681148a9308dc0278230897f0bac182831f097d13562f28c8c897f07b425f86b70d121afc17583070f32057418287f50646087c44284c509ca1f641c5869d0c82176225fc1ed0d121adc35f861705d60c1c3cc815d0fea4ec46ce84bf0052221225fc1f31152182225dc31f19490bf609290ce83db2d940f642e990362d7c3bf864c856f182418142af84220632149c3ab0af507b614981ed05d619fc40d82d9056e2a0a0f6c2fd002e19ac157897905ba403425d81ed05d21a9440392b083db0abc00b82fd09764034335897905d607b43d444bb9882161c00b866b12f240342ad84bd14aa15dc59642fd85d60abc17e8abb17562b2217ec2af201a0bac16e858705fa1ea425d867f157e2a5c1d58c0c85fb0bac56642af855e005c335897918820bac25c82fc855f005c175866b05ba12fc26a854912f20abc0f6c58b03d9152656b84970a9229720f6c4bb0b0e19fc0f6881b07520eb450e42af8976161c33f8bdb055e2a122a4c79116260ea408e870a897f198c00b8ca305d619ac26a8a550b0e308456684bf252214ac2a485ef0c75)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4744344d3b8caa0be268fc20d0465342e2008e9e9a07071c144838488b7116c1eb4cfb883a29e607a846114f133e62c28e2299c71af43234ccb8d0a1a246154cbf8d0e1a243ef4cb78d0e1a143448c35188617bc5e54cb58d0e1a143448c3a8df7147434386891872128c37d85e31845277e4ef811d133130ee61a8c430bc230ea61cc6870d1230e42f385ed185d30e634386891866178c61c491d8d0a1a24345834d1ce22472500ca010bc2282219ac2410669328e1928b2e86db0d24911836d047648a2646c349249d204e00f881296cb07fc30985aa962f0f1c2704425835a10922e3c5e90b8d0b8e17182fa817b1aec13e80bc81e300d40168027003e4eda026c04d01e12b4e0298cf694cf12f472849cb8c262b4a12bc489047905e64e5825702f127d630885b0939705fc0bc4947a38616f48c048638a0a30ea0e2c1c504a91fee072806e8f7b0a9c12d477388f20fb23a1d22306921dca38ec52725211c6e38c9191240e171490c47198e32463c2db91928e3316f42dc9208899f133c7d84387870e3e9237fc03310391bde7da903302f64122267d04502f640ba1c3d02502f640e20bccfd902f23f4212bc17d2215094e4a3886303d6223a11ec2ad0c5d070e0e186f70e8507360e68f0683cf079c0a081352189079e78281371ec907360a08135219d066e1dd8616832b00bc1e94155855208ca090c4550399040e0588103027a04842c08c95125d04862bf84df0a4a040c07380b1162e02240c880430ae60d9c097815500f21a2440f81211e260e1c7868a1d0336018c23881c30e361c6497c86ed0ee2024c0ca8efd03ce08f478182531e120a641458f17123e11f4644425383560cec4fa423d852209847848373123d079e1c384771912299c14582611e122bf478141959e26052c5b28db724910486292881f09be040c07380b1162e010c2b9836702aa01e46b48db7024206540e1871b0e324be43768b6504ae0254049823d047e018c0f38770847f3e3429f8f88847b10847c984711f11079e12e8329050a08fc0f38f5d0a7e3d6a0f3c253006204aa090c0e7016235a4081815500862c5c03c83670ae61a242678f251e423c8c0cd80630706070c38e871b0e321bfc3768dc301260a1412e8cf90d9204840e2823d03ce0bdc78e8f1b04a62ffc2d38ea482ab04ec081c0b10112064458b810302aa1ef43fd81950336338c6b490348ff7039c0588b1701120644081815500760d9c2b981c30ff61c723dec1350afe32540a0901a82ab05542bf8c951dee158609b8ee682ab160477c852509be207c77984f51dce35a477492811b6e32fc4e54103816202240c881031ad232dc2bf8155195a05541fe8d6907e2207c665901e82ab35a41f8881f1969040e1f8881f01ce02c458b83670ae632340ca81c30e321ef40818ef302aa4a0483a843d20e211b42b041558afe0504839410386ce039c58b8573016232340ca81c30e364be467d92730206055429c843d194615fc83e91f899f70d9c0738b170ae602c4646819503861c6c97c8c95250210f4651815519f303f40954ca399460ff477c8cbf8a7e3bd2651d07f0a7e41ea64ac57f0362138c26381288ac314fc2b04c8d87e2207c64a4b1799462c5c1f8881f02f605fc65f8c8c99c7066c0cb901c997f05fc65f4ccba0fe13d483b4cbf9ad20fc440f813524da405a651cb1707e2207c058817702f605fc7798ee91ad23b9c65b857f194532ee29c816e996f16042a5c54b09c532d662c8ef2995b3b9c651c4f51df1326e09a901e992b3ba4646d02f07fa40da1a9c44106a5322635f845f11a203ec2574c7b8642497a630c409103d2f461c1846b07c52c5e0bf80b10d120dac35f8bd109c6149427e8881162d2fae06480dd095d2f46058817f02f605dc26f85810a963ba40a09032962f05fc0bd8177162e149c2c084e318920e3c2a5881d205e40142779032962f117c0bf817b02ee2f045f581cd162e16042718cdf0a962f442139030962f117c0e68beb1782137c2bf8b17024a153c5e88427206235a480c41cd88ee073262cc135202d2bee00e8afa989306c4968491f923e299c7764c25a60e1eb260fd005026a3ba20b8c1c904be05c2362c28f0d890c3e7d48fa3061e3e9a57dc03307a527ae01a803305ea1f624e1c9eb0382270a23fd2d10256032400e8074802b11fc1c9814c801f2bec1f1800f002a1f0260ecc1d174606e44e44c1d838206dc4f94c158c16332a362c6c5255d3036307827c981304747ef4c0181da412c0374bff80ae082a174c5ed0cfe0ba20f6c51103d91fc63f8859c922b1a0c48a4bfd85aa07a432385b108fa18cc75f82ab0466014420b807497eb174420e4bdb8a7a08c25e4c2cf06f10cce9a58332978b1ad47024bbb8b8a16e48e64005851200125c9c33f0cc60d040428ea50c2a4a32279c05d09e52d96080819502a9247e09d8135201d224e89c913509ea42323ced18306224712366c0ed00dd17061e086131d15099e133889316ca1a3449c806b00d2019c34188bf0d320b7c09281cf12da2404294891f097204747de901720161e7436685830b82176c4ab4b8d826204ec84d4b659272019c032850b125d099e13389388c8b11cc0e386448d4b036406b860f0c591a3649c868d0d492d7e17083328d4b25b433480d520523dbc352854f1022442422b8fd69697) (ReplayFast.packedGroup 6 0xb410d80d3010e02140418323046a386c0fd86f7255a06842b886330e360d148c4853f070e215a38cc0d1019e022c545836706b61d84016821b002201b44aa88b306460d2411a871903f6216c120894e8ec3022c4b8874d864638a238cc081010a3fa401d80e5010e02148d18a592341114e111827a869f00ec2fd87fb0e121ba218dc2410e8506d60488452811700441a7888f117a0b7c03680cf005604a41a68847022e22d43a387530e9a022c1a380870102020c8088719099e387c724831b06e606d40ce81350f7240f23a6c02b019e04a41938a1c8e6f44f409a90c6869f0d3c067802b0252020c38cc06d0e3204c409d90828e33307c81046f7a23e16f488a434f869a034c06880cf018a1bdc41c8eab069e1d342948719010e04c409d8b8d212e425429f87368e9b01b409f89208def1d3442480cf010200ac04186f7027204a4724474d810e02040418849099e06d406780810056020c3a681291c920494436474d8e9a0ff406780810056020c3b088db0a5214ac09488dd11c2392427a8fcb11391d860688081005a06dc7d080e5007629642d985bd043640e218dc69706320c6c2de92608e9b033c01583250252404239bc3fd11f11c6606980cf069e149c2b4454583764a721c3c8cd048224aa1a2c3450b7216dc8be4345a36216f48bf40778b7a3e42008c01100ee15144b8407780220e1c03b8081010a020c1a286131a622d9411786750cce0d0c39b4345845608bc06880c50e320b6c30585ab0cea199c1a28737a55a0344067835b005a086c45e88ed11aa25541a48946868b0344067808501060d8c1a2472f8d06493a38cc085010621041a18a8912e10e1e06880cf010a020c1c38719222e19ac35689708e3303440678362899f3f54267470f909a1c3c76e825f1dc11c3e13082631e810e1e1c3801080ef256c06880d30c6600b410d80771c69151606980d1266a10bc305862e80ef16f403b442f8b1a1a6c2ed939d24290e1e217854511821c3c1c388668e1f0d244b18081010a09049118fe9232e1d8413282d922d24d7c10188968a8b4e9c46c442f885e23d2224c2270bb510be0408085274e385442043878102021470a408b811a2cba008c011011625c2148c66b259908fe0408083031222bc41f874d119d022e062801b00ea022c191823e8117006c0628075011608fe20d925e81170d34042822f010208b413d82270116006c062807507e218d411f88390a521aac334841709c108fe01580cf025208fc417883f1056209c0f58253824a402211fc0810106387c1c384cf0b7a48fc2fc87090e5d06967d1859b1f5d068604380830cd21552045c1a10d36022a0d0d291018a006c0bec41b00e9022e4ad89690bc22532021c2cb04f50046008823f01a2033c04580770b7a25544a78043274e1ab41b1404381a2033c1b2804282af0344069863280ef0344069863301a200b410d80871e9e021403b8f550b6e253a045c66b01a2033c0428083222e258c021cdeb01a200b410d80d3010a18cc02180770b7a256a03bcf470c023d52021c0d1005a086c0438f771e1e3d3c38c83111165004606880cf010a020c00880430cd6445a021c01101a2033c0428083008601dc2ea40438086034c068862e80ef19d488b404380ee39440218011047e0344067801b005a15141b28e2715164b74129820b09ea3d1203bc01101a2033c04380850106155433b9116808700442d9823f01a6033c0438081005e006c04180431bd63b5c7878e510a720d3c2b785550cd219cc2ea80771e160f54251825680ef0e0c23583f5089244341f140439bd608fc043808101063bf476b8f131e1e14fc23881a10706010c21787930e1e3aec77340439e26021c78780831dfa14fc0218e5f1259010e34d80871e1e020476b802f0036111c2248f0b07a61aac1eb4011847e018c043808100ee00bc00d8085010625c46f58cd714a206940218efd1dae3c0c7898f0f0a7e11c41c180110f4a10bc78b8447089237dc785841507a50046148853f065a1e543c980ff0e6e1c3c37e879702ae022c00887ae808737ac66b85b30102021404184f51dca3c947ae832d0522010c3c392f91b1605f477c4043810e3e4c1c1846b01063c940408ee500c600bc00d83e307e20fd47c283d3088e3be402187bf1e71335e5288f0909ea3dea528c69b14a215fc9484a5181a62942597d3a7165e2102046c08501060d040464a8b810a020c66b484d9dbe3cfc1328f56847f38b4426823f1c9a2a2c728c0d3019e15c2726c0d1019e02140418677222e020c79080851eb23dd41a28e4c847f020c7908087047d393619688d4909b1a6c956869b25ba0c8c42685b301063c840428f5901a2033c00d802d1e9a176c0e5923f0cea1ca49ab8e4d1e86082c12e83430f5e4882726c0851eb2072c0418f2101023b8c06880cf04c649443d7832924412136067802b02523c340428f590102088c10f8f6104f63d0c12f8125109938b67268e2c847f154c11f892c9c9b034c068802d0c66086c71acf910b723d32716c0cf005604a47868125116537de06980d10b7e18ca658c6111961377e01a803305e9372e307881095ff0f1c7bf8afe9b8710dc2b1854e85cb07ec13e411385ca044c17d4db787563a4a6d1d2fb247d2b9634286890a652b86343868b0497092c57085e715c93676344868b114a)) (q (ReplayFast.packedGroup 6 0xa6600084731f763ea4107802b004a3afc0704105841e1dc4018832d115e041414c8fa6865b173c7ce80250056000445e420f8ee211cc7dd83151f4a173c7ce819d001e3ec414780fd0066037c15682a71f5a3e9c188832d041e22bc0ac846b0a7238447d94473862a3e942e78f9d033a003c7d8828f0b8a11cc37a87291f521dc4463831110f23eb2394c6f501be003c7d883151f4a173c7ce819d01fa000414d829f1f4e3eb4196831109ea13bc3cd8fb71f6a1ca497c929702b11bd637a85cf1f3a0494463c00f1f6211cc2e78f9d033a0a3c03d83151f4a171430e46f5801e3ec42e78f9d004a00ac00080e301c211ec4cb431580621bd418a87711f52231614e821a862b1bd446285cf1f3a067403d800f1f620a3c4638fbb1f56089c7dc8ed50b6e0c52463c6f500621b6a462c00f1f6200c423986db1f751bd637a8fb8820b173c7ce807b00be0412457c5cf1f3a01ec02f832d020b04147d046f58296003c2e78f9d004a00ac00088af05561bd445ec469052f0a5c07046f58b9e003c0a588af05561bd42d985cf1f3a067403d800f1f620a3c7d58227062a3b52457ca8111ce1754339811090f30a7c1528fa91f4e1dc44174789919a3e92386c5cf1f3a009401580010f1203ec7d68ca906223e92007c47900660f9c2e78f9d001e3b542078d94801f104c0078fa0841f1c345bf81cb0622083a37ac02500560004071937c8b9f000496845cb867e096a14cc32904b50a5e07c88e0851f0a3c14b8fbb051a237214bc47d051e0a14012802b00620004070829704b63e9c1438fa90532231c45e429985ae18b214bc02b050a00941478033003a00c46798cf1273e0a5c10d85cb0b9d0a5e14782850062000408584cb1f3a086c2e88fb109ea15c47db428f9f4a009414b8fbb000211f414741a9915e23820d2c2a126f900e60108074801f04dc7da4001801e3ea400088791da9003e7dc80011daa3e840d48fa503260a24077803907e2106c2088fb51f6216f400784711f6e06c42778f9c807303240d48fa505123ee40008ed501b602c403a804f034a007c01080391f46071c14c83850e521bd40f7825d04be09547d342998b6616f492a8fb080033ee400080eb1f4101b632184b2800323140d48fa5032600047d885bd07fa003c14a82991f5900060d48fa5118a064c4768fb300fe01b40008fbb11aa3eb447a8f9d125b4dfc495c033025523d614a83110c3a16cc6da406d881e01b2462c8c51f6e11c47d8846d1f6623b647c806c918b06c446241a99f4223b40c98135000201b40758f9d1f763eac0d781a90362087c1118fad1f3e3edc7dc8fa31f520a2c03d803f11ea3ec41fe847109e523d62e888e3881e1dca46dc45508451dc60778fa0853306bc0d989971f3901b67da81411f41000603680011f7101b623a892b1f6e06c46ca400180da3e9414b81931f4203ac47a800080db0174036819311c60a6446a8f9d1f5a06a47cf8fa100f603ac3b88fab0e7a236a495c47308de3ec47d988f9881e150247ac3f107fa100c7d8881f1f5d23b64668ed491c72334470ced5026a3e8246ecfa904463eaa46dc2231f520da431b82bc85333b5414c8fad11ab06bc462c8c51f41233e15584870c591e2e7d7837f0f1523361138faa918f231c07c8ed4918f07240f285d11f623ee42d980e3019a00fc1fe806f14b21b8c7d980fb0dea3ea412f81ef034a0e3422a843e918b04d47ce48c1826a21ba45ecfab043e3e8a459c00d1f4522be03280f701c122760cc828b0ee10a3e144828f1f524c447d348978fb235f2447c5bd1f7121f67d48879845e3eaa438c5bd07090ae612f82b88f1716dc7d781a507ea35d43c585f4905f01f492940018b720004417400d845a3eaa000c001001a2572437c1291f39070e2398fbb11363ae42508a2882eb05d41b48199038521b604e81908a47147461142e58c1e0b2c172417982f2148a433cbad17020d245a4485b96862ea41a48b7a90af28ec5138349146121363158238909344fc7978139211d211e09c813f0282401a420c84104c6097c7e248419f820984851483f86fe35d241cced11d5e171470e445b80aa1a1c344838d08b502663438689003e0262417c2971d990cbe1978280905706ac0884827904e16e42de8eb2904f38842db8e12900f11649b047bf80aa32fa3dcc34303560cf23d7c9dd023a26523cbc3fd069d1e5608e8119133515b62b6802301c11e4e5968b6b06922e523b0c1171abd1d0e07b871980a201d237bc2e706920cc226bc4b909ad1b56159874283d3080c0f4404383ca010a328c1170ca10cbe00d802d065d150e29284e28023150c40292310021150e36a8010870f2a2c4204011802225c2197c2cb041506862138be90a85008e06980cf010e020c4ea40118022034c017814d0022034c01783e725ba1d34361802303421bdc0408083031220e41c3871905c221f441581bb1c3e0cbc810471990de4c7c46346f790e2237440388c4870f0204041818910721d2c43e8dd310f10d16131826120a1068600880d3005e25c41f383a30299008e017801b0045022e30782cb0c8d00460458a8b11b2022c1c38761002201b41a288ed0342238a1c3ca8b1c750d163b080d1005a086c0458a8b002201b4067808306ce0d6c38c81a1117a0d2437b8081010606246ed8846834303440678a8b06b6) (q (ReplayFast.packedGroup 6 0x28ec874846d21d928ee238846b21e928c625e8b8e89971ad433c84cb099200da4aec67312b9289e8b391590b8a44aa27fcc2918da13fc62147fb80de1fec01e80008fa71f4c0c84871890610fa0b5c16b099604420e3c1c710e126ee5de8bf90752301a259c0c901ba12ca4aac9551375283602d8c5693e3000482d826120b90d161a2800093bf324464c85e11909277653a8a7f0bc229ba4edc677098a131c304830693ab06b424092b9006638c24e3c66b0cea175a4adc5cf0bbd0dbe4ad89c686330c641b7490d921a392a1e5c9d507962b0a4eac5210a2e2aa24d8c045262e4d0a4cbc47d0965065600d81948f2b1e544f08117159926560f881fd006d25564aa89c8930f0fc4037497193f217bc504496993be046408b8aca92c7283454f495d8222243a4adc1c113e125561a489b0929f41345a2909c929b19d433586710cee373c6a387bd0bad251e34c8b5092874e9c94640bd8d6e02f2493c60b17f9233633988cc891b165c246409f8b2e027a196c65f065901b607d806c91eb18545e248cf8ba2233a0d1c0fb034523b661c8cb491d30b3c60647fb80761fea470c60f124d2376332866d0c52176c24386b524ee08f400348d58d02250a096c12d1021233626489da875b1a0c1d648c781da29623f4c01d0fd1230609988e8909b184c9aa40fd871603f241fc84d046d003623b800c812703a46b780928ef70fd441f432d8cce19d4336832c837706ec3bd48bd8c1e2692459c34910f122be4178016911f3a7433486aa90fb1a6c90a821f1f9d15e60e085170af121e61738e4490df042c27148498c2a2692420c69b0b1a48549ce9380905f1854752480f8d0e42d2404c4b90d022b6a36bc1190dae390217ec51105f91fd62938d388f8337f43ba47af855608da38ac3ab0972046438a47a58e2214f419e479b9922326430d8c968e6f1cdc7b4406d88fa01b23c5c02110391e262ca825a8ee314c425185328e8b142c282850f178d17fe2ff88411f850c76092831c8e5304941b447118552086a362c1ab06c5072e0e586c48e1b149c92f46fd822e4e8218cd2a506311a4e349867d2661051e34186eb0d721c8c3a881468b3f07ac3e78749028f34ec2cf405f80be01740a346f58bde17b45f9464b877e27d230ec06b0fe905ce0b68173035a153a0b8c46f02e117fe04488412142099485945cf930e0f9a2d1c031006a4f4465883d48ad32abc2b2caa707562aa226ac7af0232045c563447386922e22218c60f1a190e06544830486d3045c0a18c1b11690cb64c383ea862b049459d4105820a31dc18a85f10bd631d218acc77062a32020afc56502bd0c562cb8c7709a90c3e01a82588573183c0fe864a85432aec5b68c9d078a4f2a14ec1b7253d0a6630a8282835306a47f98fe704be3fba14bc60f0c2a12ba0e6c1cd10910a3e16f880e84db0ef42734215873e168a109c4e3082a1392107c1b30add070e07a80aa835306a48cd826322e106a6132826122d906960d5818883470a8432182da832f116497a8cf682e30e04218410597b22f8c5ee8bee81ff0bac183401387e21502007c2870571003622a84ae8003003476a800f000223047d0400d90fa00347dc80131f76004403280f9000203fc23c80e11f461e247dc8637050a1dc47d085b9038e0e144048b7f04be1d047d387ad054a3eb2009cfb90022019407c800101fe11e4070877105623e8400782ab054e0ab47d28fa71f5a0da40068fa3061e05c4009831110dd03fe07c8fb900223e8403280011f6203fc0828fbb08fa038415582a7055a3e947d38fad247e2dfc3a092c9116504167d88fb90c6e0034058878a81ff03e47dc801100ca00042de85b71f4a3eec155937c81fb0e5427240e387fa35d2012c0fb0349003e019800f1f6203f47cf802508d211c423581c31f6d00960128fa5065a3edc0078fb10b9e3e7400084ef1f6a03fc3b880e31f52037c2bf870d05420a6c2b48fbb1f4e171410a9213035103fe2e78f9d01fe065c7d040ff834600947d280ff1f5a003c7d8888f004a3e9407e8f9f0b9e3e7402f828f006220bc3e08fa7038e0cec32e8d651f4609b412e8367259e3ea207fc00f1f62173c7ce80251f4a0c4407f820f1f760414447828f004a18747d2420f804a3e940078fb1051e171430e81a3865a3edc07e8f9f006601fc7d98481034503fe1968fb701fa3e7c01980df01fe01fc0e1cfb30347153470840ff804a3e942e78f9d00be0a3c99b8b7f01fe3eec15385ff1f4d03fe0078fb1051e17141094025865a3edc01282a31f4e0aac7dd807d051e0a747d487710b9e3e7402f82a91f5a068c37e80ff0352037c0008570835303f47cf800f1f6214e42a687a51f6500961968fb70b9e3e74012802b000211ec14b40e3804a00ac00080e30e8906762d9821a820b03f47cf8033006201f403f8fa71f66120c12d816b1c2103f60078fb10b9e3e744cb81051f5a00ac0d4802505320c542e7814b1502003c7d880fd08d63ecc0e185da81fb04147d6802b03523ea4107802500021dc437a80e10b9e3e740ce807b00be0a3c07e93bb25f20d9419481590a721c42082c1a91f520c547d285cf1f3a0c4408241a988e63eec2e78f9d0056000415081a90deb11cc7dd85cf1f3a003c37a8fb0853311cc7dd85cf1f3a003c7d882990deb12244cb432d801e3ec42e784f51f39) (ReplayFast.packedGroup 6 0xafc16480e0900b27ac1e9468d8d321a32401ce0910f11fe61a481c11da621e23a1c2350e8608c23f8cd6903151f4e6ef85ce8f9f19cc33b895a8f833b240c847bba2863dc409a90d28e3706ac0c5430b85a60c2a002c0051511132e00284ca8d4b00144ae4651800a276a326c00513290b4600282d08b4700142d1464b800a243a322c005262518260028896804b0014012456d800a15b2185c0050615171e00293b685430014150455b800a28822a2c0050ff1135e002893486af00141ab449f800a193224dc0050f750f5e002855a878b001424d43af800a182215bc005273d0a4e00293a8851f001493a4277800a0f12133c0051b11094e002889a81c3001407041cf800a48ca01bc005006d0456002922a81b33e2c04f40d7836e438a06ac2b30a89031e34588c881570c7c69f406b8c2a02a4140406997960a4c5ef4067800a0ada032d2ab0af900a61db84e080330cec9774005800a00641929040804f16242e34019800a02ac01482c7018e00649d5802700d602ac06a925d0321009e00c868b0052001416380270d0e082c034806500ce0dcc11a406780ca019c06b86d71a5e37041888d9c81af01a4032826680d7035c00280ab00520b5406a80d900d601a40328019208208a420e84fd039e3f5c4fa8191022a361435f806704a60c44133cdb3026a3302129c005005241041b9801900ca073c055819101aa03646c286bf1b82351409d8cd080cf019c0328d611a5204ec65941cf81ae00a400c800501560b1c063849727550456014800505aa0ac445d88ad116e17b440540d78156035406380d70d121afc0e7811504a62f8c3e9830884a74ef40e7c51117050456002831f2636073c44f8b8300520b1c08a80d501ae1a2405586bf0032441447d861104ee064206bcb830fe22fa2055c0ab0d220f5c13380d7105a21a4288865081af073c28880d704a620a441983af0a4a20d2129d231100a1e7c288828f165e21d45f7931a815700641eb80c70052001416380ab00ce2184421888b022e0004048890b093e2e0c32588bb220e094a24fc029000a0b1c06a8019004e082c8138b8487af001418f904084f30dfc32240d780ce0194497402990e600a445d826700d6019441e80690466079413c841d07ae246c1e0894510e6036406b84a312ca2f1444843d790e61e0c445427990e6222c41e8bef1236047454c8b5a805300140328069046620f4439802909fa2fbc13386912532200c3a9827910ea20944524279907a1a4424b801910e62fbc27e80d5018e127c0c880af04f21afc32d83d6893f4a64402879f1d5a135a1ebc4fd107a1a4494c88050f9e125c251887303ca035403580690d7e197c34385db07ae27b443f888315c235321ebc8a3115a278c458402984ce01ac032841d00d208cc0148019092e127c1eb86870b4e36ba24fc4a300d6019420e839f00d208cc0f280270d120f045ff8daf0f82337c271869117fa24fc352849f0e3624144918427128122fe3a489169123254c5e7888a907b2e0c4398511039e4c6c44f883d10061d4c002882585be20947224873800a01a4032831f046d1fc600281cf11ee0c7c44f83af10e51f0606c80290c2a10fa36bc135025e32ba346c12505be224231fc71d0a4e3e5a21ac6810dad0efe18383718cee1392099c61313490016002904102660dc45c1832326362f6447b81cf0f06227a1b8d04106e2099c191813312d90dc609980050a5625b20f3c1fb060d04ce00284fd1b3e22fa002c005178e04cc4ab40058266073c03580651202255c20e84a31642190c09089390266073c47881c10a1601ac0328f511e6e45548ae913708d60012099d041039e04cc0f3890109460c8c13341e7877e252406b85b301b218c40f3806900ce2f541b884ef21621714880437180d601a403380651f1e04e485541e78bc2259a099c3bf1556073c47880d7018e019c03288ff128a0dc409981c11272128c16d922f03cd0dc6032806b2082073c47f841d073e16142d9806906e208cc0fd832686e30ac41658965180e1fc431f4133928a161403288f100d204cc11982b10f820dc2099c94510c2019403581cf11fe10741cf88f103ca16843ea87d70eda1dbc8718965094624e42be806700ca211c77f81331dd50efe555806b00ca292c20e83c1077e246c340839f0a0a10d21dfca4b0d1a019403480c701ae01ac20e83bf01b212c44bc866716ca0b6c11983c10d0e2fe2346ca4b00d6019420e83c11556128c346893911e201ac034891b0382145c509468d8d1a4a4260dd1f7231a16f48f44aab8d1e2aaa509d12922aa16f48b149518692284c911493f92a236b449f4c078bda17844a94bfd8ce619a403580690bb50a66054829897f3035403580650052006420e84970d7e169c1eb4bef8a4a099a3cec79d219d1e863d08e4097d3019c032853303992f8e2728bdd8cee0c125ecc52704cd2f5603580691b6118e630d8638978f036406b8bc58c5e2c825dec67f265917f626185fc974b2f542f78c6c971f1e6c8fb4b8d8c223daa5bfc6690a522e92597c11909ad2b6e8fb91eb0c0246a2565d1d9239a13d486945f38be631f48ff8c928ad315a456283a515712b1e9258ade95871a246158ec49577062400b92b6955f184490a4361819e2a2c1b04aa98cfe1a0461a4aa78a4a139a544d22b09c929461f288e69477)))) (q (q (ReplayFast.packedGroup 6 0xc141b0831f05d60dc449c841906bf0d741af423185960b946a382308be718042f94acb81b62b2c41f48b7846e22dc3d24923a3ba3de420191ee91b3212c1f7c79b23910d8618f8923018a2a2c1b08b2106bf37ac39b8e1b11b10d4e1ae831706a60fbc1af817b12a9248e5a283090402248c50e492b8d3614d2491c92b12452d1607c8b20965f11cc8e24b238cfe4d723f4c7e902552b2e06d80c905b52a660b78a14950f178453a49db8a1631b247dc8fb15551c5660c8c85188e1c5450548f195a2326218fc31f11e2276c1bd822b1439292e473847d1a59290656888f693bf186c63c45d3846e174c20e494f8756310a47dc94f139e178447d49cf8ab231524a7cc670bc2319247bcc710ab2317a478c31f061120ae56889de8c1311f46e344c794de17bc53f442d8d6e0de421688f126e912fe4e78bc1179623dc52044bb8a7e3e5224dc94f0276326a1c3c6470942123c1568313105603821abca871b3247ec597432186ae230a128c4bf0a36294a033c31f00ce381c184406780ce0944190837b06ee24dc9e4818a84a3094418f89db03990b4e1a684c684a3019c169853280cf0c7c033419b968a3c52055c69d0c11019e18484bb015609440338057060a0e1c338849b098e066c702406784a202ac52584e1070e019a525c25113b6292c29380ab0afe0dec1bb821d24f2080c54c8773020a2b2a54cc37b06ee0a7c1b38ad112b62efc4198b23233a2a6258bc3b70955292e25d8251162e292c29a4b6397ba13825a9c22505212d1e334839c80ef01dc7a685b71ea9283e2578beb0b8611f42ec425189760942503c03507cd01de2dc807684a3283c1288c411012281a507cad1141d23c615688f0966f2f4c2ac8bd6965f36647c34b2588f61602591cc990bde3212590c04f0611131e1db84c6962f4efc03384e296270f1c2554b098956117c4d24aeba56a2fc2555caab18dd2b8633a839c94e731cc5394a0f941e13f463d8210941f292c570831f15d6292c2998cc313b6433c50785ef024a2d02507ca0f024a2caa507c125135e283c5a04aeb949614cc18f8c43141204648324a0f8232283a527cb630482293a507c3a9141e3a5a570c9cf10122f2a557c24114a52aae2ac8c5c9553037c9a642af8cfe0aba54ccbb31496325a544d1cf230a16f48ed46538d021bac39183a90b3a194c3514a4b86421ab43358304840f081c5894a33873e3a02103c20700090cbe307808501020cbc13f4a318202072a43fc4b91461193601a82cb0c9a183c43f47858a9a06b43c244c7898e0c1210ac215061128a60dc8a32944306dc4e24a138d163a92266c4cd09f527be3059256899b133426c47e18c161f8241ac83509c919460db8650938b27140e089ee932326440db933f173527d61f5839509c1131e33b84c6852700ac14948258d6e20924f6c683166d251e3488946929b198c4a645a3805a168a4f1c67313c524fe1a6893e803306ac00c43b98b1e0ee233ec67d155120c62628830837b06f499e489d8d062baa11fcdeb047d168e00f85a281df03bc44e417581de05d24f1c39b258d218e2888862858b1a0c162412d9c6204b2013c695004d27065f592d0932327040e089e88ca307044c842d399860d3418f865109760b4a4edc12b05de0c12047c7b9011d0a6614189db050101ae035829913b70afc12d49bf8f7a1762328c651106224d210ac21517c526ee0f98201093d0d860688360898f448424d4067863e19dc26384c500cd210e08a85428a3b0b041b98960877f085c28e41e783ce0efc73f82ed0786210a19ac14b05ce0cd24cbc16514290b4e18f837b06ee24d416382d30066008430b80af1c0a4ba40c6499584ea358a437c86f025525b697283768a3b093c0f145098a12147244dc6111135178e59f85e3168d140e2818c3292cf19a43398d2c92cb0044334851f0229257686381391ed1256e23e862e92af0f042284953806e0ecc00249498a7a09f215ccf69227a04ec82f409b81360ae24a2c1691282154c33b8424928305a42aa45c7803e07c45914293806600742e38293049a059c070451d8a3a2c92315d361024210720b5c2f302d50dd616a8239046e18ac1548374927f2f8c182893987860ecc24d493586120804491c49b0609246e615892e8d8b0bac2dd891b0d8a1e6248dc2eb0b762d5c19e490f8c4e1762485c2ed060d241630782e503f60b2c29e8dbb050523de04888f6913f227c13e4901874a26ea47fc75b01ea09fa47dc559189d22060d6856e8a1b143444048f782320002478ca8f06c923261018aae917731842ec478b8f1601d245bc0cb043215221dcc3b925bd22c62c68fcf07164e02102c20503ea00da456c0cb01be12c2452ca29132d228e0db89c2913f4da413f489b878e34ac58b48978ab2319a448c4a1091e038239dc2cb1f16183c35a86250e75222e35b80d891071adc06342d185a208ca43fc24f04f921d62b781ad0aa921ce058823290d3015c9e745cf88f2173a430c1b301c1210e1d980368ac7158c2a78dc308764bca41ec3570b8d20ce4198bf2906b0d3432846f5869a1bd2419cb190a22367a349c69317e51bd632884e28d272c643498be10dea2fc2239c82d161220b42398b52905b2d741a48b1886d306dc1b4482995f60012412c8bd002d1ca60dc850b0e511c863e687211a45202e06589be8593) (ReplayFast.packedGroup 6 0x31e06f933880d708fc03582e880e70044043808506ba257c4258ada80d701ac03981fb046101ce035807302a60e040634153876a27ba063c23f063e0d74063807300d600d412c815302e22b4449f84a70d66321413b839f071a0e2c1d88dd705a632442c286eb0e4616742d085b723c646847fb860104c629ea169c35d072909de11f831f00d601cc568893f02a600d412c849906ba1acc6428b87188e20549a58277075620248cf427797162c7c5239265182505c649f803307ca29442ec8303044204ac298895c82a70c7c5688381109501ce03580731a6a0b944a6890480e70c7c11f806b0702295c41980c715a2212c1ae8153073e0e2c1c8817100e619f46428c910b0a17947114073860a062c16e814b190a2e1c33f80730bca234c53a4215a3ee47a41fe8f7c82e300cc2ec88e70baa0c0c4958221025625720a9c03504b20c7c568835d17c627bc98c883310963214615852d23ba46941d482ec80e72e1c10a83330f9901ae063831f047e01cc0a983b900d60e7c16983b104ee0e5c0b88aeb06be17bc2f28c8e84ef219c42d82770bca11ca0b8c2e7190501ae18f80c700e608fc01a806b07720d745f1830f06e21acc0a983ef087220543d88ad10f3605c4207925e82e3111c2098567087647948f991df234e1dec2db878725d631546338171243d10ee55588c50c362a1221cc3b906ba47dc20988fb0ace47d2209c43909921554385854e87df0c7c1ae83b907de320c17391c887df2f8c01a806b061e0c7c1ae83ef15d625f41d491e1233e17942f78a73190d0fbe18f839786ba47221b8cbe300e60ee40a9831f10ce216c3c985850cfe1a5425c8a1f24810d7e575897d0e8a194a176cc3f155e2da2173c9df18fd01ae0fd806a84ef216c33f8cf910cd054e03980c70b26054c1d883e508764b041af4153818e01cc464831f15a20d743a688331096054c1c58be3185614b464c8c850bde47ba0a9c5d911ce0c0c10e850f0a6a46e48f891ef0c6e3262039c035063e0d74039838b072e054c1b884ab04ee0bb40fd82e707dd0bb6039837109560c7c0178411159622b42e1883e85cf0b9c1814277863e09da173c66b046a104c301427790ce1a545f187930972216c50f8e6c80e700d4063823f095601cc1b8827705ce34d40fd866b046a106430142e7895601cc1b8831f082e117213bc033006a00bc13b893f063e2b441ae884b0f360b9c0fd823508320bb21b8c4ab018e2944182407380e60dc418244658b7216dc8c3445d915a1e8c41f443b8b262d1c2ea439d8cd2199c1ce43958fe646aa1b8c67715c101ce063839b06e24b04255839500e625cc21d84b0872b11dc6e388ad107d0dc61c6839b063e2b44063835d109612ac0a9835f0f3620ac8fb435f871a2f8c1cd85d914a217541818531044208742e942ed985647c2173c84b0cfa1e7417340c7847e031c174c34d1269031e06382ed06be0e0401a87bd05ca0c7c568839506ba212c1b882e886bf031c01a8d9106be121c22e83e524b608dc209925e88bb121c1f6838b17c614bc30f435f818e0e2c5f1839505da0c7c1ae8ad10c52212c1f283710a310bb604383931269031e18f835d05da117400380c706bd0e3e3758add0d461c8c268435f86be1d34314435f863e0d7422e800705da38145688a8f10960d7c232823f08ba0d3449a818d00660e3c1b892b686bf2f8c298835e88bb0bb422e8489148a19949564489863e0bb4043893515a20e345f1884b08ba1264306835d0a6e30ac7428e0488bb08fc0438935087200cc241862f151e0aac22e88dd1c09117695b845c85db0e0417643718a9e1554244888086932ddc5d1834916750bb65278d3503f60bb41b882cb05ca28fc5ed4371863e08fc49c86f5149e34d4615867503f60d741b88b650c12267c31d8b0b95a22ee24cfc67716a6355c2a7899e8c13182411c4a4f863e293c1ae8371000e1a2c6284a4f927212ac5858417149d2c2e11f8a4d0839293e23e8b0a86e30dc418246b38cfe1aca265c021006a021c265927086e3021c49a838d09061a2c3388371149e3144585c4b100e61072527c087126a0dc41c68be309060c7c3a28a4f095a03e41ab4a4f86ba2cba1b8c66b010e24d41c68be306e1273e212856e92fb31149908c40918b273c633480d8bd617c461747a381f60b6a350c105171d14662968c2b0ace23dc8f6436190b6212c3c985190be20ea426e87a30e661c8c4068c9f0d410cc619883611869202656887f28f3b2b4433f881b0efe325c623882b1b6e306228cc84b0a321e4a359c6811c56293c61842358472231411a455d95a23242174c8f70ace1fcc8d342e796f22d0463e82e705d10d861d283a918150cc61d383a917f50ba65bc833114dd08fe49b83610f3a1acc4be83610f3a128c18f823f0612079410182e90cfa2b4440481ed0aba366c28a4809988e202450542e98cfa255442d884b0a220ba459443ef95a218a41f7495d92ba47123cec3810f39267e8ea88fb23a51e7649b830903f60c7c1ae8203047e24e43f481cd185608ac110863b0f3a2c2c404899e968b06e40db8ba096534a6c404875516ce2e444598b28927308fc2984371a55a14c21afcc2b238908fe18f830904060d841b8835f04420c140f282eb06ba2d8c1cf8939002249a411f435f86e20d8418f830505d60d7c49c8b6286e3)) (q (ReplayFast.packedGroup 6 0x80607d84ac83f7196445941f38cfe4aca0f4c6b71091079e3d584fa80d30cc403441cd8cfe1faa0cac94f182d05ae2828c3482a7000476d81311f7d043e9878c3481ff247c81e8f2d0262423206cc345209d01ce0e0807281572cfc2f38b3c80e706dc4bf406b863e01ac055807306460b72039c0d9063e02ac1ae8073021e183c07f410f95a20c7c055806b06462e1c5a88803047903fe3458e051a02189400340d9863e01ac19180ab15a2212c03981fb18e2036411d82e50fe503665c38b5103821d7491140d1968a0dba055c16b00e602ac10187e0815702ac06882eb0d6e01cc03583230d16220c06c883505de054a06cc07301561a2c35b801700d60c8c58e80d90167128c10840ab860202ac54580b301fe07cc1008115042502ce18f806b06462b4405582eb00e619f407f81e50f32052c24c84a31832321435c8c4712261c5c5d88a7b140a2c1c63440ab81a20bac545807300d60c7c08780ab0406182c5b68194815701ac039810f01a20bac54586b706461a2c44181cd03ca07cc10080b30ee6079c055800483cf2b4425f83cf06ae0cc427e8ad10cfa311c1c78c84839b01cc06882eb15160c7c48581958f4a0c1418182d0821f08b407f40d18d6e01cc3458f8b00e61a2c752864100e6034400b84a300e60c7c17583070bb20344441806b064607a4568815301fa0732068c16b00e60bac18f81e700e607a40688073063e0bac18385d907ca2b440358a8b064603fc3cc83af021e1264109819481a305ac18f82eb00e603440f3c627011e2d5c485825481a301cc3458d1300e60bac54586b7063e1a2c18385d9177e0b9c44180d1134a182c17e84e303ce0ccc54c8031003a20a2199c57f18ad079e06e8a070605034618f82eb00d6034419180ff0a6608440f3430381b609543dc42e7951601ac19183030a6a0b9a181c31f00d60c8c17580d1185614dc07f81e7845a24ba032c1c100c901ce18f806b06462b44181884b06ba01cc10183390c521e6c74683330c26079a19cc30300e601ac191831f13960cca181c0730603080c07f41fb863e01ac5688323177101ce035832315a23264039831f15a201ac191879b03f60d744258629163a15742f091f683f70c7c035832300e605ac5688c99163a19fc568882b192e32445418bb91bc627320f3cb8717722d440d2d29b0d721dd43b3836c82a703fc10081f305d62a2c18f83af0ab6058419c8a15015e0692068cd69142a06bc19f407381a20c7c035832302a607ec180807303ce19f45688302861f351c4df430182a605ae0fd80fe82a70c7c0358323066601ac1878301043e08b410081f303ca0344191831f15161e640a58d6906a6054c2ec83e5075e05ac087816119ea2c74568835f04da1384421839f11ee317c60c8547192d0d7e568891b092e06521a9cb57011d0cce5688a83170e32645dc8b510fe61b52187c31f15a201ac19180ff163a19fc181c84b06050c1e10c86af011d0c0e1818b5082bf057c0704303a5361d5443c8b86857f144428a419594162a0c5dc81b70e2903460358323063e06540828ad10c5203443cd82eb01fe420411681fb0f320afc7cd42ef8d3a1f6215fcd6902624402055cafb015506560ca8ec903220c7c0358323032a08b41138ad101fe212c1ae8bf31d920c1c17789c7151e27fc0948ddd12e241b4870812f229106560358195057e0c0c0fd834d01fe0c1c3358675129a0c3c30e8a4a861f0084051845327010c0e15f806b06460c7c3458ad1061e0afc34586b706050c3e425835d062e0c0e18786be857f06540358323063e20d418181fb01fe0d744198ad1057d0c0e0ca883500d60c8c18f868b15a20ccc1ae884b062e0c0a199cad100d60c8c0e6c21103990c0e35f819108c6185a15fc84b06050a0607d899d12120b6a0e6c09f1909065603581cd14f20ccc0fd819501fe2534183419583f60a04706845f044603ec15f8195141d0cce0e68a79063e1a2c1878a1306a61afa187c45f0c2d07360e684e50cd219cc262881d12ce11f42ea430581be031c4b0429d842e08ca14cc5ff02621c3a0e6cad100d60c8c18f830f060a0f3c53c845f039a07ec2d18298839b1a4c19981cd06ba14cc33e829d23dd0c1618f830f06ba01ac19183050d250a7614e84c68667146c623430f80d60c8c17580ff03f61e646b48533042224ba14ec29d1902366c5d34309826a3dca14ec5ef05390c160e683038a66084449142fd8ce619a43e784790bbd0bb656882e9824a2d420cdc49b03363bea173c9bb01fd0a76504829d17690b76568884a85a7191c3d7883e852312a4027423f866220342f58900847b2b445418ad1192e2e1c5dc926516a103463148ad106ba0342118c033258d07364aa879302320d82068c84b0d4101ae18f868b00d603440e68d130d8a128c17585bb0586032c0f98b21116d073603580d109460c7c11f8309040607ec3f4838106ba2b4442587c10e6d034649b838101a218a418f8ad106ba2362068c93701a1054e06f823d1d410346182874d063e054c49a807381a60344568862f00e5054e177812b0e9a0c7c184820302a60f9407e82110a660734115823082a70c243a682910442054a13bc2ab12b508c61ae863b06ba47548e2884b10b617b417e8b0c82e32b445a84153863e2b4442582ef02560d7439b406b847e01ac1758d35002d) (q (ReplayFast.packedGroup 6 0x16c2102c5b10b52163c10241dfa1c2479c27791ee814f182c28b80a6815b02b42368475241102b6902846f241d029e05380ad03be149c2c041df8946104c24e8303056a077c05385af094602b4209860b0522099c24e83d103be1a1c2b08a1d00d61aa475289ea860749f409542b58c1602b424e84a3056a16fc293874c856b127425180ad03be1dcc31f8303082649f409582b48607077c05684a30ee61274209863f1de6411493e812b18b10a4624e8413015a128c25a927d0256104c05684b5093a1a1c33686750946199c47980550b1a0cb434f81df014e066c148800124c632b42cb86350f2d0a460ef858d09460cb414882b5856a0b4609d83028523165c24e84a303be02b434f8413096a1a1c33686750cce23cc02a819b0c6a0a4409d83fd069e054a148c1df0b2216340cd82910b7a16dc168812f1e521b6c79e42d19e2e1b6c7804291815a128c333806b082612d424e86870cda19d447980550b1a064426a41039fc23f7427a8fbe815b295c568806b093a0d6414880ad022e4e62056c1df076a3bac1ac836b0c1612a424e8a5b015a2b4414881b705a2040c209c60b0fc90ed6305868713790dae568806b03be25a41b5855e86b3077c305849d19ce11145c24291940a279421389d68207040c000426792d616aa0efc4a3052202c422840a78c16127434384950c4206cc38f40a186b20de2011c0a10c1a008c05386b502ca1afc3318798814f077c13380a68687074c50b40a78142187c01186b50c1a381414c89a5014d077e01180a10d6a1834702861f0532016c50680a78c1a12640ea841308cd008e0ef80a7093a008c1a182c31122123c0b48425041e154a1a1c0a10c1a029c1a181df093a008c32383b5084a2244155823326f621cc233442582d2369c4a043b58942094c156855302d222421a1c16526a509362d08b4083bf029c35a860d1c0a016c2a686bf0cc60d0a053c60d014e077c35a854d0d7e1a2c02d41df893a0284053860d1aaa285c21b81df139d029e30686b50d7e19842a78941093a26ca050c3b50c1a1ad435f855f11ea0cbc4a280a7049a0b2c331832f0c1a09fc19e80a104a6191a1dac0a704cf183435a854d086e1afc3318425067e0d0c2508266849b093444840a78f0e49fc72f854f0cc2132438580a707691c2e4a2860d0d6a234438588908f0f01ac02d477b83f2139214bc0f5052d1d8602681908ebb039c074913a8b4b19cc2d284e4853300d4010820a8497092c14c424781da091c01f87da8e9b1a6c5598e8a8d6722cc70492648d1f1a3c359473d82fa2eec5444111819e06b4088803686770cec461429788c60a5c67b40ef8f5a03bc39e443d90ea159a11bc539087905f6893817d215204bc82a417d8e9a3d2482a813d230608dc095801d02f91d3609d9054846f03e407d82368c4b356c6ac86be85fb4b743128ca30c520bf23a2c06b15891cde34d85328e5f1adc5b792b8871f1a0c40a934b071d1c86170924685631a0c35c87671cd607943978821056208ec606471f947a1afa38acb3108fa2142385c24d04fd12fe08b8917037212fa37ac6810d711b5622a843d0956345c1e746c595a225a2359c69716a11a96114925e89ef143c27b46a188f62182088c6730cea044234ec3f10ee51a4e2828acc898b19fc262434580d62ad214cc43b15cd036614c834501b117e656885f88cfb2b445a646598a72159a24dc49b1431194e29a8b4b0a6119361bc865d031918ee56084f88c7306dc3b04625864a42f230fc60b0a2f1ad45c245098a122cac28b8b388c3b43442c792f280c7018c03f846b266d0d4e4e1835303722e72304c9c5037228845cf432780d60c9a301c13702723cea2c9c59307ea100c79945ffa46a4e2c3db45eb901e179e3368b648b4307ac2d045d386ba001a2e1c1eb11bd16ee3e983e68b731a0c98a45afa50614ea2d0c06b152909b6292826c8ac324bc4238561118204f477f4561908e1584775459d932e15c22cad133217e04d47af4593a29a0ff479845638bca06a21f6c0cb11ad00e61f683eb019a00e22adc0fd07d5151e51a81c114bd1466018801d041507de309859103ee16ba173cc7d05ce39ea28ac5891c2d009e2f4802689b3098c8cc44d18aae15ec56344c58d021a0c56244bfa516061a24dca53023e2622244cc1d0af90d16000834504ca4162241c117131112065438a7e88bb0f0c272445387522ada21dcaf50bc22bb221cca4303d62ad2013c0270c71104e02981c287df12e434a88d487cb1ccc26c43bf8a82207c23340278e3e009a1d5cc190756311a1dac371006d093e0d689b281e3093c07843b1803600bc1ea8a8c8147036c06e863280b3028c0fe8071078601621d7c75f071d0e660b08342872f088c2eb4395a71a0d921c7cad916bd041e083818a82bf130c0af438da3ce17148c542c58b0a0b121c0c58503d62c8a1b8c02d0c990bc62ca82f086df120c4f14029898a00a21b6cb7f0d550d86240930286bf01ac3fe42f185e20efa1a9c36711450ce63428ac282bf0d342b1815e86672bf40c64323909e440a18fc3ab074e2f32183c0f90eb50c166ef8398860704c484a4301897227b217ec2c7001103de07b828285df11cc1ef886685d706b407041bf819206fa173cc0b189a109c63e42e58e42398a168cb8b1762109c5cb423d80a62652101c6750d49) (ReplayFast.packedGroup 6 0x48468e826501862d646fc409588e211b42228557002a17442348393012a19dc0544095a6c217242e69277000619e408588cd09322a3c094405388ea11c4009855708da02b412e819700a6025447c91b32006098c130917b238208a48eb40958026014c12e855708ea11c423680ad032e473c7ff91b104c2098c2c591be80a7155c234847508e211b405680530242097400a80c11c2210fc04a84570176049c12c927f025102ee06d8b5707d1025623a8471032e3ffc01d80bb07e201bc37186ed08d210fc223809522b605ec6b49122815b208c056840f0ad9014e12e8053038b19a46b492c7018300d4019825501b604a2029c25d0d5e014c9b780a99ad24b1a029c3930736177a009c46d08e211d400990f921fe23e4878401388da11a42ab8013219a43cc51d825d081e02a48618d83018243dc0e282a7055a42e486d82611f921ea402990e5052e100c1bc8ea508e5071612e840f0152430c06090f716ae42e41308fc90f520e1c8728635016e0d4431690ad0dc216cc6d140c1881e0974853826504be3f2485c87a909ed02a66c180030452322451b85c90899004e001847104ba021c00990eb1afe432c05490c1004a190c114902b1d722fac20a86bf0b5a185a054c25d0151004e00a80bb018209742d985d10c0600f447c90af002601bc37092fb247e071415390ba838b48fc1c281c52175180e47c901a8b1708a48bc456d8dfe04aa1f4d1fd22f248442d883e889ef1ac4226d0a721ca16b487b83e98806180a1c3c7a921ca103c56990f7070e0fa401a83b900d64c12054c0a9216e2d640cb90a504ca3f1a054c25d04c2097c7e390a500a602a2061c08904c246b41a886e1018627c429c8ebb1ad2446a222c25d240646f42228ffd04ca09848ba8b59235d111612e819688531fdc1b8438786a2100c3738bf10df218d42d985f88697103c496433b824a19f2175cf531f1e17147cd418595be162c3a6418388f60baa052c0691a9101f655e89990122286203dc7870eba3f8a03ccad100f201f4226818480f301e434187ae80f32df405288eb00fa211403d8079036e060a03ec07d12dd077608e8c2c8153116467b407f836615b203ec1dd030a01fc03c807d0d6e1ad44a580a91a0e0d2c68d40a992961f2435a86b701520e1c19d825b000e037c938438792964b5c03f807d1ad638dc9f489d51c79077603f807900fa06144a593970de2341a0c2c06b03b90296052896f1a7214ac03381850f8201fc03e81dd0d6e1ad44a58429088a0d2e5b98386830b02944b78d390a56019c0c288951a7214ac03384fd06951136220894a86971a1436f8d0100f601e408e8ca71c8220ec3d38717175d0616052896f1a72149c295806700f601e443b8837030a229a0eec6df1021029649d87b712de01ac0ee834b00fe487c3da878125ba2564226807f097a156405284f71141113669c807f0a520294453434b869601fc052886a869701fc03d834b1601077643d807b00fa1f3448887cf11964b9c0ee876303ca1cac396844d15fe24a45aa8924889b01fc03c8903089a1b7c1cf92368f9f21ec3e689110d6e1b7c4d247cd90ba1e9c3a8844f11551ede4b786851a0201ac36f47af80d622323d2cad100d11e8e05884e48f3b03e4027469d8a4e21bc34e90ea8f331a0c9a045d38d6e174a3cbcad101a11e1e0758f6681ef3b2407b80748e9b0be456f46038b362f8225fc603097d03c607880168e5f35046a186be8e3f120c50c470b95a22a0a372cad114fd1b6e624858086e307e41b886788c3f032c9e244bf9e2a050484e43af90f20ebc3aa432386464daa199c091097d09ee199827a87cf01ac57b40fd81fa0f9a2f6c5e10bca2fc22d7c4bd0bfd103613d8d4704650b9e95984fd0322139c0448a3284db0414035824b023a16bc08b8ad10db6103413682e68bc70c9c50e42e780d622a42f1818b1ad22a9c29280b10ac109b664885e100d622a41368d2718c509b60358c910bc216bc454810504da150c26186eb0e5a0b9a2f1cd2718d902ae05585ed024a178a055c12501551036035824b023a16bc08b813d025e04ec56881050c3e324436d840d0fe2041437284c304251b96082841b0dc9103627184e703f23c44867822708191b962b388fb1e251b6e50089f88c3f187c553440d9e2242bc20685bd21d5187e292886f01623c42136c10504da16be5688c3a8b4317b464845938f8a3282039c073145225d2081c10311260984896912f09ea422a2c8d0931e6204c4821455f80ae0d7a2a6c67f0d7207343a88d3a8a4704744c5451795a228920e4c2870392364a264d2dd06b912d666385c288df1ccc372436b8b260daa233c90d11690e1e35a872e86e3042409542f180620dc20f8c1f105e109465688af4805700ac1c3423f87e208fa087c523021d081e1f8825083ef07dc10344518d06206c4c582d9073e4d8c17f408b95e2022c3de884c84d7199445e426781f2099a0ebd2e103d60acc135868303ae0bfc0bf8a70886f0fa42bb858f21a10e2e34d92ad0b7e182c93d887d08160e2c4204425859e23fa209cf1f07ea3c821e8cce91d5e0fdc74f43b594320474529436ba2b245441fb8f3a856b0ad456a4359984e2ab215ac2b51579061e44e8186849b093451240a5814a2c6a196c69b0e390c0e2958d38856b299c5794291a5ca0de2133c0b1009e))))) (q (q (q (ReplayFast.packedGroup 6 0x13f45c48bcd1632047425c844f05be049434684670e8e0da42ab80270ea627449ac84731c89039e41980f725ba2e240358ab516320b7c4c08ab501fe2744073811117c2357421c40e7956a2f5c07f89d102222f8458c82df0d0602345e1898103ca10e40d28b5d01ce0b9c2ab8907166d044658c82df01ee023448a921481ff1bf458c40f797ce03fc41980f705fa049a07bcb8901fe044404681270d6e0d744168e65062e08b40de80f6824f20cc046881082230d1458c86fd13a103fe41980ff000a2fc40888a43056602340358b19156a1a0c9928c8d16b903fe5f0867f068a03fc52141119712019c55a8b89148620cc5fb8683011a20cc35c875102222f8458c86ad26be199c4bb41118bda0e02079c4fd0fd902361a2808d171220cc35d80f317c24e245f8880f14862fb41598b19024e2744088831b16b9049e1598638822303cc5f086bb101e005c41987830c7e2f32079c0f314861a0c07fcae3163103ce0798683011a2e247058bd681e718545e1883301e6149c58c8783179903ce5f6858710661aec6e58b1901ce1a64079839f09c212dc12140f397e220cc1968bbd17cd039e5e6831f0a4502360468bf110664b7419292b50c522c644b690d4811b2fdc419408b86f20ddc046830a810f263c08c8ab6800b001405389b3010e00140d881ad019e182c5b682a1003a00cc0888a810981021e00281b301ba0e2c3438087077222241864087814e182c2568201134501de03b82ea80c7049c60d40058c160014043808b00c610542d84063800a17ac305808b093203cc1f88063010e1a7c2cb8635045208ac956866721a2102c7b691cd069e3fd2045c68701161ad418680050c16021c04580a703e214ba045c60b07161dcc0318b6d000a0b0c10d808705ae0b542f580a70a5e298c03a81a301164b445c68422811702bc46290ab0336022c1689260815f3e34876813522ad021e3528cea80c7018c00282d525860d72031c60b000a018c1148ceb0b6210542f5860b16da001403182290b6233ac11782c30716086c16b82d50d3e029c2cb86350a5e298c1e380af181e315c043934905dd022e03b88c52059021e1ed808680c7022c031408781ce068c10a8127118a021a073cb370461022e00292ad0cce2844115925f014e14a49768a1d08464b42043cf7b07fa47ca031d2ad0cce434492f841524be029c29740058c1608f4002841b04cd001611e80050c16103c323847d18c249ec21b40058c16018c54d92f3047a018c0458087014e1154297860b16da298c002408b8932105430e4063847a182c5b6842f05a60c9427e806b0c8e11f42f5869f014e1a1c2cb863501ce16c42d48b1103ca19cc2c1858f04820fc424c852915a6018c752881702ae214410280ff011606240a581530462047426841538692009c4ec811d152d03fe3c98198811701ac05380ff02a62b7c0c28b77011608243a341538d0201ac2dc8ac70f6503fe43f8d0e80c7182c21782d301ce16c4323823d064a09041f885290bd61264569847d10a2028c9688633050a03fc05383430d3e165c31a819b00c630740a940ff80d6029c192823d09fa1a7c2cb8635033203fc0cd8d970bf61df438487410dd20af43fd80651de2047456f42418c1610bc07385a9047a029c7bf852e83332e540328c2c81cf08f430584150c8e11f405380e707da18ca073c23d082a029c1e3852e80c717ec3be8741069e018c7958f2d1b2e3602031c74103321eb40738f6300c63d8211ec60b0c8e16fc05192d124be33ac116856084633fec7bd834f23e5082634a830083e3303c62b41c5913e171c3de408b975a2e0404587f91691022e0538b3511661d543ab87490ebe1ddc045935f12a22982093c4650719042e8f98575229103ce11e80f31bae16c2077c3fd07ea3e12061c60b0b56029c115830680f301e407740c180f213ca030c07900c102fe03c832a817701e436440b99826291c1208b60815b226c05384990a69009601285d8812b15941d3845280b307ac44c935e804f02e46258ad118be009c5e980ad06da025469c8b99166601ac56b89330ace02ec62e80bf14ba049439487f90a16279c5b880590fe2127c87d90fd03e223ea05fcad118be025469c8b990172312c0138bd3015a0db4627806b15ae2ccc159936b0e92082205dcad118be02e4625802717a602b41b68c4f00d62b5c59980bf14ba07ac7358b71104a02ea05fcad118be02b404a826b252102ee39489e681732b4462f863f015b3084035931f15ad02560358ad716662b4462f802717a614a45934027804e2b4462f4027804e01ac56b8c21023a12e42878b3305be1a64092844f18121d3c38087ab0e661332013c095064a4b746528c5518ba009c62d4095973201ac56b8683015a312c0e08094815b0cb462a83df0a1e2ccc092869c8153047498540959896143c953405384c209948b540138026098c1328e24802737841308de4800711a4009805324de000c04a402386f21fda001c4710aae11a423680a9000619a46b482310255000e2ab8469000611c423680a911f209740118197015a0dc4238855708da02a46b4836e815b345471982611c9d008e47c86b1054e02e412a86af006a384443880230da607142ed40a9869641c409d9152812b11b404a90790276457204ac47108da111405f80951d8a395c12e9277032e) (ReplayFast.packedGroup 6 0x1054025801b1cba1b3437086cf00461a1434480ff0afe14c207fc40f1d5e105474f837f07e21a1434486bd1d9611c41f184f51b1a06bc31280ff055a2b4448e81cf0a6103fe0d785b30cc602ac1548d690a7a445a042c1010d0a1984042847708f612442a78ad111ee3b2a042cec519d20404017813f010a0fc400d8e5d1bfe107475780ed007e01bc37086cf17a2048475e4085827e33a408083f1004600bc00d84091cba37fc02580ed00de1b8437192fb0dda340c70e80851c7e091c46781531da2180475e4085855237fc00d8e5d0d7a076404280f51bb20a0c690865d048a05ec6d54085810a1a8447280fe82a7006c72e862b100e111c0228d20827f00bc2d98023003608cc388803126ee12fa09bccd919c211ec2758ce4820300bc5728ce91bfe3b1407b8100824f15fc2964023805e006c11c801b0045044600d81411b710406046801b0d0e1a1434486bd08020fec7488e4f079e11841418d1504ca081a07fcecb09da363207bc479011a20640de40e5803603b40728d088113006c119404b82fe33540258cbc805f049c044821f0cb6197c02b802f0bb61a145688c910c5202ae41388388113049c0a9808901a602aa073c5bd192102ae0f286870d0a02ac10f826d01ce32446a585bd1a6d039e34586870d0a092c13686910bb902260698089081e33846a886850d121a2c36287f10262361a069c0d3195e04f465c40d3828204fc69740c5827235ea055c65f0cb62a4a044c08d01fe049c046808919d206f40d184790cbe196c10f80ab0bae23ba055c34b1b1a04d46ec40898156049c046840307fe0224670834b01ce0232055c127011a335474f81bd01123a641a58d7b026a3712044c6870cbe196c3428105043e175a017c6870d1210243ef402d8d0a1e6a00dc0ab0d0a1a2400d802f011a0314044802d090e20640f88cd481130224062802d01561a1c32f865b0d0a176c32181048113006c04440c580360442016c01b005a02261128223199900b604480ab0ee6022401680ab011a1a1c34280c5020a209c1658c910be229aa062c0d315a2022400d80ab0d0a32443b980f68113197c32d85d712f61af4055801b0d0e1a143448225043a33b46748cbd15a202241df83cf00d23352044cad1003602ac2a08cdd0d0e1a143df862319aa33142cd860118f9006e055865f0cb603143b9801b072e02ac0468101080204da00dc0ab011a040420180c50d7a15040d283bf0f7e20740198661011228ac00d84790592198c13787b902e609d40bf837d0ee616cc2e88e1d0c4a36ac5188e3e8203031405586bd0a8206941df87bf103a00cc33080891456006c23c82c90cc609bc3dc817304ea05fc1be87730b6607547178d491b42174408081cb1c1d022606280ab0d7a06941df8089038d075606280ab0d7a06941df87bf0a823a5404486870d0a3a8c0ea86231d3e071c71782cb0be5075606280ab0ee6197c32d85d6834b1a1c34480ab079e069209bc0ab0d0a2b3a062c0ab011a1a1434480c51d5e0fec09b40c58d1202ac0468685080a0ff42998ea8805b02ac04686870cbe196c344868b04ba00b414c822b03aa08749c083eb01fd00b612e802d005e031463081c719aa02ac04686850d1233a40f8c3ff0a6633820e3c0c518c206920dec4051a150696055808d0d0a1a24108853303473a640ccc4031d8905fe020803f1be1031601780ab011a03143d480ff87a203fc7ed8cd881ff0fd41fe8cd4818b348468a83fd195500be112822f005e196c32f85db01561a1c34280ff1ce500be07d80ab0f1500b6016825d018a0664055808d0d0e197c32d86850d1205fc0178e9108060ffc66c8ea9044a14b42ed8105093a08fa0ccc0c51d5e05fe14d80ab1326207209bc5331d890316055808d018a0ff41fb802f1d3d0316062811199d2034e1178e72818b02ac04683f507b60224343865f0cb61a2c0178cd51be208942ed8e0f1a9206446e285bd02fe260a017c29b01561a242d18254805b0224055808d0d0e197c32d86850d121af406283cf077e00b401783fd01a608942ed80ff820a2b446488643104d034e66282631979031604480ab011a1af407f80c5077e00b41fa802e818b02ac040c6870d0a1a243d2402f9bfe098c71f402d9be6098c719401b81561a1c344868b005a021400d802f01020f54062820b01a6044407f8d10822302ac34486870d7a0ec434287a481ff37c41318e2e81a7031434480ab0d0e0044046885910be0abc42940c581a602ac34486870d7a0ec406282ba81570fc434286890d1603fc1118229045e054c05586c51a6634dc6978caf007e03ac09a814100de04446a886e125ca4bec6a28295038e103c6a540ab81fe08bc0a982230d0a1a240cc8cb9031635a4659813719c214c466086870cbe196c342840f094602ac66c41998332068a055c5db0b7a02ac64841a39a5e062c0988d691ac1066609a813b031635a469441538d7a3764674813b0c4903fe0938e730cbe196c112822b02fa37a42088e690b7a176c34386851922144473780ff0fe210646b98e67024a166c59e41279b7a1af4666813b0e5d039e093840301cd049e2c88cd50276352207fc6850d121af434580fe82231a14344868b0d8a34a207fc6c50e5d03de6608cd90b8a33b2073ccb30dae32e2046c06b156a20cc073808d01ee1a6c96e832d2522)) (q (ReplayFast.packedGroup 6 0x37a42cd8511186a4c7c573402d800600b40588e66805b1a1401686871ce6041400180f9011a006c1fa8e690ba21522016c6870d0a1a24251849d011a0f3c7338ad10661003e00d8ce2800700b400784a3000611ec017801b0cc61a1434489b3139e083c0d88379007a39f46bb84ef0ee23a0a01ec68505b900be00d803d00061214016800f0d0a1a2435e86470946129c207802f00f233846598cd100ba33041888508807b00b4017840f081200f4062802f005a103c204803d0036012c09c8d6c8097010401683f101da012c0374079855a01fa025c6e7005e00b42078409007a012c02ec00f00361af405b86468097012c09c8d6680974c1c076800f0c6a0a2415e836702721fdc6b9403d801e006c35e8647005a129c00186351d32395c762835100221b9c12993071d061eb46e8402f800606c4016800f094626ca016c02d009600f4007849d005d00b601680f70079012e665802c807b00b427e808d007a33540528ce8807b00b400786870d0a1a241e7849d185500b6016803d19c100b6001802d009600f442a8e98809702340078081093a4a3c0cc402d805a00be04686870d120f3c0179258807b1a24017c0030d0a049a016c0030d0a1a2401681271d5100b6007849d0d1202341fe92891d89000e00786870d0a1a240168003011a00bc01e9259079e12746158ea907fa0ce201ec02f000602340168c61037a068a017cae50007003c34286890ee2003c011802f0006003c016805d0c6a006c7618e571d063aa423880791ba100be001800f094e006c35e803d0c8e3abc765802f09ea363201ec003001e129c00d86bd0022191c18980d31b0e3b0c27a8ea8800700b400780030046361c09a8dd08007003c00d86bd0c8e1024253802d0c6a00bc0018e591d363b2c74383510dce4c1c3d68dd4805f37ac1894003801e18d401684a700361af4323802f1b82003c31a802d0946006c09183f1034e00f4020804b1cae03b41458c0100060302025c00f0946332a01ec4090d0a1a246158e98805f102401781411d3100be00d81411cae3b14008835106261b9c6128e82805b003c342868901a61dc467040238d0a1a240598c2a80271a2434383cf0d7a1efc1df400f80361a1c3428689005e008c0168013007a003c6648ce1020208cc0258bf519da18dc2818c80809700bc00d8023007a003c664810104661a1c3428ad1190218dc07f8cec801f00b400d800f0222395a007c02f003608cc007801307e200bc01e804b01da008c03786e70df200b404285b317ea026431b8e031d46166c28885f6813316cc1f885f8810b003c00983f1005e00f402580230d0e1a14345824b11da2b440428637051a320460081eb01310216011802f0d0a1a1c476868b0496003c01e8085013337c426985b8811317842d0408580461a1434388ed0d16092c007802d002600f420e80850112233c751408989a61922042c02f00260fc401e804b01da01bc3708cff039214f407f8e42801f004c1f8802f007a012c076802300de1b9c37c9307005a10746fc8e990b360214044800f0c6e233c763400f801e14f471c408987e216cc5fa85f50c6e3b1a01ec02d007a048475b801307e200b401e8ce10036395c0178df9007e1b3437086cf08123aa404280230706231c07185b301fe3b1a01ec0130812006c09b813f01ca026401e808901d636e201ec02f0046004c204813f026e00f401f810f0282372201ec4091be6043c01e8d32821f231c2d9850511d902260178023010a022400d8e4f1bca00fc0ce8a5881cb04fc09b802f0046004c204808501120fc4008801b0d0e1a143448447092e122c23083c501ca064c0a98e4f1bca00fc52c84ff0bc2043a0a9c0e502a637cc67e846b00760304463828d051616cc2758e031bda20046fd4153807e1b3437186ed008a345446385b30b6e18b4692413f826e04fc22d81411b9904fe017819115a2048435e801b05061a14344868b1bea394c68c8d4f04ca126a09bc02f0046004c2048085011204dc66e845b0322054a044c65f0cb60aac2ea8088826f04fc011801b1992004c0168409026e00440bd80f519f61ea425880e102ee09742b98cb90b0205d40d98cd082f700bc65e801b19921a1434486bd050632ac13281ec82a732f400d8cc91956099435e82830d121a143458ad1093632ba09fc013081233641c1802d026e00bc65e801b199202141f88023088e118465580450dde4ccc6ba8bd119da16cc155862c814b0ffc2018ce08027008c3438685020a00bc00d8233042e08e4046802d0d121a2c3fb813f079e0d5c23c84af00262b4436280a4827f00bc00d80230d0a1a1c119810504721fdc046802d0d12054c2e8813f04220a44490415380461a1c3428105011a00b4017801b0cbe196c35e85d515a232dc0a9851b050633843df81a282a702340168023005e006c3438685196e131c28d8df919c2395c13281a308c23472009c01b0d0e1a1435e80f5059a19340098ad1098d00b60168ae4827f352c1fe8cae820332f42cd8cd4805b021413b802c8027006c0098d0919fa097c68240ff855628b2016c40f010a00bc00d865f0cb61af42ea8949005e008c20780850cb6197c2ea801b0d0e1a1456886af00590226342868700361af4151827d15a200b64ee802d1cc2380c12f8e42810b00bc044402382020fc40428ce9005e) (q (ReplayFast.packedGroup 6 0x8a40f5822a80cf0bcc1cc40198c1e00640348e27059e2cc424e86a7092a12a415380a101c1006630781a1024e019c0048c2b0a6e183c3628d5301a100260978431059e183c00c88bd01ee03bc95f8009093a0712077c00712e611dc418888880332f240938ca5043a00644708ec911c2389c1678b31046611f407a81d9064100665e4812f0862049c652821d00320a9411d8027011a17ac58e8e27059e07940e98271045a07f497b8b31022a212430c91d108460d9438a833701fe06c44b9858705ca181c3f1877f1b520e7c20180ee843b2f242188027025e049c167860f11d209fc1168b31084a11648e8884908821e3a093c1b11662049c24988511791068603f80d0824f17ac58e858709462cc424c8619043a04bc0938027148208fc0d08204843b183c2538b310c4e389c24980e1059e1264050c0a1038908562ab8a0d1481068e0d885eb163a09740f488a90de61db41978587006a00cc010824d141a254c2ab808d04ce085410e81a30449099e30783a70cf636a2126c6f30e7e2904126802703621bcc39f881b097a299c1d6823084bb357412e416382c6009a12ec12f04ba2c2c131c12f05ba221c158820084bb081412e85eb115207c458a81b1004e29042da425d825e2c2a12cc61301cd02ce56880b281572b4405540b795a202da052cad10149095e56889da81732b4405c407d95a201f2129cad10e3d093656882b484972b441da424795a21202122cad10875090e56883aa84832b44241423f95a21ffa11ecad1174908e6568879a84632b4458f422b95a2291a114cad1157908965688b8a84432b4460b421d95a2300a10acad113ad08465688a0884172b44551420995a22a72103cad1152908165688c1884032b445c341f195a231c20f6cad1188d076e5688b0483ab2b445b441cb95a2282a0e3cad1143106f6568899883672b444d741b195a2325a0d7cad1091a4d9464241a78bca02320d2cad105be18f464241a38a0e379a0cecad100d6221c163870b188e06748448c84833b2b4416a8c47033a1e6c2c6806b08a2221a0cec06b023a221a0ccc57b004d0656261802682bf334c013412f80fe22f2069c54f004d02769408026810b0e94046407f858e0de438d86ca80d317ac163837900d201fc56485250366337c310407f80d2021406680df02be009c69f832500fe32146ae808d18322b641d385af192d02164368069058e0de46ae87c1010a043c2188973016a1b2c01381b30f1d02166ae84ae80d334fc1638379064a3574042807f079e1f040348433021e034c13d809d095e0c942998b24820f0554070408589460b1c042842d01a60de41a6823305521c6c0e74085810a106c2c040859a7e089c11684a3058e0de408383251aba095c0d980b107e20d340e7841108562b446428c910f360214044826d0676065480a4085810a289c0979100832714040464187836e045c0c3417f823239e4282870682fb00c4414417ba5361ae473587750ece25420bad00d004d049e307812682d70f943a740ef82d603bc29f841281df03bc7c6416b9f020fd47c440d381a606420a9c1eb096900060008304828300042af413f8002201209ec0010b9d04e6000902a826f00042dd41358002132a093c0011a01048e000873a82230004445410f80023e2a080c001136d03fe00089aa81fb00044f540f78002344a076c001051d039e0008ea481cb00040ed40e380022342069c0010e69034600086be818b000433c4099911e0262060c699063902de1268599075902ce56f899911fa2a72055caf905c22e1a04cc497171a0ef427284b709ce13f404c8a4115a2251c64282e90c7502a600088ae814b0c9c068914081330ef46694085a0de415c83b905304f24202040c47901f901fe286808c80f30004550835e80df2094255405d8d5a1994522404b89721a04237885c807b17a4046402f8a420232016c1eb0a99006e1d384a30119004e1d4808c801f0004417400380d62ba2000c00f00060004208897b00361af4323802d0d0a1a2415f88630156089c73b8e470c6e39ca007c00100061a1c34286890026003c01780510fbe25ec1138ad101563242017c0130002000c343865f0cb61a1401e802f020900f60098003011a00b4000865f0cb63a7c1f98eaf0ee600be11385d68027023401680131cd20fe47394013811a00b40098e6707fe39ca016c00100361af4323800100061a1c32f865b0d0a00b40178ec51cde354411385d704d900be20d8002805b1a1434485330002000c343865f0cb61a1476281050bae089c737400f8002003a011c03d02910006001802d045a0004001841b005e012c011813d1bb1012e762802395a200b4001804b0046089c02e4023809600b4001865f0cb6112401786870d0a008c136404b80021044001402f80022b440168003005e089c025841100bb3864762865f0cb61a1475485db01cd012e001841b000100f60548700805f1a1456886870d1200bc6a4803d1a66166c0b5403d8d7a1892017c0b100050006568802d0006006c34286890d1608b476487c112d2089c43986bd00360a0c34386850c4a34cc69e8d490002166c1328a6e805b1a14344802d0a62332c737402d8006197c32d8685005a106c2088e731cde39a4017817d0bb616f437d8c90805f000c0168e73082e399c20d8e6f0d0e1a14344868b0442) (ReplayFast.packedGroup 6 0x2960fa829c80af09fc02b400d8086023c1e383c117d602244e587a90776015c008800d095e11ec23c847d12ca17645f288e701a6085c357803704ee02c4052833d0322082454040a5811211e423e85d90d5e239c02b87a90782031c55480e70b4e05e428e80a481371adc0908395000d023e0448057163a023c112840912ca150a047c04311e1015e02b8043011e12ac1e48455048e2c7411e808918c2259401782210ab207cc58e408f88120f0c0448965073e010c123805704522c740d88099040a19fc9c740578162037402b92d10ac1015e20a85348087054c021801d00a2015c06e8495025214d42b040578086014402b808f14f2026c07b82cb0819026e044804318c203f404d805100ae00740478a7902a604ac059822302f102ce35780a581b21c2a04dc06b00860f344548b1d0792023c0a98423095a26cc04d806b073e06fc0ca80d3083e1bac078872b08960282021c0b3011e29e40a9806b01120e7c6308965014a12a40538b1d11522bec40984d70362010c07b81b503f6034c0b78219121d010e0d88173061e010c0fd40a5811231844b280b3011e29e40a9806b073e108c1f689b3014a0d9405b8b1d11522bec40984d705ea05b406985cb0362010e2c3806b036a010c0e640b7811e0a12052c0b302a6108c4d9808918c225940478a7900d602dc58e858d042a029416a80c3052204d42b040a5811e029205bc06b073e165c57d881307a6135c06981b10cfe1bac0da87230012068a059c08f00d602241cf83c708aa123c24e8b1d115206c42c38c6112ca10f406981cd10361bcc40a873f016607a425e80b7110d02ce4a380b303421f2a07ec5d90c8621a2047c08f00aa0642047c01100d6022412b8219042e045407e86650cd606c408787a904aa023c16a812703164e6c1bc4127904a053c1eb833c811f023c52b88a9163a161c09382490e1503f60448257042e054c035801118c2098c03f83910ba901fe3208121269203f42e9807f1499098e52b83d3093e127429a425798c202242ec847d0c4e19049c180d08453048411041bf836206d62c381cd0dd64e2c050415381120f0c2048965042503c633f86eb0a9a1cac11481c7036a06f2077c1c7048203ba044c0f104c6054c1238b1d011209e404c81bf07861054008849f04da00c409482570676406a131c06b01e215740a981f1110e098c00c870b04fa09e41e38a57040a072c199817084fb01ac44380190e160e7c04c83c1040a2c740f585c30faa1f5c3988751036a0a0c0e5426380d603c4443855d00220e7c585828d14ae09e458e841507861614131827d0e15098e24f806b04c50a360788b0b00d6054c44386830aba0e7c3cb8285163a05c44fe8def0e1603dc10042898e420802142c1cb00d6221c341839f078e17ac1028e890e150a0e41281a105f109f60f581cc84c70bc41314221887a034a078c0f1270e084a078c0f1000a08840a9806b0162091413e8ae9024a08ec5d48c6506d21fe44fd882516f509f60d38bad15de319c3fc87291702209450140f181e2054c1238b7502a6091c0788415190634e45db867f1c1631ba123c3c1162508860788221169d09161928374844300145a18b49270e069c20a84e281e303c411085e116910886078822107822d0a110c0f10c6a054c01e84ab078e2cf2078c63502a603c425583c7044a00f463c40f182a615ac1cf8099082a0f0c1e080f10cfe17846088c8b04fa1f42078cd3900062ea463c80990c6a22b451681bf1a720d8c63280110442216c37e89fb01e2127a110c69705be018c10681c10631054e2b5839f0442105c20a83c10506128c31f855d163a01ac12282df02a621bc1368327024a0bec86790cb0e8e13a4162415380d62c7412282df011215741368153048e01a416381b10422245c3a38b030ea6079468f80c0850708841e084a316922d0c2f08b4e844318fc2ae8279044209fe1938178844300f405383c7044201ac1288683073e06c4090938f17d606540fd80d30afe11ec2a584af0116059495e427d884e09ee0ca84e284f315740d38b1c82f302c450e89b90e1a00440588a1d04ee2c741128179093a05f40954179816228746b4817902fa2fac0944277814e0f1c4e0417988c205e40c4821084eb14cc39b92ac84e311ec4da426f8ab207c2135c19501a50236203808c84cf0f74046426187ee023212fc3fd011909761d0808c849b0fd4046423f8806023211dc50f011908be1ef808c844b17bc046421d8a7215c2105c5390885082629c92ee840f14e495b40278aa2009a0fec553004d07ee2aa802682d305a4013416582ca009a0d2c6b5004d02b600280ac826b029c09a418380d229320b7c083030500ae306802a826b0014329412380d2048a082c39b026903fe9b9855c80a703fc0298feb04be3fc2029c05309b1040e0358886809f08e431481052421007e058801f045e4ab401cc66909c9007e058800501f207ec20d8527007201d4764804f08fe334c00f801d0042139433486770d5a040c30689188207159c04684ad08460fb40638abb02de0cfc12a81a502061e4442b914683f702c496a41dba36e447429f91ba83a70e9c04641c586d602320d2c99106a6158c03941a185c20b7c0ed412f834a076a093c2070412071c37b820a81ff45ac7f2826122dd03be0e393a10a2d038634c81fa8143)))) (q (q (ReplayFast.packedGroup 6 0xa60348010802b49140d8401180d6023a004c0a1002a0024385804f0052005416a80a10012001c0d8855d00d6298c3058927182a339c536834315a6055c75f80a30eb6124c4d98a57107a09ac137801100f9013e003806b163a013c034888703d639ac097404f80d6001c0474029802a126405080ad04f22c746778009036201ac44381a118a61c2a00ac015000e07c200ac06b000e00a400a804f09fa221c341808b0f32202403481ca809f18a411c84ab0142013c05c83b31d81013e13d80a08053028404c8535005100560358887047218a400381b10aba0284027855704de09ac00a80190b120284137855704d6107c30287e3013a35a4341868f03421e3417684f121e1013e03588870d06001c0f8850b256500a62ae80a1013200a444d83eb045e013a047c88703e2072c394817080fb06c47f6808f2001004603e8011097a437a05cc1b1041609bc32c9217084e081205bc0db254502d644381d70e15009608f80248143040c050817081670b74100838f02050296341817a811b07ac3854067845e00f4046402783f61b04013401980d6221c033868310360b6400c81ca81431e0c0f6409b85ee08c40508984812719fc66d881a802300440d9408b81161572048c0850d45023e21380b8811706c411c85148037019c00d80168113022c2c0401b80d6221c58e808903d601fc102808f11e2006c2a6408f963a02240f5807f028e1534112839f154e090a045cb2504390226033870a80ff019c0d7407782ca0cfa034c01700cf06c40c58165097a052c12c8b1d0cfe1b746ae820480af07c40d88205084e0544081404382ca07f201ad07b20fe14fc81b402583261d9200ec1f9004d006648b81708023145c0488230800f01ac00888870022001c9d0817080230c0c96e8325000e0036833800d20c215dc831825f1dde03e438c400d849a1dcc8314007800e01ac0068794800f06440c580110d8e02d400340118322006403480d108c62b4c026818b001a35a400881ab143a16041a68373064a14cc0aa81ce802301a40c8804d031635a400c8581001a0ddc1bc8325044614cc00c84910b02103c1608011001a18bc67a855d00ee04ec098819d213d00660c581ad003211ec0454019831602d46b4806903220d1c00c804d0afe158200cc01900d601a4006824b0316052c8ca81af163a221c0f5811d1c02075200cc57f1a7100460c58069032222140cb801d0022038c974800680230644034849d009a2b4c24a84a903160d341bc81ab020d00363fa800d014e006458e8043032201440c584fd02221ea4272866f1492038c0d58378801b00d403587f500ce00946b4847f03f24b4404e84e5019203745f5839f001a015c0808ccf14fa094c58e8011110d00963fa803500d601fc01284e50cee19a4337813d0ce61fd40c88069134a3b242318ad301ea12bc23e819b0baa16b413c407f8fea02c4006819a80f33e6425d8f2680cf15fc028c4e70b0202c464a8560806b1fd455381830069010e3fa803580d6009644381170395004608b83230365002e044800d0d361c740058005048d002e00680250086023c044869b01620044630800b01be033406e847d25824b44336864b0406084c0be92dd02c2118424787891aba0b6c01a400b804a010c04780890022002c325821314fa05f201ad2d104261c74033835b114a01e402988570b2a00d451c8a23145e1fe45324035844a18dc2a3914a801700340128043011e022434d80b10e3a00442ea85db0556002c03592dd006a4ab403f86350d56190c10f8545006e048412d843d07a635742e980d3088e1184028842902b6024a029c70f04be014a049c35d01b2215c0ed809b014a024c7bd825f23c9024e0bb84d1023614fc8d18ff9050e024a052d11322323f4c14389b08137404c83584f520d100d6052849f0a5212cc04d8035018902961d98b16806b00dc24f810d0a5205f42308188801700d407281d903a238c400580bc811f0224006869b00220454630851e804b054c00680890d361c74012847b011e137c090843c811f00342df8088804b3184012405782421e3a012c057001a022434d86ad001a022434d871d004a015202bc0570162027411b808f014a097c8a9853f221d029678c853f1e69023e79c825f22ad015e220800d01121a6c38e8025161101564c882250c11009600680890d361c749c38121004a07ec12780d2804b02246308011004a015465d805115f50156044800d0d36110438e8054804b0034044869b0e3a196405881210f1e009402aca450845009600680890d361c7432c80b102421e3c630806b00860044012813f00a3117c91d8890804b0034044869b0e3a196494880b102421e3c630806b09fa4e1c53c804300224b4410180c50bb60adc179820d076e0092021c00d0786022434d871d079212ac9c3842313660484069929109fa3184035805500a2007407e820d004a2a444128206804b32ec02b899b004a010a02bced904be133a021c9a7134224c44d6402585be03043aa87590e921ce448b8b1b13e500360448043001a0f0c1e483cd00aa2fac58e8c6100d608941288025041a19f416f81910182084445f8754804b00440128868801b01ac04783c7008602244e587a90782202c5f5800d01f603e4052805703220d9407392d10b4e095406c80ee80af0f0402b80fb06f1) (q (ReplayFast.packedGroup 6 0x1c03940e38daa0022070c00706a5037e003834881b3001c14040d7800e264206ac00710cd03460038792819b1c7400440c7800e3072061c12d001102fe4bc8008817b0e8c00440bba70e002205cc007142902d699a800881671b0c00440ad8a560022055d291001102a63548008814f1a6c00440a58a520022051c007139102860038b94813b001c4c6409b800e0d7204cc00705b502569568008811b001c587408b800e2ea203ec0071759019e0038ba280cb149c004405f8b7e0022027c165068100766b48c49003900ee003835d018e167200cc0dd019a037c23d804e802f001c0048ba3002e0014632867f00be069c63385bf00d613f46358b3b15be161c16f803b024a0da44f9882516ee1acc0708a69097a006201dcc2d002600ea02fc009002e0014632806503a630141cf805f16761dec0928d8f1489019602f806b15be005c11d8b3b0012001c0028c6517460c8c0928a6906d2183c4f989a526920d241ae87f11af1017e0048017000a3194616801300d6019201dcc2d15be01bc0c989a8802f01ac0038c6f002e31941128ba315be00ec534859f0fde489201dc03b1aba12aa00bc00718de00ec02f8ba315be1a0c37586b90e4e1b643a88017073e08ec0338c671396002c9128a68802f24f47bf9363030a07dc00b405f80762b7c6378c2d00be01941cf93c71aba18445348e8b18ce00f40038c6f17461a0c0f0861b18d501966168adf0d06206c94a8193210d017e6168adf18ca004c291403b95be27cc01d8025007100ee00389f300762e8a022c57713e900ee0038051183a08ec08b803b008a1d3c38283150285011648b8b3a807708ec08b857d00ca06ec0c087c50f8e1f0c145819f0e261d24381932f122e044c17f82fb05c61b4402f814901d200ec1aa82650caa195c3b5876927aa1c9405d92f90dda02fc0f7825d04ce0e240ac8421008901460468093036e2bdc0458aef00a200f4117807c80a3024c004836d15d219fc294809900a22b7a045c009012602541b683a315d2022c56f40998a1636fa04ac009011a025434d871d0955025604a832d00110256003823b15be12249b987c51bfa2ba2049c007154902360048007154a011c56f800515d2022e285809c80fb156c8ac401180220022023c63f001100e6596806b159a0b7c3ca874a800f00241928009008e34e427e87ed007201f44f080090072001c61680470d0634e427e934080ff004c4d4407d83160dec1638d6900fa1d8450e407d80120ddc1bd829f01160c0c054939b0315011e035807d008e2afa03ec07d001202340358af301160c0c50d84350dea2a5c4cd8767002e062c19a8a9e80fb002403e806b15e6022c1818adf1a7213f44988ae9034a203a03ec06b00722b340048d3909fa2eaa02ec0950ad1011e00480391a7201fc02e83e700d601f46ae8a1b00d61f9c574806b15e6011c004806b25ba2bba02ec05d0011023e0dc817f152d01f6045808d00fa01ac4cd800900d60c0c56f81b9023240fa046c06b00722b32045c009007234e403fc0070a5d01f6192800880df077456f403980120c9401c40579c52002201cc009007234e4058800b0a521fd402b84b325a21eea034c0310a3208d202bc00925ba0912027c64504d500e600480390d590136054806e80470474011402d8a16141461640298a1615648b04027a4be002200ac00906da00142554011a5a6138a004c0a1002200242f38132801301ac0048b0b0022009c0538015110e1c2c0e586830051009e00a8027005a221c0f881cb0d0600bc6df402d814200445a585a512ad009e4438683002a1c2c0f881cb01aa23c200ac015032235a40278009009a178a00ac015009e02840ca8027004233dc0c64015809e0054034804f0e1623c40168205102a366c3d88347097a02840d88a670dba155c137814b1592202c4a14015897a0044053826f110e1a0c00a8204809f00b403f8057009e03ba02bc011015a0282027c02d00ae013c128868300fe00a4108404f809e028404c808b0021015e02b807c811700f407f407d87b2094202bc77900fe1bac34180d70379013e36c9224805b1c2c1008887014a05c2008c05701420044027802d03e201ac443820507b21cac553839f156206c202bc0a1002200b40f8852504f500b60468b1d1bfa1f142858ca0803706940874019834a22f2008c01900120b740358887005a006c046804f163a08140e9854d05620042016c201003301ac4438b1d00ae0064027809b03a600b202bc0190e15006e03e8019003601ac02b81c70482022a02bc0570119022e0278b1d0dca08ac11281d3012501f60358887011601f2027c0a10132013c0f8802f011e00240e58b0b163a027633f8dbe809f013c0358887011e006403e404f80d600240478b0b03961274027408f8206006c17b8b1d0156357431e870a811b0024585408b801202ca02bc06b03962c7433f8028809f2c7405a88f0805306dc35c876f0e2e438c0c3825080231c2c58e81eb020500260038011001209bc035888703e200bc81140118142026402b8009805201ac0508195009e00240d88887034213941cf83c1163a023445c40098142013c0ca84e507660e7c008806b110e09ec20c834d013200242e08b1d0052068422e81b1004e058c01b88b903ca0b1c14e407d8512072a034c683110d013e050819525f9) (ReplayFast.packedGroup 6 0x7600080070f2a002408e8b2d014222cc5b582df1c8a0d1c62280c1041a002c00c833d01ce06443e0827308c62b4c06c8232803300043f886b70cd619d405f87c10336089401e8c37187a203c45880fe802f01dc02781650cee063c97f81fa80170004037802d03820d640ba4009800e002400080150f2a2a5c049800b15bd002654b80010012001c3ca80550fe22bdc092801715de05d40c5815d011202b4471822f007a43ba00bc00115ee0024003879500aa1fc407380bd03221f040cd822501ea034c2318003095e11f405a400d80021a4a004c001152e001c0048adf002a00343ca4015800200b2006c093001707043fc835902ea2a7a004c009000e02b4006800b0db61582006c0010f29002e0048071001a015c05f86670cd61294056858103162c940588785035a05bc2088083043a0e7401d8163006e078c15380630015002657b8001152e001c56687950972005400e8008802b000456686810126366c50d8d5d03162bcc55f814b010a17fa004c0010f2a049411d81a502ea026c86e80650136022c84890e121b204ec1268f090162435a003c00700d60022008c0011599003e000805c801702f4577400980021e84566400780024e84596850526b5000600080090166029c066800709ca016c03688ba8003003c0678009014e001c00086b700160044418912109ca03b415b8167018a00ac6d24011801202cc00780a7019a108a007c009014e03340598015000e1394058800f15f604a4010400f800e139400480b101660204005848f0c1a128491d8eab0041002e00480a7019a005400880b3000e000435b83290956187c223800f106244842728081028202640e180b1001601ec9df80ed006209540258073209a44ec8928fe32262012404b81c8802300240598001014e03340264009808e002400387a2801300640088017001212cc1388001009a001c00a84e501c6002c063801e8033001c6b4802109c9005e008855b003235a40108016803300443b980090cb2005c00c82370016007e8b2915f0a7e444200cc0090cb2000441280050022038406b801f045e069c90640178002209400280110012005c0e280e1034e035a008c0a500210026004826b000e048427240098032000400481690add0026000800703f602dc1078b9306c1001e33480ab014a01ac06681950176000432c8009005e020400a8017038a035c00381a701ee007c070807309b6014c01481eb0ca20142017c669019a02ac052804d0001002633480ab014a00bc00684db0002033425980f7001100be33480ab014a3b240c885fd0cee02e40004029a2e63d1413091768043002c0cd4015971a005200bc659003e483490082611f31000600b857300020294010865904f500860108001014a005c2ac827a80430004052827b0002029443780170a1600a487d81c1024a0232000c00101f201d4010881d0162057c7648045002e156401781c103720644051402fa2ae4594126914e8003011400b80010016066c00e8d69046e00d403c813b0ab24592000c02f008a019400b85730002156429d8043011701ac04a4043808a005c2b9802f00ca00042ac877b015e066c12f824d1f09000603581a5003209ac00080c30085011600b85730cb2065404584e4805f02ac05380450cd2138400b85730136022c005809d01de00bc905409d821647ba00bc017008e037a00bc09b002e029443780a5015619a427084090016077a00bc047002d025623c8136811711ec4d988db087901f604281930a2501a6009858503260fba033c6830fb90036113800c80cb02a4006405b8446003202bc22d0019014e10f800c806719c401980e88097014c0d44033820a2222013c0ad014a30b2006c04b000a015c0198c79004e016c006812b18920294056805700d600cc032889703321354070903e80cb00cc013805b001a04ac96880dd01924b9462480ad00ae13f48e3914101aa0384149809e80670034095803100ae4b4406d821b01ba00cc0a686330e79016e0258057000a0034035847f25a204ac03480db059620fa025c00d02560424019803125a2037406d92e51ad2012c04a80a7043618c40a6833f0e7a035415c404b801a009c20d847e808704e4255400d801a009c20d8a1c801b015c021804b03fe001400680650c3e016a032c79d0097010c02b806500ce2db42d8823500961d0a033c065008600340028611095501960218027012a199c2d684191439016e04c883e8097086c06587188087010c03e804b001a005c0e080671686069c8a1404380fa012c006802700d602940458adf15d22a5c56687f9024a01940478a9f21a6155c2ac899b0bc2010c02d8af68117009c052808b263e2cb2045c027014a003402581250f0630b40e0908e80fb015c013806b00fa029461e8b490f062bba03ec04b00ae00345a480170382019e092908e8097023402b800d00d604946b8802700fa019c049808b05be1614134804b014202940ca822f013a432a04cc0fb0131019625c8fcd0af10036078806b004e019407e80ad0f2a003207ec0fd143903fe96f85ad15a6064207ec027015a1f02078c02700ca02b413a40d3903a11e40108297032102762a0886501a501564b1809280a3014404e401f8ab2005a003c00700a9002600f800881df001c1774005800a0022074c0070ba50396264800880e7))) (q (ReplayFast.packedGroup 4 0x148c00140058006001416f800d001e069c03480010b0a0b7c00385b30d0601640058a550036048c1348c2c802304740c982df00fd003e0008007001e128c016400f800a000c0088001000e0034001800505be0284005800f1c8a1d5c3bb92a9094630b2007c00102220342006c001000a005c001800d001e30dc008c11d0d2e0b7c25c812518121c043aa87ab028a050c72280c109f213ec07583e100c229dc4c3803f008205ac5ad400f8002141461b400d8476000400b8c370006001434b82df097204941178c0903cd00160008b2d263e000e00080030126001456f83cb002232844fb87c4801313743cf8592800b00040038005000608ec00680390032003c00e8009010d00760008add0071006624e8006801b001c24e8001000608ec0038005001a04443a28009157100360008007013601540028003001e0f3c00691450fe21d8418490d6801b001c24e860f092a0034091810f01ce029c0728032801b00040498039152e266c0db817e8007005c0008093000e006456f81c100062b3454b800d011e1fe41ac899b153e006c04f40198946001a00bc005000d002e0008038801312e40c98090800f01ac00480670002001c004811d165a0b7c3ca8c45014222cc72280c116d60d1c106800b0ae6039c00b8019067e057400e80270111) (q (ReplayFast.packedGroup 3 0x9c0e0806b00024a9a005c06b001d0016002805f00d6000c00c8783169100160358004801301ac00b800300220024079805e8013004405380090006001c05584fd001a004c088801b075e002a008c011000a0062008c003000a31e40088b4880030004262401b8002034200cc0011879004e0008b2c801b000461b400b80022daa004c0090016004c0064009800200240018039003a274c327807c8013000400e801b003227a400780030072064c75880d70046413411f8008803b000401c80250005006e0038001003600e40098001000a00e400184d51315006e24e80010a5e017a007c003000202843c1808c801b) (ReplayFast.packedGroup 0 0xe000400a84a30011000603580030fda005c00480050016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36272 : (runProg 6 (evenMask 217) (s36272,get4 s36272 0) p36272).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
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
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h61 h63 h64 h74 h76 h80 h84 h91 h94 h104 h107 h110 h116 h117 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s36272 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3854,Z7024,(R u1 Z4 1)⟩,⟨(R u84 Z904 84),Z5049,(R Z7815 u116 116),(R u84 Z904 84)⟩,⟨Z1833,(R (R Z5731 u63 63) u127 127),Z1833,Z1833⟩,⟨Z2735,(R Z6396 u116 116),Z2735,Z2735⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4292,(R (R Z7172 u74 74) u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1127 u94 94),(R (R Z5311 u63 63) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2018 71),Z5860,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6580,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4510 u63 63) u127 127),(R Z7292 u116 116),(R u1 Z392 1)⟩,⟨Z1316,(R Z5426 u91 91),Z1316,Z1316⟩,⟨(R u43 Z2244 43),Z6050,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3433,Z6751,Z3433,Z3433⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4931,(R Z7588 u28 28),(R (R Z675 u30 30) u46 46)⟩,⟨(R u1 Z1666 1),(R (R Z5580 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),Z6208,(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,⟨Z3621,Z6857,Z3621,Z3621⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3879,(R (R Z7053 u74 74) u80 80),(R u65 Z23 65)⟩,⟨(R u84 Z999 84),(R (R Z5218 u91 91) u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1873,(R (R Z5767 u63 63) u127 127),Z1873,Z1873⟩,⟨Z2837,Z6446,Z2837,Z2837⟩⟩,⟨⟨Z289,(R Z4323 u91 91),Z7203,Z289⟩,⟨(R u71 Z1165 71),Z5340,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u104 Z2072 104),Z5906,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R Z3092 u64 64),(R Z6624 u116 116),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z465,(R (R Z4588 u63 63) u127 127),Z7367,Z465⟩,⟨Z1433,(R (R (R Z5463 u63 63) u91 91) u127 127),Z1433,Z1433⟩,⟨(R u12 Z2260 12),(R Z6094 u116 116),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3488,Z6772,Z3488,Z3488⟩⟩,⟨⟨(R u7 Z720 7),(R Z4955 u91 91),Z7653,(R u7 Z720 7)⟩,⟨Z1715,Z5636,Z1715,Z1715⟩,⟨(R Z2585 u54 54),Z6262,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3710,(R (R Z6886 u74 74) u80 80),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4108 u117 117),(R (R Z7073 u74 74) u80 80),(R u1 Z39 1)⟩,⟨Z1032,Z5256,Z1032,Z1032⟩,⟨(R Z1921 u117 117),(R (R (R Z5785 u63 63) u117 117) u127 127),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u104 Z2907 104),(R Z6488 u116 116),(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4368 u63 63) u91 91) u127 127),Z7241,(R u7 Z316 7)⟩,⟨(R u84 Z1213 84),Z5374,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u57 Z2102 57),Z5978,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3317,Z6672,Z3317,Z3317⟩⟩,⟨⟨(R u12 Z564 12),(R Z4678 u117 117),(R (R Z7450 u28 28) u80 80),(R u12 Z564 12)⟩,⟨(R Z1497 u94 94),(R Z5497 u91 91),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2313,(R (R Z6130 u28 28) u74 74),Z2313,Z2313⟩,⟨Z3547,Z6795,Z3547,Z3547⟩⟩,⟨⟨(R u12 Z777 12),Z4985,Z7729,(R u12 Z777 12)⟩,⟨Z1752,Z5661,Z1752,Z1752⟩,⟨Z2629,(R Z6314 u80 80),Z2629,Z2629⟩,⟨Z3756,Z6903,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4246,(R (R Z7129 u28 28) u74 74),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1079,Z5293,Z1079,Z1079⟩,⟨(R u104 Z1963 104),(R Z5839 u117 117),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z2952 121),Z6530,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4444,(R Z7263 u116 116),(R u71 Z333 71)⟩,⟨(R u57 Z1242 57),Z5403,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2183 u110 110),Z6014,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3351,Z6720,Z3351,Z3351⟩⟩,⟨⟨Z631,(R (R (R Z4718 u63 63) u117 117) u127 127),(R Z7483 u80 80),Z631⟩,⟨(R Z1603 u127 127),Z5540,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2425 u63 63),(R Z6174 u80 80),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3593,Z6832,Z3593,Z3593⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5020 u63 63) u127 127),(R Z7774 u116 116),(R u65 Z856 65)⟩,⟨(R u43 Z1782 43),(R (R Z5697 u63 63) u127 127),(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨Z2667,Z6354,Z2667,Z2667⟩,⟨Z3801,(R Z6943 u80 80),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3861,(R Z7039 u74 74),(R u1 Z10 1)⟩,⟨Z910,Z5054,Z7822,Z910⟩,⟨(R u104 Z1845 104),(R Z5739 u117 117),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6408,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z247,Z4304,Z7185,Z247⟩,⟨(R u7 Z1135 7),(R Z5317 u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2023 71),(R Z5864 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6592,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4544,(R Z7296 u80 80),(R u65 Z427 65)⟩,⟨(R (R Z1340 u74 74) u94 94),(R Z5431 u91 91),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨(R u43 Z2248 43),Z6058,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3441,Z6755,Z3441,Z3441⟩⟩,⟨⟨(R (R (R Z700 u74 74) u80 80) u110 110),Z4935,Z7602,(R (R (R Z700 u74 74) u80 80) u110 110)⟩,⟨Z1680,(R (R Z5597 u63 63) u127 127),Z1680,Z1680⟩,⟨(R u57 Z2518 57),Z6220,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3645,Z6863,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4058,(R Z7057 u74 74),(R u65 Z27 65)⟩,⟨(R u84 Z1007 84),Z5222,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1883,Z5771,Z1883,Z1883⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6456 u28 28),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z293,(R Z4338 u91 91),(R Z7217 u28 28),Z293⟩,⟨(R u71 Z1172 71),Z5353,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u104 Z2076 104),Z5942,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3107,Z6638,Z3107,Z3107⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4635 u117 117),(R Z7419 u80 80),(R (R Z541 u76 76) u107 107)⟩,⟨Z1447,(R Z5470 u91 91),Z1447,Z1447⟩,⟨Z2282,(R Z6102 u74 74),Z2282,Z2282⟩,⟨Z3500,(R Z6780 u80 80),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z742 71),(R Z4960 u91 91),(R Z7658 u116 116),(R u71 Z742 71)⟩,⟨Z1726,(R (R Z5642 u63 63) u127 127),Z1726,Z1726⟩,⟨(R Z2607 u116 116),Z6284,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3716,(R Z6890 u74 74),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4120 u63 63) u127 127),(R (R Z7078 u74 74) u80 80),(R u1 Z43 1)⟩,⟨Z1047,(R (R Z5267 u63 63) u127 127),Z1047,Z1047⟩,⟨Z1931,Z5821,Z1931,Z1931⟩,⟨(R u57 Z2935 57),(R Z6496 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4390,(R Z7249 u28 28),(R u71 Z320 71)⟩,⟨(R u84 Z1220 84),(R Z5378 u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2126 121),Z5986,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3321,Z6700,Z3321,Z3321⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R (R Z4690 u63 63) u127 127),(R (R Z7459 u80 80) u116 116),(R (R u12 Z572 12) u28 28)⟩,⟨Z1554,(R (R (R Z5502 u63 63) u91 91) u127 127),Z1554,Z1554⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6138 u74 74),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3564,(R Z6808 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4990 u63 63) u127 127),(R Z7740 u28 28),(R u1 Z817 1)⟩,⟨Z1756,(R Z5668 u117 117),Z1756,Z1756⟩,⟨Z2651,(R Z6322 u80 80),Z2651,Z2651⟩,⟨Z3762,Z6911,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4254 u91 91),(R Z7138 u74 74),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5297 u63 63) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1977,(R Z5848 u117 117),Z1977,Z1977⟩,⟨(R u121 Z2956 121),(R Z6542 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4462,Z7272,(R u7 Z337 7)⟩,⟨(R u57 Z1251 57),(R (R Z5407 u63 63) u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u43 Z2191 43),(R Z6022 u116 116),(R u43 Z2191 43),(R u43 Z2191 43)⟩,⟨Z3359,(R Z6732 u74 74),Z3359,Z3359⟩⟩,⟨⟨Z641,(R (R Z4728 u63 63) u127 127),Z7503,Z641⟩,⟨Z1614,Z5549,Z1614,Z1614⟩,⟨(R Z2449 u107 107),Z6184,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3608,(R Z6839 u28 28),Z3608,Z3608⟩⟩,⟨⟨Z881,Z5036,Z7781,Z881⟩,⟨Z1814,(R Z5702 u117 117),Z1814,Z1814⟩,⟨Z2672,(R Z6362 u28 28),Z2672,Z2672⟩,⟨Z3824,Z6973,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3866,(R (R Z7043 u28 28) u74 74),(R u1 Z15 1)⟩,⟨(R Z940 u20 20),Z5198,(R Z7832 u116 116),(R Z940 u20 20)⟩,⟨(R u104 Z1851 104),(R (R Z5746 u63 63) u127 127),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u126 Z2815 126),Z6420,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z267,(R (R Z4309 u63 63) u127 127),(R Z7193 u80 80),Z267⟩,⟨(R u7 Z1143 7),(R (R Z5323 u91 91) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u104 Z2061 104),(R (R Z5868 u63 63) u127 127),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u57 (R u43 Z3021 43) 57),Z6602,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨(R Z436 u74 74),Z4559,(R (R Z7305 u80 80) u116 116),(R Z436 u74 74)⟩,⟨Z1358,(R Z5444 u91 91),Z1358,Z1358⟩,⟨(R u43 (R u12 Z2252 12) 43),Z6070,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨Z3447,Z6760,Z3447,Z3447⟩⟩,⟨⟨(R (R (R (R Z704 u74 74) u80 80) u94 94) u110 110),Z4945,(R Z7621 u116 116),(R (R (R (R Z704 u74 74) u80 80) u94 94) u110 110)⟩,⟨(R u65 Z1695 65),Z5614,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2542 121),Z6232,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3665,Z6868,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4068,(R Z7062 u74 74),(R u65 Z31 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5234 u63 63) u127 127),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1894,(R Z5775 u117 117),Z1894,Z1894⟩,⟨(R Z2876 u127 127),Z6464,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z297,(R Z4350 u91 91),(R Z7225 u116 116),Z297⟩,⟨Z1182,(R Z5359 u117 117),Z1182,Z1182⟩,⟨(R u104 Z2080 104),(R Z5960 u74 74),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R Z3121 u116 116),(R Z6648 u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z4647 u63 63) u127 127),(R (R Z7432 u80 80) u116 116),(R u12 Z548 12)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5486 u91 91),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2291 u76 76) u107 107),(R (R Z6112 u74 74) u80 80),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3517,(R Z6785 u80 80),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4965 u63 63) u91 91) u127 127),Z7672,(R u71 Z749 71)⟩,⟨Z1739,(R Z5648 u117 117),Z1739,Z1739⟩,⟨(R Z2612 u116 116),(R Z6296 u80 80),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3733,(R Z6894 u74 74),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4206,(R Z7084 u74 74),(R u65 Z65 65)⟩,⟨Z1060,(R Z5273 u117 117),Z1060,Z1060⟩,⟨(R (R Z1949 u46 46) u54 54),Z5829,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2941 57),Z6508,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4402,(R Z7254 u28 28),(R u71 Z325 71)⟩,⟨Z1224,Z5391,Z1224,Z1224⟩,⟨Z2145,Z5994,Z2145,Z2145⟩,⟨Z3325,(R Z6710 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z615,Z4698,(R (R Z7466 u80 80) u116 116),Z615⟩,⟨Z1574,(R (R (R Z5508 u63 63) u91 91) u127 127),Z1574,Z1574⟩,⟨(R Z2344 u110 110),(R Z6154 u74 74),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3570,Z6814,Z3570,Z3570⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5001 u63 63) u127 127),(R (R Z7757 u28 28) u116 116),(R u65 Z840 65)⟩,⟨Z1760,Z5685,Z1760,Z1760⟩,⟨Z2658,(R Z6334 u80 80),Z2658,Z2658⟩,⟨Z3778,(R Z6922 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4264,(R Z7152 u74 74),(R u84 Z183 84)⟩,⟨Z1108,(R (R Z5302 u63 63) u127 127),Z1108,Z1108⟩,⟨(R u7 Z1995 7),(R (R Z5852 u63 63) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2960 121),(R Z6560 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4466 u63 63) u127 127),Z7277,(R u71 Z361 71)⟩,⟨(R u121 Z1279 121),(R Z5413 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u43 Z2200 43),(R Z6030 u74 74),(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨Z3378,(R Z6739 u74 74),Z3378,Z3378⟩⟩,⟨⟨Z649,(R (R Z4732 u63 63) u127 127),(R Z7520 u116 116),Z649⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5565 u63 63) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6193 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3613,(R (R Z6846 u28 28) u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u84 Z891 84),Z5040,Z7793,(R u84 Z891 84)⟩,⟨Z1818,(R (R Z5706 u63 63) u127 127),Z1818,Z1818⟩,⟨Z2680,Z6370,Z2680,Z2680⟩,⟨Z3828,Z6985,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R Z7047 u74 74),(R u65 Z19 65)⟩,⟨(R u84 Z950 84),Z5206,(R Z7842 u116 116),(R u84 Z950 84)⟩,⟨Z1859,(R (R Z5752 u63 63) u127 127),Z1859,Z1859⟩,⟨Z2825,Z6434,Z2825,Z2825⟩⟩,⟨⟨Z271,(R Z4316 u91 91),(R Z7198 u80 80),Z271⟩,⟨(R u7 Z1149 7),Z5334,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 Z2068 104),(R (R Z5872 u63 63) u127 127),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u57 (R u43 Z3034 43) 57),Z6614,(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨(R u12 Z453 12),Z4580,Z7334,(R u12 Z453 12)⟩,⟨(R Z1363 u28 28),(R (R (R Z5453 u63 63) u91 91) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2256,Z6078,Z2256,Z2256⟩,⟨Z3469,(R Z6764 u80 80),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z713 7),Z4950,Z7636,(R u7 Z713 7)⟩,⟨(R u65 Z1703 65),(R (R Z5631 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2564,Z6248,Z2564,Z2564⟩,⟨Z3675,(R Z6881 u116 116),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z35,Z4084,(R (R Z7069 u74 74) u80 80),Z35⟩,⟨(R (R u84 Z1022 84) u116 116),Z5244,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1902,Z5780,Z1902,Z1902⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),Z6478,(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4360 u91 91),Z7232,(R u7 Z305 7)⟩,⟨(R Z1205 u20 20),Z5367,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z5970 u80 80),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z6660,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u12 Z555 12),(R (R Z4670 u63 63) u127 127),(R Z7441 u80 80),(R u12 Z555 12)⟩,⟨Z1485,(R Z5492 u91 91),Z1485,Z1485⟩,⟨Z2295,(R Z6120 u74 74),Z2295,Z2295⟩,⟨Z3531,(R Z6790 u80 80),Z3531,Z3531⟩⟩,⟨⟨(R u12 Z771 12),(R Z4975 u117 117),Z7701,(R u12 Z771 12)⟩,⟨Z1744,(R (R Z5652 u63 63) u127 127),Z1744,Z1744⟩,⟨Z2620,(R Z6306 u80 80),Z2620,Z2620⟩,⟨Z3739,(R (R Z6899 u74 74) u116 116),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4232,(R Z7107 u74 74),(R Z87 u74 74)⟩,⟨(R Z1074 u117 117),(R Z5288 u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u104 Z1954 104),(R Z5833 u117 117),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6522,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4420 u63 63) u127 127),Z7258,(R u71 Z329 71)⟩,⟨Z1228,Z5397,Z1228,Z1228⟩,⟨Z2160,Z6002,Z2160,Z2160⟩,⟨Z3335,Z6715,Z3335,Z3335⟩⟩,⟨⟨Z625,(R (R Z4707 u63 63) u127 127),(R (R Z7472 u80 80) u116 116),Z625⟩,⟨Z1582,(R Z5517 u117 117),Z1582,Z1582⟩,⟨(R u43 Z2402 43),(R (R Z6162 u74 74) u116 116),(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3578,Z6822,Z3578,Z3578⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5011 u63 63) u127 127),(R (R Z7766 u28 28) u116 116),(R u65 Z849 65)⟩,⟨Z1764,Z5693,Z1764,Z1764⟩,⟨(R Z2662 u116 116),(R (R Z6342 u80 80) u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3784,(R (R Z6936 u28 28) u80 80),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4276,(R Z7159 u74 74),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1121,(R Z5307 u117 117),Z1121,Z1121⟩,⟨(R u104 (R u71 Z2010 71) 104),(R (R Z5856 u63 63) u127 127),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u121 Z2964 121),(R Z6568 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4484,Z7282,(R u104 (R u71 Z367 71) 104)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5417 u63 63) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u43 Z2212 43),Z6040,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3386,(R Z6745 u74 74),Z3386,Z3386⟩⟩,⟨⟨Z653,Z4926,Z7551,Z653⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z5575,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6200,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3617,Z6852,Z3617,Z3617⟩⟩,⟨⟨Z899,Z5045,Z7799,Z899⟩,⟨Z1826,Z5712,Z1826,Z1826⟩,⟨(R Z2691 u20 20),Z6386,(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z3835,Z7003,Z3835,Z3835⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3858,Z7033,(R u1 Z5 1)⟩,⟨(R u84 Z905 84),(R (R Z5050 u63 63) u127 127),Z7819,(R u84 Z905 84)⟩,⟨Z1834,Z5736,Z1834,Z1834⟩,⟨Z2738,Z6398,Z2738,Z2738⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4294,(R Z7173 u80 80),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1128 u94 94),(R (R Z5312 u63 63) u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2019 71),(R (R Z5861 u63 63) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6586,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),Z4523,(R Z7293 u80 80),(R u1 Z398 1)⟩,⟨(R Z1336 u94 94),(R (R Z5427 u91 91) u117 117),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u43 Z2245 43),Z6052,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3434,Z6752,Z3434,Z3434⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4932,(R Z7593 u28 28),(R (R Z676 u30 30) u46 46)⟩,⟨(R u1 Z1672 1),(R (R (R Z5583 u63 63) u117 117) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2507,Z6210,Z2507,Z2507⟩,⟨Z3632,Z6859,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3881,(R Z7054 u74 74),(R u65 Z24 65)⟩,⟨(R u84 Z1001 84),(R Z5219 u91 91),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1874,Z5768,Z1874,Z1874⟩,⟨Z2848,Z6448,Z2848,Z2848⟩⟩,⟨⟨Z290,(R Z4326 u91 91),Z7204,Z290⟩,⟨(R u71 Z1167 71),Z5350,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u104 Z2073 104),Z5910,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6626,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z493,Z4626,Z7382,Z493⟩,⟨(R u84 Z1435 84),(R Z5465 u91 91),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u12 Z2261 12),(R Z6096 u116 116),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3489,Z6773,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z722 7),(R Z4956 u91 91),Z7654,(R u7 Z722 7)⟩,⟨Z1720,(R (R Z5637 u63 63) u127 127),Z1720,Z1720⟩,⟨(R Z2586 u54 54),Z6264,(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3712,(R Z6887 u74 74),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4114,(R (R Z7074 u74 74) u80 80),(R u1 Z40 1)⟩,⟨Z1038,(R (R Z5257 u63 63) u127 127),Z1038,Z1038⟩,⟨(R Z1922 u117 117),Z5786,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u104 Z2914 104),Z6490,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u7 Z317 7),Z4369,Z7242,(R u7 Z317 7)⟩,⟨(R u84 Z1215 84),Z5375,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u121 Z2115 121),Z5980,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3318,Z6690,Z3318,Z3318⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4684,(R (R (R Z7451 u28 28) u80 80) u116 116),(R (R u12 Z569 12) u28 28)⟩,⟨(R Z1498 u94 94),(R (R (R Z5498 u63 63) u91 91) u127 127),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z6132 u28 28) u74 74),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3548,Z6799,Z3548,Z3548⟩⟩,⟨⟨Z782,Z4986,(R Z7734 u28 28),Z782⟩,⟨Z1753,(R (R Z5662 u63 63) u127 127),Z1753,Z1753⟩,⟨Z2631,(R Z6316 u80 80),Z2631,Z2631⟩,⟨Z3758,Z6905,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4248,(R (R Z7130 u28 28) u74 74),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1082,(R Z5294 u117 117),Z1082,Z1082⟩,⟨(R u104 Z1966 104),Z5841,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u121 Z2953 121),Z6532,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z334,Z4452,Z7265,Z334⟩,⟨(R u57 Z1244 57),(R Z5404 u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2185 u74 74) u110 110),Z6016,(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨Z3352,Z6724,Z3352,Z3352⟩⟩,⟨⟨Z632,(R (R (R Z4720 u63 63) u117 117) u127 127),(R (R Z7484 u80 80) u116 116),Z632⟩,⟨(R (R Z1604 u91 91) u127 127),Z5545,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2429,(R Z6176 u80 80),Z2429,Z2429⟩,⟨Z3594,Z6833,Z3594,Z3594⟩⟩,⟨⟨Z859,(R Z5032 u117 117),Z7776,Z859⟩,⟨Z1788,Z5699,Z1788,Z1788⟩,⟨Z2668,Z6356,Z2668,Z2668⟩,⟨Z3805,(R (R Z6944 u80 80) u116 116),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3862,(R Z7040 u74 74),(R u1 Z11 1)⟩,⟨Z915,(R (R Z5056 u63 63) u127 127),(R Z7828 u116 116),Z915⟩,⟨Z1846,Z5741,Z1846,Z1846⟩,⟨(R u126 Z2809 126),(R Z6412 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z261,Z4306,(R Z7190 u80 80),Z261⟩,⟨(R u7 Z1137 7),(R Z5319 u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 Z2057 104),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6596 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4546,(R (R Z7297 u28 28) u80 80),(R u65 Z428 65)⟩,⟨Z1352,(R Z5433 u91 91),Z1352,Z1352⟩,⟨(R u43 (R u12 Z2249 12) 43),Z6060,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨Z3443,Z6756,Z3443,Z3443⟩⟩,⟨⟨(R (R (R (R Z701 u74 74) u80 80) u94 94) u110 110),(R (R Z4936 u63 63) u127 127),(R Z7603 u116 116),(R (R (R (R Z701 u74 74) u80 80) u94 94) u110 110)⟩,⟨(R u65 Z1689 65),Z5606,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2524 57),Z6224,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3649,Z6865,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4060,(R (R Z7058 u28 28) u74 74),(R u65 Z28 65)⟩,⟨(R u84 Z1008 84),Z5223,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1885,Z5772,Z1885,Z1885⟩,⟨(R (R Z2873 u117 117) u127 127),Z6457,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z294,(R Z4339 u91 91),Z7220,Z294⟩,⟨(R u71 Z1174 71),Z5355,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u104 Z2077 104),Z5954,(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6640,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z4636 u117 117),(R (R Z7421 u80 80) u116 116),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1459,(R Z5471 u91 91),Z1459,Z1459⟩,⟨Z2285,(R Z6104 u74 74),Z2285,Z2285⟩,⟨Z3501,(R Z6781 u80 80),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z745 71),(R Z4961 u91 91),Z7659,(R u71 Z745 71)⟩,⟨Z1729,(R Z5643 u117 117),Z1729,Z1729⟩,⟨(R Z2608 u116 116),(R Z6286 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3718,(R (R Z6891 u28 28) u74 74),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4192,(R (R Z7079 u74 74) u80 80),(R u1 Z45 1)⟩,⟨Z1049,Z5269,Z1049,Z1049⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R Z5822 u63 63) u127 127),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z2936 57),Z6500,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4391,(R Z7250 u28 28),(R u71 Z321 71)⟩,⟨(R u84 Z1221 84),Z5380,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u121 Z2128 121),Z5988,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3322,(R Z6702 u116 116),Z3322,Z3322⟩⟩,⟨⟨Z599,(R (R Z4691 u63 63) u127 127),(R Z7460 u80 80),Z599⟩,⟨Z1558,(R (R (R (R Z5505 u63 63) u91 91) u117 117) u127 127),Z1558,Z1558⟩,⟨Z2334,(R Z6142 u74 74),Z2334,Z2334⟩,⟨Z3566,Z6810,Z3566,Z3566⟩⟩,⟨⟨(R u1 Z823 1),Z4994,(R Z7750 u28 28),(R u1 Z823 1)⟩,⟨Z1757,Z5670,Z1757,Z1757⟩,⟨Z2652,(R Z6324 u80 80),Z2652,Z2652⟩,⟨Z3763,(R Z6917 u80 80),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4255 u91 91),(R Z7142 u74 74),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5298,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2957 121),(R Z6544 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4463,Z7274,(R u7 Z339 7)⟩,⟨(R u121 Z1268 121),Z5409,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u43 Z2194 43),(R Z6024 u116 116),(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3372,(R (R Z6733 u74 74) u80 80),Z3372,Z3372⟩⟩,⟨⟨Z644,(R (R Z4729 u63 63) u127 127),Z7505,Z644⟩,⟨(R (R Z1627 u28 28) u30 30),(R (R Z5550 u63 63) u127 127),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6188,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3609,(R Z6840 u28 28),Z3609,Z3609⟩⟩,⟨⟨Z882,Z5037,(R Z7785 u116 116),Z882⟩,⟨(R Z1815 u107 107),(R Z5703 u117 117),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2674,(R Z6364 u28 28),Z2674,Z2674⟩,⟨Z3825,Z6975,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3868,(R Z7044 u74 74),(R u1 Z16 1)⟩,⟨(R Z942 u20 20),Z5200,Z7837,(R Z942 u20 20)⟩,⟨Z1853,(R Z5748 u117 117),Z1853,Z1853⟩,⟨(R u126 Z2816 126),Z6422,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z268,(R (R Z4310 u63 63) u127 127),(R Z7194 u80 80),Z268⟩,⟨(R u7 Z1145 7),(R Z5324 u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 Z2062 104),(R Z5869 u117 117),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u57 Z3022 57),Z6604,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z446,Z4561,Z7311,Z446⟩,⟨Z1359,(R Z5446 u91 91),Z1359,Z1359⟩,⟨Z2253,Z6072,Z2253,Z2253⟩,⟨Z3452,Z6761,Z3452,Z3452⟩⟩,⟨⟨Z705,Z4946,Z7622,Z705⟩,⟨(R u65 Z1698 65),Z5615,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2547 121),(R Z6236 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3666,Z6871,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4074,(R Z7064 u74 74),(R u65 Z32 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5240,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1895,Z5776,Z1895,Z1895⟩,⟨(R (R Z2877 u117 117) u127 127),Z6466,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z298,(R Z4352 u91 91),Z7227,Z298⟩,⟨Z1197,Z5361,Z1197,Z1197⟩,⟨(R u104 Z2081 104),Z5962,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6650,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z550 12),(R (R Z4648 u63 63) u127 127),(R Z7435 u80 80),(R u12 Z550 12)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R Z5487 u63 63) u91 91) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z6114 u74 74),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3519,(R Z6786 u80 80),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z751 71),Z4967,Z7684,(R u71 Z751 71)⟩,⟨Z1740,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1740,Z1740⟩,⟨Z2613,(R Z6298 u80 80),Z2613,Z2613⟩,⟨Z3735,(R Z6895 u74 74),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4216,(R (R Z7093 u74 74) u116 116),(R u65 Z67 65)⟩,⟨Z1070,Z5275,Z1070,Z1070⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z5830,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z2945 57),Z6510,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4412,(R (R Z7255 u28 28) u116 116),(R u71 Z326 71)⟩,⟨(R u84 Z1225 84),(R Z5393 u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2151,Z5996,Z2151,Z2151⟩,⟨Z3326,(R Z6712 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z620,Z4702,(R Z7468 u80 80),Z620⟩,⟨(R Z1577 u63 63),Z5509,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2345 u110 110),(R Z6156 u74 74),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3572,(R Z6816 u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u65 Z843 65),Z5006,(R Z7763 u28 28),(R u65 Z843 65)⟩,⟨Z1761,(R (R Z5686 u63 63) u127 127),Z1761,Z1761⟩,⟨Z2659,(R Z6336 u80 80),Z2659,Z2659⟩,⟨Z3780,Z6923,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4266,(R Z7154 u74 74),(R u84 Z186 84)⟩,⟨Z1112,Z5304,Z1112,Z1112⟩,⟨(R u7 Z1996 7),(R Z5853 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2961 121),(R (R Z6562 u28 28) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4467 u63 63) u127 127),Z7279,(R u71 Z363 71)⟩,⟨(R u121 Z1280 121),(R (R (R Z5414 u63 63) u117 117) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u43 Z2206 43),(R Z6032 u74 74),(R u43 Z2206 43),(R u43 Z2206 43)⟩,⟨Z3382,(R Z6741 u74 74),Z3382,Z3382⟩⟩,⟨⟨Z650,Z4921,Z7543,Z650⟩,⟨Z1637,Z5566,Z1637,Z1637⟩,⟨Z2454,(R Z6194 u28 28),Z2454,Z2454⟩,⟨Z3614,Z6848,Z3614,Z3614⟩⟩,⟨⟨(R u84 Z892 84),(R (R Z5041 u63 63) u127 127),(R Z7794 u116 116),(R u84 Z892 84)⟩,⟨Z1820,(R (R Z5707 u63 63) u127 127),Z1820,Z1820⟩,⟨Z2683,Z6374,Z2683,Z2683⟩,⟨Z3829,(R Z6990 u116 116),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3876,(R Z7049 u74 74),(R u65 Z20 65)⟩,⟨(R Z969 u91 91),(R (R Z5207 u63 63) u127 127),(R Z7851 u116 116),(R Z969 u91 91)⟩,⟨(R u104 Z1862 104),Z5761,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2826,Z6440,Z2826,Z2826⟩⟩,⟨⟨Z285,(R Z4319 u91 91),(R Z7199 u80 80),Z285⟩,⟨(R u71 Z1158 71),(R Z5336 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u104 Z2069 104),Z5878,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u121 Z3046 121),Z6618,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u12 Z454 12),Z4582,Z7339,(R u12 Z454 12)⟩,⟨(R Z1364 u28 28),(R Z5454 u91 91),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u12 Z2257 12),Z6080,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3470,Z6765,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4951 u63 63) u127 127),(R Z7641 u116 116),(R u7 Z714 7)⟩,⟨(R u65 Z1704 65),Z5632,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2576,Z6252,Z2576,Z2576⟩,⟨Z3677,(R Z6883 u116 116),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4091,(R (R Z7070 u74 74) u80 80),(R u1 Z36 1)⟩,⟨Z1023,(R (R Z5246 u63 63) u127 127),Z1023,Z1023⟩,⟨Z1908,Z5781,Z1908,Z1908⟩,⟨(R (R Z2900 u54 54) u64 64),Z6480,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4362 u91 91),Z7234,(R u7 Z306 7)⟩,⟨Z1206,(R Z5369 u117 117),Z1206,Z1206⟩,⟨(R u57 Z2089 57),(R Z5972 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3197 126),Z6664,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u12 Z557 12),(R (R Z4671 u63 63) u127 127),(R (R Z7442 u80 80) u116 116),(R u12 Z557 12)⟩,⟨Z1487,(R (R (R Z5493 u63 63) u91 91) u127 127),Z1487,Z1487⟩,⟨Z2306,(R Z6124 u74 74),Z2306,Z2306⟩,⟨Z3534,(R (R Z6791 u80 80) u116 116),Z3534,Z3534⟩⟩,⟨⟨Z774,(R (R Z4978 u63 63) u127 127),Z7702,Z774⟩,⟨Z1746,Z5655,Z1746,Z1746⟩,⟨Z2622,(R Z6308 u80 80),Z2622,Z2622⟩,⟨Z3741,(R Z6900 u74 74),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z88,Z4236,(R Z7114 u74 74),Z88⟩,⟨(R Z1075 u117 117),Z5290,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1957,(R (R (R Z5834 u63 63) u117 117) u127 127),Z1957,Z1957⟩,⟨(R u121 Z2949 121),Z6524,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4424,Z7259,(R u71 Z330 71)⟩,⟨Z1232,(R Z5399 u117 117),Z1232,Z1232⟩,⟨(R Z2161 u46 46),Z6004,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3337,(R Z6716 u80 80),Z3337,Z3337⟩⟩,⟨⟨Z626,(R (R Z4708 u63 63) u127 127),(R Z7473 u80 80),Z626⟩,⟨(R Z1600 u91 91),(R (R Z5520 u63 63) u127 127),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2405,(R (R Z6164 u74 74) u116 116),Z2405,Z2405⟩,⟨Z3579,Z6823,Z3579,Z3579⟩⟩,⟨⟨(R u65 Z851 65),Z5015,(R (R Z7768 u28 28) u116 116),(R u65 Z851 65)⟩,⟨Z1765,(R Z5694 u117 117),Z1765,Z1765⟩,⟨(R Z2663 u116 116),(R (R Z6344 u80 80) u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3795,(R Z6937 u80 80),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4283,(R (R Z7161 u74 74) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1123 u94 94),(R Z5308 u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5857 u117 117),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z2965,Z6572,Z2965,Z2965⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4490,Z7287,(R u104 (R u71 Z370 71) 104)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5418 u91 91),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u43 Z2213 43),(R Z6044 u80 80),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3388,(R (R Z6746 u74 74) u116 116),Z3388,Z3388⟩⟩,⟨⟨Z654,Z4927,Z7563,Z654⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R Z5576 u63 63) u127 127),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6202,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3618,Z6853,Z3618,Z3618⟩⟩,⟨⟨(R u84 Z901 84),(R (R Z5046 u63 63) u127 127),(R Z7801 u116 116),(R u84 Z901 84)⟩,⟨Z1827,Z5715,Z1827,Z1827⟩,⟨(R Z2692 u20 20),Z6390,(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨Z3837,Z7006,Z3837,Z3837⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3859,(R Z7037 u74 74),(R u1 Z6 1)⟩,⟨(R u84 Z906 84),(R Z5052 u117 117),Z7820,(R u84 Z906 84)⟩,⟨Z1838,(R (R Z5737 u63 63) u127 127),Z1838,Z1838⟩,⟨(R (R Z2740 u54 54) u61 61),Z6400,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4300 u117 117),Z7176,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1129,(R Z5315 u91 91),Z1129,Z1129⟩,⟨(R u71 Z2021 71),(R (R Z5862 u63 63) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6588,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z405 1),Z4530,(R Z7294 u80 80),(R u1 Z405 1)⟩,⟨(R (R Z1337 u74 74) u94 94),(R Z5429 u91 91),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨(R u43 (R u12 Z2246 12) 43),Z6054,(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨Z3437,Z6753,Z3437,Z3437⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4933 u117 117),(R Z7596 u28 28),(R (R Z677 u30 30) u46 46)⟩,⟨(R u1 Z1677 1),(R (R Z5585 u63 63) u127 127),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u57 Z2509 57),Z6212,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3642,Z6860,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3966,(R Z7055 u74 74),(R u65 Z25 65)⟩,⟨(R u84 Z1002 84),(R Z5220 u91 91),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1876,Z5769,Z1876,Z1876⟩,⟨(R Z2850 u63 63),Z6450,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z291,(R Z4330 u91 91),Z7208,Z291⟩,⟨(R u71 Z1169 71),(R (R Z5351 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u104 Z2074 104),Z5918,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6628,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u43 (R u12 Z503 12) 43),Z4627,(R (R Z7409 u80 80) u116 116),(R u43 (R u12 Z503 12) 43)⟩,⟨(R u84 Z1438 84),(R Z5466 u91 91),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2279,Z6098,Z2279,Z2279⟩,⟨Z3491,Z6776,Z3491,Z3491⟩⟩,⟨⟨(R u7 Z723 7),(R Z4958 u91 91),Z7656,(R u7 Z723 7)⟩,⟨Z1723,(R Z5639 u117 117),Z1723,Z1723⟩,⟨Z2596,Z6268,Z2596,Z2596⟩,⟨Z3713,(R Z6888 u74 74),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4115,(R (R Z7075 u74 74) u80 80),(R u1 Z41 1)⟩,⟨Z1044,(R Z5264 u117 117),Z1044,Z1044⟩,⟨(R Z1923 u117 117),(R (R Z5787 u63 63) u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u104 Z2920 104),Z6492,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u71 Z318 71),Z4372,Z7244,(R u71 Z318 71)⟩,⟨Z1217,Z5376,Z1217,Z1217⟩,⟨(R u121 Z2117 121),Z5982,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3319,(R Z6694 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z4686,(R Z7453 u80 80),(R (R u12 Z570 12) u28 28)⟩,⟨Z1499,(R (R Z5499 u91 91) u117 117),Z1499,Z1499⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6134 u74 74),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3550,Z6803,Z3550,Z3550⟩⟩,⟨⟨Z811,Z4988,(R Z7737 u28 28),Z811⟩,⟨Z1754,Z5664,Z1754,Z1754⟩,⟨Z2632,(R Z6318 u80 80),Z2632,Z2632⟩,⟨Z3759,Z6906,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4249 u63 63) u127 127),(R (R Z7133 u28 28) u74 74),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1088,Z5295,Z1088,Z1088⟩,⟨Z1969,(R (R Z5842 u63 63) u127 127),Z1969,Z1969⟩,⟨(R u121 Z2954 121),(R Z6536 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4453 u117 117),Z7266,(R u7 Z335 7)⟩,⟨(R u57 Z1245 57),Z5405,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2187 u74 74) u110 110),Z6018,(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z3353,Z6728,Z3353,Z3353⟩⟩,⟨⟨Z635,Z4722,(R (R Z7486 u80 80) u116 116),Z635⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5547 u117 117),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2431,Z6180,Z2431,Z2431⟩,⟨Z3595,Z6835,Z3595,Z3595⟩⟩,⟨⟨Z864,Z5034,Z7779,Z864⟩,⟨Z1794,Z5700,Z1794,Z1794⟩,⟨Z2669,Z6358,Z2669,Z2669⟩,⟨Z3806,Z6952,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3863,(R Z7041 u74 74),(R u1 Z13 1)⟩,⟨Z917,(R Z5193 u91 91),(R Z7830 u116 116),Z917⟩,⟨Z1848,(R (R Z5742 u63 63) u127 127),Z1848,Z1848⟩,⟨(R u126 Z2812 126),Z6416,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z262,Z4307,(R Z7191 u80 80),Z262⟩,⟨(R u7 Z1139 7),(R Z5320 u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 Z2058 104),Z5866,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z3018,Z6597,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z430 65),Z4548,(R Z7298 u80 80),(R u65 Z430 65)⟩,⟨Z1353,(R Z5440 u91 91),Z1353,Z1353⟩,⟨(R u43 Z2250 43),Z6066,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3445,Z6757,Z3445,Z3445⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z4939,Z7604,(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R u65 Z1692 65),(R (R Z5607 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2535 121),(R Z6226 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3656,Z6866,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4062 u91 91),(R Z7059 u74 74),(R u65 Z29 65)⟩,⟨(R u84 Z1010 84),Z5227,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1888,(R (R Z5773 u63 63) u127 127),Z1888,Z1888⟩,⟨(R Z2874 u117 117),Z6460,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z295,(R Z4346 u91 91),Z7221,Z295⟩,⟨(R u71 Z1175 71),Z5356,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u104 Z2078 104),Z5956,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6644,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z4644,(R Z7427 u80 80),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1461,(R (R (R Z5472 u63 63) u91 91) u127 127),Z1461,Z1461⟩,⟨(R Z2289 u107 107),(R Z6108 u74 74),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3505,(R Z6782 u80 80),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4962 u91 91) u117 117),Z7663,(R u71 Z746 71)⟩,⟨Z1732,(R (R Z5646 u63 63) u127 127),Z1732,Z1732⟩,⟨(R Z2610 u116 116),(R Z6288 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3719,(R Z6892 u74 74),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4196 u91 91),(R (R (R Z7080 u74 74) u80 80) u116 116),(R u65 Z62 65)⟩,⟨Z1051,Z5270,Z1051,Z1051⟩,⟨(R (R Z1946 u40 40) u46 46),Z5826,(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u57 Z2939 57),Z6504,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4392,(R Z7251 u28 28),(R u71 Z322 71)⟩,⟨Z1222,(R (R Z5381 u63 63) u127 127),Z1222,Z1222⟩,⟨(R Z2131 u107 107),(R Z5990 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3323,(R Z6704 u116 116),Z3323,Z3323⟩⟩,⟨⟨Z606,(R (R Z4692 u63 63) u127 127),(R Z7461 u80 80),Z606⟩,⟨Z1564,(R Z5506 u91 91),Z1564,Z1564⟩,⟨Z2336,(R Z6144 u74 74),Z2336,Z2336⟩,⟨Z3568,Z6811,Z3568,Z3568⟩⟩,⟨⟨(R u1 Z825 1),(R Z4998 u117 117),(R (R Z7752 u28 28) u116 116),(R u1 Z825 1)⟩,⟨Z1758,(R (R Z5671 u63 63) u127 127),Z1758,Z1758⟩,⟨Z2656,(R Z6326 u80 80),Z2656,Z2656⟩,⟨Z3775,Z6919,Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z141,(R Z4256 u91 91),(R (R Z7143 u74 74) u116 116),Z141⟩,⟨Z1103,(R Z5299 u117 117),Z1103,Z1103⟩,⟨(R u7 Z1992 7),Z5850,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2958 121),(R Z6548 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4464,Z7275,(R u7 Z340 7)⟩,⟨(R u121 Z1270 121),Z5410,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u43 Z2196 43),Z6026,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3373,(R Z6737 u74 74),Z3373,Z3373⟩⟩,⟨⟨Z646,(R (R Z4730 u63 63) u127 127),(R Z7510 u116 116),Z646⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5560,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2451 u127 127),Z6190,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3610,(R Z6841 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R Z885 u20 20),(R Z5038 u117 117),Z7791,(R Z885 u20 20)⟩,⟨(R Z1816 u107 107),(R (R (R Z5704 u63 63) u117 117) u127 127),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2677,Z6366,Z2677,Z2677⟩,⟨Z3826,Z6979,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3873,(R Z7045 u74 74),(R u1 Z17 1)⟩,⟨Z943,Z5202,Z7839,Z943⟩,⟨(R u104 Z1855 104),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u126 Z2818 126),Z6424,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z269,(R (R Z4311 u63 63) u127 127),(R Z7195 u80 80),Z269⟩,⟨(R u7 Z1146 7),(R Z5325 u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 Z2064 104),(R (R (R Z5870 u63 63) u117 117) u127 127),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u57 (R u43 Z3032 43) 57),Z6606,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨Z450,Z4563,Z7323,Z450⟩,⟨Z1360,(R (R Z5450 u91 91) u117 117),Z1360,Z1360⟩,⟨Z2254,Z6074,Z2254,Z2254⟩,⟨Z3454,(R Z6762 u116 116),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z707 7),Z4947,(R Z7628 u116 116),(R u7 Z707 7)⟩,⟨(R u65 Z1700 65),(R (R Z5616 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2548 121),Z6240,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3668,(R Z6872 u116 116),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4082,(R Z7065 u74 74),(R u65 Z33 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5241,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1897,Z5777,Z1897,Z1897⟩,⟨Z2878,Z6468,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4356 u91 91) u117 117),(R Z7228 u28 28),(R u7 Z302 7)⟩,⟨Z1198,(R (R Z5362 u63 63) u127 127),Z1198,Z1198⟩,⟨(R u104 Z2082 104),Z5964,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6652,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u12 Z551 12),Z4664,(R Z7437 u80 80),(R u12 Z551 12)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5489 u91 91),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6116 u74 74),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3521,(R Z6787 u80 80),Z3521,Z3521⟩⟩,⟨⟨(R Z754 u80 80),Z4968,(R Z7693 u28 28),(R Z754 u80 80)⟩,⟨Z1741,Z5650,Z1741,Z1741⟩,⟨Z2617,(R Z6300 u80 80),Z2617,Z2617⟩,⟨Z3737,(R Z6897 u74 74),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4221,(R (R Z7097 u28 28) u74 74),(R u65 Z68 65)⟩,⟨(R Z1072 u117 117),(R (R Z5276 u63 63) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u104 Z1951 104),(R (R Z5831 u63 63) u127 127),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u57 Z2946 57),Z6512,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4416,(R Z7256 u28 28),(R u71 Z327 71)⟩,⟨(R u84 Z1226 84),Z5395,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2157 u46 46),Z5998,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3331,(R Z6713 u74 74),Z3331,Z3331⟩⟩,⟨⟨Z621,Z4704,(R Z7470 u80 80),Z621⟩,⟨(R Z1579 u63 63),Z5510,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2346 u110 110),(R Z6158 u74 74),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3574,Z6817,Z3574,Z3574⟩⟩,⟨⟨(R u65 Z845 65),(R Z5008 u117 117),(R (R Z7764 u28 28) u116 116),(R u65 Z845 65)⟩,⟨Z1762,Z5691,Z1762,Z1762⟩,⟨(R Z2660 u116 116),(R Z6338 u80 80),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3782,Z6925,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4274,(R Z7155 u74 74),(R Z189 u76 76)⟩,⟨Z1114,Z5305,Z1114,Z1114⟩,⟨(R u7 Z1997 7),Z5854,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2962 121),(R (R Z6564 u28 28) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4468 u63 63) u127 127),Z7280,(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1282 u91 91),Z5415,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u43 Z2207 43),Z6034,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3384,(R Z6742 u74 74),Z3384,Z3384⟩⟩,⟨⟨Z651,Z4924,Z7548,Z651⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5568 u117 117),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2461,(R Z6196 u28 28),Z2461,Z2461⟩,⟨Z3615,Z6849,Z3615,Z3615⟩⟩,⟨⟨(R u84 Z894 84),Z5042,Z7795,(R u84 Z894 84)⟩,⟨Z1821,Z5709,Z1821,Z1821⟩,⟨(R Z2689 u20 20),Z6378,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3830,(R Z6994 u28 28),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3877,(R Z7050 u74 74),(R u65 Z21 65)⟩,⟨(R u84 Z997 84),(R Z5210 u91 91),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1868 u116 116),(R Z5764 u117 117),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2828,(R Z6442 u116 116),Z2828,Z2828⟩⟩,⟨⟨Z287,(R Z4320 u91 91),(R (R Z7200 u80 80) u116 116),Z287⟩,⟨(R u71 Z1161 71),Z5338,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u104 Z2070 104),Z5890,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z6620,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨(R u12 Z456 12),Z4584,Z7344,(R u12 Z456 12)⟩,⟨(R Z1365 u28 28),(R (R Z5460 u91 91) u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u12 Z2258 12),Z6086,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3471,Z6767,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z716 7),(R Z4952 u91 91),(R (R Z7650 u28 28) u116 116),(R u7 Z716 7)⟩,⟨Z1706,Z5633,Z1706,Z1706⟩,⟨(R Z2581 u54 54),(R Z6256 u28 28),(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3707,(R Z6884 u74 74),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4092,(R (R Z7071 u74 74) u80 80),(R u1 Z37 1)⟩,⟨Z1024,Z5248,Z1024,Z1024⟩,⟨Z1919,(R (R Z5782 u63 63) u127 127),Z1919,Z1919⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),Z6484,(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z313 7),(R Z4364 u91 91),Z7235,(R u7 Z313 7)⟩,⟨(R Z1207 u20 20),Z5371,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z5974,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R u126 Z3204 126),(R Z6666 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u12 Z559 12),(R (R Z4672 u63 63) u127 127),(R (R Z7444 u28 28) u80 80),(R u12 Z559 12)⟩,⟨(R Z1495 u94 94),(R Z5494 u91 91),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2308,(R Z6126 u74 74),Z2308,Z2308⟩,⟨Z3545,(R Z6792 u80 80),Z3545,Z3545⟩⟩,⟨⟨(R u12 Z775 12),Z4979,Z7714,(R u12 Z775 12)⟩,⟨Z1749,Z5658,Z1749,Z1749⟩,⟨Z2623,(R (R Z6310 u28 28) u80 80),Z2623,Z2623⟩,⟨Z3750,Z6901,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4239 u117 117),(R Z7124 u74 74),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1076,(R (R Z5291 u63 63) u127 127),Z1076,Z1076⟩,⟨Z1960,(R (R Z5836 u63 63) u127 127),Z1960,Z1960⟩,⟨(R u121 Z2950 121),(R Z6526 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4432,Z7261,(R u71 Z331 71)⟩,⟨Z1235,Z5401,Z1235,Z1235⟩,⟨(R Z2162 u46 46),Z6006,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3339,Z6717,Z3339,Z3339⟩⟩,⟨⟨Z628,(R Z4712 u117 117),(R Z7475 u80 80),Z628⟩,⟨(R (R Z1601 u91 91) u127 127),(R (R Z5531 u63 63) u127 127),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R u43 Z2406 43),(R Z6168 u74 74),(R u43 Z2406 43),(R u43 Z2406 43)⟩,⟨Z3589,Z6826,Z3589,Z3589⟩⟩,⟨⟨(R u65 Z853 65),Z5016,Z7772,(R u65 Z853 65)⟩,⟨(R u43 Z1767 43),Z5695,(R u43 Z1767 43),(R u43 Z1767 43)⟩,⟨(R Z2664 u116 116),(R Z6348 u80 80),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3799,(R Z6939 u80 80),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4288,(R (R Z7168 u74 74) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1124 u94 94),(R (R (R Z5309 u63 63) u117 117) u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5858 u117 117),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6574,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z387,Z4504,(R Z7288 u116 116),Z387⟩,⟨(R Z1312 u28 28),(R Z5423 u91 91),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2242,Z6046,Z2242,Z2242⟩,⟨Z3390,Z6748,Z3390,Z3390⟩⟩,⟨⟨Z657,Z4929,Z7571,Z657⟩,⟨Z1659,(R Z5577 u117 117),Z1659,Z1659⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6204,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3619,Z6855,Z3619,Z3619⟩⟩,⟨⟨(R u84 Z902 84),(R Z5047 u117 117),Z7802,(R u84 Z902 84)⟩,⟨Z1828,(R (R Z5716 u63 63) u127 127),Z1828,Z1828⟩,⟨Z2731,Z6392,Z2731,Z2731⟩,⟨Z3840,Z7018,Z3840,Z3840⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3860,(R (R Z7038 u74 74) u80 80),(R u1 Z7 1)⟩,⟨Z909,(R (R (R Z5053 u63 63) u117 117) u127 127),(R Z7821 u116 116),Z909⟩,⟨(R Z1839 u40 40),Z5738,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6404,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4302,Z7179,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5316 u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2022 71),(R Z5863 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6590,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4539 u117 117),(R Z7295 u80 80),(R u65 Z424 65)⟩,⟨(R (R Z1339 u74 74) u94 94),(R (R (R Z5430 u63 63) u91 91) u127 127),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨(R u43 Z2247 43),Z6056,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3439,(R Z6754 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4934,Z7598,(R (R Z678 u30 30) u46 46)⟩,⟨(R u1 Z1678 1),(R (R Z5586 u63 63) u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u57 Z2512 57),Z6218,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3644,(R Z6861 u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4056,(R Z7056 u74 74),(R u65 Z26 65)⟩,⟨(R u84 Z1004 84),(R (R (R Z5221 u63 63) u91 91) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1879,(R Z5770 u117 117),Z1879,Z1879⟩,⟨Z2858,Z6452,Z2858,Z2858⟩⟩,⟨⟨Z292,(R Z4331 u91 91),Z7209,Z292⟩,⟨(R u71 Z1171 71),Z5352,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u104 Z2075 104),Z5930,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6632,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4634 u117 117),(R (R Z7413 u28 28) u80 80),(R (R Z540 u76 76) u91 91)⟩,⟨(R (R Z1443 u76 76) u91 91),(R (R Z5469 u91 91) u117 117),(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨Z2280,Z6100,Z2280,Z2280⟩,⟨Z3498,(R Z6777 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z725 7),(R Z4959 u91 91),Z7657,(R u7 Z725 7)⟩,⟨Z1724,Z5641,Z1724,Z1724⟩,⟨Z2605,Z6272,Z2605,Z2605⟩,⟨Z3715,(R Z6889 u74 74),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4116,(R (R Z7076 u74 74) u80 80),(R u1 Z42 1)⟩,⟨Z1046,Z5266,Z1046,Z1046⟩,⟨Z1924,(R (R Z5788 u63 63) u127 127),Z1924,Z1924⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z6494 u28 28),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z319 71),Z4384,(R Z7248 u28 28),(R u71 Z319 71)⟩,⟨(R u84 Z1219 84),Z5377,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2119 121),Z5984,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3320,Z6698,Z3320,Z3320⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z4688,(R Z7458 u80 80),(R (R u12 Z571 12) u28 28)⟩,⟨Z1553,(R Z5500 u91 91),Z1553,Z1553⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6136 u74 74),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3563,Z6806,Z3563,Z3563⟩⟩,⟨⟨(R u1 Z814 1),Z4989,(R Z7738 u28 28),(R u1 Z814 1)⟩,⟨Z1755,Z5665,Z1755,Z1755⟩,⟨Z2634,(R Z6320 u80 80),Z2634,Z2634⟩,⟨Z3760,Z6910,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4252 u63 63) u127 127),(R (R (R Z7135 u28 28) u74 74) u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5296,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1975 u110 110),(R (R Z5846 u63 63) u127 127),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2955 121),(R Z6538 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4457,(R Z7270 u116 116),(R u7 Z336 7)⟩,⟨(R u57 Z1248 57),Z5406,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2188 u74 74) u110 110),Z6020,(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨Z3357,(R Z6731 u74 74),Z3357,Z3357⟩⟩,⟨⟨Z637,(R (R Z4726 u63 63) u127 127),(R (R Z7488 u80 80) u116 116),Z637⟩,⟨Z1606,Z5548,Z1606,Z1606⟩,⟨(R (R Z2448 u107 107) u127 127),Z6182,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3596,(R Z6837 u116 116),Z3596,Z3596⟩⟩,⟨⟨Z869,(R (R Z5035 u63 63) u127 127),(R Z7780 u116 116),Z869⟩,⟨(R Z1813 u107 107),(R (R Z5701 u63 63) u127 127),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2671,Z6360,Z2671,Z2671⟩,⟨Z3823,(R Z6957 u116 116),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3864,(R Z7042 u74 74),(R u1 Z14 1)⟩,⟨(R Z938 u20 20),Z5197,Z7831,(R Z938 u20 20)⟩,⟨(R u104 Z1849 104),Z5744,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u126 Z2813 126),Z6418,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z265,Z4308,(R (R Z7192 u28 28) u80 80),Z265⟩,⟨(R u7 Z1141 7),(R Z5322 u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 Z2059 104),(R (R Z5867 u63 63) u127 127),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u57 Z3020 57),Z6600,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4551 u63 63) u127 127),(R Z7300 u80 80),(R u65 Z431 65)⟩,⟨Z1355,(R (R (R Z5442 u63 63) u91 91) u127 127),Z1355,Z1355⟩,⟨(R u43 (R u12 Z2251 12) 43),Z6068,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨Z3446,Z6758,Z3446,Z3446⟩⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z4941,Z7612,(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨(R u65 Z1694 65),Z5609,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2541 121),(R Z6228 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3663,(R Z6867 u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4064 u91 91),(R Z7061 u74 74),(R u65 Z30 65)⟩,⟨(R u84 Z1013 84),Z5232,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1893,Z5774,Z1893,Z1893⟩,⟨(R (R Z2875 u117 117) u127 127),Z6462,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z296,(R Z4348 u91 91),Z7223,Z296⟩,⟨Z1177,Z5357,Z1177,Z1177⟩,⟨(R u104 Z2079 104),(R Z5958 u74 74),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R Z3120 u128 128),(R Z6646 u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u12 Z547 12),(R (R Z4646 u63 63) u127 127),(R Z7431 u80 80),(R u12 Z547 12)⟩,⟨Z1464,(R Z5483 u91 91),Z1464,Z1464⟩,⟨(R (R Z2290 u76 76) u107 107),(R (R Z6110 u74 74) u80 80),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3506,(R (R Z6783 u28 28) u80 80),Z3506,Z3506⟩⟩,⟨⟨(R u71 Z748 71),(R Z4964 u91 91),Z7669,(R u71 Z748 71)⟩,⟨Z1736,(R Z5647 u117 117),Z1736,Z1736⟩,⟨Z2611,Z6292,Z2611,Z2611⟩,⟨Z3722,(R Z6893 u74 74),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4200,(R Z7083 u74 74),(R u65 Z64 65)⟩,⟨Z1054,Z5271,Z1054,Z1054⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R Z5827 u63 63) u127 127),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z2940 57),Z6506,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4400,(R Z7253 u28 28),(R u71 Z324 71)⟩,⟨Z1223,Z5390,Z1223,Z1223⟩,⟨Z2136,(R Z5992 u28 28),Z2136,Z2136⟩,⟨Z3324,Z6708,Z3324,Z3324⟩⟩,⟨⟨Z609,(R Z4696 u117 117),(R Z7465 u80 80),Z609⟩,⟨Z1565,(R (R (R Z5507 u63 63) u91 91) u127 127),Z1565,Z1565⟩,⟨(R Z2342 u110 110),(R Z6146 u74 74),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3569,Z6812,Z3569,Z3569⟩⟩,⟨⟨(R u1 Z827 1),Z5000,(R Z7753 u28 28),(R u1 Z827 1)⟩,⟨Z1759,Z5680,Z1759,Z1759⟩,⟨Z2657,(R Z6328 u80 80),Z2657,Z2657⟩,⟨Z3776,Z6920,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4260,(R (R Z7150 u74 74) u116 116),(R Z164 u20 20)⟩,⟨Z1105,Z5301,Z1105,Z1105⟩,⟨(R u7 Z1993 7),(R (R Z5851 u63 63) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2959 121),(R Z6554 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4465 u63 63) u127 127),(R Z7276 u116 116),(R u7 Z342 7)⟩,⟨(R u121 Z1271 121),(R (R Z5411 u63 63) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u43 Z2198 43),Z6028,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3375,(R (R Z6738 u28 28) u74 74),Z3375,Z3375⟩⟩,⟨⟨Z647,(R (R Z4731 u63 63) u127 127),Z7515,Z647⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5562 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6192,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3611,(R Z6844 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R Z887 u20 20),Z5039,(R Z7792 u116 116),(R Z887 u20 20)⟩,⟨(R Z1817 u107 107),Z5705,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2678,Z6368,Z2678,Z2678⟩,⟨Z3827,(R Z6980 u116 116),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3874,(R Z7046 u74 74),(R u1 Z18 1)⟩,⟨(R u84 Z947 84),(R Z5204 u117 117),Z7841,(R u84 Z947 84)⟩,⟨(R u104 Z1857 104),Z5750,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2821 u117 117),Z6428,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨Z270,(R (R Z4312 u63 63) u127 127),(R Z7196 u80 80),Z270⟩,⟨(R u7 Z1148 7),(R (R (R Z5326 u63 63) u91 91) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u104 Z2067 104),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u57 Z3033 57),Z6608,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u12 Z452 12),(R Z4576 u117 117),(R Z7333 u28 28),(R u12 Z452 12)⟩,⟨Z1361,(R Z5452 u91 91),Z1361,Z1361⟩,⟨(R u12 Z2255 12),Z6076,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3458,Z6763,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z710 7),(R Z4948 u117 117),Z7634,(R u7 Z710 7)⟩,⟨(R u65 Z1701 65),Z5630,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2560,Z6244,Z2560,Z2560⟩,⟨Z3670,(R Z6879 u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4083,(R (R Z7066 u74 74) u116 116),(R u65 Z34 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5243 u117 117),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1899,(R (R Z5778 u63 63) u127 127),Z1899,Z1899⟩,⟨Z2885,Z6472,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z303 7),(R Z4358 u91 91),Z7231,(R u7 Z303 7)⟩,⟨(R Z1203 u20 20),Z5363,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2083,Z5968,Z2083,Z2083⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6658,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u12 Z553 12),Z4666,(R Z7440 u80 80),(R u12 Z553 12)⟩,⟨Z1484,(R (R Z5490 u91 91) u117 117),Z1484,Z1484⟩,⟨(R Z2294 u76 76),(R Z6118 u74 74),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3524,(R Z6789 u80 80),Z3524,Z3524⟩⟩,⟨⟨(R u12 Z770 12),Z4971,Z7699,(R u12 Z770 12)⟩,⟨Z1743,(R (R Z5651 u63 63) u127 127),Z1743,Z1743⟩,⟨Z2619,(R Z6304 u80 80),Z2619,Z2619⟩,⟨Z3738,(R Z6898 u74 74),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4224,(R (R Z7105 u74 74) u116 116),(R u65 Z71 65)⟩,⟨(R Z1073 u117 117),Z5285,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u104 Z1953 104),(R Z5832 u117 117),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u57 Z2947 57),Z6518,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4418 u63 63) u127 127),Z7257,(R u71 Z328 71)⟩,⟨(R u84 Z1227 84),(R (R Z5396 u63 63) u127 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2159 u46 46),Z6000,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3333,Z6714,Z3333,Z3333⟩⟩,⟨⟨Z623,(R (R Z4706 u63 63) u127 127),(R Z7471 u80 80),Z623⟩,⟨Z1581,Z5513,Z1581,Z1581⟩,⟨Z2401,(R Z6160 u74 74),Z2401,Z2401⟩,⟨Z3575,Z6818,Z3575,Z3575⟩⟩,⟨⟨(R u65 Z847 65),Z5010,(R Z7765 u28 28),(R u65 Z847 65)⟩,⟨Z1763,(R (R Z5692 u63 63) u127 127),Z1763,Z1763⟩,⟨(R Z2661 u116 116),(R Z6340 u80 80),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3783,(R Z6934 u80 80),Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z194,Z4275,(R (R Z7156 u74 74) u116 116),Z194⟩,⟨Z1118,(R (R Z5306 u63 63) u127 127),Z1118,Z1118⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5855,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u121 Z2963 121),(R Z6566 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4474,(R Z7281 u116 116),(R u71 Z366 71)⟩,⟨Z1288,(R (R Z5416 u63 63) u127 127),Z1288,Z1288⟩,⟨(R u43 Z2210 43),Z6036,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3385,(R Z6744 u74 74),Z3385,Z3385⟩⟩,⟨⟨Z652,Z4925,Z7549,Z652⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R Z5571 u63 63) u127 127),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6198,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3616,Z6850,Z3616,Z3616⟩⟩,⟨⟨Z897,(R Z5043 u117 117),(R Z7796 u116 116),Z897⟩,⟨Z1822,Z5710,Z1822,Z1822⟩,⟨(R Z2690 u20 20),Z6380,(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z3833,Z7002,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3878,(R (R Z7051 u74 74) u116 116),(R u65 Z22 65)⟩,⟨(R u84 Z998 84),(R Z5215 u91 91),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1871,Z5766,Z1871,Z1871⟩,⟨Z2829,(R Z6444 u116 116),Z2829,Z2829⟩⟩,⟨⟨Z288,(R Z4322 u91 91),(R Z7201 u80 80),Z288⟩,⟨(R u71 Z1163 71),(R (R Z5339 u63 63) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u104 Z2071 104),Z5902,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3071,(R Z6622 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z459,(R (R Z4586 u63 63) u127 127),Z7363,Z459⟩,⟨(R u84 Z1431 84),(R Z5462 u91 91),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2259,Z6092,Z2259,Z2259⟩,⟨Z3472,Z6771,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z719 7),(R Z4953 u91 91),Z7652,(R u7 Z719 7)⟩,⟨Z1712,Z5635,Z1712,Z1712⟩,⟨(R Z2582 u54 54),Z6260,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3708,(R Z6885 u74 74),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4100,(R (R (R Z7072 u28 28) u74 74) u80 80),(R u1 Z38 1)⟩,⟨Z1025,(R Z5254 u117 117),Z1025,Z1025⟩,⟨(R Z1920 u117 117),(R Z5784 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),(R Z6486 u116 116),(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4366 u63 63) u91 91) u127 127),Z7239,(R u7 Z315 7)⟩,⟨(R u84 Z1209 84),(R (R Z5372 u63 63) u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u57 Z2100 57),Z5976,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R Z6668 u116 116),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R u12 Z561 12),Z4674,(R (R Z7449 u28 28) u80 80),(R u12 Z561 12)⟩,⟨(R Z1496 u94 94),(R Z5496 u91 91),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2310,(R Z6128 u74 74),Z2310,Z2310⟩,⟨Z3546,Z6794,Z3546,Z3546⟩⟩,⟨⟨(R u12 Z776 12),Z4983,Z7717,(R u12 Z776 12)⟩,⟨Z1750,(R Z5659 u117 117),Z1750,Z1750⟩,⟨Z2626,(R (R Z6312 u28 28) u80 80),Z2626,Z2626⟩,⟨Z3754,(R Z6902 u80 80),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4240 u117 117),(R (R Z7128 u28 28) u74 74),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1077,Z5292,Z1077,Z1077⟩,⟨(R u104 Z1962 104),(R (R Z5837 u63 63) u127 127),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u121 Z2951 121),(R Z6528 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4437,Z7262,(R u71 Z332 71)⟩,⟨(R u57 Z1239 57),(R (R Z5402 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2164,Z6008,Z2164,Z2164⟩,⟨Z3341,Z6719,Z3341,Z3341⟩⟩,⟨⟨Z629,(R Z4716 u117 117),(R (R Z7477 u80 80) u116 116),Z629⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z5538 u117 117),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R u43 Z2408 43),Z6172,(R u43 Z2408 43),(R u43 Z2408 43)⟩,⟨Z3591,Z6830,Z3591,Z3591⟩⟩,⟨⟨(R u65 Z854 65),Z5019,Z7773,(R u65 Z854 65)⟩,⟨(R u43 Z1773 43),Z5696,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨Z2665,Z6352,Z2665,Z2665⟩,⟨Z3800,(R Z6940 u80 80),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4290,(R (R Z7170 u74 74) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1126 u94 94),Z5310,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2016 71),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6576,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4506,Z7289,(R u1 Z389 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5424 u91 91),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u43 Z2243 43),Z6048,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3415,(R Z6749 u80 80),Z3415,Z3415⟩⟩,⟨⟨Z663,Z4930,Z7577,Z663⟩,⟨(R u1 Z1663 1),Z5578,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u104 Z2485 104),Z6206,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3620,Z6856,Z3620,Z3620⟩⟩,⟨⟨(R u84 Z903 84),Z5048,(R Z7813 u116 116),(R u84 Z903 84)⟩,⟨Z1832,(R Z5728 u117 117),Z1832,Z1832⟩,⟨Z2732,(R Z6394 u116 116),Z2732,Z2732⟩,⟨Z3841,Z7021,Z3841,Z3841⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36272 ok36272)
