import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s21245 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 109955995140150) (lf 90117) (lf 90117)) (node (lf 10847144912193109417990) (lf 7453205258689818394636) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 15101239497) (lf 123154362794036)) (node (node (lf 1269899) (lf 1008918473160097856) (lf 1269899) (lf 1269899)) (node (lf 35737416622125) (lf 747678908983590932) (lf 35737416622125) (lf 35737416622125)) (lf 61029942616135) (lf 1035947767908483083)) (node (node (lf 12013707411) (lf 6051162634893771505672) (lf 12013707411) (lf 12013707411)) (node (lf 15235342531) (lf 8191102054232423186464) (lf 15235342531) (lf 15235342531)) (lf 64877763379250) (lf 8265123215508996046876)) (node (node (lf 86321998758028) (lf 7305676339897124077576) (lf 86321998758028) (lf 86321998758028)) (node (lf 8043708269824413548682) (lf 891817186803892286) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3227975) (lf 1008900881645305900))) (node (node (node (lf 1335431) (lf 981896874993221686) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 765688909446594572) (lf 1400875) (lf 1400875)) (lf 122060489244826) (lf 116557292929078)) (node (node (lf 139275) (lf 125351439925312) (lf 139275) (lf 139275)) (node (lf 3959873587) (lf 6125039690877872898070) (lf 3959873587) (lf 3959873587)) (lf 57731273498697) (lf 774704901438930972)) (node (node (lf 85771907383428) (lf 666607517010395144) (lf 85771907383428) (lf 85771907383428)) (node (lf 125908377182403) (lf 891800692518862880) (lf 125908377182403) (lf 125908377182403)) (lf 3252619) (lf 1026915279751774252)) (node (node (lf 10671579287) (lf 8191237149027105013768) (lf 10671579287) (lf 10671579287)) (node (lf 1695823) (lf 999907975236288582) (lf 1695823) (lf 1695823)) (lf 3285391) (lf 1008908577555300404))) (node (node (node (lf 9463472261) (lf 1080987063388209206) (lf 9463472261) (lf 9463472261)) (node (lf 26941055082509) (lf 8781559983183671934988) (lf 26941055082509) (lf 26941055082509)) (lf 1843297) (lf 109960491499584)) (node (node (lf 1433739) (lf 1008916274808094792) (lf 1433739) (lf 1433739)) (node (lf 32438948806682) (lf 792716003158392854) (lf 32438948806682) (lf 32438948806682)) (lf 1876141) (lf 1026906483658752028)) (node (node (lf 2214764553) (lf 6125012661583527231496) (lf 2214764553) (lf 2214764553)) (node (lf 98531217785703672605851654) (lf 792723701350400036) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3293455) (lf 900814488306450476)) (node (node (lf 88521290514576) (lf 5903624713299868942348) (lf 88521290514576) (lf 88521290514576)) (lf 53331750395977) (lf 94567328546860) (lf 1035937872303685684))) (node (node (node (lf 1237127) (lf 8412697184591615311930) (lf 1237127) (lf 1237127)) (node (lf 4228243499) (lf 6125039689778361270292) (lf 4228243499) (lf 4228243499)) (lf 15504023779) (lf 109958276907019)) (node (node (lf 3288604689) (lf 8486484175180238897236) (lf 3288604689) (lf 3288604689)) (node (lf 12819325087) (lf 7305676349792728727578) (lf 12819325087) (lf 12819325087)) (lf 16040911055) (lf 7822320292945868685340)) (node (node (lf 8043618172539944263818) (lf 6493992579054663139336) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 57729259986953) (lf 792726999885283370) (lf 57729259986953) (lf 57729259986953)) (lf 3162411) (lf 7822338316140471222316)) (node (node (lf 15235080355) (lf 6493929530858903093260) (lf 15235080355) (lf 15235080355)) (lf 981901281160872082) (lf 94565113888779) (lf 1008926169741606964)))) (node (node (node (node (lf 286731) (lf 123151745286198) (lf 286731) (lf 286731)) (node (lf 1035923583015338118) (lf 7010501415318493364236) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 15034122440) (lf 9060565044)) (node (node (lf 42334217805837) (lf 1008922871206674496) (lf 42334217805837) (lf 42334217805837)) (node (lf 11216124835161333678096) (lf 765693307493105684) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 4353927054535982596166) (lf 1026943869671735392)) (node (node (lf 14161207443) (lf 7010393326728413020168) (lf 14161207443) (lf 14161207443)) (node (lf 1613893) (lf 7453250305681208459296) (lf 1613893) (lf 1613893)) (lf 15168323762) (lf 8412724189696705167388)) (node (node (lf 2214846487) (lf 8781415865796572561416) (lf 2214846487) (lf 2214846487)) (node (lf 981897982089117834) (lf 8191246189211708604484) (lf 981897982089117834) (lf 981897982089117834)) (lf 3178833) (lf 1035922479409578028))) (node (node (node (lf 1597579) (lf 1080976068271767606) (lf 1597579) (lf 1597579)) (node (lf 90067113590792198824411146) (lf 7453277316283856453644) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 1826911) (lf 126453166161974)) (node (node (lf 647179) (lf 8265060189303468556360) (lf 647179) (lf 647179)) (node (lf 3557179428) (lf 7453205264187376533526) (lf 3557179428) (lf 3557179428)) (lf 13282160193960349040712) (lf 7527046286976412385308)) (node (node (lf 116558702747780) (lf 6051207670890045292552) (lf 116558702747780) (lf 116558702747780)) (node (lf 125908377247941) (lf 87967910199328) (lf 125908377247941) (lf 125908377247941)) (lf 3227913) (lf 900814488306368556)) (node (node (lf 14966579351) (lf 8191246156226359771144) (lf 14966579351) (lf 14966579351)) (node (lf 7449747535) (lf 999910174259544138) (lf 7449747535) (lf 7449747535)) (lf 3187075) (lf 116553870213172))) (node (node (node (lf 10000375941) (lf 981886979388473402) (lf 10000375941) (lf 10000375941)) (node (lf 11879686315) (lf 6124994653782087483412) (lf 11879686315) (lf 11879686315)) (lf 53332622835744) (lf 116557561364544)) (node (node (lf 1695879) (lf 8855464086054305038408) (lf 1695879) (lf 1695879)) (node (lf 102816351084699) (lf 882787997316579350) (lf 102816351084699) (lf 102816351084699)) (lf 62129856929895) (lf 837755296490635292)) (node (node (lf 50031738740763) (lf 7231817306008113594376) (lf 50031738740763) (lf 50031738740763)) (node (lf 127007486173379) (lf 891802891542118436) (lf 127007486173379) (lf 127007486173379)) (lf 3244315) (lf 1008900880973955116)) (node (node (lf 123156108132496) (lf 6493920523659648335884) (lf 123156108132496) (lf 123156108132496)) (lf 101553310987325458780586000) (lf 94567328645164) (lf 981896874993221684))) (node (node (node (lf 4899020805) (lf 8486511182484352008250) (lf 4899020805) (lf 4899020805)) (node (lf 7449600047) (lf 7231844334202947633172) (lf 7449600047) (lf 7449600047)) (lf 15504007331) (lf 1026932871938015243)) (node (node (lf 10805715085) (lf 1008922871877861460) (lf 10805715085) (lf 10805715085)) (node (lf 4362584096) (lf 882790196339834906) (lf 4362584096) (lf 4362584096)) (lf 62129856913489) (lf 8855337961075482624028)) (node (node (lf 18143888236565) (lf 8191093033839028895752) (lf 18143888236565) (lf 18143888236565)) (node (lf 57729796874249) (lf 8191264189316566958122) (lf 57729796874249) (lf 57729796874249)) (lf 3309867) (lf 8855355984270085161004)) (node (node (lf 55528894341157) (lf 6125012663782550487052) (lf 55528894341157) (lf 55528894341157)) (lf 46734747664404) (lf 9328574516) (lf 1080983764853276724)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918844280247222326) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1450151) (lf 7453232280287582666764) (lf 1450151) (lf 1450151)) (lf 51683154083866) (lf 131950724382772)) (node (node (lf 95118293082253) (lf 1008926169741606976) (lf 95118293082253) (lf 95118293082253)) (node (lf 16174686381) (lf 882786897804951572) (lf 16174686381) (lf 16174686381)) (lf 131407143297191) (lf 1035953265466703883)) (node (node (lf 1220629) (lf 630578719991365640) (lf 1220629) (lf 1220629)) (node (lf 55531042054213) (lf 792721500716531744) (lf 55531042054213) (lf 55531042054213)) (lf 16040845503) (lf 8486529180390187106332)) (node (node (lf 6375596059) (lf 792708306576998408) (lf 6375596059) (lf 6375596059)) (node (lf 42336231399437) (lf 999906875724660804) (lf 42336231399437) (lf 42336231399437)) (lf 3277151) (lf 116553870131252))) (node (node (node (lf 7158066364012550996100) (lf 116555346772022) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 783720904639398026) (lf 7453367388276404027404) (lf 783720904639398026) (lf 783720904639398026)) (lf 12913153249393756454942) (lf 131950724382774)) (node (node (lf 647215) (lf 8265096218100487585864) (lf 647215) (lf 647215)) (node (lf 531458844581576742) (lf 8781370837496880168982) (lf 531458844581576742) (lf 531458844581576742)) (lf 60480320979018) (lf 8486276978811053899804)) (node (node (lf 450583) (lf 7010438362724686807048) (lf 450583) (lf 450583)) (node (lf 7822338331541218279556) (lf 7010528450110397169700) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 3195149) (lf 1008900880973873196)) (node (node (lf 6509830175) (lf 8191264170624869285896) (lf 6509830175) (lf 6509830175)) (node (lf 6375989319) (lf 130849266532432) (lf 6375989319) (lf 6375989319)) (lf 85771235524636) (lf 126450682822708))) (node (node (node (lf 13221666949) (lf 8043681238323460374586) (lf 13221666949) (lf 13221666949)) (node (lf 11611185293) (lf 5903651739295679725588) (lf 11611185293) (lf 11611185293)) (lf 15101313184) (lf 918844284206678088)) (node (node (lf 7600842271574581133446) (lf 8265096220299510841420) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 102816283967642) (lf 82470352060438) (lf 102816283967642) (lf 102816283967642)) (lf 110620845065368920025317422) (lf 1080949679992520732)) (node (node (lf 102815008792731) (lf 693629116385280008) (lf 102815008792731) (lf 102815008792731)) (node (lf 1035941177416278150) (lf 882796793409601574) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 3195173) (lf 1080958476085624876)) (node (node (lf 2885984291) (lf 7453151215494289850380) (lf 2885984291) (lf 2885984291)) (lf 696403) (lf 954857688331354156) (lf 112157300195380))) (node (node (node (lf 13490069641) (lf 981894675969933376) (lf 13490069641) (lf 13490069641)) (node (lf 16040468655) (lf 8191075026037589147668) (lf 16040468655) (lf 16040468655)) (lf 57181383442500) (lf 1080976068271767563)) (node (node (lf 11879587985) (lf 1026940568922259546) (lf 11879587985) (lf 11879587985)) (node (lf 4765294659) (lf 7231862355198526914592) (lf 4765294659) (lf 4765294659)) (lf 62129789796432) (lf 8412634117704157593628)) (node (node (lf 17594132414484) (lf 7010510420318724866056) (lf 17594132414484) (lf 17594132414484)) (node (lf 110514207752328) (lf 882802290967740464) (lf 110514207752328) (lf 110514207752328)) (lf 3244337) (lf 8855392013067104190508)) (node (node (lf 15369281699) (lf 7453178237092054122508) (lf 15369281699) (lf 15369281699)) (lf 14295802005) (lf 109960223064116) (lf 1080987063388209204)))) (node (node (node (node (lf 1335429) (lf 1026930672914726966) (lf 1335429) (lf 1335429)) (node (lf 11879620745) (lf 7305676342096147333132) (lf 11879620745) (lf 11879620745)) (lf 122610245066907) (lf 109955995058183)) (node (node (lf 7526974222789667537028) (lf 1026943867054456896) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1466419) (lf 909808495569223700) (lf 1466419) (lf 1466419)) (lf 127008761233574) (lf 126453166194790)) (node (node (lf 5704687637) (lf 7010429355525432049672) (lf 5704687637) (lf 5704687637)) (node (lf 97926681079912863791333380) (lf 7453367399271520305184) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15973728446) (lf 918828887084269612)) (node (node (lf 10805829787) (lf 855758701360300040) (lf 10805829787) (lf 10805829787)) (node (lf 42336164282380) (lf 909835981749305414) (lf 42336164282380) (lf 42336164282380)) (lf 3309929) (lf 131948911968308))) (node (node (node (lf 4630585349) (lf 119853881704502) (lf 4630585349) (lf 4630585349)) (node (lf 1417261) (lf 891789697402585100) (lf 1417261) (lf 1417261)) (lf 15101321375) (lf 1080966174479351866)) (node (node (lf 1302673) (lf 8265123239698251857992) (lf 1302673) (lf 1302673)) (node (lf 34638576050203) (lf 738672809240461334) (lf 34638576050203) (lf 34638576050203)) (lf 1974501) (lf 900805692213329948)) (node (node (lf 10604437638) (lf 675614716265152520) (lf 10604437638) (lf 10604437638)) (node (lf 8412670172896167501956) (lf 8191120070829955956772) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 3162383) (lf 8043618180232095678508)) (node (node (lf 6509830161) (lf 999873891047030792) (lf 6509830161) (lf 6509830161)) (lf 16040714443) (lf 981870490002604060) (lf 954873077803057204))) (node (node (node (lf 188423) (lf 8855337977568157040698) (lf 188423) (lf 188423)) (node (lf 3288719399) (lf 693635711844433940) (lf 3288719399) (lf 3288719399)) (lf 6778806339) (lf 1026930672914726919)) (node (node (lf 3288473613) (lf 8412724216084984234060) (lf 3288473613) (lf 3288473613)) (node (lf 96111964126363120197550110) (lf 720660608143589402) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 132507192058063) (lf 1026906483658850332)) (node (node (lf 120409073885339) (lf 7453205256490795139080) (lf 120409073885339) (lf 120409073885339)) (node (lf 57729259987013) (lf 8781559997477323096102) (lf 57729259987013) (lf 57729259987013)) (lf 3227943) (lf 8265042159511796252716)) (node (node (lf 12013838499) (lf 8781316788803793485836) (lf 12013838499) (lf 12013838499)) (lf 14295916739) (lf 1008900883859898412) (lf 1026937269984591924))) (node (node (node (lf 221195) (lf 109958276907072) (lf 221195) (lf 221195)) (node (lf 12819226791) (lf 6493992585651732906004) (lf 12819226791) (lf 12819226791)) (lf 15369789637) (lf 116557293109332)) (node (node (lf 1812111379) (lf 5460866824533992112136) (lf 1812111379) (lf 1812111379)) (node (lf 14161584323) (lf 6272640670563140157472) (lf 14161584323) (lf 14161584323)) (lf 16175186096) (lf 8412670146501176623132)) (node (node (lf 88521223348365) (lf 8191102041038283653128) (lf 88521223348365) (lf 88521223348365)) (node (lf 99739700883462732043010058) (lf 7305793463174249873470) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3350935) (lf 981879283881033772)) (node (node (lf 1026915284114751620) (lf 6125039685380314759180) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 64877494943814) (lf 116557292929076) (lf 102258876825654))))) (node (node (node (node (node (lf 155653) (lf 112155286831158) (lf 155653) (lf 155653)) (node (lf 88859811120685952352403462) (lf 720652911562194956) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1843413) (lf 123154631229492)) (node (node (lf 1400971) (lf 1026932871938015296) (lf 1400971) (lf 1400971)) (node (lf 62126769446957) (lf 6494019607249497178132) (lf 62126769446957) (lf 62126769446957)) (lf 61029942616103) (lf 1080983766665396314)) (node (node (lf 14161191059) (lf 6124949611188743929864) (lf 14161191059) (lf 14161191059)) (node (lf 14161633475) (lf 747685506053357600) (lf 14161633475) (lf 14161633475)) (lf 1859795) (lf 8412697168098940895260)) (node (node (lf 87971467526284) (lf 7453250292487068925960) (lf 87971467526284) (lf 87971467526284)) (node (lf 927853687049044106) (lf 104460584615998) (lf 927853687049044106) (lf 927853687049044106)) (lf 3293511) (lf 8855446056262632734764))) (node (node (node (lf 1597575) (lf 1008918473160097846) (lf 1597575) (lf 1597575)) (node (lf 58827831877675) (lf 8781415867995595816972) (lf 58827831877675) (lf 58827831877675)) (lf 122060489179290) (lf 123154362794038)) (node (node (lf 385041) (lf 1080989262411497536) (lf 385041) (lf 385041)) (node (lf 12550824099) (lf 6493974572352735019030) (lf 12550824099) (lf 12550824099)) (lf 62129454243913) (lf 6862963500321660567580)) (node (node (lf 116558702747794) (lf 666607518621007880) (lf 116558702747794) (lf 116558702747794)) (node (lf 112713432342661) (lf 891800694129475616) (lf 112713432342661) (lf 112713432342661)) (lf 3260675) (lf 1035922479140732972)) (node (node (lf 12819095707) (lf 882780300735184904) (lf 12819095707) (lf 12819095707)) (node (lf 5436465227) (lf 108858631127110) (lf 5436465227) (lf 5436465227)) (lf 3309935) (lf 1080966172666970164))) (node (node (node (lf 10000343173) (lf 126450951569462) (lf 10000343173) (lf 10000343173)) (node (lf 26391299309580) (lf 76972793921548) (lf 26391299309580) (lf 26391299309580)) (lf 53332689952801) (lf 112155286831115)) (node (node (lf 1695883) (lf 8855446071655795523656) (lf 1695883) (lf 1695883)) (node (lf 105015911276715) (lf 7305793441184017317910) (lf 105015911276715) (lf 105015911276715)) (lf 1679533) (lf 1035913683047710748)) (node (node (lf 2147663892) (lf 6272586614173472079880) (lf 2147663892) (lf 2147663892)) (node (lf 113812943986883) (lf 7305793448880598712356) (lf 113812943986883) (lf 113812943986883)) (lf 3326223) (lf 918828887084367916)) (node (node (lf 1008894837821505680) (lf 6051198665889813790732) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 62127843418185) (lf 94567060127788) (lf 109958276907060))) (node (node (node (lf 1368199) (lf 8486484160886587736122) (lf 1368199) (lf 1368199)) (node (lf 7449468971) (lf 6272613642368306118676) (lf 7449468971) (lf 7449468971)) (lf 15369789635) (lf 1080973871060746312)) (node (node (lf 5436088337) (lf 981901274113589332) (lf 5436088337) (lf 5436088337)) (node (lf 105015844126878) (lf 7453250302382673575962) (lf 105015844126878) (lf 105015844126878)) (lf 16040911023) (lf 8265042150715703230492)) (node (node (lf 8043618171440365453450) (lf 7010501413119470108680) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 57729796874309) (lf 7453367404769078444074) (lf 57729796874309) (lf 57729796874309)) (lf 3195179) (lf 8043699245025388494892)) (node (node (lf 12013887651) (lf 7231799293808627335180) (lf 12013887651) (lf 12013887651)) (lf 1744981) (lf 94567328989228) (lf 1026940568519524404)))) (node (node (node (node (lf 548875) (lf 125351036977206) (lf 548875) (lf 548875)) (node (lf 11879637157) (lf 7305649320498383061004) (lf 11879637157) (lf 11879637157)) (lf 1794139) (lf 7113965579)) (node (node (lf 80999653353768227677749252) (lf 1026937269984591936) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 132503030849709) (lf 792714905257377812) (lf 132503030849709) (lf 132503030849709)) (lf 131407143526599) (lf 1035951068658057312)) (node (node (lf 12013756563) (lf 7231754255613330292744) (lf 12013756563) (lf 12013756563)) (node (lf 55530505150531) (lf 765699902952259616) (lf 55530505150531) (lf 55530505150531)) (lf 974951) (lf 8486511165991677591580)) (node (node (lf 4228128799) (lf 7010555456314998652936) (lf 4228128799) (lf 4228128799)) (node (lf 1679437) (lf 891820485338775620) (lf 1679437) (lf 1679437)) (lf 3244369) (lf 4295409716))) (node (node (node (lf 1335443) (lf 981901273039798326) (lf 1335443) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 792710507210866700) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 6510338139) (lf 9060565046)) (node (node (lf 385031) (lf 8486421118188385828936) (lf 385031) (lf 385031)) (node (lf 3557179412) (lf 720658409120333846) (lf 3557179412) (lf 3557179412)) (lf 1621357445551800392) (lf 7822194192156302082076)) (node (node (lf 188435) (lf 6124994647185017716744) (lf 188435) (lf 188435)) (node (lf 117111747289221) (lf 1071944679627030560) (lf 117111747289221) (lf 117111747289221)) (lf 3293449) (lf 918828887084285996)) (node (node (lf 14966841503) (lf 891787499989942280) (lf 14966841503) (lf 14966841503)) (node (lf 5302214727) (lf 111057654382666) (lf 5302214727) (lf 5302214727)) (lf 3219847) (lf 119852807749684))) (node (node (node (lf 11074117765) (lf 1008908577555349562) (lf 11074117765) (lf 11074117765)) (node (lf 11611234469) (lf 7305586274501646270484) (lf 11611234469) (lf 11611234469)) (lf 53332622835744) (lf 119856096297024)) (node (node (lf 1433759) (lf 1035937872572366920) (lf 1433759) (lf 1433759)) (node (lf 104466155454634) (lf 891795194960723990) (lf 104466155454634) (lf 104466155454634)) (lf 62129856929871) (lf 954848888547098652)) (node (node (lf 50031738707987) (lf 7305604282303086018568) (lf 50031738707987) (lf 50031738707987)) (node (lf 927851487757353094) (lf 891802893152731172) (lf 927851487757353094) (lf 927851487757353094)) (lf 3277083) (lf 1026915279751872556)) (node (node (lf 123156108116112) (lf 7010429357724455305228) (lf 123156108116112) (lf 123156108116112)) (lf 101553901283135817486237712) (lf 900814488306286603) (lf 1008918473160097844))) (node (node (node (lf 9740205138888510980100) (lf 8855446063959214129210) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879702699) (lf 7305631310497920057364) (lf 11879702699) (lf 11879702699)) (lf 1035953273856082082) (lf 1026932874555457612)) (node (node (lf 11879456909) (lf 8855446078252865290324) (lf 11879456909) (lf 11879456909)) (node (lf 35738289045536) (lf 84669375315994) (lf 35738289045536) (lf 35738289045536)) (lf 62129856913457) (lf 7822338307344378200092)) (node (node (lf 18143888236557) (lf 738665112659066888) (lf 18143888236557) (lf 18143888236557)) (node (lf 13490512069) (lf 909820590197129258) (lf 13490512069) (lf 13490512069)) (lf 3326251) (lf 8043735273822407524396)) (node (node (lf 10773132750418740527108) (lf 6272586616372495335436) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 5704810516) (lf 102263909990452) (lf 1026943867054456884)))) (node (node (node (node (lf 1106053) (lf 954873077803057206) (lf 1106053) (lf 1106053)) (node (lf 11879637129) (lf 747674510937079820) (lf 11879637129) (lf 11879637129)) (lf 51683154018330) (lf 102263909990454)) (node (node (lf 112710479126669) (lf 1026940568519524416) (lf 112710479126669) (lf 112710479126669)) (node (lf 132503030833297) (lf 891794095449096212) (lf 132503030833297) (lf 132503030833297)) (lf 130857387704518) (lf 125351439925259)) (node (node (lf 29139004465171) (lf 5534689829625983565832) (lf 29139004465171) (lf 29139004465171)) (node (lf 55531042086981) (lf 792721502327144480) (lf 55531042086981) (lf 55531042086981)) (lf 1949918) (lf 8855464061865049227292)) (node (node (lf 4228112407) (lf 792708308187611144) (lf 4228112407) (lf 4228112407)) (node (lf 44535388872717) (lf 107759119499332) (lf 44535388872717) (lf 44535388872717)) (lf 3318163) (lf 119852807667764))) (node (node (node (lf 1089541) (lf 1080980466318344246) (lf 1089541) (lf 1089541)) (node (lf 837765199746654346) (lf 882782498147827724) (lf 837765199746654346) (lf 837765199746654346)) (lf 15101321435) (lf 900822189384204346)) (node (node (lf 81605370723245044590002182) (lf 8412670170690432434248) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 531458844581576726) (lf 6272631657866327261206) (lf 531458844581576726) (lf 531458844581576726)) (lf 60480320978986) (lf 774704904928591900)) (node (node (lf 86871553228934) (lf 7231799291609604079624) (lf 86871553228934) (lf 86871553228934)) (node (lf 8412634141899923931268) (lf 7305676355290286866468) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 3244301) (lf 1026915279751790636)) (node (node (lf 4362346525) (lf 909801898499457032) (lf 4362346525) (lf 4362346525)) (lf 7449731143) (lf 85771235541020) (lf 7114063924))) (node (node (node (lf 13221798021) (lf 8265042167208377647162) (lf 13221798021) (lf 13221798021)) (node (lf 792728653582860428) (lf 6272586620770541846548) (lf 792728653582860428) (lf 792728653582860428)) (lf 1859683) (lf 954873081225707592)) (node (node (lf 1187857) (lf 8265123241897275113548) (lf 1187857) (lf 1187857)) (node (lf 1564735) (lf 6272613645666841002010) (lf 1564735) (lf 1564735)) (lf 13503521126143666798638) (lf 900805692213428252)) (node (node (lf 120407194837147) (lf 6125039683181291503624) (lf 120407194837147) (lf 120407194837147)) (node (lf 1035941177349128326) (lf 7453376409769309945894) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 3227941) (lf 7527172396562072010796)) (node (node (lf 2886000675) (lf 666609716033650700) (lf 2886000675) (lf 2886000675)) (lf 6107603027) (lf 981879282806915083) (lf 1080976068271767604))) (node (node (node (lf 900799099506311300) (lf 1008916274136809536) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11745452199) (lf 720657311219318804) (lf 11745452199) (lf 11745452199)) (lf 57181383442468) (lf 1008922873824018516)) (node (node (lf 792721505079361672) (lf 1035947768177016922) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 5033746499) (lf 7305649331493499338784) (lf 5033746499) (lf 5033746499)) (lf 62129789796400) (lf 8855355975473992138780)) (node (node (lf 88521223397525) (lf 7305658325498614562824) (lf 88521223397525) (lf 88521223397525)) (node (lf 1663051) (lf 891809488611885104) (lf 1663051) (lf 1663051)) (lf 3309873) (lf 8265123224305089069100)) (node (node (lf 11611185285) (lf 693631313797922828) (lf 11611185285) (lf 11611185285)) (lf 117112082825364) (lf 109960491499572) (lf 125351439925300)))) (node (node (node (node (lf 1597573) (lf 109958276907062) (lf 1597573) (lf 1597573)) (node (lf 1351817) (lf 7453250294686092181516) (lf 1351817) (lf 1351817)) (lf 122610245001371) (lf 109960223064118)) (node (node (lf 7527046280383705464964) (lf 1035951066443415616) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3691421747) (lf 81370840432660) (lf 3691421747) (lf 3691421747)) (lf 130857387475110) (lf 1080990361923141643)) (node (node (lf 46732801187861) (lf 7231790284410349322248) (lf 46732801187861) (lf 46732801187861)) (node (lf 112713432342723) (lf 882793493264105504) (lf 112713432342723) (lf 112713432342723)) (lf 3187075) (lf 954857684640104492)) (node (node (lf 10805829783) (lf 7305793433487435923464) (lf 10805829783) (lf 10805829783)) (node (lf 13758980237) (lf 8191264204709729747014) (lf 13758980237) (lf 13758980237)) (lf 3342697) (lf 102258876825652))) (node (node (node (lf 2483134469) (lf 1080983764853276726) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131685) (lf 891789699013197836) (lf 26941055131685) (lf 26941055131685)) (lf 14967070927) (lf 109955995140103)) (node (node (lf 1433745) (lf 8412697192288196706376) (lf 1433745) (lf 1433745)) (node (lf 32439015923739) (lf 747680008495218710) (lf 32439015923739) (lf 32439015923739)) (lf 1974477) (lf 918820090991247388)) (node (node (lf 2214780949) (lf 675614717875765256) (lf 2214780949) (lf 2214780949)) (node (lf 1630279) (lf 765702103586127908) (lf 1630279) (lf 1630279)) (lf 3211535) (lf 8264979109117012951084)) (node (node (lf 6510092321) (lf 1071931485487693832) (lf 6510092321) (lf 6510092321)) (lf 14966972615) (lf 1026906486276390940) (lf 981894675969933364))) (node (node (node (lf 319495) (lf 8265060181606887161914) (lf 319495) (lf 319495)) (node (lf 4228259887) (lf 693635713455046676) (lf 4228259887) (lf 4228259887)) (lf 7181492323) (lf 1026930675263766600)) (node (node (lf 5435957261) (lf 1026932872340865100) (lf 5435957261) (lf 5435957261)) (node (lf 11732417495893667069982) (lf 720660609754202138) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 132507192058031) (lf 1035913683047809052)) (node (node (lf 120409073868947) (lf 720650712538939400) (lf 120409073868947) (lf 120409073868947)) (node (lf 40136939708425) (lf 91266445082662) (lf 40136939708425) (lf 40136939708425)) (lf 3260711) (lf 8412616112101741101100)) (node (node (lf 15235063971) (lf 5903633720499123699724) (lf 15235063971) (lf 15235063971)) (lf 14295916691) (lf 1026915279751708683) (lf 1035944469373550644))) (node (node (node (lf 352267) (lf 1080973869248479296) (lf 352267) (lf 352267)) (node (lf 16040452263) (lf 7453223277486374420500) (lf 16040452263) (lf 16040452263)) (lf 15369543845) (lf 116555346771979)) (node (node (lf 1812127763) (lf 5534653800828964536328) (lf 1812127763) (lf 1812127763)) (node (lf 15235326147) (lf 7231871362397781671968) (lf 15235326147) (lf 15235326147)) (lf 811091) (lf 8486457122796149047324)) (node (node (lf 720662262378037388) (lf 8781397851398063046664) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 99740291233317385788735498) (lf 882809985938522174) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3178821) (lf 8855419034664868462636)) (node (node (lf 1368103) (lf 6272613637970259607564) (lf 1368103) (lf 1368103)) (lf 64877494943766) (lf 116557561364532) (lf 900822184887795766))))) (node (node (node (node (node (lf 286725) (lf 116553870213174) (lf 286725) (lf 286725)) (node (lf 15503515811) (lf 720652913172807692) (lf 15503515811) (lf 15503515811)) (lf 1745097) (lf 125351036878859)) (node (node (lf 1663115) (lf 1080976068271767616) (lf 1663115) (lf 1663115)) (node (lf 11215908654132681342992) (lf 7453250299084138692628) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 57731273252903) (lf 1026943867054456839)) (node (node (lf 10403111059) (lf 6272523563778688778248) (lf 10403111059) (lf 10403111059)) (node (lf 15235375299) (lf 7231889376796291186720) (lf 15235375299) (lf 15235375299)) (lf 1859763) (lf 8486484144393913319452)) (node (node (lf 1302559) (lf 765686708812726280) (lf 1302559) (lf 1302559)) (node (lf 981897982156300426) (lf 7453376426261984362564) (lf 981897982156300426) (lf 981897982156300426)) (lf 3162443) (lf 8486529189186280128556))) (node (node (node (lf 1204363) (lf 1035940071326974006) (lf 1204363) (lf 1204363)) (node (lf 58827831894059) (lf 7010555458514021908492) (lf 58827831894059) (lf 58827831894059)) (lf 120410617757850) (lf 125353654517814)) (node (node (lf 253963) (lf 7822338331533634011208) (lf 253963) (lf 253963)) (node (lf 12550824083) (lf 7010483406417541988374) (lf 12550824083) (lf 12550824083)) (lf 62129454227529) (lf 774704902110019612)) (node (node (lf 116558232961156) (lf 5682272789415183171592) (lf 116558232961156) (lf 116558232961156)) (node (lf 125908377215173) (lf 8781541979780278698016) (lf 125908377215173) (lf 125908377215173)) (lf 3318163) (lf 94565113954348)) (node (node (lf 14966579355) (lf 7453376393276635529224) (lf 14966579355) (lf 14966579355)) (node (lf 5436465223) (lf 999907975907491910) (lf 5436465223) (lf 5436465223)) (lf 3342703) (lf 109955995140148))) (node (node (node (lf 11074084997) (lf 900822184887844922) (lf 11074084997) (lf 11074084997)) (node (lf 24741830492172) (lf 5682272796012252938260) (lf 24741830492172) (lf 24741830492172)) (lf 6510329936) (lf 112159514787904)) (node (node (lf 1302663) (lf 8486529204579442917448) (lf 1302663) (lf 1302663)) (node (lf 105015911276699) (lf 7453367393773962166294) (lf 105015911276699) (lf 105015911276699)) (lf 131956697825452) (lf 85769020932124)) (node (node (lf 1269787) (lf 6493947543058389352456) (lf 1269787) (lf 1269787)) (node (lf 127007083520195) (lf 882795692287361060) (lf 127007083520195) (lf 127007083520195)) (lf 3162395) (lf 954857684640202796)) (node (node (lf 123156108132508) (lf 6124985642184786214924) (lf 123156108132508) (lf 123156108132508)) (lf 62128917192781) (lf 94567328563244) (lf 1080973869248479284))) (node (node (node (lf 1630343) (lf 981886980462428218) (lf 1630343) (lf 1630343)) (node (lf 4228243495) (lf 6493974571253223391252) (lf 4228243495) (lf 4228243495)) (lf 15369789603) (lf 954875280248963148)) (node (node (lf 5436219409) (lf 8855419056655101018196) (lf 5436219409) (lf 5436219409)) (node (lf 35738356162593) (lf 765696604417376282) (lf 35738356162593) (lf 35738356162593)) (lf 1080995317645164718) (lf 8412616103305648078876)) (node (node (lf 8043618172539877081226) (lf 7305649318299359805448) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 44535120437257) (lf 882798992432857130) (lf 44535120437257) (lf 44535120437257)) (lf 3244331) (lf 8265060173910305767468)) (node (node (lf 15235113123) (lf 7453160222693544607756) (lf 15235113123) (lf 15235113123)) (lf 5704925252) (lf 1080958476085461003) (lf 1035947767908483124)))) (node (node (node (node (lf 286739) (lf 7114063926) (lf 286739) (lf 286739)) (node (lf 1368229) (lf 7453223273088327909388) (lf 1368229) (lf 1368229)) (lf 52232909840411) (lf 9329000500)) (node (node (lf 81000833945388945089052676) (lf 1035944469373550656) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16174686383) (lf 7453367392674450538516) (lf 16174686383) (lf 16174686383)) (lf 131407143526567) (lf 1035951066443415563)) (node (node (lf 14161240211) (lf 7305541231908302716936) (lf 14161240211) (lf 14161240211)) (node (lf 46734412161093) (lf 7231916398394055458848) (lf 46734412161093) (lf 46734412161093)) (lf 7986798647) (lf 1008892085552283676)) (node (node (lf 2080595991) (lf 7305703361494888349704) (lf 2080595991) (lf 2080595991)) (node (lf 44535388921925) (lf 909834882237677636) (lf 44535388921925) (lf 44535388921925)) (lf 3342673) (lf 109955995058228))) (node (node (node (lf 1597587) (lf 1008922871206674486) (lf 1597587) (lf 1597587)) (node (lf 102816082665643) (lf 7453340366678639755276) (lf 102816082665643) (lf 102816082665643)) (lf 53332690034767) (lf 9329000502)) (node (node (lf 385055) (lf 918844282260521032) (lf 385055) (lf 385055)) (node (lf 29140413874196) (lf 8191075027137100775446) (lf 29140413874196) (lf 29140413874196)) (lf 61030076604459) (lf 8264916049926136627228)) (node (node (lf 3691241495) (lf 6272568599774962565128) (lf 3691241495) (lf 3691241495)) (node (lf 125908377182341) (lf 1071944679627227168) (lf 125908377182341) (lf 125908377182341)) (lf 3326217) (lf 954857684640120876)) (node (node (lf 1318945) (lf 8781541966586139164680) (lf 1318945) (lf 1318945)) (node (lf 6375989323) (lf 1071967769371410506) (lf 6375989323) (lf 6375989323)) (lf 774704907143184412) (lf 123151745286196))) (node (node (node (lf 13221601413) (lf 7527172404258653405242) (lf 13221601413) (lf 13221601413)) (node (lf 11611234445) (lf 675621313334919188) (lf 11611234445) (lf 11611234445)) (lf 6510215200) (lf 125351036977163)) (node (node (lf 1695903) (lf 1080973869248757832) (lf 1695903) (lf 1695903)) (node (lf 104466155454618) (lf 891795196571336726) (lf 104466155454618) (lf 104466155454618)) (lf 62129856929839) (lf 981870486713974812)) (node (node (lf 85231410240267290920763402) (lf 7453178234893030866952) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8486430125394151096454) (lf 90166933454884) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 3293467) (lf 1035922479140831276)) (node (node (lf 1335331) (lf 7231790286609372577804) (lf 1335331) (lf 1335331)) (lf 101553901350691461298454544) (lf 918828887084204043) (lf 1026932871938015284))) (node (node (node (lf 9731907717) (lf 918844280247222336) (lf 9731907717) (lf 9731907717)) (node (lf 11879702695) (lf 7453205263087864905748) (lf 11879702695) (lf 11879702695)) (lf 1876069) (lf 1035940071326973963)) (node (node (lf 10805715081) (lf 8412724223781565628506) (lf 10805715081) (lf 10805715081)) (node (lf 4362469408) (lf 6125057710773940551712) (lf 4362469408) (lf 4362469408)) (lf 62129856716849) (lf 8043699236229295472668)) (node (node (lf 15944730714125) (lf 6272640657369000624136) (lf 15944730714125) (lf 15944730714125)) (node (lf 13490512009) (lf 7305793455477668479024) (lf 13490512009) (lf 13490512009)) (lf 3178801) (lf 8265096202707324796972)) (node (node (lf 10773348923200854310916) (lf 7231817308207136849932) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 14295916741) (lf 9060220980) (lf 1035951066443415604)))) (node (node (node (node (lf 1138821) (lf 981894675969933366) (lf 1138821) (lf 1138821)) (node (lf 1368201) (lf 7010528436916257636364) (lf 1368201) (lf 1368201)) (lf 50033282596890) (lf 9060220982)) (node (node (lf 112710479093893) (lf 119853881704512) (lf 112710479093893) (lf 112710479093893)) (node (lf 16174686353) (lf 891794097059708948) (lf 16174686353) (lf 16174686353)) (lf 130857387704486) (lf 1080989262411497483)) (node (node (lf 3557007381) (lf 5682263782215928414216) (lf 3557007381) (lf 3557007381)) (node (lf 46734412128261) (lf 8781442900588476366880) (lf 46734412128261) (lf 46734412128261)) (lf 1949886) (lf 8855473069064303984668)) (node (node (lf 6375596055) (lf 7305766411889671651336) (lf 6375596055) (lf 6375596055)) (node (lf 43985633099844) (lf 999906876395864132) (lf 43985633099844) (lf 43985633099844)) (lf 3342687) (lf 123151745204276))) (node (node (node (lf 872488965) (lf 1008926169741606966) (lf 872488965) (lf 872488965)) (node (lf 837764100167843978) (lf 882782499758440460) (lf 837764100167843978) (lf 837764100167843978)) (lf 123710025195679) (lf 954865384912748602)) (node (node (lf 1187979) (lf 954873079279550536) (lf 1187979) (lf 1187979)) (node (lf 531454995955236886) (lf 6493992586751244533782) (lf 531454995955236886) (lf 531454995955236886)) (lf 60480320782378) (lf 85765531271196)) (node (node (lf 86871553228934) (lf 7305586267904576503816) (lf 86871553228934) (lf 86871553228934)) (node (lf 8412670170696942895236) (lf 7453250307880231714852) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 3260685) (lf 1035922479140749356)) (node (node (lf 6509830173) (lf 999873890375827464) (lf 6509830173) (lf 6509830173)) (lf 13893198023) (lf 918820095219302428) (lf 131948912050228))) (node (node (node (lf 1105927) (lf 8412616119798322495546) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 7231817312605183361044) (lf 1433647) (lf 1433647)) (lf 6913040483) (lf 981894679258415176)) (node (node (lf 1140957193) (lf 8412697194487219961932) (lf 1140957193) (lf 1140957193)) (node (lf 35738356244535) (lf 7231844337501482516506) (lf 35738356244535) (lf 35738356244535)) (lf 13503521126143398363182) (lf 954848888547180572)) (node (node (lf 102814874558611) (lf 7231844327605877866504) (lf 102814874558611) (lf 102814874558611)) (node (lf 1646665) (lf 891803992664358950) (lf 1646665) (lf 1646665)) (lf 3162407) (lf 7822320301741961707564)) (node (node (lf 11208532131) (lf 8191020978444014092300) (lf 11208532131) (lf 11208532131)) (lf 745555) (lf 981879286095626284) (lf 981901273039798324))) (node (node (node (lf 1138699) (lf 1026930672914726976) (lf 1138699) (lf 1138699)) (node (lf 12819226795) (lf 8781370836397368541204) (lf 12819226795) (lf 12819226795)) (lf 55531914428452) (lf 1008922871206674443)) (node (node (lf 1204243) (lf 1026943867457142880) (lf 1204243) (lf 1204243)) (node (lf 13356277955) (lf 738678305187987488) (lf 13356277955) (lf 13356277955)) (lf 62129789599792) (lf 8043735265026314502172)) (node (node (lf 88521223397517) (lf 7453232278088559411208) (lf 88521223397517) (lf 88521223397517)) (node (lf 58829979623499) (lf 891809490222497840) (lf 58829979623499) (lf 58829979623499)) (lf 3277119) (lf 8412697176895033917484)) (node (node (lf 15369347237) (lf 693631315408535564) (lf 15369347237) (lf 15369347237)) (lf 6376022087) (lf 112155286732811) (lf 126450951569460)))) (node (node (node (node (lf 1138823) (lf 1080973869248479286) (lf 1138823) (lf 1138823)) (node (lf 1450121) (lf 765688907835981836) (lf 1450121) (lf 1450121)) (lf 120410684874907) (lf 109960491499574)) (node (node (lf 7527046286980976582794) (lf 123152416636992) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3959857203) (lf 1071938082557460500) (lf 3959857203) (lf 3959857203)) (lf 1071983720075411622) (lf 131948912394251)) (node (node (lf 117108525670547) (lf 7305577260705321746440) (lf 117108525670547) (lf 117108525670547)) (node (lf 125907571876035) (lf 882793494874718240) (lf 125907571876035) (lf 125907571876035)) (lf 3195139) (lf 981879282806980652)) (node (node (lf 12819112095) (lf 7453367386077380771848) (lf 12819112095) (lf 12819112095)) (node (lf 13758931085) (lf 909835983359918150) (lf 13758931085) (lf 13758931085)) (lf 3162479) (lf 900822184887795764))) (node (node (node (lf 2483200005) (lf 1026943867054456886) (lf 2483200005) (lf 2483200005)) (node (lf 26941055131661) (lf 909804095912099852) (lf 26941055131661) (lf 26941055131661)) (lf 14967070879) (lf 109960223064128)) (node (node (lf 1695889) (lf 8855419050058031251528) (lf 1695889) (lf 1695889)) (node (lf 34088820293674) (lf 6494019608349008805910) (lf 34088820293674) (lf 34088820293674)) (lf 1974445) (lf 981870486713958428)) (node (node (lf 1543675913) (lf 8781325793804024987656) (lf 1543675913) (lf 1543675913)) (node (lf 56630151028807) (lf 7010555471708161441828) (lf 56630151028807) (lf 56630151028807)) (lf 3244303) (lf 8412553061706957799468)) (node (node (lf 123705863954589) (lf 5534689831825006821388) (lf 123705863954589) (lf 123705863954589)) (lf 16040714439) (lf 94567060111404) (lf 1008916274136809524))) (node (node (node (lf 581639) (lf 8855355991966666555450) (lf 581639) (lf 581639)) (node (lf 7449485359) (lf 8781343814799604269076) (lf 7449485359) (lf 7449485359)) (lf 7181459523) (lf 1026930672914726923)) (node (node (lf 3288473609) (lf 8265123246295321624660) (lf 3288473609) (lf 3288473609)) (node (lf 11732412989545260630046) (lf 6272631660065350516762) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 16175194319) (lf 85769021030428)) (node (node (lf 6862900449933387776138) (lf 720650714149552136) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 57729796874311) (lf 7010555475006696325162) (lf 57729796874311) (lf 57729796874311)) (lf 3309863) (lf 900814490588217388)) (node (node (lf 11476983971) (lf 6051207673089068548108) (lf 11476983971) (lf 11476983971)) (lf 14698569923) (lf 1026915282369413164) (lf 116555346772020))) (node (node (node (lf 614411) (lf 954875276826345536) (lf 614411) (lf 614411)) (node (lf 16040583343) (lf 738671708118220820) (lf 16040583343) (lf 16040583343)) (lf 125909249589412) (lf 1008926172627337306)) (node (node (lf 10134659219) (lf 5682227753418909384712) (lf 10134659219) (lf 10134659219)) (node (lf 13624729795) (lf 7305658338692754096160) (lf 13624729795) (lf 13624729795)) (lf 811059) (lf 954848890023739420)) (node (node (lf 87971467575444) (lf 6494019600652427411464) (lf 87971467575444) (lf 87971467575444)) (node (lf 120410416455883) (lf 882809987549134910) (lf 120410416455883) (lf 120410416455883)) (lf 3195205) (lf 8412724198492798189612)) (node (node (lf 10846928735012479320070) (lf 7231844329804901122060) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 64876689539094) (lf 119855827861556) (lf 981886979388424246))))) (node (node (node (node (node (lf 548869) (lf 119852807749686) (lf 548869) (lf 548869)) (node (lf 15503581351) (lf 6272631652368769122316) (lf 15503581351) (lf 15503581351)) (lf 1843401) (lf 125353654517812)) (node (node (lf 1155085) (lf 981901273039798336) (lf 1155085) (lf 1155085)) (node (lf 11216124826914795126800) (lf 765693305882492948) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 61029808136231) (lf 1026943867054456843)) (node (node (lf 12013723795) (lf 6493884492663606050824) (lf 12013723795) (lf 12013723795)) (node (lf 8338874188302428700867) (lf 7305676353091263610912) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1728691) (lf 8855419025868775440412)) (node (node (lf 2214846491) (lf 8191120055436793167880) (lf 2214846491) (lf 2214846491)) (node (lf 981896882577490058) (lf 891820483728162884) (lf 981896882577490058) (lf 981896882577490058)) (lf 3342667) (lf 1026915280154820652))) (node (node (node (lf 1335435) (lf 112157300195382) (lf 1335435) (lf 1335435)) (node (lf 58827831861283) (lf 7305703363693911605260) (lf 58827831861283) (lf 58827831861283)) (lf 999919527894007962) (lf 126452897726518)) (node (node (lf 385035) (lf 8043699260418551283784) (lf 385035) (lf 385035)) (node (lf 102266595197074) (lf 7305631311597431685142) (lf 102266595197074) (lf 102266595197074)) (lf 1621357445551800420) (lf 7379472334386467536924)) (node (node (lf 954848892909928580) (lf 5903633718300100444168) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 125907571875973) (lf 909815092638990368) (lf 125907571875973) (lf 125907571875973)) (lf 3178761) (lf 1080958476085526572)) (node (node (lf 12819095703) (lf 891787498379329544) (lf 12819095703) (lf 12819095703)) (node (lf 6376005711) (lf 1071965570348154950) (lf 6376005711) (lf 6376005711)) (lf 3252619) (lf 112155286831156))) (node (node (node (lf 13221568645) (lf 954865381221597242) (lf 13221568645) (lf 13221568645)) (node (lf 97318390292645) (lf 5903633724897170210836) (lf 97318390292645) (lf 97318390292645)) (lf 6510329888) (lf 116557292929088)) (node (node (lf 1433735) (lf 1026930673317609544) (lf 1433735) (lf 1433735)) (node (lf 105015911211163) (lf 882787995705966614) (lf 105015911211163) (lf 105015911211163)) (lf 1957999) (lf 1080949679992504348)) (node (node (lf 50031738724379) (lf 7010456377123196321800) (lf 50031738724379) (lf 50031738724379)) (node (lf 127007486189767) (lf 882795693897973796) (lf 127007486189767) (lf 127007486189767)) (lf 3195163) (lf 981879282807078956)) (node (node (lf 1008894837821505680) (lf 6272559594774731063308) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 62128917192777) (lf 94562295316491) (lf 954875276826345524))) (node (node (node (lf 1122313) (lf 8412724206189379584058) (lf 1122313) (lf 1122313)) (node (lf 7449468967) (lf 7010483405318030360596) (lf 7449468967) (lf 7449468967)) (lf 15504007363) (lf 1026932874287022156)) (node (node (lf 9731940489) (lf 8412724220483030745172) (lf 9731940489) (lf 9731940489)) (node (lf 4362584112) (lf 882790194729222170) (lf 4362584112) (lf 4362584112)) (lf 1974385) (lf 8486403079600620503068)) (node (node (lf 1286173) (lf 7453223270889304653832) (lf 1286173) (lf 1286173)) (node (lf 57729259970569) (lf 909820588586516522) (lf 57729259970569) (lf 57729259970569)) (lf 3260715) (lf 918828889097732140)) (node (node (lf 1351717) (lf 675616915288408076) (lf 1351717) (lf 1351717)) (lf 5704925204) (lf 9060139060) (lf 119853881704500)))) (node (node (node (node (lf 548899) (lf 131948912050230) (lf 548899) (lf 548899)) (node (lf 11208532105) (lf 738667311682322444) (lf 11208532105) (lf 11208532105)) (lf 51683154083914) (lf 131948911951883)) (node (node (lf 81000834017446539126980612) (lf 1080980466318344256) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879686289) (lf 882786896194338836) (lf 11879686289) (lf 11879686289)) (lf 127008828350631) (lf 123152416636939)) (node (node (lf 7748434236364146507923) (lf 7453115184498247565320) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 55530505183301) (lf 7305703374689027883040) (lf 55530505183301) (lf 55530505183301)) (lf 974903) (lf 8855446047466539712540)) (node (node (lf 4228112411) (lf 7453277314084833198088) (lf 4228112411) (lf 4228112411)) (node (lf 44535388921869) (lf 909834883848290372) (lf 44535388921869) (lf 44535388921869)) (lf 3162463) (lf 112155286749236))) (node (node (node (lf 1597603) (lf 1026937269984591926) (lf 1597603) (lf 1597603)) (node (lf 6862972516324592599178) (lf 7305793435686459179020) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 6510338127) (lf 131948911968267)) (node (node (lf 647199) (lf 8043735289215570313288) (lf 647199) (lf 647199)) (node (lf 34638307581975) (lf 720658410730946582) (lf 34638307581975) (lf 34638307581975)) (lf 58830516477995) (lf 8412490002516081475612)) (node (node (lf 253975) (lf 6493929528659879837704) (lf 253975) (lf 253975)) (node (lf 8412670172896167502018) (lf 747687705076613156) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 3178765) (lf 981879282806997036)) (node (node (lf 4362346527) (lf 909801896888844296) (lf 4362346527) (lf 4362346527)) (node (lf 7449731147) (lf 122052770775120) (lf 7449731147) (lf 7449731147)) (lf 85770967089180) (lf 125351036977204))) (node (node (node (lf 11074183301) (lf 7822320309438543102010) (lf 11074183301) (lf 11074183301)) (node (lf 11879686285) (lf 675621314945531924) (lf 11879686285) (lf 11879686285)) (lf 15101321377) (lf 126452897726528)) (node (node (lf 1695919) (lf 8043735291414593568844) (lf 1695919) (lf 1695919)) (node (lf 104466155389082) (lf 909809593470238742) (lf 104466155389082) (lf 104466155389082)) (lf 13503521126143666995246) (lf 85769020948508)) (node (node (lf 85232590957989897410068490) (lf 693629114774667272) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1035937878814244998) (lf 792724800862027814) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 3326235) (lf 94565114052652)) (node (node (lf 2617548835) (lf 7305577262904345001996) (lf 2617548835) (lf 2617548835)) (lf 1728595) (lf 954857684640038923) (lf 1035940071326974004))) (node (node (node (lf 13490004101) (lf 954873077803057216) (lf 13490004101) (lf 13490004101)) (node (lf 12819243183) (lf 720657309608706068) (lf 12819243183) (lf 12819243183)) (lf 57731139018789) (lf 112157300195339)) (node (node (lf 11879456905) (lf 8855446081551400173658) (lf 11879456905) (lf 11879456905)) (node (lf 1597507) (lf 6272631663363885400096) (lf 1597507) (lf 1597507)) (lf 62129454063665) (lf 8265060165114212745244)) (node (node (lf 18143888187405) (lf 6494001586253917896712) (lf 18143888187405) (lf 18143888187405)) (node (lf 13490495625) (lf 882802289357127728) (lf 13490495625) (lf 13490495625)) (lf 3211569) (lf 954857686116761644)) (node (node (lf 11611185315) (lf 7305604284502109274124) (lf 11611185315) (lf 11611185315)) (lf 14295916693) (lf 9328656436) (lf 123152416636980)))) (node (node (node (node (lf 1204357) (lf 1008916274136809526) (lf 1204357) (lf 1204357)) (node (lf 1450149) (lf 7231889365801174908940) (lf 1450149) (lf 1450149)) (lf 122610245066955) (lf 9328656438)) (node (node (lf 6346382602072256233604) (lf 1080983764853276736) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1080961229026328720) (lf 909808493958610964) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 1071983720075411622) (lf 126450951569419)) (node (node (lf 5704491029) (lf 5903624711100845686792) (lf 5704491029) (lf 5704491029)) (node (lf 55531042021381) (lf 7305793446681575456800) (lf 55531042021381) (lf 55531042021381)) (lf 1818814) (lf 900814488306352172)) (node (node (lf 6375858207) (lf 7453340364479616499720) (lf 6375858207) (lf 6375858207)) (node (lf 43985633099788) (lf 1071964470836527172) (lf 43985633099788) (lf 43985633099788)) (lf 3228009) (lf 7113982004))) (node (node (node (lf 2483101701) (lf 1026940568519524406) (lf 2483101701) (lf 2483101701)) (node (lf 837765199679471754) (lf 7453376395475658784780) (lf 837765199679471754) (lf 837765199679471754)) (lf 15101321423) (lf 1026922978950807610)) (node (node (lf 1187975) (lf 8855392028460266979400) (lf 1187975) (lf 1187975)) (node (lf 1531963) (lf 738672807629848598) (lf 1531963) (lf 1531963)) (lf 58830449360938) (lf 85766202359836)) (node (node (lf 10134634630) (lf 7453160220494521352200) (lf 10134634630) (lf 10134634630)) (node (lf 8412670172895966150788) (lf 765702101975515172) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 3293453) (lf 1080958476085542956)) (node (node (lf 53330676293661) (lf 74773770665992) (lf 53330676293661) (lf 53330676293661)) (lf 14966972619) (lf 954848892238331932) (lf 918844280247222324))) (node (node (node (lf 73735) (lf 900822187169611834) (lf 73735) (lf 73735)) (node (lf 3288719403) (lf 7305604288900155785236) (lf 3288719403) (lf 3288719403)) (lf 7181475939) (lf 1008916276754251848)) (node (node (lf 2214731789) (lf 8486484170782192386124) (lf 2214731789) (lf 2214731789)) (node (lf 35738356244511) (lf 7305631313796454940698) (lf 35738356244511) (lf 35738356244511)) (lf 16175194343) (lf 981870486714056732)) (node (node (lf 120407060603027) (lf 7305631303900850290696) (lf 120407060603027) (lf 120407060603027)) (node (lf 44535120453701) (lf 909818391173873702) (lf 44535120453701) (lf 44535120453701)) (lf 3211559) (lf 8043681230626878980140)) (node (node (lf 11476967587) (lf 666609717644263436) (lf 11476967587) (lf 11476967587)) (lf 14698586323) (lf 1008900880973791243) (lf 1008922871206674484))) (node (node (node (lf 106507) (lf 1035937872303685696) (lf 106507) (lf 106507)) (node (lf 16040452267) (lf 6272631656766815633428) (lf 16040452267) (lf 16040452267)) (lf 57181383196708) (lf 1026937269984591883)) (node (node (lf 1543675923) (lf 8855464099248444571744) (lf 1543675923) (lf 1543675923)) (node (lf 13624713411) (lf 738678306798600224) (lf 13624713411) (lf 13624713411)) (lf 16175194289) (lf 8265096193911231774748)) (node (node (lf 86322065875085) (lf 747672310303211528) (lf 86322065875085) (lf 86322065875085)) (node (lf 58829979639883) (lf 96764003221552) (lf 58829979639883) (lf 58829979639883)) (lf 3309887) (lf 8486484153190006341676)) (node (node (lf 15369281669) (lf 8781343810401557757964) (lf 15369281669) (lf 15369281669)) (lf 6375923735) (lf 112159514787892) (lf 131948912394292)))) (node (node (node (node (lf 1204359) (lf 954875276826345526) (lf 1204359) (lf 1204359)) (node (lf 96768164659336) (lf 8191120057635816423436) (lf 96768164659336) (lf 96768164659336)) (lf 122060489244874) (lf 112159514787894)) (node (node (lf 7527046286980775231620) (lf 1080987063388209216) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3557187603) (lf 5903651740395191353366) (lf 3557187603) (lf 3557187603)) (lf 62129454243941) (lf 774704901304713244)) (node (node (lf 117108525670533) (lf 7453151213295266594824) (lf 117108525670533) (lf 117108525670533)) (node (lf 117111747289283) (lf 7453376406470775062560) (lf 117111747289283) (lf 117111747289283)) (lf 3227907) (lf 1008900880973856812)) (node (node (lf 14966595743) (lf 882780299124572168) (lf 14966595743) (lf 14966595743)) (node (lf 112713499443340) (lf 8781560015069509140550) (lf 112713499443340) (lf 112713499443340)) (lf 3244399) (lf 981886979388424244))) (node (node (node (lf 4630814725) (lf 123152416636982) (lf 4630814725) (lf 4630814725)) (node (lf 24741897609229) (lf 909804097522712588) (lf 24741897609229) (lf 24741897609229)) (lf 1008928926708908190) (lf 109955995140107)) (node (node (lf 1302667) (lf 8412724213885960978504) (lf 1302667) (lf 1302667)) (node (lf 34088820293658) (lf 765694405394120726) (lf 34088820293658) (lf 34088820293658)) (lf 1876173) (lf 1008892084880834588)) (node (node (lf 2214780937) (lf 5903651732698609958920) (lf 2214780937) (lf 2214780937)) (node (lf 6912811079) (lf 7305703376888051138596) (lf 6912811079) (lf 6912811079)) (lf 3260687) (lf 8855274919476792344620)) (node (node (lf 123705863938193) (lf 5682263784414951669772) (lf 123705863938193) (lf 123705863938193)) (lf 16040845519) (lf 94561490010123) (lf 1026930672914726964))) (node (node (node (lf 1122439) (lf 8265096210403906191418) (lf 1122439) (lf 1122439)) (node (lf 3154468903) (lf 6051252713483388846100) (lf 3154468903) (lf 3154468903)) (lf 7181459491) (lf 1026930675532202056)) (node (node (lf 5435957257) (lf 8412697198885266473044) (lf 5435957257) (lf 5435957257)) (node (lf 12819325103) (lf 7231889373497756303386) (lf 12819325103) (lf 12819325103)) (lf 16175194287) (lf 1080949679992602652)) (node (node (lf 8043492070650799079562) (lf 6272631650169745866760) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 44535120453641) (lf 7305703380186586021930) (lf 44535120453641) (lf 44535120453641)) (lf 3326247) (lf 8855337969871575646252)) (node (node (lf 12013854883) (lf 6272568601973985820684) (lf 12013854883) (lf 12013854883)) (lf 14698569875) (lf 1035922481624170540) (lf 1080980466318344244))) (node (node (node (lf 1155211) (lf 981896874993221696) (lf 1155211) (lf 1155211)) (node (lf 1450033) (lf 738671709728833556) (lf 1450033) (lf 1450033)) (lf 1892455) (lf 1026940568519524363)) (node (node (lf 10403094675) (lf 5903588682303826657288) (lf 10403094675) (lf 10403094675)) (node (lf 14161600707) (lf 747685504442744864) (lf 14161600707) (lf 14161600707)) (lf 679987) (lf 8855392004271011168284)) (node (node (lf 87971467575436) (lf 7010528434717234380808) (lf 87971467575436) (lf 87971467575436)) (node (lf 120410282221763) (lf 891817185193279550) (lf 120410282221763) (lf 120410282221763)) (lf 3162439) (lf 8486511174787770613804)) (node (node (lf 10847144907794593103878) (lf 7305631306099873546252) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 64877494845462) (lf 119856096297012) (lf 1008908577555300406))))))
set_option maxRecDepth 524288 in
private def p21245 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd2a04cc04d01313296179836118af0d0462b806a99470eec0cc8c9d083206fc21f4ca1807203741b3806a85b3096c17285410aee0b6264fca41090e28da64ec4191779307e11d81d1183d2ea6205843e97372e6c1d383b117312e6e5d483a51735326e2458508993313dc14b4c898322322264bc26f052d325618082ff0a11305e03d8261182d324e608853e992313742894c5d80c23172647c0cb038132360d582e299170ae40c7814c97a306ac5e84c89876216a2643c135005a0d2a642c2fb0669320e1dd835297a309f45e84c8187760d4263fc2f518fb0eec1a54c7b817602e41714c79890a28fa63bc4bf066931d60a08b0898e70a8415f4c7185ea0d2a637c02f06652f6e12c848309d62f6c29f4c498b3a3122636c17d012d313e62782e298d70bd41a94c69826207f2633c47f06a531960ec81f898c714a40354c4f84fa144a626c48505e20d02622c0cf05c5310e13e8c35877a034260fc257183e08aa17dc2fb05f214222d5c0d9007609042d54c2387a6306e18683e49817080461683408b5701dc611455d80ee15722d4c05b1815035e02d8c1a811b035c04645a780fa313a28dc05d0a3508a603d82288b4b0e9c621428984b60a221bdc07d06f5168e1d28c4c80d7015c035414d80f205320fec05b03f9023e03b808e845701ec115414f80f2053a1a0c05d0681022e03b808a8407016c101420180b608021bcc07d06f116861e283948a3f169c28f45978b4e165a2a9c5a70aa516762d48c448b3716a42ce45858b5216122bcc5790b4916662bc859a8b2b15e42ca458d8af216322c9c5930b4516462c985988afb16842c8451d8b5614722a8c5ab0af9148e2d585508023148c008451f8a3e004228ec51d0021301e02d8c069827067461a4bed81062fb25f3c08317cd2fa60418be897bf113c5ef4381810a0e0204fc07f013d026e03f809a977f018c5df4383810a0e0a1c3c085070d08260318208846f020c11b422f810608ba118c083046108ce04182329787020c5e14235810608d21a6c065069901ce02f8072813301fc04c409780fe025a04ec07f013904d60308134977b02045de415f8102057a0aec08102b9058e0408162869f01941a7435180ca0d425eac2fd17a92f360238bcc976f018c5db456380c2304a07ec0fd026f018409b41ff80b615940ff856298c331840b5816913a13186500816d14d904e6030819b0271161e22781c486a701941a945778b2615da2b7c5790b0d15162d485448ab301dc06c82410076022a0ffc5a70b56154c2ac856f03da07fc24f828698bf00b419b4c5d833603425e2c083178914fe02d81fe816714fc0594c5b87aa2f1a2aec55d011d316614680d098af15fc293437b85e60dea60dcc1b0165301e12f8c0698ab020c13580d0870b02141c2453980ae02cc29c85a90a4e01ac0028c0a85270a4c0684389810a0e22629c06304da0342628c50f0a01313e06e83ab0a41312e1d1805705e6312a626c05718970d7c1a04c498b120f2a2a1c5430165311e05985390b52149c035437b895a0dea290c36100ae1482622c5390165302e60581fe85130b941444c4388860f3260dcc1b040115d62d08574982b00440598c150a3915a62c98568988301840d481348abb1574059453b8a7602ca60bc2b90166305c0a64bc981660f345e4853884530ae41144c3f87aa10ac2084c3d80f608a229bc5690b2614da61dcc390fba045c3624c39822a046437e45418a8202ca61bc29d055514960738524826701840d38132986b03b40e04c33853a0aa22b0c5a90ac130c62d385588a53169c2944c1f8ac6307c1434c2b80862f5a298c5ab0a61300e6018286983b16ac2b14c1b983a15622c0c05b185502360c3816b016602342aec5390b5214ba2aac0d904820a1a292c07f0082025a28dc5550aba146c29285270b06306a29ec53d0165148605985390a7a146c29085270b02306e60d806a985f169c2c04c2d8aba164c2c14c2b83a607fa614c1a7184f018409c4c2581a2009409a4c2381160a14610c531183f16ac2b74c1d8b4e14f22b9c5250ae5306e00383408a9716842a54c119822155260cc5a90aa9151e2d585468aff16a42bf4c178a8e30562d5853a82c302040b04c1381fa04ca608c5a90a4d30260418c0897a702145e94c0f8a4a1572606c4570961302e2ae80b30a4a1502604c2750465301e0e981fc980b0a14601c0b30ada16a429c4c0187e204920b2c08102c9078626b851483bf077c0f0850897ff01c41b84bfd87a20f9a1fcc50b067e0fe25fdc1bb05d12fe60db82e897ef04c41594bf5859a0b3c151823097e714245f8c02b005a11aa5f7c093037e05fa5f6c1e504ee08c25f5c50f02620fea5f4c275045d2f9e139823097cb0f441f24be3802e00b41984be1859a0b4404181d704ea08c25efc3bb179d2f7604283b505fa0e225edc2870aaa16a42b64bd9817202f421f41c3817a03340e1434b80ca0d2a5ebc05f01da01ca0edc0c3019200c20ecc1d903b614225eac065076a0d2a5e9c3b707112f461df80d0979f067c21f4bcd81da163e02f836f00e5072e2d4858e838b072c05c81c4979703c414b4bc98b5216225e3c375081d2f1613b8232978707741174bc186ea10525dfc491176d2ef6086815e97770f641ed803097730a8416a82bc976f07741398208976b10ac5d9c3d5081d) (ReplayFast.packedGroup 6 0x35de225863d1aba35bc6bac05f136d35c64d78391122135be02f835d06b22b5c4cf4d5d8c7a112c032805f134e35741b18ad71335357631e805f00ca26aa31ec3e90c7a0d6c1b2806500c22e84565844f1ab918f6225863d07d1357e1b48b8a9713008c0098b8895af0fc456b463d86aa008c009863d07e22e2619a84bf066118f603280611abe0d7c5c48ac3089e18f26afcb91158e113c09f8b1a8897019402f844b127f247454983691529112e225835f127d112e02f844b1241315e1ac899e95af007c0098124811b01e40464ab186b62e4a523c065174524fe1b08a9a8c8f191c56b816d13fd191e0b7816913dd18f609f8b168c43073c6a9451b8192008c28d437985e60de22f3c5e7122e23e40b589148bcf179c47f816d127d179e0b7816911f911de0f484768a3712ec1c1444b80ca017c491835d12390fa66b7844b02620fa4202861a87d3112c09885e7027a019402f840906e20c241f486208897179c6b780c5016e0724225806500be146c31e8141080a0dc4323830907d30f441f4451b81be01940318061155a2abc5538aa1074a121428d8aa5148e14fa552c00f000a315a523c26704ca2ac42888aa48bcf35bc06280b70392018402f85e7124e18f4202864707a2357c28783fa8bcf04c46b780c5016e0724032806300be007c0098d5f12ba254c4ab84850bce186c3138405093618840928119148d35be06280b70392112c6b88d6f1ae604c46af4d7380ca018402f893b06ba24d26b8c06500c20da41af8acd027e2c8a6b7c06500be25741ae89569adb0d7c1ae89b89ad724e409d89209ad3004c01084bf1acf130c0fc4a7182b205f2225ca710896357c030805f1acb04c449c4d5f8c4606ec30a4a718896031405b81c900be256a327c131124d112e6af8d650c9e112c3394a6784fe087a327c01f0026049406280b7039201940318a67023229ac5398a61090a193c523849a94cf112c3004a4780c601845388a4714c2144453382af088e188a6b2c01f0026357c09280611ac1358e14d83d118a118f632b81bb0c79358609f81411499193e345864f0376112a6afc405018a02dc0e480611ac2357c32b863d0c3606ec0988aaa9ac30184568813f1651357e06280b70392019403083611596357609f8b208c8f19cc0dd86469ab701940318d5988c212626abc1151a15355608c8bfc9aa709642d44d518a3614fa6a7c10b020205f26a6c1cf1a97099c29f4d498792318e631858a9a8f010407380728a9b0ef41a64535819a02f40e4441985ee0e02006c41902c9000e15c823d0a6a0534001800d0a6d14d62a6854b0ad214d4114800501150b76206814e84d309a416e453784ae14da6a2c059032a15026a1c3050a11080e12f82029a83042409a46f987720c141c146c18d82045408c86f88d831b0408b87d8984b01846124d3f89ae144a69ec3111a77115c2384d3982fe05f4024809a9a6f128422a84709a6b132422d84b0863b0c74193803098bf005c62f4d33809a027a698cc9300d5112621484489a5f021403f8029002a31dc1cf4d2d822e2ff2695c50d08b61402694c2d30a29349e26b84f893cf115428049e39a4e279c1c689e29a4f0e3c1c88ac69a4b0f142224d2386260f92690c1e918652ed61ba8bb49a3f04641554d1d83ea094a68ac29b1a29346e14d82aa9a33009400a81209a2f01fc04081809a2b04541554b3d89aa164c2a04a25847e08ec5124a09941208f459e4d1388ae11ca531c085010210cc2114a538106294c689816b02da298a689ca5300fe020c4e3816913f534461ba84b09a1f0f4c1f34d0d810a020456945b78b6e045c08a85fa8b6f16c408c85b69a1729144de816b148d34261508bf78a1e2fda683c1110555341603f808102fd2b4e1eb84248583088c1604a5380fe020c04089eb15a605bc5294ca5875632924f9c16f02d227ca681c04d0135340611182bc83c7078c0f2850899ff14240f282d099fb01ec12b854099f701f41d6859c99f309940cb853c99ef03c467ac19d01a133ce078819f01a133c61de835099df09ac12381d7045d33b6022807299d70f4c2084ce988ae11d2333c0531909196e66c80d101020b42328c65b0ca20c44333465b86260c3432d4ce7871e0e344e64ce585060b9a671c0e913a5338611d8c3c983f12b460f4537847a14da2b5c5790ad5337e02781248a6f022c29b8c3c999b00ec6664cdd84de0b8a66dc4ad09a53366041827501a1335e0858164927b24f4256893699ab014c0184cd383a208fc61e4cd184ae074411d822a999f0ecc2408340999b0e3c120808f199730841434cc98342331e082813486730ed419c4cc583460b1c13a82e297d30b1c5f44cc3849e03ac04d412981fe0572091c129002e048a19cc2fd06990cbe197801b0671330614d82a8997f0f5c1f94cbd82b2108265dc1bb089932e608f83f28d371194231803085270f5c20f428b85160a4a34bc4df09ba1a360de84508d03137c06841bd837e06f4068466d8d361a04336868d086601f403d86970a2632c626384b48d3701e403e83d508291a4616982e88cdb19b4658869a8cdb32dc33684bf0d2e32d43484cb780fa01dc6594cb580fa01ec6574cb3878a0e5a658c07d00f612e43488697195f115c25b4cad87a61052655c05b0b0630bc607853d001214fa654c07f01d20342653c2f506d6)) (q (ReplayFast.packedGroup 6 0x19a64828661843a13e20e1c0a100020d7c0e1806a8b9701dc03d807913d612e41c28383083a00bc01682f703f2285c5038a21024211bc4e383f30d8114b632e81e90b95070e05080a900ee01ec296858d079a169422081c313f5183e00c801b0462033c1c144b78b7e0e5c3058133092e17341c5860f019e09dc1c182fd096d183e09985cd071608c4017838307720ed425bc07d00f6126c25b866c8bb7121c55241778b7e0e5c12284970b9a0e2c0bb860f0bca176c074845101d6125c307807d00f612e43308b6916ce2c242218cb50d0d198605d8133046208cc0eb86688bb7125c30785cd0716026c0248041013a01e403e807b0bb62b8c4c18a8502ea31d22edc38b01360064099823104d60e2c04d80410096087a1ccc159084505de2df8397048a125c2e6838b0bb602f40738385070600bc00d82f706060bf4210860f0b9e027c0bb83f30bca16fc2e6838b013e12e40fc83988bb7125c2e6838b0c16340c04e809b0032006c020804b0bb60e0c06783b504620e642f2464d82b212d6210850705a10e662e6807900f612e41cc84b515ba2ce459b817508a22bbc2218687062619d225ac371096a19741868676896b07a425a439980fa01dc1cc460b8c1e125e03b807b092d176e00d8049197e0e1a2e7c0bb017a08c40178382848b0e5c2df807700f6091424bc69d0b9e12e43058692848b16fc1cb807700f6193433084970cf6079c12285da8cf701e403e807b15c6069403b8a1b09721734307838b00ea2cd433880eb19862dac5b38d03002601045b1898306ca11bc32e8371051a0eec068467180f601f465884f8892f19842df83970c9a183c0998497017608c411981d7052a19a625c807900fa01dc33489f1141a0b1c337c5c701da087a334c0e7043d125e2df83970c1e04cc330864d09720024053807d00ee19a45088497145219bc0eb81f9046228fc022805304ee243c5188a411942120c649449780f201dc03e89f1034a04cc50884f704d628fc5208231090600840f2866d18aa0eec24b466f80ee01f403c89f1034a01d410f805f09f2175e1df827701a1171e03e8077145a28a450082e50bae171a334c1330b9a0e2c04d80190082012c118826b043d19862df83970b9a183c1c580a100160004054807900fa01dc03d83b707060e14017801b05ee0c1417e841b0cc227ac56f8ae10136039c572894306ae01ac293857f068212de22d84b68cc301e403b8133046202ec13b809b093b27dc4f789e9090e1274336464d8b9a183c1c585e58bca131403e807700f609141cc84b703ce0c24229847c8c870eec65345db8c1e179425c8cb50bb5183e26084bd0bc332d434a45cf8d3a12f42f044b58626173a1cbc5bf096a173465b83970d1d17d601782088baf07a43264397896a0e5c6aa867a872f12d42e6840100fa01dc1cb86608ba705646bc44b58b9a17d403e807b196a12d425b84c709f6144c2e98429178e19fc65b84330d0d174e289842909822f1c2e98cb70866175a302c49509260eec653820d08f917d603e807b096a01f403b807b1b0e090a2e6c07700f617d426084b9097e19c42e682430506190a2fac5f500ee01ec33484c30976176c34a8243050619322fac60f0c0a130c2fa460f80f601dc305c1e90489181665a85e08beb32d4337439787860e5a2dfc605097e182c2fa8d850c1e16fc03e807700f612d46c3c4ed072d361625c86058c1632d430245bf8c1601dc03d8cb50c0a130412185be9b07141424c4d51877209dc2724aa5954a3542101c1d3040536061898ce89aff0d7c6af4be185a2091c5f0400d821a00326bec1cf04ca07f26bdc8d1036a1baa6bcc3d7084135ce0d2812897cf142417d831988d200c2099c1dd17cd00fe01f836308de0c62082c10502652f2612d80e509de2f226a5c04d012d2e2603c80fb031a3052523c29b0a010d6e2438d4a80ab018402f835b00aa35cc49c45538a66154c0f6405580aa0d6c030835f06c22b421adc055148e0d6c1af836117122e4a523cb89148d35d61e983e4971301541aa8b8908060fdc1f44ad78aae14fa2b4cc3d0ad233f2508c07700fa2842225c3e10a1101562258055027a01940308ad69adf0a0c1764d5f9abe0d941b38ba2993304f45654ad795960da456649ad80f6074c28e405580be01944d38ad70896018449a83550046004c098813b025e255c22789a900aa130c2608333148d01561d3806300ca017c4b980c7016e35bc02a825904ce263464c89ac80ab35e4031806500be25cc0638055004214f46188c071ae935e6063806500be008403d8d75846226026b7c0c7016e019402f801301b60394486898d013612ec14b4ad78896017c0328061126a031405b813b0392255a523c06500be291c4cd89a706c626aa523c05f148e315c4d14a4786b20d5c6ba444b948e2b5c032805f0896266c4d5806500be35761b189a698af0d7462b444b88962b5c52383f700c2017c49983591275291e6b7836706ca35745234d778482023a6b7cd5d15ae01946afcd5f170d35761b0835b08962b5c03083f715912b5e56b805f1aba112c03083f712260d845274d5d80ca017c56b893e99a7088c5dc499583a616a22c0c25f19a5157612f8580867b09640e782410aba023c19e8533186214fa31ec2e31329112e225863d1aba35bc1aa8d7706ae017c4d183f11711) (q (ReplayFast.packedGroup 6 0x1e543de87ed02620f0c6ccc33f15950e1e20284bf0972118c1c283871b2636641e28d9b1b3b10ac2224d9b99761eaa6ccc7b70f4e365e1e38cba870f1f843e587ef0fe21e543de837502620f0c5678387026e04741f94385870a29761db8a5c870f0f641ed8387026e2b3a6cac0cb05c22fd26c9c7d30fd22ed43fb4d5b9b1e0b344f5c19d02f9118e23189eb19730f5c2e98159087632e421249eb88c60cb41908329097211e623c83ed0a120fc465a82a51a2e27ac0ed8d37179e356c2894d91859a0b3c041866e9b1b020404182ce9ab7031c6ad84e49b170efc5e74d49816a02fc0e48d049a6f19bc0188c9f82aa2ce24f5cd17030605f46818155016e00c2337c2a3054a00c2231cd4908c512be5fa82cf01760284337446388c610a41f484af196a362c1f9811f023a030c1db83bb03b627ac18344af897e118c2818d37035610fc05e83ef0392060c04d804b08f9118e25c84af07e6044408e811f0a2e144c65a82df08c62d9e5b38508895f327c25c83cf07b20f6c25f8387026e145c16982e107de363c0a282c717f6363414d8c3f10fe225c44a83c50a1e04c42808acf095e2afa6c7c17d030203a40e44d8d900e200c5da880c9b0f0b4c28b4d8588562f1a64fcd491b0a327c1f98111097e10a468d8d869b172f3c21f8d051b13069463c4d87907e20d462d8822993f361464f8d369b0b36141f981110972145c1698d1b1aed118e231846103b613926c2c517193f140c16984b91aee0a6c64f4d7790821cc467288089a930f5c2e9815907e610ec2128111097e0e0c0178b671671350e13b85149a6f141c16681a519f310fc1df851499ef033c21f4bed85962fb42844cc3906a2f044114cb9865232de17b8382996b0a8c232850899630f0465d49eb8a06119423189eb07e5327e506847c993b126424a8c93877a0d2a63cc0cb03562fd263ac29b05560bb408881ad02f9316626384f298af118423e4c4980620a8c5f34c178ef223c45ffca1710712f0e50b883e96d7126c5b4c21109f12d9e14c82aa96c7084c24d4b3985a20b3459bc27504612c2614d82ad855a2c2423a4b3580a20cca584c30902220fca577c053009e0fca571c1e9198220c2326c64d15c52b960d682e895c7324425d838495c30c4c18888ac95bf04641f34add828a08841684a8583d2344a520c3f713a9193625d8a40846b193411a8a5d8772144a34bc6970a25290628b8c910a260e0c37c830308420b142844a3f8b22160a51ec1e7198128de17085168b2f165c29e4a2d83760bb2514c29501a1289614a84f88cf7024c33d4a23852a316250fc513143b131c2584a1b8096027a50bc1e9198128461818d42941b079c1544a0994ba29d40b589d8940f0f446914a0185fa0ed41c149f7828a104a4f8c199033a0b3a4f7c0550cad1a7605c869c93d7047401849e9836a1132347c0850d1e00c24d6c1b50db11a760af80bd005a0e22347c2f70d1d1a561958cb88d2703fc090433d81b20cf2347c12107e519fe01581648cf704940c04677805a19d600d81248ce30c141c4466f839205fa329c2990ca519a621584468ca70514166460f88c2124a305c0e5189117c606581c88bcb0cfc24445e186222f922e7c0550be1173602a86528b97129469e45c783ba09cc11b45bf8332071a2d2c3110be115d606f8d488007096c001455b831e305a29bc0d90a6d14b65128a088a370c3c69b44b780b633e224ec03b1aed125e02d89ac872f0d8462b42dd83220b721bdc26f19ed0a261e88bea84530984114426981c61692122c0e10511070e1d5837a801b06940064177834a3272054c273178502862e7860f013501161cb85bf0b9a0e2c24b80450bca13042f0404582ee01e403b807d038627c403d8a1b048a12f40998a11008a033c11982c70a3201f403b84d9077a28fc3368485146d01160bb81c3008a01dc0bb807b00fa070c50d84bd026612e403c89f10b7e02ec118823303ae0b1c50682950cdd011603b807d147a011451b84bd00f6286c2df80a1141a075c052c23104ee09ac27c40a180ca01dc03d807d143612f40998a1100f227c405284b7148228fc27c848304d631546a682330342068c2ad82b713ca28b42ba82af04d1011603b807b00fa286c25e8133142212e42df80a1001602a405280a70676127450681d7046207e413b8045193e243c65585a2893b0cec508807d00ee1274487805f096e327c24d866c896f12e425e807900ee01f44f8807b143601d427b8bc504ee0b1c06881990b8d127605080a9014e01f403b835f18f22a920e1c5bf072e125c2e6838b0c16070c2f241e5870a0e0c1eb82f707e5070e2df83970c1605dc2e6838b00ee01ec25c81c3017a173c1c1802f00360bdc17e81f9142e28645038a1d06ae2ffc29641c38b7e0e5c122860b02ee17341c5807700f6070c0f2849d07720ed450c807700f6288c50e86690142002c000807700f60d7c03585270afe333c510449d82ee01ec03b80790b7e17341c58245072e182c0e181e513d6146c24b8075070a054c068828d0ce1079603c8077026608d406783b9076a08c4119802f03ca0e1c0ac849c846b0e141c1802f060632f411a41c3896e16fc0bb8397048a01dc03d8a1f0b9a0e2c50e85cb0036070c1c145cb82ee01dc03d8a1d0b7e0e5c122860b143e17341c585cb03870ee41da8a190386) (ReplayFast.packedGroup 6 0xf4421483fa976b355446f4b098ef6285c41d48a385363142329c2d30ca5202e1e2844c8d2b0b4c672467b82fa363c065819d17e9196e67f8b388a030f5c65a44f1902a347c45740a195ba0282239c2b31a5213c21a1c4a502f30f1c28084f08193056433d850706361094167839b05a62b940bf40a18686028425d80f90192228c3a88a17101d03261a180c901f205e4239887510160f1c14d844d055606b40a0813b0222060c0be8d4702aa04dc49c447388e61d1c3a083c71b3911ce0f482a909fa0a6c23984a510010d0e0bc8add0f5631d43c54323850633941698c590a290c6e15182c31b250c1e22b84b282f302840ac817907ae174c68684250d2a10a41bf83e90cde19ea0bcc40901930324050840509760c1c0bc81451aaa0c6c6d78da6863730fc44341799a9211941528178860f056458440c9976a05440ac808101420c8c18d82c501920c1a191c0cf06850c6e5da815906460284202814509760c6c3b382d30cb51d9e28a871d877e145a32dcc3f0f561c7467287e886470fa421585fc863705440ac876702aa020425d843f186a145c32d831b06460f845f348a18976017c03180b71ad20a5c10f465b82a2228432d434385be0c1e21f851681930a941518a5d01920c6c19181da819303242828507073e02543378343060d30d621f84e50a2519ee1be847916720b441668019004200ac13a81e305c203441eb867a86fb10ec1be8422976b02846a4840508ca0a9458481799b2a12d46c781c9024a05e405e801b06460e241cf4b0988ca0a9425a81ad0a0e32f446dc429088d11962328b389143024c1cf47678ece144c441c3b7087d1d9e1dc8a1107111d3e0328c348ceb00bc1f043e395c20f92156c1e9055102866bb80f9055a028446d88a11962231a050c2ad1aee03e456e88831b7e2ed40508892855b35dc15689f707c619d46588767142e209a33accb10fa10f8e3d9874f142e2032156c3e31aee0ab433a8add1612348c1e0830f072a33a41b981e90e8a1d1c569c15915a52c263d487ab0f4e0f5c0ac83c1061e10941b983948ceb35dc1f182ad08ae2c246e28dc71a1e19d26e3c815142e1d5a33ac675115d37163dd87b91a1f174c2148dac961321c443787a50e8220041eb81e916110ab61568add83761a4622384290d22145a156c2ad1a1e2b74691c743142e200a687c7a715bb0f04187837507290ab622b886f0f4a21b43a0880103d20a6c56e850705590f8e6bb83e293ef206c3ae8a170f851f361888d7487c70f8c07c867513ee1f3469188bb196223523e6cd0f0f9a32c46e1cd550f7d1f366aa87cc9a1f220c611887493ef343c69189f7196237063dd8d1f102927de4fb87c89a4735543d54d0f87a6348c1e98d0f07ca046418887b69b7f220c1e08874995f05646ad4add86ea32bc56e84129aef36fc6bb80f9080a19d43ea876b11be285c4154dbf9aee03e41f186751b4b35546c2c7e30fef281c3e4467582b232d43fb8cbd084a2ce421d843d054a0e0c33a8d8e9aef03e46c284051aee2ed46d24dbd853636ee1ea8c509b0b36ec6c28d551b7a1fca6c2cdbb07a636126dec3131ae936ee6d78d550f4d36de59c82d1005600bc1f081e29b670c4c69d4d938a2a09dc1184a2d8262208a3fbc019005612ba25ac17d02fe0124092438782320faa07cc38701f228b43eb8a2d0fee03e41c384b90fbe12fc25a87c6945b1fdc0ac84bf07a228b421e83e70222363a516c159046a108a3fbc4bf09720e1c07c87f70fde1f843e587d70fe20f4c38f87ad050636da3fbca2d0fa21c943fb87b3078a36cc280c4c70a02144a516ca2d0f921c743f487ab078a36cc26384c90a261f94302c4610c0928b66c98bb50f4e28b438c4db9898e10a42894a2d850628b26dbcbc70852361c1734db5821204da694c4c71a5136ce14184f49b6305146754daf885636b60dd8446895f049463c40f9870e03e42048cb5197a12bc6d5c42907d132d60ac8cb49b430f141e0887a81f303e41c384b91b42287c6aa8da69b5310a46c34da7945a2394141876a9b43368425f8bb51b3e369663a881e9b4731e402681809b43367c6bbc83118eb0f542158bea943f355444349f79a3e2082209c3751782104c27d8429143d23460a28c3e8c1f0a0c2794465803200ac30740f9897e0e1c25c8da101f20564232840911a20a6c15582a90222079c63c8327864e11f2468cd55105903e625f838701f20a6c15581190eda234444488eb11ba0a0c1ba82e705a6145c21489f718e903e64168823106a35dc1e982d301f22f1a6d0c38711d220fc68fc29b1a3d32d628383df1672006430744af9a92056423283870a1232d465e82a5095e0c746c78cdf08f9367e1e98ade896b0f14050c159089a11140d6842902fe12d405084229b370edc1c14d99822205f2280c4290889117e102849881f310a428b4011998200f414d8a4708be2f1c2808bc10322117407c801099730c345f24011829a152c0084c7982fa0604074809a8f9f006401783308f1f011c10f44658a0a119459c460f824a356a257c0bf18f111e6040802716710e1e25c838706420ca465c832d08f1118e1e283c70f6d0e1e25f84b9080a118c1c383d71a1a174c0ac843d07e610a42128563140212bc288860f1b36367c69287b70f1e1f3c1e381311b31367e3e987c519621ed26cdc7cb0fe2)))) (q (q (ReplayFast.packedGroup 6 0xcf20ffc25903fd062e0c582d887f30fe423386ce87f30fe420188310e5a11442198839080e206c31684390c5610dc068883d1846209a41ec839085236c45f74467880634b441843f988ce138c42187d3086620e41ea8429080e0fe440d44678fa610cc41c83d50852033c28a8279080e206c1fc884309361254233834a8fa7144c3e6c27d0a2d1ec602180728ef7138c28a476f88721142396c44f0a2e0b4c572880c8ba7145413b85d3059e042c0af42eb85060baa340c4dd0d011c9608b83e68e4709c4679469788661142344c081010a109225ac08100fe02d405f84b48d0f039c04d468597ae060a2f8c0bb0be119fe0cc81648cf70144092467984760b9a332c08101060b42117c67f045d14b62968b5d142a090459842f7810a0bda328c1ab059917e60d1816485ef0bdc01843ad875a2e6a2f2c3df02ae17946cd84248bcb107c210838302ae076a0a9c1530841170e08485088b7b2e946b68bae8ad309ec10441038ad2363a080c101020614222b4c19f02f912d60e4817a895f1f4c1e087c4882b32f41cc841187ba0e0a1cdc02507c50dfe098880080470044201802286fb0bd41a740f99a7e135c0f0843709f20b7c514402381f2008a156c159096903e615680f90022141c20a84c5054a0e6c25a8145058a145c21483d10822101c18183e4855b004415680f9098a101c1cd80110a0e10541be83d50022141c20a837d054a0f8c25a814506fd0e6e15283e3089e15a428b8013058a12ba156c0f9098a004415687d1140e1f72156c507082a101c14c82ad0736173c1e982a507c615a425a8145058a16f428b4569889e1a5a1f1c015024a345a1cdc30317c90ab622b87911b761f5207cc0f90022101c15683d107c50ab63b78ae30fb903e61cd801109760a642838415080e03e4156856907a6115c6ba831111461ca22b4c7270b961c5a156c2ad07a6115c3e68c510f1903e607c877b0b961d5a07cc5c301f2205418885688b871fa42e587ba882b10cc65e439b802212ec14c839b082a1dac1ea84730e5911e626485e488e7115c628441588f2101c23985a5082a07a42528d128b4b285c40944738fbe1e443dc83d50a1e1294098847316d634ea23cc82b142e1f5220aca1710650e6e008850702b232f4212839b089e05fa1f1c3e5062227da1bfc37f15c61dba1bec8e30ed6233c45781e9061e33a2181c313060508d616f84df0a29008e011837d046a36dc0a284790b4a0f5400884c5080e0f8c33c84148b7b10a420845a587aa00442628407046a36dc0a2847906fe0f943288415882210a434b437f882210a434b8bc10cc90df6011823506fa0dfc3b58a070ec50dfe5ff81e90022115c23a840709e2369418788ce86fb08d46c287d486070c44453409588ae291a011c3030b4a08d4008837f08f236dc01181510cf6142416f84530b7a0f5404a88a30b850256008847906fe08d46db80230a12054433d82df07aa1a1c04a846b0032051420a8373080e0cd41be45bd828a07a423a83090552228427f837d06e610522d2c303046a00441bf8479097636dc011850908a6305c2d2872f1ac61daa2d2ca85080e13c42528b0886071a1411a801106fe11e425d8db7028a0544011867b0a120b7c18187250e3616f43938687012a1c8c24f8d3b0bf232b2181c01108f20dfc11a8db7004619ec16f82d30a1205440a284bb0b4a0c0c3ef83d51aea10542fcc30906e60df22d2c5f9080e16946ba430382a2004411a84790d0e025467287b306061ec204ac01102a211a469b80950d1210dc0de8671030601441be46898a26114427081bc8d0f0bec182837c8d0b08d400887d507a20f9418884070f7519ee5f685148607127c26484f2804705441f0802305f60c0c1be85d385be350c165437d873e05d40498451086e034211ac01108f2056421982cd167228dc1cc82df004208d45f7837d01a115a60f48ce88a03140c1ec8c9c8633119c18c445f88d2117a18fc31f07e50ac615882e703f6299a279cd1309e608ec183431b84ae15a207cc3d108ae228a064c1451b3102861e28cba80230c6c05080f90192236447a86870d0a059c15b883d0a0223b43f5829b05560f5428780108a030c6c05080f9107a140447380c902b20f5c2e9842508761fac0f2829b1a0d140618d80a101f21402064c0a101f20c6c44c877d097623dc14180c90d1219ec16982e68cf711946c485168a03347c3f540c9814203e418d80c911310c6e050831b0f022f0c3f7437f8056327a18dc31b06fe054423282d3028a028433d8501186a07a466082a909fe330a61ac7e108261f2a33dc4570e3e1dcc6de87308a0312ec2808ce50cf52dae1ab83fc8cf7210450b87f08a03115c40488911b7a1eb2232ccf90a2d0c6e05084650a020a6418d82cf1a9219ec169811105562fdc3ca45018cb60fbc6ad446586fe115c0508db70532119428082a903d21dcc39883d3114514063b68a17105911963f087950fae0f4c628437f82b203e423283d70ba634342128429087610f433d83e9023e196c337831b06fe0b3c26282df0a22289406844658a0205642328d490532341c33d450182b2028407c850107ae174c6868425085210f433d83e9184e196c08f831b0f2a19bc167813106fe0bdc17e84050a2213143e58b6b0f7a1fb4187833f1585140605087d70a021e5465e850f0262) (q (ReplayFast.packedGroup 6 0x2a3a001c003045203040138209010a020c130853712ea125c4bd84810d3114de05f8025090a18a409a808501061a64098893d1259098613084850c5202fc0428025010604d429b8131125a24dc1d582f3148e0d0229bc35d1ac9098601280bf0182009c1048261026a24aa130c0c1004e08240428975075601fc48180811282020c4b6805d018602fc03a80fb031a0fdc4bc851112e2098415c8537087e102c0a7854b0166036c4bb4537889e25dc4a980db02d6156a24bc96d095a25ea0d7c405066d000e11481af0b0207840418081059e02fc012813508fe021403a80830102000c10882170c22125c4a1898312fe14dc4b6895f031e0eac0e782650b51125e042807f0102184c4848997128e24c44b8896305e603ec12f81d30076125a309c08501020ae44a0894d124a0eac17982af0c4a18c42528a488c2318dc31c84a50c6610142f9cd550c69000e05f8025026a11fc04085dd0be6000c4c58945125e0ae40988612800711fc2ee85f3017e009409a80b500fe005404086110c3a101c20281c9024a05ec2db8913122a245c47c8919031a000a30ec6630c66187432084ef05aa2662308c029002a0d541ae861108060cd41cb4611817e02d403f808103922664488894f12b6063c001c16b000517ce02e808500ea020c0408943130625fc4be83ab05e6063c12d853d185e0d041ae89848b03078405f80b5004a181c30885ef094a17cc20381c90c0604d42f481bb0c9d06be11480c1017e01fc0128083010218f40d782e30b0208341088253026a249c28884930a06141432d4927924e07444b483f71251249e041892d07ee261a31ec5810422177603f85dd120e039448845dd81b2036c4c8453780fe020c48280db130906be29b82f30756017405f807f004a020c04081af128624142ee851109362624106895f042200ec09a897d125a09745c445dd810606bc05f8025130e04d41fb892c835f14dc1d581af0b03126428280c1017e020c04082d105c506be02e80c1017e01fc0128083041a0b8c108813504a606bc4838961125e08fc58441af80fe06bc11e823b120106be05f8025026a0adc05a85c90b8a177418d8023035e04b40e089268a6f030405f80b5010a01fc041890f1306160431e820d12ce084401d81d1047e0b8c129898f056e17242ee85370366008c0e089588c7b020c04289830102253423f807512ea126c12f81d30a2232244d84581810a01fc48780db135d1006482895f048225f2114c401166211fc040894b0106260406080bf002a009c4b9849903a615742828557183a16044b281f904720b44114863c8b03020c4c081d30102252c03f890d018202fc11f858104520adc31e4b31817e009409a89350106260403f8211041a2634129896504762c2609885c4880302fc05a8029004a00545848b53166204d449a8b5712ae072425d840106652d5e01280150276300448e4b31817e00945ab80bf004a127c09a8b310c612d4e03f890d010a269400a802713360e445a98b5908de359c4b24b59817e00945abc135166218925a9c0bf004a04d430f8b31826224d2200c029002a12ec2008370961302fc0128135126a04c43144ae5805e00b41534ae38592142256bc41b179d0aa627e82a895ab073c556c2590a7d2a160eb84668d131a2421f4a6985aa0b9a533c4251ae6107a52dc01918dd181630285128e470efc3914651834a194223cc4a308f1100619b840106651a1e0c6818703222ab22d5c05700b2017449a445985ca096c2d5404180821a1a185c241001e001c2ab85310a460cf40f68459061611c252ac265040118b6242862c949312141328c0a948f30b42ae45db8766176a522c23f072217b238ec71d09c913fe13b823687fb0c3c23842b3856613fc1fe4a37946e2d5c5ce8487175928de51b8b5309022d6251bc48509062e7a4f6c9ed02da05a44fe49ed93da05bc56a4a15942a273a514ca5502d629a250aca6b02d6295a4fbca7313ae05ac52d49ef82de05b456d45bb8b76177411f8a528aa700ec1208553067923de015812091eb00a419948db95360d7c54a48d98816057a450c13f149d209e00b8826908706a4613483d948a04fc48a483184be125a413c02d06651c2e017802d054e0bea2c7c0470b1d1b6e38581bb0db51b9e37384a50e291d0e6c7819b02f91cb602181248d1703b40e44673984e04dc05c801700e5195e1da82fd06a516662418d4d0abe1664254462d99560d04005800f0b51125e24b8ad68c2b10cc21043cb87460f2a2fec05303f117b638c85ed0ec2347c39543fb856636a41fd45ed8bda100c3b245ed95ba1d0a2d7c8db0a2d0c162818421084a0c146cd446780a60bda116c22d00210fa602b8c46818f0e3401f40c5810609cc06840138c2a119c06380c507d210a4215851705a618b42e785fd00260b8c23380c5016e07242f68a710b5d18b609883e90852145c169850f05360aca315c0dd00d518566d5861508ce361c5fd4013803e004c20281248c4704f40a08aac8b5f2fe42d746018236346a15fc29d057d127609e813b12b9119e0318061003e004c23389ef093a10143398601024a0464524449d8262188a233c6230262119c02a84050cad119e300801f002619cc092811907d201940318061149e292c242868b0932114c1fa88a30c450eb621483ac867b036424e42d980ba) (ReplayFast.packedGroup 6 0x274c00389cf17ba063c08289ca831f065c0c789d5083626fa082c185020a26fc0c68c271379041620d89d5032a04144de455b93a611fc12c859f0a720e941d483a7139e27644ea8591138204fc4de81a90ab5167e00080091a6116460cf83bb00ca275c00184e30b2203422cbc07d074614e22c8c9d701da23e424889c508fe067c28889cb0ab626f432182af139a29546088ca08adb0e8c2b3cbd513a1156e09a8d41020e326a107c1351379001e240835d04ba13b41d280070682160c2c984d4800f13b412e8481074a001c2cf84d4800f003c00384ed04ba03942ad8287047212041ae8529186201ac29f88f9138a083c4e1823b0266271a2adc48104ba13b41d2856d0b3613522a5c9c904ba03941af85db138a08344e489d709020d7c27680e5138600dc03584ab8a5616442554537999226fa253c0910305125e24b823f0476278224bc9dd047a2ad2245c48b0d56046434f448b822a045c38d442789220ef413d85f506a50f8e6738a8e87c30f8454b839113a50f861c9838d13a10f2e06f8c6305310dde01784b9066d0aee21b8c908563014c19b4299871a0f2a148c26319b50a2616881a305950a0637d81190d8508a6085815c824f011c039411b86be0d5c4d14067936a0d845d0401d802a009c14881f88007000c061802906a6000c0618029003a0d2a01ac36906ce2a3a00ec405003a00d408d80bf016a072400a8025024a01fc040817b0b6e019c093829d0c0616c40db8a5305762942093c5f30bd5046e25385ee80cf02fc05a81c900fe020400a8025024a05ec2db82ab17fa17ea00ec003006a00a4012801d0816046c033848b080a0f842848299024e02fc05a81c900fe020400a8025024a05ec2db82aa824f180c2fd85e908560a2208dc01d0816000c01a80c3017e02d4042807f0052009400a80810236122c2028ca707c20724092839f0a1205ec14c8581092e363416984c1017e02d40e4807f01020054012812502f616dc041812705ce09fc12981e7055618342fd8d810c0d049e15585ee823702fc0618035003a102c21f8512803b00d403f808301020074114811b05a2141424a8211041a094a08dc0bf016a021403f8025002a02042e085d50b92176400885e31a1a071c09385ad0ba206dc08d8a5314da12b45044229806a021404180811b1a0b4416985110a0e109c3258bfb0cf900760018035018602fc05a808500fe009400a8027010208e40338405194e0724092839f02f616dc00e84b903f214dc114866b0c8a16d42fb81e90501007603f8081080a0054012812502f608e4060801d016a02140148083052e0b446c885070a22109c2ff864b0b721a0c14182b080cf08e401a8003017e02d400881c700cd01d611f823d14f1019e061808500fe009400a808301020b4428284950c0a08342028ca7024216dc1cf8581045214da01ac003018600a4203834a8007000c01a8075017e009409a80b5002a020409081c100ce0ddc09e8141153d0dde41e8a50806b00d403acd05017e02d403a81c886370d846af4075804a100c1f14035817e02d40e080c3018202fc05a80350b6e3094686840500ea021409e81410c462aa4553840d063500d600a80250242021403f808106ee03ec63080bf00fe00940408035026a342c09885e8806b0d8401a8641080a129e6aa8648806b030403f80270366270406a8035194a11fc242820914c10dde2d88d1b0b650c6e1b08654856306cc08a8a64850306cc08a8a5e80eb030c05f8d0d080610fa001c003016a0304140807509720a5a140c4c1000501d6001861100ea16ec05a80150106020410d807306de0b44282847c81f7191c50a40758006156c30882b10b76171415b80c1004e082405f808500ea00940418081026a177418d85df06ee03ec4c6898f12fa25144b7892f0756097c0e9818d0b5103ee2d5800308da021403a808301020a0411e828301f6250c4c1892d094e06341d5859686ef021403f807501060204482890f121a23f4483890311f6074c1d5818d1aa50c6e03f837706362434242890286ef2634242896e863716ac06180c1010a01d4041808101f61204242896d12ea2504495897b047a095c1d5818d09ca139c60140fb8b5602140418081134a26044a58973126a097c0e9823d031a03ec2f18c3d0636159c1bb854b029d171606080270562082430b85ef0536283410f42b180060ac46ac855b042a172410686128563000c2308499042a000c30880c1017e118424c855b05c60b4c0418081041a0b4414c86130b8a143c158461380fe020c200c4010c26240411d89068c2708f411f89608c23000c308801d0052009400a80270102145430e8461093208346c882a70c25187628a80c3018212e42724613818202fc05a808500fe009400a8027043e08242468c570a1212fc1f683e3024a07042db8581123e23e41c789208c23030c06080b5002a1454039821b06de12e462b84e48ab701fc0418d1c8007156c00145bb818202fc1714581802a009409080bf026a01fc040861f0b6a17dc0988d568ab702fc05a808500fe009400a8083010201cc10e821b080e10141b782530d161cb41cf817b0b6e14dc114861f1a3617da29bc07f010205ec0428a7b151a11bc2dd89d0845301fc6738228892f17046aa85d084c3270c23789cc8453021403f839f010629f454389d3148a))) (q (ReplayFast.packedGroup 6 0x6540c4818d13aa27044df8ca302160bca1e4c21113890bce0848352840730c4633820285bb152461881d3059b0abc0fe4105820a275a145c9d108fe195a12fc57d13a5091e24189d6843302cc6134109891e1422083c2b7046d02ae4e0813f11f1028e05180ab13b209742f140ab81460954015820909c2028c12a801f004a00ac05980d1015608dc4e382571392042408385d482130a5427240ab804a095400f80a3005a005c015866f015602c610480ad891a1422055c02d004a007c00b866f014609540158109021a26f41048491139e0b34053c3f70a222752051c255005a005c00f8025005602cc4e2826704ca096412f89d9139627244e389d3014e0dec02f89c111f202ac33782c704622f8414589c30a22139401b89d50886028c0848536814711fc05880a30a12326c4e789d706be32942ba89d107161be2055c9c50166095413282e31395029e4e2826713b20ee44e883bd139e0bcc1df89d513a6097c4e38259139209944e580b1015a02ac053825501ea00ac1188237048e0adc16389c3137e073c20682dd0a92153c28f8595006e10c447c84430791038624182670a7e157c2bc8598804300ac059820f08fe008410289c48043038401380210166086403d807d138e274413583b50a73017c06888f9083303c42f4421984ce0ea42be81cd0b5103860138021032a06240c989d51382272c1dd837a818f11fc24885a3139d00fe12c8261138203841de818900b60db4063847f069a0ce464082ef05ea27444ea89cd19f6339c2bd803f13ad031e12c80e1039e14fc2ab8c0f0aa2031c4ea83a71a8a01f42b340c7877a2f54321834b13a2273417780c713ad066e4e380dd80f608ec60140b3833603744e980b3139e03341b285c281bb274c06e83a713aa08642e288f88433274c06e83a313a202cc4e781a186da2f5206ec0dd033723e405989cf019a02e41b6834b030b006c03940dd8432270406e8079137e068429b40dd93a615f40cd80dd138a061420c85388433274c2be819b01ba27140c282190332067447c89bf139601e413285388afb037c07185f6879309844e0419b88fe02cc4e7819b11f20db405989cf019a0d420cdc47f0166273c0c280cd0afa0f241a6833905ea27444e6807d033515f606e89c5083309942e489ca879311fc05989cf030a0dac4e6803907d201f42f5419b80720fa2059c9d30c0e26f40cd89c101c60e940d089bf00f2061406e89c500b6069c4e582650b3a16240d489d50886182c47c835f07920e2c059857d019a10c4205840d13a20fa420c80391399182e30389bd0ce6274c1d28607137a06844df8079030a03744e2805b0336270407181a71396099429e8c2f0c21181e4e983a501ba271402d81850c16270407183f713aa06ac0d289cb137e099415780790a7a30bc618813f11f2181c308c35506de275c62689cc8c0f03744e280b919da181a305c19f1481181e6be89c28bff078c11b45c58352067c2e245eb8cae274206ec1850bd627041308199033e067447c89bf13aa272c03c8211041a275c4e489c301ba096c01b89d30be70da42f945eb8bd6061409f89bd034e06840d48211139626fc4ea89d7139201e42ff89d300ae0da41d38bc88bff04fc4de81a913aa110c4e945fb81c203742fbc9c104c223e22facca7139d17ce1d383e88bdf0ea44e945eb842a23e22f4c13f1381178e10889c88b9306740d385c58a6e27022e1cca713990416032800301a2336413c826f138e27144e4807b03a6170c06e81051aa5166613383a109a90d061de835285e309ec1de84e48427084c2d889c884c3085410cc21904c217144e742618b9227545e689cd043227144eb800301da12141ac82f107620d042c18c2f181e162c2ae89c704ee09844de8c5d0772274c4e8821d13920394277829884c317245204219979a27642cc89cd13ae271410c826106c6274a10cc9d701da33b41b689d30432273a2ccc9d709d616d2130c9c304c216622efc35506ce0d3417a89cc8b8b0db45eb801b1925170e00184850906273c62189d8850f09cc4e3807b04da272413d89d900b2095407283a909da2cf2131c57909a9061e276860a820f01ec24889cf00ba275c06980bd017202ec05a810711f203b402f89d3138227241d284ef04ae08ec2e28c02820f12444e789d701a600dc1b0806b0a4e14ac08385731392095c11d828709de274a083c9d3020e0e941d489cf09222762083c0f11382034c05c807b030e098c4ec848d020e14de09f89bc820f04d408385c2830f015c09f859d137a061c29b45dd827e083a2ecc3f7041d175610689c280bf017c07780d08b230e941d183a70752273c4e889d513b2021432b87230b2227222e8c2fb19a917260cf844f0d1517160c28189030e26f466389be8b8312144eb45bb832a064429b89bc8953037c0354219979a273417889d9000e13a44e48219095116d610e89c8879b039427783cc8b67121429f45b1800e275a2b5c277077235441c1802f097a08c2268c23b050d12a624089cd04c20d646678a3f095108ae131822b0ad613422d6c07b132916ae4e38cc5137d133e072826706be176a082c4830aba157c2bc84cf095a04144e844cf89d6120c12c84ce846713ac241818f00f601e400489c7137e2f6c1638275047208ca0c7c25900b616a460181cd03a608e459b89c6820b) (q (ReplayFast.packedGroup 6 0x162c1e68269088207244e0419184ae1342070c4ad0455029e0ca89bc801f003c4e4406186be12a2007c00f13ad00862ee89c0801f0f2400780030166120c24289d9139e09c43a7400f807e23e4010806100c601944de825f138a273c1b080e10c4e0abc4e58217138600dc0358527001e029c4ec40e18042038403280630936273c03080a71379038601f88f900c6271403289cf04be272c132848f040100860ee89d9000600fc47c80b3032200844e2849b04ce038462a80d1138e097c137807b0aba272c61881db043226f40c982af0bde09aa0edc03f11f20d9c4e686430bde12dc4ea4021832207744ec80030166314c01089cf0416270c12f82028043007c1a489d3042600cc01081da842700fc47c89d306d213a425584a8832306441e44203807e23e401b801f016632944e883b70bb227520c8c1dd13b200fc47c80b304ce038462a89c704be157460c85270322273c1d98200832300fc47c85df007e23e4035803918d62732070c267007e23e41d0825f0402273c1dd83b513a627544e884e906d2165c0708191032e074c4df89cb138e0b1c67781cf138508061b08aa483bb000c01f88f9016609c44e980d10afa0e841de83b9077e273c4e889d5189601f42c18c2f181e329401b89c30416271425b855d1396271c67782c705862f820d0c03105ea0bf44e689d106c60a6201fc5b5007e274a0c5c2af041d00fe179801f0166083c12c85fb13ae09844e08189007e273c1d2835d0c5900fe13089c10312096402d89d709de17ec0c5836d0ada15042b98245139608cc10d89d9007e270a0c5c07d034227420c3c2ff07e505364ec83bf029a275207ac9c909de17ec1de83b513b2274410481d503ba270c60f89c6818b0da402b807d04ba0e840c383e919ce00cc17a81da8163190c22189cd0cae00e44e889d70422272427783ca801f30642bf835b001e333a051c5fb0ab501660598063018a271c293859b00060344629827b1392276427583af0521007e0168203139e03d44df801f07420ec41d5820113a9007e12f8203139e08644de80b1138a062c4ea80f5137e007c01280590312064c4e089cb04c2113c28888f913b2028c4e984cf139214d467940a3889e02ec0678bcf02ae16fa02cc0b1138a01644e58203139e170405889c501ea26fc05185ad198a271a02cc203139e08644de80b1138a0abc02c821313b20ae42e080a30162035c4e242138162271410189cf0146121c06b818b13aa03d44df802d00fa27440e1c3b7038501660c589d501ea26fc01680cf00b201f4100c9d10387106c1c440598162271410c89bd00b2028c29e8c310386276413b8c07138d070e10189cf0146121c10040b1816209cc4e3807b014609b44e485fb043226f402c82791396064c2a0857703862704172819302620b6a0e1c0b104e6271c03d80a304da27242fd8219137a016413c89cb0326150c2b7827b13b2033c0c589d501ea26fc10189cf089e0d4c5e789d10816070a058c0f5137e0434085802b0162274c10988f90406273c108854a816302c44ec42138406084c4e74353876e2b5a15cc0f5137e00b4015807b00fa271c15c89d085bb0fdc4e742b9877208dc0ad838881eb03d41a989d9043226f400f8025016609c429c835313b208644de8203139e0efc520418b8406273c0a6c21907ee26f207ac203139e08644de835313b203d40c589c5055e029c4e540f5939203d44e5835313b208644de8203020f029c4e740f581ea17ec01582b90a3e053408389c68573080c24789ce81eb17ec1a989d90316271410c89bd031a080c4e780a301ea00b4067827d04ee272c4e382af05720b7428f814f0756102c1c489d086a7097c10c89bd0262080c4e783b3043226f40c680a300f2062c4e2848701ad062e015818b06a617ec4e4826d04110d4e0c58353043226f40c680790406273c051853f13b208544eb88f90902148229fc18b005615a21a9c203139e00ac1d9856913b1062e1a989d6829b080c4e78219137a01e40c680f501460fdc4ea80590a76151c0c5814d1382059c2c3451f8406273c10c89bd00f2063407a80a307ee275402c853b0a8e322c15c81670316161c4e043538406273c1a9848f874a274a1a9c25f08fe08644de818d00f2080c4e780a3042a148447c42f3842a2712101c219137a04c410c89bd00b2028c016820307420eec1da83bd13aa27444e989d9032a01f42be85430b1a0bcc1a7835506d627344eb84e905310bce10183bb13aa08644de83a1032a274c2be80a3076a274403e80590a82164c1de89d908fe275c27484d4840700b4101834a84c718ac00281fc840708644de802d0166147c4e5848f015e06240c689c1137e0984085810d11f20bcc4e283530406326c6718105820a2762101c2031392028c016835308fe326c10089d90abe13b413142f384f20bca247c51f13960d5410c89bd014600b400f802506da0d4c47c847f027e329c4e089cd13a6275c1bd80390afa1644247451f86aa08644de80a3005a007c0c9835308fe0db447c813f194e27044e689d313ae164401c857d0406123e13589c9138a13bc24883e909f218ba135c59f01ad080e10c89bd00b2028c016848f04da09bc13589c51396271c0c9807b0406097c29e448f843226f400f8025016614e2221c36913ad0bce012801f0166034410c89bd005a) (ReplayFast.packedGroup 6 0x1f4c304860d0d1a1c94362413f81821fd4285833f097e04fc3f9405783e2015a09fc45509421222089c4330a25016e0e7805b048200ec03b8557061614c4291851d0ab207ac14f8113055502c61f880b0810f021c24b89de825f03c40e4412d9a3e1d52083c13100c5014602883f117c60492082c279041103d616a8bfa81bb074c41840d7815a077c15340c786de0cba062c0ab0935030621b84e10a2502fe0ae8163034a107a05bc99f071e2672059c9e3158902c602886770669021e04384971566090455e40af992a0d2a055c2791919029e05d8c8e814700bc63b87ce80fb1cb407f817e80f70a0408b81150fb501e6627851680d72bb44fc823f15f101a642981bb1089013e0bf804902f9012e027804b0301019605a80bf038d018e08a814280c332541a740598356078202bc69b08f900fe19583f280731184193403783660ba2010c02d0036048200fc01f022e0464363401f8dfe04543ef4007800e28ac507823b1441003e0d28882801706940b2400984fa33d2003c00716c208fc5a04007848208f459d400586c22a4a000c219137a00fc47c85e90002001c07889c904b6272c12e89d9043226f4083800104ae271c12e89d904b22efc4e24001800e02dc00080050b22338a002c219137a00fc0554001843226f400589d505ba002c0008005138a00240038219137a00fc47c813f138203c44e4820d1386338c06980570a26275c5df84ef0335002e0008005138a00240038219137a00fc47c813f138203c44e480bb01660b8c10689c319c6034c02b844f0a2207144ec84ed01ba271c161854b195e2f7c4e74009807e23e410c89bd000e02ec059813f13820b8c0788ce3031a06544df89d5058a1444004806313b100260038ce3043226f40ca89d5031a26fc01f88f90162328c0844005800a270c0e7800b0a4e30640fe8001000e034c01f88f900ae0304004859c801700144e1803f11f200dc10c89bd000e02f409f89c119c6031403085f51399001610c89bd000e02dc01f88f9003e04fc4e08ce30016149c06289cd000a30c4007807b00fa271c54289d0801f00fc47c800701a6015c053853c800b001c10c89bd007e23e409f89c119c6002c29380c5139a014c634803f11f203144e68007016e02d400f81cd000a00c403082f5139d002e000803f11f208644de800701a6015c60c80090b3a03040c681fd180e26fc0e689c704962fa2004c07b00f216aa000c219137a001c01f88f9000210644e44001800e034c01f88f900ae08644de89cb0326000429e8c310b3a149c05e800b139a00244e282af01ae098c4e9847f00d2018463589ce801308644de89cb032600fc47c8057000e034c000859d0a4e002c4e68009006600dc4e181d5000e02ec05b80b5007e23e400f820908fe00c417b82f513a2273c2d389d6801308644de89cb032600fc47c8057000e034c000859d0a4e007c05985dd1382003c6714001939608644de8007016e007c03d807d0012271c4e880011386075c23389cd0016149c60c82cd041a2712005c007007e23e400f80b3018a338c010400184fe00fc0f3821f000e00e44e08ce3007e23e403d89c7001600040698bb708fe275c277836900d6149c2bf859b018e13544ec4039807e23e410c8536801f00fc47c800701a6110c035400780b2273c003800f077616ec4ea400f80b2273c01f88f9000e08644de81931396028c059818d137e0204032819513aa2f44082400793a6028c02c89cf001e001c4e28259007e23e42fd80af139a00e41b283e90b3e01f414540af825a271c04180a300b2273c032800f000e271412c803f11f217ec02b80b305ea02bc29e807d13a20ed4068827713b203d423f859f06aa2f5207ac007138a091c33640af80b2273c07a834b01ea274c0518059139e003c00389c50bf60ef41da89d913a213b403e834f08fe02bc0c789ca825b274c0518059139e003c00389c504b200fc47c85fb00ae01ec2d68cfd0a7a11fc2c98529018a273417a80f5067215344e889d9095a13b426940f5807e23e44e98529018a273402c836b139d031601c8365095102be051800f000e271412c85fb003e02cc0c580d68147028c4ea83a713a5028e02c89cf0c8627344e9803f11f202bc02c89cf001e001c4e283a306ca274405186568183007c059812d041d029e00f80b3025e083a02cc9d3001e001c4e28259007e23e42fd835f074a17045524007801e09fc01f88f9000e09ec4ec89d300b2018e2a589ce80b3018c003827b13b2003c4e98279139609cc4e382550bf600fc47c89d706d2029c10389c306720162031c00704f6276400789d309da0ea413989c700f609e44e582550182018c2fd803f11f2007c0598355014e270c0ea85b1139e275c06289d5016211fc09a89bd03260a1a062c03f11f2015c00f81970be6167401985890341029e03d8057006e08ec0e8806b0a4e14ac2b0857319a230f40c8828505ae132c2ce405983aa003c01f88f9000e09cc4e3827b13b2033c0608063003e2744256805919422734029803105ea273c1b08481040e232a003c9d300c6003c13f80b313ae000c06880a701ea273c003814c814f00fc47c89d7001e17ec00f80b303b6273c24883bb076a27644ea89d1040a04d405380c483b711fc1d0803f11f20da400784ef0166001c4ec83bf077227544e88c4b185e))))) (q (q (q (ReplayFast.packedGroup 6 0x22a20f2c18b03ca08940ac83d703620c140888b66844b028445c41e583ca051410581111a360eca105c1811b1e05f412689f083cb104c61f88c08373062c3db80a10f7906c60ac8ad3059a0792006c3a1001a1e940d8874103d230cc42241b18742003443d83a910e618ec31f88450472130c43688791b42113422281b1037210a4217826b0a2630142638225060d00361d4800d02cb2b74461400d87420ea4034800d07560594214820b03d2330417bcdad102d05961d5851705a62fec17f400d801a00dc1eb816505ed003601b84c3075630dc088800d06d9082e0c6872882cb10a401b83d7098605940a28305084a14245728d9a82cb0e9c692820a801b040c00683f302061c2c19981a5002e05921d9c817014220421d8c70b06650eae3de80f50f1901a642980690d210ea620180368417082c40843a790a6082c40b436d8a2e0db403c43a190aa21d40c6881881df03bc039439599921d0a1bdcae5015d093e6a3824f043d0db60d189ea81f334fc21c80f886b703ac04e42818366041a009c0130501098e009826284e7004c139425b8026096a0f7c01303dd076e00981da832f004c0cb43398026288a18ec0130d190c660098318862f004c2e840098026002218ac0130d0103e600980f88627004c337430380263122175c0130d1d0af60098be684eb004c18e41bd802633620b8c01306f505260098ca881a3004c0de405580260342018c013006100de175886f02920bac437805504ea1ee43708115036600dc155865302e109d6175805511661ee413a88b508ae0c0c15e88ae86070f54451881285d70bac6968d550d710bae02a8dc304ea281c1ad42bd88660e6452e841484eb130c011405580aa10240a3c433028d091e21986150822108a121c817142e1ef2113c1b70d21086611184b282932b74458408d86e6303202ac055097602320a3c5170432114206cc23709fe09d428a408d80aa023445987b9098616943aa408d80aa023406c8147117a367c3e24147828e370426181491b3e1e920a4cd7508de30cc38b8ce505aa1e320a3c8bb1b3e1efa06cc85107a62b7c3ce408d80aa0524261808d117a21c43ab881505aa3392046c227011a21ec3af881d19a62332046c08d054203643a0814710f1036615083d305aa3394239875c811b0f4c1c5880101b2186430782830672131c1d785150a26206c1698429044634ec26682eb011a33aa113c8c910ea0c8c3ad41498f3a046468d87fa828f13cc6948d0081b3130c394408d84860c5c046405581b20154453884d114a0f4c4568149109a20440a388ab09ae06460c8814b84aa126c1dd80ae82930f4c69f88ab1022051e1508d2a80ab051c45788b300aa22d20a3c0d9140e22ec1e981471a7e10a45e388c6828f22ec1e988c5118e116c0a382470a25051e1ba8a1c81b3036445388a507a62b7c3db40d981b2051c457830307d604643dd414781b2051c02ac375181a131c02a8512828f036445a8ae11ae9036618988b3118e22ec1ba83d31192197432c8bc1178e051c0a4814b085234d43728513118a131c15e836d0962089c11288bf08ba16842168cb304d60c5406c8c148627215c42a884f10a221641ba83131b663034274839486db004c32f836c86f3004c1b6c5130182145c13e868c86b7204468f87b686a700ac33a43398c1e36e42074327972a2e3c185c40d15d1012604f8d3300920fca17fc8bf102e285c3ac42fd854a048217bc15300f1015e0098056857b145c28982d3098e0af427e84b285e719fc0c142f1858e058205bc0b712150b6e22d847884c3099c130405588522eca009c0130b9e0b6c2e680551a3e186a009c40700250b7616a867917710b6e201801285af0f5c5de42cd887635e208dc11b136e2ac45d1411b9afe046c4d542b9857221341e2885885730f041e3885c853f0a8414e87948533210c614851682db043463c416b9b520ffa0b4c16902da05ac5374169800205a4501429189861492145cb2902762a6a143ca3917320e445c3428581ca038c587428197760fca13bc3d5110d09ce1ef83dd006102ce4f180b313ca0e4c567426d965a2c8c2438b0284d70f1427a84c70a2610a4692426987e2048a132c265132613b44db426589d213ac4c842638106175a114c1a3058a08a2130c0d50bb5097e5cb8b65095a2e3a12ec7290e2e041c353407580ea000212dc5150e46145a12ac5050929092e05e80cd0381091e2148bc6848b0cf46108554846727bc502816913e908be00a88f4845704543694219833a01e2109c07f04a507ce0d986fe83df07bc0f98030841f077c153810884170b54639420394e61274557420184022c442758b2a840313bc2748b1482bb08a45f9815c831f063c44e81b30e1907f636981bb0dc507ae37c841e83bb0f1c1e188d283b7033406780c30cde0b8a0ebcd8d17e9046e1ae811a834300ac0d0402388da008a0eac3ab06f1074e24882f0839b0b7c2e941c781b233320d0c0170bc9061e17a8186801f106c007419b858e02e405d85f9045e03fc253408b81b2332c0454197823e047418c41919a7e02ac0f0418f836a06ec36e418d85aa34220c5c4c3002104fe09f87b282c710ec648413f827e2b743f7413f827e10cc3f383d508522fac3cb414d85be0b3a09fc513098e100c3ee84070f86053409f8cb90fa1053620187dd07a2) (ReplayFast.packedGroup 6 0x28c21f1c40b07110efe6da842085230a441cf40e781ce05fa1a7c513191a145214bc297094d072629381c8825f067c09741e5837a079216cc2d90d72045c3dc42d9877e0454370418587e219ea03bc259048201dc02e83a518060f0c16c4137826e061421f8ad0830b0d641ae8ac6826f2b345658363158503f6098835501fa06141be834f005a04dc1f140fd959a04e407e867316462a540a089aa8903149c0e2801105c5110e3d687f105061c7a20dc3ed06690f2620d807580ea120207bc01911ed03761e480dd06c20d744ad40dd96420da44ab403d81ee00f406e4419974e110c5d84415802a00a4198441188c210421edc7c507b622dc68f881c87b720741ed8859001a100c46181070dd2130400843db90f6207416a87c5053a2fda0d8c1b107da101420185350a0e02bc0e2818103321a2c20a41b187b60f5c20181c5098206c205ac01501690f2620c895c80fb01f40c143058db60c140da889a876b0ed40da83c9113d127e0c6873e834f210c0d38516832f065c1f9437b86f60d2a0d3c1a7093d14de1cf84c318d914ae16282a68a530b1466b41d986a60762293c19d033e145a290cc95068102ae28a80ab0a25147e250800689d3060c27481808857005c215451d817602e417184648a330eac0af8b3884df09bc28a44ff94de256c09e8aaa83fb07f40da81b310e513f62f3816906be03ea0c2c351069e02f40c244fb8e9606ec3be44f38056005c0fc420184022ca459684ed162512ae255851289d70f6407d835702d305a456c816913e62962254c6e309521c3a145c28b15a113a60cc812e83df07bc129406780ce16f226ac23f16bd134e0dd87ae84c309845354075800201d41208a8289a300840c343958ac60e5218fc021063d0bc625d832f0235084e0418212857f0eec1de8518819330dc06482be856709640e340578032015a128c50f0565043e18f810e849f09441274057804e015a0cdc19b05e1133e5728a10899b0e9c62b4129804204a2265c11b06e2003225bc35303bd124e07983148637144c28a849303560c6a259c1e301b112c61e883d50de90fa625283e889571f4c27240b5816a01ca254c3c707861bba253cc970a29127e421807887b327b45148000841335846b54105841204141ec449d978a302428a449785c60232247c19d0a2d05860b08489834606960d2851682a710f40a94483827624ca240c07514ed0bee17d844a861b0c3418886f088f306ec0d986ac88e7236c49143ab819608c414440b78b8e0eaa059c3e1016e04f40594471840a087a20dc087027a1002101c2030836248a237c0410d09119e237846716f20d8c5bf446f970211bc5c1429784e20a5a033c06706d235b44d4446f86ae2df2233c35d06b22dea1d4c0cf0751117606580b9052d116e2ff8252888b2c0c09d8a8088870d5c5cb443f95920d5c5664435861e0c443b0442f865e1052216c40d13651066594835f1645080e101814111410f8e20c893a87c30f841f18a8c885700b419a441b893a24ea20ccad106ca2b2220ac11b0019104e2488cf084f3116c2648488823709e408d4411841a3272132c2651375016e0e7805b1559103e6408cf10a250ffe1cf84c487d30c4423884fb07c90f7e57e8b0107ee2a821eecd3f09ae052a1ecc27b0a2909de1e88276879b004442f43cb836a1d221e4c1b307690ab60d082ac877f045c08c86b8814f029c0a443b781220152135c1b304d50ed636f81bb0e1d0ebe1d781b3135a2262178c1a305e10ece1378bca834300b40d0431f87b20c7a0e6c0cb03990b6601d82d883ff073c0ff40a38032028a1bbc01906ed099e13385da85b7142c16d43af8db206ec384426b83761afa121c311061e04c440f412984860e0c066812904d508a628382290c290eae27f849a856704c4159439785c2194428b416d8a1204040b642df85be1dea0fbc4e3092900e60fb803881c30ebc07041a98352069c28b428180e20a04079434789ba13e21a2c34506e10c6618c849886370d1c21f4229886608a428b427986360e5c6ae899a8323135c0c88d3e81f3135c0f08d3f0872052c13c80f905c507ae281843303d6044a1d4c0bd052d0d061a08c830a250e9e2308d5905ea32721d0ccdf0cf611f21c6c43508a10dfe1b0835d12410c160d986da85e72fc408042819a66010404e809f06e2289400d834084d735e41db824387ae299a0dcc04d030506c600881b0806f014c3c7400d801a06e401b84030022090c13588170dc60a043de40638366018a135c22704d5090e40082f30da5004e41380128373003401b83a10372100c56e82430eb10bfe21e8517034635e2179c7a5020e21ca006c4bd00190b3625e8010820f06d4083408d8e3a1452006c00d006e0b3443a86d3080621cc0da8447085210ac2898871098e0a4c0468878859b00dc20182cd044e205c68a87bc859b00dc201800d0dc609ae0fe8690821f043c01f803084c733dc171420b849613920f2c2630a2902de05b8d71071a0e4c48741b185e606020b2c5171b161452006c00d0752062c0b2887510f621cc4368da1036206e63a08801142e1e920d8c037031621b46a481b1006e0fc443a837f01fa2b1c568849f08de21dc55b8197041a094424c8bd5016506c643981b10416234443841658752059400683a9031613141d48037001a062c0dc81e515ba)) (q (ReplayFast.packedGroup 6 0x5e40ce840f046e11b410e82950432100c0e4811b01ba02c418884bb06aa11b44138d03061e0b34005817a8433018c236817907020d5410e82f0833b08441ee4179833a05e403183810976146c3e4419d870205e42508323046e06740f48218833b08dc0ce8cc10e5d06761c08063142e12ec0ce882082f30c8c0bc87e48647349c031417980c6349c0318237070223cc3bb81e9097605e467442198a8e1cba07ac06300b2149c11b81ab05c2144c263832308aa08643978739046e1d1c07a84510ee5086610c87931a421ff210cca17027e08643cf432390c623cc3bb84570431016602c8d3e862306d40d98890861f1c1428d86ec846f12f403141dd8bfe0d4c11b4179861e235a0a5cd3f09ae2da40a54067870620ec3f484031a3e2392031c0670fd20e0403188e506220e1a033c06700c607740bc8381094a0c8c18784c3119d0c8e69d88e283bb0fa41c04179870212940bc81dd0702172c09f41dd870212940bc81dd0702172c3bc41dd87020c44252847682f30c8c3b54067912e018c1c08887094a34f444a406380c60e14201808906860e02031c381070a129403181790701018e1c0840305320e142528355112220d409880630e0207740c5818d00cd07760ee8ad0870b100c1c14381844a0e041ed8407070723bc56e8896870312e400684bb080a0e045da87e2870310141c087f70fa90e06203840506b6221c503887e86b72b74167cd550129089611282cf06b609dc3d58adf110d0d6e203835b15ba025468f883486b7101c17ccadd01110b3e11284f10f7508962028871080a003411284bf114d0896202840304490aa62678380853f08f41208b32852f0b9458d41298252048a0c2c39d02fe060c07f818484e3046404a426f800a0e1212ec24d059d039e61580e700e5082610484fe84b72e545d78365137109460188d490241034608380d0848f14f436581190d6908a6268834a82e305c412d420b80e6011c1f941eb8696046a0eac439091e1dba0e5c27104dd068e293868a81bf11e41e586a481b708241b483630906246a06ac0d501be036c47f40d592b60354501405380a631920cec30f055211d20bac25703a23382053c0a702ea092a0caca5d07050646360830f06221bac08a87c6814f0664053417785f2106a0b5c10b0a55015e0158056828f068c2944089811213040bb87f102d61f2c3f58147094a1ef42028a070129051e3f5813f08ae05ac3e5814707fa1ef209ec13d15a105de25e808882d7130c04441478112101404a8a0709861f2a075c223157d02260a387f10e3e1eb404484c70d2a1452044c13f0e3e051c3f880890fd61eb422b8219015a00441358d6e8113051c22187ad0e3e0a643ca8131031a12fc05687cb00221afc0e2826b01122a8c4ed80eb052d051e0a380ad0f2a06343d6414782d61fb4008823503c2135c25d82e1028d05ae25c87eb02d612ec20287cb0a361ef20b5c7950a1a02541e88d2d13ce1afc14f80110159053e50d835b043d051e3d685130f2a180c0e2826b1086051c0b18a2500a9051e3e5813f0fc20e141ba81311551044e0bb8ae281fb2a6c1b28a90815b1e843ff80ad01a3347c04a40ad880a023e3d08067012a347c3ff4067815a023c43588530ffe019c26084bf10961cec42d8283078604c40d38ac1042e0844266406780ce02b625c808e80cf019c435408f90a6219c3d0808f01a2178404a408f815a023a068c869080a214c25088690ffe151c42940ad8ffe101442980d1147a02b2068c355094a064443540ad8ffe069c09887a1157207a439d84c3097a216c43583c315a1023e04a8311070e1e82033c7ff080a214c434833f094603f2019c1310a1e05ac1284005833a030453184070d2e034411480af0226138c1c6805501da05242198517035a0e64201820b053200cc0f582470a121264662841d041a094c1e4848b0002097423985430bda0e3c00289208067067421981130806101c53180c109c60e3402a83990d2e03440a480ed045202bc10581470532117c15b80d308820e2c26184bf0462003408d8067190a199c0198037011e02b2095c00700ea1b04252801e811f102c1e4848b000211cc047852f0a8a16140e581d5083a0eb40ca812b07ee053c52b43ad949a0da448941d5875a150c21881d5032a292a1ccc0f10d2d0e36293838c833b067434b427d84fa1b9c388427d8942128c389420b8806048a0ceca630866082c0ce84031922101c0898517081e002400680ed05e1067621f8433033a02f4255419d833a298c2198113001209f41dc82e30732070221fc4330a2d082e25c84330a9a108c0cc8079087e044c0ac820a8a9b10cc2a68512814f05d4053454d89720ee421f84e48a971c2c59a4549827624d22a3c33f01f9150e54c8a9706d2247a2a0c0eb043d14fe1b1891a8a7b045c08a87908a73351c3d8817a894f010403e43cd9a8e01f2176c053066610141584153805e006c0fc40958fae0bb43b68889105a1304473850f0262018c37b83cd11d2025468d83cf0222054c0c68d8f02b2217a1e6c50f11ba0f5404a88e885db222441682ed10be0b541508d0111d10bb617683cd11d50bb6141823905da00440d986f6879b22241e6885f031a20b21e6c7d7056e20b409884bd079a018c37b43bf9992210c1df40d181a210fe21987cd022505be5468b1902de) (q (ReplayFast.packedGroup 6 0x1dc43938d1f0e6d044e53f8a8100b62a2a07ecb43048228ba069c0050912060c0af40c78d662f1c3544045929210344ce40238046086c02240958d82064400f8c3b094a30341858b94808b13040118407008a103c06080af0a0a100c1a58677005a00a4638800d000a002c25e84c3006a083410b825503ee131c12781d500aa03cc0df844f0d82064400f8c3b02be12946068ae9081a096a022c403080e003402281f3023501160fa802380460a3c0118095018610dc0224095880e00342018095002a00a405a834b09860cc408d40958396015421c804480c709f400640458fa6144c28b84c30982011402a80090edd011628983bd043a101c201842e804700140318253008a008c20385170a261f4c0068403012a0ef40ee845109860b1c12584c103020cbc3d8811a812b084c0318253008a008c20187d30a2e001407e82e103b9008e21c8022808b130c201800500c6101c0db80ed08a2031c2608429097a094c00583cd04de085414c81fb012a032402284b10dfa2f1c3754045824602ec0ee800d03fa034c1ec819b008a11fc04640d382460d8c1218191149d011600680d3017a0b2408980af08a604dc2338193048605bc0de83a305ca11d40228afa83fb003405e81690592066c057813708ce090c14b8b6e83f7002c1e9872500160f4c006830d07c906f65b8835d16d9031e20184c30982031a0dbc403080e02f40318253098206f40db81f389860cba0dec37b015e0b0c10f8bbf0a2906de203814b8236003207ec055037a350a031c213080e100c6a3800d09861304197814b01fa075408d8091081e0304031824e829700140a581b681fb101c2618403098203f20dbc277043d03f6091800d1a8e0cbc08d8bd5043e093420981b7006b03f401a853f124103f607e8922836f1b0400f81911876129412f412d812a032425281f281d71b442a387148143111455d408f8032006c235406982622092019caef18c9002e0478033025a002c03484b9100e04c40068891112e0f1c44a84c10e8e00444248299093a03aa047c033100e100c05087aa801700cc0058892806700cc034800d00161f8c04787d507a2306c25f87c8811f00cc56e84030111019e251800c8067081c019806709821cba033c033040e019c26084031a3e1daa033c033040e019c04784bf0ec5023e2618add11a5019e0198207070232c42608772806706dc10384b900ce0e04047840303fa0a6c098850f1a3e00cc15a82db067607ec6ac88e0811f023c56e8834811f06dc11c812d00220e041aa8cd315ba023a103c1b7001604b441b82230eea081c201801119a62182111c00b0702130c46a8cb111da100c5da41b7801623c40db84c10ef106de41c800b036e23c2103c00b1a3e237a0dbc4b900ce0a0c0db8a6910c906de11c812d0022100c68f88e2827f0f0c006412d827e04b4201820703661bd40db8d1f0d99081e09f8403143e06da096c13f080606dc0968143026207f66aa882a836f1af409f84031a5a1f5209fc13f097206dc00587e2836f04fc25c800b0e06345441b413f827e07f40db8d15011106de09f81fd1a2a1eac0db82e905a60e040338517078e11220fec13f100e089c41a413f8e0e1b5c3808d97070104b608a81190de901a61aa838080c7081c02a400d801a0a541ed400d80d204fc034800d098212fc03184c7099218143e0406380d21e9438b82830f6e139c09682d30a2e10a40fe806309e907f60028c5b044904b603482e70f4901a600684b9098212fc1ed80690e8221b443c812d108a127411181a703fa21cc1e2844d186e04ec55f41fd800a100c1128d9f019104b603481fd025a20020fec069001a130440080110456346a096c0690806028668f80c880d3003425c83db00d2028467282d30a2e10a417b800d09720f6c0508ce505a6145c21484bf000a100c1128d5507aa22d45e388a481430034260872900d30034260829b00d20aac05081150d4d028600684b907b60a6c1558d6f05b2100c0fe4069801a12e41ed84c1097e01a43a9812d01421d62096c403025901a6006829b09720f6c260828314d201a40088005044a0f54068406980d2100c6aa884e80c7018c044429589720032146c47306fe24fa04ac095000a237c1ea87d9105e0a6c0684095812a2b740644179827e30e409f8d1b02f109de25b8104846f1cac38c87610c021aa209ec13d136d0866267838883cb1aec08b87c68193032440281e50811032610c888f080e032210cc4bd0972222c3a287a9142e20120f2c7a90536001413b80d0836b085426640d18a1e04c41fd40c98f520254068840906aa06d442381e5098621f4692880b085206b428b82d3019107963d48745186607a4445880502620a6410c84bf03c906d60c581b48433143c09887a9053600cc50b82b50676121444581fb1ab222320f2c09510fa0f1456840d18daa1ea40688804836b21f443781e50daa101c04a81b510150796437887d03ca08942038095078a36720f2c87d000a025440581ad0559070656e809482f3203456e883e81eb02541c3808881bb082410180dd06d20d742a4891c808b011431040ad808a14ea040c2b90159018e23184ae804710dc0f2400b80c608dc0bc838106aa067410e828d052a103c00585170a2603d417183150046020400a802500fe04840e084fd0b71002e1c0835500c6) (ReplayFast.packedGroup 6 0x1a2c2534065803a12e425e84bb0082101401480c50342001403281630672034c10f80ab020a0ddc213837081a7054c10d82b106820dc2032c015024a12d2014c041080a12ec04184b9000a04a40698015005201fc00180650b6e0cdc54c858100020e4454840d3818a010425d84bd01a613e418a801d000a071414040d3818a13dc66e8514818b12ec0418489087a108a02cc2e70d49010602c80410a2a337427c4041803a03141eb80c70976020c149851100b2137c0b18d0d097210940ae816700aa0efc25e8033081e001419c8040818f077c0824041801a087c020868b00da0ec4047813708ce015c27d80c7055e034c250874d03761dfa069cb4f1426116459740c78e56146c39a40c5800a102202cc00500b1020e267819480b30bfc204401d803a349a012cb33141608f459f401d80b2135c0ce8405097211fc00284e701060054012807f010a000c00e8125096a16dc53f8a99153a2a24000823f03a2038202cc19d097612e425e84d703c234fc02c8005018a0c6c282846906720eec5b18cdd06e2004428c840518bd031669f805908760ce2060c3c1001902ce0ab800a8147128400640a187ae002a049ccbf0015017e0cb850880a3107c0054035811e037c02b402d85e61cb2009c02b0025008e16e8c32801329c40054005880e00340288005023600140288009089e10dc21c8407001a100c63e8c870cee080c10480db06d20d8c4aa4005801210dc21c8407016a00140e5805e800b0014203821b016a351c02880350012113c0068403004632045ea8c7d18ae085407c802f005a0c0433b80d303ee05ec118812b032501de1f085ec800b101c10d8d4700a200d400684030046023c03b8005086a024c5bb8b4d148602842a98215039e2d6a050c035072209bc5d54093806a008c203800d00a217b41ac826f050d001603b8407001a01446a3821b011e00d400484290806008c002800b17262e1c2f68093067e316c3c48c570f0d025e25c84f909ae0cfc3c24093894a12840b784f909ae316c3c440778806008c203800d00a2351c10d808f0012113c02b8035012606f403b85ed06ba28bc1c7826f170901de10d8d47001a28d45a38b8b01c6085414c8b51026e062403b409386c610d41ab8a3b16962dd41c98553039e08545aa408f811e024c1b1835714762d2c1208b74812706f407e835d146a09045a3408f811e024c1ac8b6f168a0904519409396ee2d341208a42811f28e45b982411691015e02b8b2116520d6458d405780ae2c741ae8b1680af0d8c1ab8b2280a3101c02b8d47080e00d4201800917c631040288643089e01a606e800c80af015c01a840700a2100c5f18009089e034c0bd40578012101c201803517c63104321844f086e10e42148023000a01a405d8be302be34cc20a832f097201443e7800d0016015c02f821b042a0e9c118808f07aa031c11b816f078605a2047c075000e01ec251801e80d300242278035080e100c5f186430b1e310402bc057001900d600484070806008c00280350176072c03480930c86163c25f81cd011e145413d8094811f10ac288870b066a006415382fb018a023a049c069006a100c2038009089e10dc00280bb001a07340b0809317aa0e2400d80730235024e091800d052214dc00d81ea80d300d420184070012113c21b800d00d20f3408d8c8105be0dea034c009089e061201ac403080e34bc004844f086e10e40028055006a0614049839f030619dc5e94035880612fc09184071a5e002421c843700aa113c006802309760a6401a8d47043a086c10a806d00d20c2432180a3190a08c46c1812b09ca122c0b780010402025c1f5812c812f028454e8113090e2a52034c0050046101c2018009086e113c25f84bb053234bc21c8055006a085410d821d1a8e048c006829117aa0e2410c869d0ce200bc0eb84eb093208c42888063000e106407586b309921ac201ac123001a01a401a86c1003e129410140698246190c06e405782460372004c009097e002404b82990fa6144c203800d0806008c13780570236103c64983bd18ae00a400d8677063a079c01a809f048e330405981e480af008c004809700ae1f4c11884b90532144c2638407001a100c002800b1a8e087410d8c5708fa103c2558453026e02f43d88069018204c439b40c18182051c3b08d550e31051e1e18d1117460cfc3c440c18bda128c688878880d301d400380c1094601a40988d1107f1030606081310f31030608c81311065025e00484b90532144c28b87d3080e00342018023000a11440ea83b3179a12fc5f18051012e08342098277051a0304230813302920bec0a381810792122a04bc47b043d00263e985170806101c00482bb1a7e103c25d832f099602d418e81b680131f4c2898517080e00342018023000a0024058832f1a5e11440ea83b3179a0254106841304ee028c14680c106f208c424581490255025601b821f02ee3192004c5130a2e101c00684030046025422881bf073600241bc8d47081e046a04ac513080e003401180950a4a046c2078c930922006c0a98541012d025620181230a26131c3e98517080e00340118005001607745ea8c9303220e7c017802d02a60b84118815f012a066c01a821d0255077628b84cb036f304c228419b8246064e24583e1046d00260048a5d07fd06461de837a82df)))) (q (q (ReplayFast.packedGroup 6 0xbe20483f102720f240178737093e1d42017c40907e204e403b80b1005e01c409e874b0e7a0b54399408387921e04606877c80b3029c6a3804b808a052a00dc527003601ea007c4050be206b400784c30a4e012c2d782e300b21a4406440598cd200d46c781110cee002c1e783e6809710140ad400f8106062c01c84050be206b40008027004a149c1a78079179603a4092842901a60dac0e9839f043e003c02c804b18c9034e1b88309088e03d2041c001098a00e623084c10106101c20284bf007207146a48157074231e406981990d15034e01c814701a609d41a2803082af04040858c78810713040028527038a004425f80830c0a00142308409024a064405080651ab2042c06b411b89c20eec289407b800a046c28b406d80f6055a022cbd5194e0114036415d80ee0304442415b859e02220acc0bb092d055e3b280770ed1043603c80cd0039042e086810b0a11054e25480c100ee1bca096c12d0d6d053e1dd8507015d053601d82410aae30c4291857103da01c42aa41478422085c6ac836b18ad050610d81b4827b2e0c03e808d16f62f344cc412398fe048a09bc18309d217c422d412d825a06cc0028691011104b600087b5000a0224202807713d1041e0648005038103f61ec80fb00fa03e611989f681bb09c404440d584ca050406a40978efa1c8439981070d5d01ee060813f0f05011604b80dd008a03f403d80f9129d03f65c6840d15cd011604780850089037606e808f010a268206ec9b500f62e4204bc0dd064e025c07e412b806a0192094c173038903fe07f8b38824b01e408d8c451751048e5ea80aa817f02fc032411b8ece2ea2089c505092a0ef46c1400b80ca366c0054105806a002a07fc3ab11b102c656880b1153604f409d8bcd165103f65758baf081a2eaa07cc9af081a26d2075c22d0299038e03f83b681c303fc46c40dd937210b44a840db81b62c84594808d12b5036e06d809b013e257206dc957011e2c8a06aca9b151613b454e40a9842a086c1928127017602e42668496805f2a4c64c89a6802f145c3b3802f01962ea2001c01707da11841948321065a0c942608d330a1213041d38003062602a41028031021611840808411042a084406a834b03b60afa06ac1c501aa006435186a1031a1a9200bc4c107da1184284801706420cb4001831306420c941a583a70a6a353c107401786520c84196800308be00c41f880170216368a00bc461002d0066200808d003100f601e830281b30ebc03883b481ab179c04680fa81a707c423840c5833e2ea2055c0a100a100361ab800c813f0d74006409b86be003204bc3650019023e1b4800c811b0d84006408586c6003203ec359001901ee1b3800c80ef0f1c0064073867e0032038c4a50019002e210800a80db108c0054065884a002a02cc4170015015e21e800a808310ec005403d82b6002a01ac159001500be000808c805b12e40474027800a068a012c0050391007600084aa803717c42404017802e05b200cc0250032286411d8a2680330a7c26a40158f620fca000c01b097a006415180a5003a141c06382a5000a004425c84bb00ee071409a8027029e005413f84f7042e1454289816b00021a2419c4001838a297421d83bb0016132c134806909960c2428a82d306aa10140bc8001005a0c1451b83751aea35ea016c0d500d600b45838b1f095a2c92016c02d00f61214136402d922e099c53a400181be122c02c800114c228241308916802b005424984f8804f001400884bb00320a8c0528525043a086c0138085000602d468c800706de101402040278cc2137410d821d000a004429280190546029403b82a5026a071425d84b9003a141c063831500da01c401882fd001a0bbc032802700ae32dc016802f13fe280c1ae8a04805f139c0178b0315ee2ca458982b3164d00be2f6802f16420e3c58f402f86ba025c5558af515fe29bc58584a1007900b6003802d06ba2bd4501823f161500b64ff829f161d009e0068a0106fa061c039804080330064052801d020a08d400280110972199459c83ab059600b40b1833900aa13e4288864d083e09cc290806d006e132a00cc4b9005e009c00c80050022007404d84f90976137404f807d015601c4076800d14b60d3410d803481570714079407d80fa194418a409b803a148425d821d0996023e0178019035e296a03ec5130a2e0b8418a407785c2032c0d281d680df209c18b402d82be2ef40858bf2802b0054013821f097207e2014c7b107e6102200dc4bd005a007425c8029003601bc13b821f039613dc1a7406f83b2054c27982a708d6112a016c005005214740e481a70036102424e801d09720874037821b06de00b425d834701360aa403e804100ea021c09882468083122c020407380ea001c03d84a10d8101961d783050a3e037a00dc029000a006c0b2852704c601e200dc01d080a103c00680290972001400d851708ca2f640d480650162049c06e4065803a1014014800500361194244851717b2103c00684bd0236015c10e821b1a8e14e403b401b834e0074202840f18f6006c09384b9016201a200dcc7b003a1014207800d00520014032821d016a086c6a380730032005c00d80d903de17e429c803480ef023c06f4065803a101420784b90995010603a80768053001425e8041080a00a425d80c500ca) (q (ReplayFast.packedGroup 6 0x10146a4800f0046055400e8113042a009c1f98183009a0c0c1a48050804f005400b801d0022044c10a82a30806047c1f882510692006a008c4030022005c013815502a20074162807a804f101400b84030022062c007817d009e05fc07383f1003601145d480b905c2097469c401d802a100c6a4800f0046017c1f881b905790056201801d043a0074202821b1a8e00541a8802700720c14285802900e62d2c51d8b750482037c25e818f04f20ed201cc01d080a086c6a3801506a2003c020803b15ea2c445908a03042a00e201dc01d080a086c6a3801506a2003c00b82b7013e27fc5798b0f050a00ec12084ef042a2bf40ff8259039e05d412281c717b62c1c1c58b1f0ad62c92020c01d080a086c6a3801506a2003c5918b1315ee281410a8b0300e6016a018c21b1a8e003c0188af516222c84501803995fe09640e7814d0b6500c610d8d47001e021404f89ff162e2bcc587803b04820fc4277821501f6022c12c8afc801b086c6a3800f16522c8c5898af7140a2b6c02e800d074a039458e83f1024e085407c80b90ce62c0c2ac8ba904b214c434380ac8053019c05183b509720eba00ac405003a008c05e81270029009e202801d004e003c6a383f10305009e0088023003a101401480b9017a009a00ec405081e101400d83f1001e0a640344011801e008c00b8105002200d40bf80eb00ae0104071400f8046005c00780310072100c202853506a2052c1f8801d020a00d4081401d880614d400780c5003900e620181c48063101407680231856082a011c0170a0e0fb4201840507de008c00781c500c2356c0a8868b00350096135812c80470fbc202840307da140c0008299004a008c6a3821b042a11f424c8039030600c416b8a5d01fa018c1488153051500e62838397002d00c62818025042a126420180a1004f2ea400e4025880a141c207811b015d008e20283ed0295005e01284050002009c00b80050046071414c804b080a0dec0324027800a008c0e2829900960094202837b02823564106805118ad005e05480168047009c01284050002001426084bf007201ac01880810046030403b806e804701b40118823027e2102035c039004a000426084bf080a0014035807102621cc44208283027e33941698515098e13d2038c005145901be42e818d105101ae56e8039804a000425f8027080a001401c803100d61fe4401880f1012202c09d8c3680d700140008025080a12fc01c8131006100e60ae8881027e227a018c025098212fc14c804b080a0dec5658ad100fa02345638939065a0fc4237402780960094202837b000200140448299007212fc013878b0f6a1e6c3d3813105422b2c69283f501a1009e00282f8804b101400280310112000414c8039004a134c0dd878b0f6a04c40388ad0804b0094013803105320004035878b0f5e1ed40988071155d01ae0028001006200e465d80888073022403b87990f6a00de0c687a2804b00e414c8037004a01960a5805187e201a2025c0cf019a0b8c3b3403980de103a01bc0bd06f6052c1f880bd06f6001414c8069001e00dc0e2403180a210143858079008e0ccc01c800f08fe000400282991a8e086c05a80ef024e01bc10a83ed07e202e463d845f009612cc0928031021e094c059814500ca0364041809100ea01ac043852d022a0abc3644091812e01c439f40838002094c0028083012e01c43c18add0ea1020e14e807500d6021c29682c1022a0abc36740798532101401c806f00a20fc4007806880a300e42028051099601be08d837a80a300e4007847f080a001410e8d47043602d410a804b0a02017c259805100cb094c00380df00b328145818b1300b62bda028c039042a101428084b3016a012c02f821b1a8e0874007847f0002001402c80d9010a2bfc5018b1115ea01445854059880a00e410a804b016a086c6a3821d001e11fc000800500be12cc06c8afb160a2bc458689fd00a3157412b81d10299012e2828ae5193900e62028039002e00de000800500960a64207854b0e160fb41768333018e00dc023804d039604dc5e580688097000402584c307da0cac0288c65018e087c0e5845d092d00e614c8405081e001401c804b07e201440e2806880a3000409380bb0172125a025c40f0296351c0254039880a00e41f880168073101401c80a10126031c38588270666296c05f8037054e072c28486f9069d00e62028005038a014414c840f024a02e42448039000200140e2814b1a8e0f640a98063172501461848405002f103c0a58001000a043400b80a100ae05640144017821a001409281ab002d012e013839f099e29741f1810d03860284049817f01ee010c17982ea8073049c034402f800e037a00dc3710295003e00780050389003e002800f0a6a00e4204801b005e016402881291856012a028c1b107e500be29a819f004e132c5d4837b17aa053c095401b8002003c01784090a6a17c401c8a5b045e32dc4138ca707da006c0cf812f02922ea403280350e1602dc0f784c4803714d4007802f08120fb465b8039045e296c1f88051004a149c03c81710a2e006c0488d8f058a33140378252805f00040c58139001e102429a85f10072009c0128527098612741a7837b01d203c463d8125098e117c2658095014217f41f8848d01ae042c0328373005e020a00cc019000d) (ReplayFast.packedGroup 5 0x640f18230801b000c05c800b080a008c1054003880a003405a8015080a008c005800307e6003409380bb1a8e087400984bf002e130c029803f00220c7c00e800f060600ac1188021004e00a40128af3013e2bd2014c027003a005400184bf0046002c1f980170986014c202800d1a8e0874008831f007e0c0c0158127017608c40108013001e2c4404f8b0e804b007400a8003097e008c00583f3002e130c0298405001a351c10e8011063e00fc181802b024e02ec11880210716003c15b80250a66159419e817513f50096009801d002a000c25f802300160fcc00b84c300a610140068d47043a004418f803f060600ac1898127017608c4010800f004a309c087803d08062ea410a847f18622b541ef4027802e008c0058003007e00542028011063e0fcc181802b001a007425f84c300a6351c10e8127017608c4010821508fe003c02c400d8026008c005800307e612fc2618053003a00442018405001e036c1d7800d01b2037c0f48b4d1696026c4b540258026008c005800307e6005425f80170986014c01f840500220c7c00e800f0186033c05e83a90606049c6a5802b01b608c401040138046002c00183f3002a12fc00b84c3007e1014008831f003a31c406180bd07520c4c09381090129000e0058015080a008c00b83f3000631c417a80c300260e9c19683130211004e202802300160fcc0018c71017a049c0088099024600740078827026a2364104800b0022100c202800f02a6080c04785e68007008c00583f3003a00442028403001e000c03f8d470092013426080db0026036409a82028007008c00583f3080a003c00184c10049000e0038003004e005420281330999001e011800b07e611ec01940038046002c1f98027002200542028403001e13340018211000e085406f80da804f008c00583f3080a003c012c827045e04d403480150046011c15e8015042a360a010c0110806101406c802e803b007425d84b90016004400a8405001e008c1f984bd104e296c117802109f2136426d822900aa03cc02382150631008600a84050022005c27b82110936095407f8122803b12ec008801d097a34ca00ec00b00460fca005c01100161a4c02183f10036002c202801100422f541a58c7d01560334070400d8022100c012400b880a002c05e87b10039002e00b8023002a009c15281010cb6130c20280110042002c20182d10492088423083f10452006c10a849b098e00a4018800c8053004420183af060e063a013c40500220fc40908043004e08a400d402780220484021801d802a0fc408d801a8023003c008817d023a009a008c0150806005c00880cd072a))) (q (ReplayFast.packedGroup 3 0x36b4214836c801b000c005800501ba2b743c5400b80060464064800515ba0372004c005001200d42938d8e800f00140038daf0006056a003c003000a03241ea800715be0222003c00307aa032463a8adf0f15000e2028011000603341148003002a005c00382111b060e5a003c0070976001c25e84050972003400180b90022100c0078023013a006c06d802d00a6037c0528018800f003400580110806101400780db076a001c26083af01b2063c0098221060e131c06a4013801a0054001801b0172004400b8007098602641448253041a360a003c00d001e1014201800301b6006c05c80cb0022008c6a5800701be) (q (ReplayFast.packedGroup 2 0xd6a004c003000e00245fe87908013000c003800900172ff40644009800a02240dd81310285001e00180070222002c006800f003e1ed40048036801f000c006800b000a03740888007001e041c08b86b7037636b4214851705a6339424580030986202c0f2400f8006002400780c90f360f4415080d0801f) (ReplayFast.packedGroup 0 0x2001c00480050006002a002c003000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21245 : (runProg 6 (evenMask 217) (s21245,get4 s21245 0) p21245).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h58 h61 h64 h76 h84 h90 h91 h94 h104 h107 h110 h116 h117 h124 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u124 (R u121 Z3045 121) 124) 127)
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u108 := (R (R u124 (R (R (R Z3118 u116 116) u122 122) u123 123) 124) u128 128)
  have u92 := (R (R u124 (R (R (R Z3119 u116 116) u122 122) u123 123) 124) u128 128)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u118 := (R (R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126) u128 128)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u96 := (R u124 (R u92 (R u84 Z1438 84) 92) 124)
  have u44 := (R u108 Z2242 108)
  have good : Claims4 f s21245 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5431 u91 91) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z942 u20 20),Z6940,(R Z942 u20 20),(R Z942 u20 20)⟩,(R u108 Z2279 108),(R Z4286 u90 90)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5601 u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1184,(R Z7105 u116 116),Z1184,Z1184⟩,Z2619,Z4631⟩,⟨⟨(R u65 Z421 65),Z6717,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1701 65),Z7420,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z5029⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z6822,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1919,(R Z7780 u116 116),Z1919,Z1919⟩,Z3645,(R Z5294 u117 117)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5456 u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1023,(R Z6980 u116 116),Z1023,Z1023⟩,(R (R Z2344 u110 110) u125 125),(R Z4330 u91 91)⟩,⟨⟨(R u7 Z302 7),(R (R Z5639 u96 96) u117 117),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u57 Z1248 57),Z7189,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2669,(R Z4922 u91 91)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z6743 u104 104),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1746,(R Z7469 u104 104),Z1746,Z1746⟩,Z3322,(R Z5202 u90 90)⟩,⟨⟨(R u71 Z742 71),Z6860,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1977,(R Z7824 u104 104),Z1977,Z1977⟩,Z3823,(R Z5333 u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5491 u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1088,Z7026,Z1088,Z1088⟩,Z2454,(R Z4424 u96 96)⟩,⟨⟨(R u71 Z325 71),(R Z5689 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z7243 u104 104),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R u126 (R u118 Z2816 118) 126),(R Z4946 u90 90)⟩,⟨⟨(R u12 Z557 12),Z6766,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1788,(R Z7520 u116 116),Z1788,Z1788⟩,Z3388,(R Z5235 u96 96)⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z6886,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,Z2041,(R Z4192 u90 90),(R Z5358 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5560,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1143 7),Z7069,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u121 Z2535 121),(R Z4499 u117 117)⟩,⟨⟨(R u7 Z342 7),Z5763,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u127 Z1595 127),Z7336,(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R u127 Z2868 127),Z4992⟩,⟨⟨Z649,Z6795,Z649,Z649⟩,⟨Z1828,(R Z7641 u116 116),Z1828,Z1828⟩,Z3517,Z5258⟩,⟨⟨(R u65 Z853 65),Z6906,(R u65 Z853 65),(R u65 Z853 65)⟩,(R Z2131 u107 107),(R Z4239 u117 117),(R Z5390 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5436 u91 91) u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z969 u91 91),Z6950,(R Z969 u91 91),(R Z969 u91 91)⟩,(R u108 (R (R Z2290 u76 76) u107 107) 108),(R (R Z4298 u90 90) u117 117)⟩,⟨⟨Z267,(R Z5610 u96 96),Z267,Z267⟩,⟨(R Z1207 u20 20),(R Z7116 u116 116),(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R Z2634 u179 179),Z4652⟩,⟨⟨(R u65 Z428 65),Z6722,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1712,Z7428,Z1712,Z1712⟩,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z5036⟩,⟨⟨(R u7 Z710 7),Z6828,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1923 u117 117),Z7800,(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z3689,(R Z5303 u117 117)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5461 u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1044,Z6986,Z1044,Z1044⟩,Z2401,(R Z4352 u91 91)⟩,⟨⟨(R u7 Z310 7),Z5656,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z7196,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,(R Z2689 u20 20),Z4926⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z6750,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1755,(R (R Z7481 u104 104) u116 116),Z1755,Z1755⟩,Z3353,(R Z5210 u91 91)⟩,⟨⟨(R u71 Z749 71),Z6866,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u7 Z1987 7),(R Z7834 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3866,(R (R Z5342 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5513 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u118 Z1106 118),Z7040,(R u118 Z1106 118),(R u118 Z1106 118)⟩,(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z4432 u96 96)⟩,⟨⟨(R u71 Z329 71),Z5695,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1490,(R Z7270 u116 116),Z1490,Z1490⟩,Z2826,(R Z4952 u91 91)⟩,⟨⟨Z615,Z6771,Z615,Z615⟩,⟨Z1803,(R Z7547 u104 104),Z1803,Z1803⟩,Z3445,(R Z5240 u96 96)⟩,⟨⟨(R (R Z809 u76 76) u96 96),Z6890,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,Z2052,(R Z4204 u96 96),(R Z5365 u90 90)⟩⟩,⟨⟨⟨(R u12 Z156 12),Z5567,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u7 Z1149 7),Z7074,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u121 Z2548 121),Z4531⟩,⟨⟨(R u71 Z362 71),(R Z5770 u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z7375 u116 116),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,Z2884,Z4999⟩,⟨⟨Z653,Z6803,Z653,Z653⟩,⟨Z1837,Z7675,Z1837,Z1837⟩,Z3524,Z5265⟩,⟨⟨Z882,Z6919,Z882,Z882⟩,(R (R (R Z2160 u44 44) u58 58) u170 170),(R (R Z4256 u90 90) u91 91),(R Z5394 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5443 u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u92 (R u84 Z1001 84) 92),Z6965,(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z4304 u90 90)⟩,⟨⟨Z287,(R Z5625 u96 96),Z287,Z287⟩,⟨(R u84 Z1221 84),(R Z7150 u116 116),(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2658,Z4675⟩,⟨⟨Z440,(R Z6726 u104 104),Z440,Z440⟩,⟨Z1726,(R Z7439 u104 104),Z1726,Z1726⟩,(R u127 Z3257 127),Z5042⟩,⟨⟨(R u7 Z720 7),(R Z6834 u104 104),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1931,(R Z7809 u104 104),Z1931,Z1931⟩,Z3754,(R (R Z5317 u90 90) u91 91)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5469 u91 91) u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1072 u117 117),Z7010,(R Z1072 u117 117),(R Z1072 u117 117)⟩,(R Z2425 u63 63),(R Z4360 u91 91)⟩,⟨⟨(R u7 Z316 7),Z5665,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1363 u28 28) u155 155),Z7201,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),Z4932⟩,⟨⟨(R u43 (R u12 Z503 12) 43),Z6755,(R u43 (R u12 Z503 12) 43),(R u43 (R u12 Z503 12) 43)⟩,⟨Z1760,Z7503,Z1760,Z1760⟩,Z3373,(R Z5215 u91 91)⟩,⟨⟨(R u12 Z765 12),Z6871,(R u12 Z765 12),(R u12 Z765 12)⟩,⟨(R u7 Z1995 7),(R (R Z7848 u104 104) u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z4060 u90 90),(R (R Z5347 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5524,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u118 Z1121 118),Z7053,(R u118 Z1121 118),(R u118 Z1121 118)⟩,(R (R (R Z2504 u104 104) u110 110) u128 128),Z4470⟩,⟨⟨(R u71 Z333 71),Z5710,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z7285 u104 104) u116 116),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2848,(R Z4963 u91 91)⟩,⟨⟨Z628,(R Z6777 u116 116),Z628,Z628⟩,⟨(R Z1816 u107 107),(R Z7610 u116 116),(R Z1816 u107 107),(R Z1816 u107 107)⟩,Z3489,(R Z5244 u96 96)⟩,⟨⟨(R u1 Z817 1),Z6895,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u57 (R u43 Z2086 43) 57),Z4216,(R (R Z5369 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z5590 u96 96),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u71 Z1165 71),Z7079,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),Z4543⟩,⟨⟨(R u71 Z368 71),(R Z5824 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u1 Z1663 1),Z7403,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R (R Z2899 u54 54) u64 64) u184 184),Z5006⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z6809,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z7710 u116 116),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,Z3547,Z5274⟩,⟨⟨(R u84 Z894 84),Z6926,(R u84 Z894 84),(R u84 Z894 84)⟩,(R u108 Z2177 108),(R Z4266 u90 90),(R Z5400 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5448 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1008 84),Z6975,(R u84 Z1008 84),(R u84 Z1008 84)⟩,Z2334,(R Z4321 u91 91)⟩,⟨⟨Z295,(R Z5632 u96 96),Z295,Z295⟩,⟨Z1235,(R Z7161 u116 116),Z1235,Z1235⟩,(R (R Z2663 u116 116) u123 123),(R Z4696 u117 117)⟩,⟨⟨(R u12 Z456 12),Z6739,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1735,Z7462,Z1735,Z1735⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z5197 u90 90)⟩,⟨⟨(R u71 Z733 71),(R Z6851 u104 104),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z7818 u104 104),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,Z3799,(R (R Z5324 u90 90) u91 91)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5484 u91 91) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1076,(R Z7017 u104 104),Z1076,Z1076⟩,(R u127 Z2437 127),Z4412⟩,⟨⟨(R u71 Z320 71),Z5680,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1461,(R Z7213 u116 116),Z1461,Z1461⟩,(R u126 (R u118 Z2809 118) 126),(R Z4940 u90 90)⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z6759 u104 104),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1764,Z7509,Z1764,Z1764⟩,Z3382,Z5227⟩,⟨⟨(R u12 Z776 12),(R Z6881 u116 116),(R u12 Z776 12),(R u12 Z776 12)⟩,(R u71 Z2019 71),Z4092,(R Z5353 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5529,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1135 7),(R Z7063 u104 104),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u57 Z2515 57),Z4489⟩,⟨⟨(R u7 Z337 7),Z5732,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1574,(R Z7302 u104 104),Z1574,Z1574⟩,Z2857,(R Z4985 u96 96)⟩,⟨⟨Z635,Z6787,Z635,Z635⟩,⟨Z1821,Z7622,Z1821,Z1821⟩,Z3501,Z5251⟩,⟨⟨(R u65 Z845 65),Z6900,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u121 Z2117 121),Z4228,(R Z5376 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5594 u96 96) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1172 71),Z7084,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u118 Z2592 118),(R Z4574 u117 117)⟩,⟨⟨(R u1 Z392 1),Z6713,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1694 65),Z7411,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R (R Z2929 u104 104) u116 116) u128 128),Z5015⟩,⟨⟨Z689,Z6815,Z689,Z689⟩,⟨Z1893,Z7769,Z1893,Z1893⟩,Z3613,(R Z5288 u117 117)⟩,⟨⟨(R Z915 u90 90),Z6933,(R Z915 u90 90),(R Z915 u90 90)⟩,(R (R (R u43 Z2210 43) u44 44) u171 171),(R Z4274 u90 90),(R (R Z5418 u91 91) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5432 u91 91) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z943,(R Z6941 u104 104),Z943,Z943⟩,(R u124 (R u108 Z2280 108) 124),(R Z4288 u90 90)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5602 u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1197,Z7107,Z1197,Z1197⟩,Z2620,Z4640⟩,⟨⟨(R u65 Z422 65),Z6718,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1703 65),(R Z7421 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2961 121),Z5030⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z6823,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1920 u117 117),(R (R Z7789 u104 104) u116 116),(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z3649,Z5295⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5457 u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1032,Z6981,Z1032,Z1032⟩,(R (R Z2345 u110 110) u125 125),(R Z4342 u91 91)⟩,⟨⟨(R u7 Z305 7),(R Z5640 u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1279 121),Z7191,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2672,Z4923⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z6746 u116 116),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1751,(R Z7472 u116 116),Z1751,Z1751⟩,Z3323,(R Z5203 u90 90)⟩,⟨⟨(R u71 Z745 71),(R Z6861 u116 116),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u7 Z1981 7),(R (R Z7825 u104 104) u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3824,(R Z5337 u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5499 u91 91) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R Z7029 u104 104) u116 116),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,Z2463,(R Z4427 u96 96)⟩,⟨⟨(R u71 Z326 71),Z5690,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1484,Z7265,Z1484,Z1484⟩,(R u126 (R u118 Z2818 118) 126),(R Z4947 u90 90)⟩,⟨⟨(R (R (R (R u12 Z569 12) u28 28) u44 44) u140 140),Z6767,(R (R (R (R u12 Z569 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z569 12) u28 28) u44 44) u140 140)⟩,⟨Z1792,Z7539,Z1792,Z1792⟩,Z3390,(R Z5236 u96 96)⟩,⟨⟨(R Z806 u76 76),Z6887,(R Z806 u76 76),(R Z806 u76 76)⟩,Z2042,(R Z4194 u91 91),(R (R Z5359 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5561,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1145 7),Z7070,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u121 Z2541 121),Z4504⟩,⟨⟨(R u7 Z343 7),(R Z5764 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1600 u91 91) u96 96),Z7337,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,(R u127 Z2869 127),Z4995⟩,⟨⟨Z650,Z6797,Z650,Z650⟩,⟨Z1830,Z7661,Z1830,Z1830⟩,Z3519,Z5260⟩,⟨⟨(R u65 Z854 65),Z6909,(R u65 Z854 65),(R u65 Z854 65)⟩,Z2136,(R Z4240 u117 117),(R Z5391 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5437 u91 91) u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z997 84),Z6952,(R u84 Z997 84),(R u84 Z997 84)⟩,Z2295,(R (R Z4299 u90 90) u117 117)⟩,⟨⟨Z268,(R Z5611 u96 96),Z268,Z268⟩,⟨Z1212,(R Z7126 u116 116),Z1212,Z1212⟩,Z2651,Z4654⟩,⟨⟨(R u65 Z430 65),Z6723,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1718,(R Z7429 u104 104),Z1718,Z1718⟩,(R u57 (R u43 Z3032 43) 57),Z5037⟩,⟨⟨(R u7 Z713 7),Z6830,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1924,(R Z7801 u116 116),Z1924,Z1924⟩,Z3691,(R (R (R Z5314 u90 90) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5465 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1046,(R Z6990 u116 116),Z1046,Z1046⟩,(R u43 Z2402 43),(R (R Z4354 u91 91) u117 117)⟩,⟨⟨(R u7 Z312 7),Z5658,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z7197 u104 104),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R (R Z2691 u20 20) u60 60),Z4927⟩,⟨⟨(R u43 (R u12 Z497 12) 43),Z6751,(R u43 (R u12 Z497 12) 43),(R u43 (R u12 Z497 12) 43)⟩,⟨Z1756,(R Z7482 u104 104),Z1756,Z1756⟩,Z3357,(R Z5211 u91 91)⟩,⟨⟨(R u71 Z751 71),(R Z6867 u116 116),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u7 Z1990 7),(R (R Z7835 u104 104) u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3868,(R (R Z5344 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5514 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u118 Z1109 118),Z7046,(R u118 Z1109 118),(R u118 Z1109 118)⟩,(R (R (R Z2479 u44 44) u64 64) u176 176),(R Z4440 u96 96)⟩,⟨⟨(R u71 Z330 71),(R Z5698 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z7273 u104 104),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2828,(R Z4956 u91 91)⟩,⟨⟨Z618,Z6772,Z618,Z618⟩,⟨(R Z1813 u107 107),(R Z7550 u116 116),(R Z1813 u107 107),(R Z1813 u107 107)⟩,Z3446,(R Z5241 u96 96)⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z6892,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,Z2053,Z4207,(R Z5366 u90 90)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5569,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u71 Z1158 71),Z7075,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R Z2556 u117 117),Z4532⟩,⟨⟨(R u71 Z363 71),Z5771,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R Z7390 u104 104) u116 116),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,Z2885,Z5002⟩,⟨⟨Z654,(R Z6804 u116 116),Z654,Z654⟩,⟨(R u108 Z1846 108),(R Z7676 u116 116),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z3525,Z5269⟩,⟨⟨(R Z885 u20 20),Z6920,(R Z885 u20 20),(R Z885 u20 20)⟩,(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R Z4260 u90 90),(R Z5397 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5444 u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1002 84),(R Z6969 u116 116),(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z4316 u91 91)⟩,⟨⟨Z288,(R Z5626 u96 96),Z288,Z288⟩,⟨Z1224,(R Z7153 u104 104),Z1224,Z1224⟩,(R (R Z2660 u116 116) u123 123),(R Z4679 u117 117)⟩,⟨⟨Z446,Z6731,Z446,Z446⟩,⟨Z1729,(R Z7442 u116 116),Z1729,Z1729⟩,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),Z5044⟩,⟨⟨(R u7 Z722 7),(R Z6837 u116 116),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1937,(R (R Z7810 u104 104) u116 116),Z1937,Z1937⟩,Z3756,(R (R Z5319 u90 90) u91 91)⟩⟩,⟨⟨⟨Z35,(R Z5470 u91 91),Z35,Z35⟩,⟨(R Z1073 u117 117),(R Z7011 u104 104),(R Z1073 u117 117),(R Z1073 u117 117)⟩,(R u127 Z2430 127),Z4376⟩,⟨⟨(R u7 Z317 7),Z5666,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1364 u28 28) u155 155),Z7203,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z4933 u117 117)⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z6756,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1761,Z7505,Z1761,Z1761⟩,Z3375,(R Z5216 u91 91)⟩,⟨⟨(R u12 Z770 12),(R Z6872 u116 116),(R u12 Z770 12),(R u12 Z770 12)⟩,(R u7 Z1996 7),(R Z4064 u91 91),(R (R (R Z5348 u90 90) u96 96) u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5525,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1123 u94 94),Z7056,(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2507,Z4474⟩,⟨⟨Z334,Z5725,Z334,Z334⟩,⟨Z1553,Z7295,Z1553,Z1553⟩,(R Z2849 u63 63),(R Z4979 u96 96)⟩,⟨⟨Z629,Z6780,Z629,Z629⟩,⟨(R Z1817 u107 107),Z7612,(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z3491,Z5247⟩,⟨⟨(R u1 Z823 1),(R Z6896 u104 104),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u57 Z2089 57),Z4223,(R Z5370 u90 90)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z5591 u96 96),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u71 Z1167 71),(R Z7080 u116 116),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),Z4562⟩,⟨⟨(R Z386 u104 104),(R Z5828 u117 117),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u1 Z1672 1),Z7404,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R Z2900 u54 54) u64 64) u184 184),Z5009⟩,⟨⟨Z679,Z6811,Z679,Z679⟩,⟨Z1871,(R Z7713 u104 104),Z1871,Z1871⟩,Z3550,Z5285⟩,⟨⟨(R u84 Z902 84),(R Z6927 u104 104),(R u84 Z902 84),(R u84 Z902 84)⟩,(R (R Z2187 u110 110) u122 122),(R Z4268 u90 90),(R (R Z5404 u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5450 u91 91) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u92 (R u84 Z1010 84) 92),Z6976,(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,Z2336,(R Z4322 u91 91)⟩,⟨⟨Z296,(R Z5633 u96 96),Z296,Z296⟩,⟨(R u57 Z1239 57),(R (R Z7165 u104 104) u116 116),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R Z2664 u116 116) u123 123),Z4699⟩,⟨⟨Z459,Z6740,Z459,Z459⟩,⟨Z1739,(R Z7463 u104 104),Z1739,Z1739⟩,Z3318,(R Z5198 u90 90)⟩,⟨⟨(R u71 Z736 71),Z6856,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u118 Z1960 118),Z7820,(R u118 Z1960 118),(R u118 Z1960 118)⟩,Z3800,(R (R Z5327 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5485 u91 91),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1077,(R Z7020 u116 116),Z1077,Z1077⟩,(R u127 Z2441 127),(R Z4421 u96 96)⟩,⟨⟨(R u71 Z321 71),Z5681,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1464,(R Z7225 u116 116),Z1464,Z1464⟩,(R u126 (R u118 Z2812 118) 126),(R Z4941 u90 90)⟩,⟨⟨(R u12 Z547 12),(R Z6762 u116 116),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1765,(R Z7510 u116 116),Z1765,Z1765⟩,Z3384,Z5228⟩,⟨⟨(R u12 Z777 12),(R Z6883 u116 116),(R u12 Z777 12),(R u12 Z777 12)⟩,(R u71 Z2021 71),Z4100,(R Z5355 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5535,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1137 7),(R Z7066 u116 116),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u57 Z2518 57),Z4490⟩,⟨⟨(R u7 Z338 7),(R Z5739 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1578 u63 63),(R Z7305 u116 116),(R Z1578 u63 63),(R Z1578 u63 63)⟩,Z2858,(R Z4986 u96 96)⟩,⟨⟨Z644,(R Z6788 u104 104),Z644,Z644⟩,⟨Z1822,(R (R Z7625 u104 104) u116 116),Z1822,Z1822⟩,Z3503,Z5252⟩,⟨⟨(R u65 Z847 65),Z6902,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u121 Z2119 121),Z4231,(R Z5377 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5595 u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1174 71),Z7089,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u118 Z2605 118),(R Z4575 u117 117)⟩,⟨⟨(R u1 Z398 1),Z6714,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1695 65),Z7415,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u57 Z2945 57),Z5016⟩,⟨⟨(R Z700 u110 110),Z6817,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1897,(R Z7771 u104 104),Z1897,Z1897⟩,Z3632,Z5289⟩,⟨⟨Z917,Z6934,Z917,Z917⟩,(R (R (R u43 Z2212 43) u44 44) u171 171),(R Z4276 u90 90),(R Z5419 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5433 u91 91) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z947 84),(R Z6944 u116 116),(R u84 Z947 84),(R u84 Z947 84)⟩,(R u124 (R u108 Z2282 108) 124),(R Z4291 u90 90)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5605 u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1203 u20 20),Z7112,(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2623,Z4649⟩,⟨⟨(R u65 Z424 65),Z6719,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1704 65),Z7426,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2962 121),Z5031⟩,⟨⟨Z705,(R Z6824 u104 104),Z705,Z705⟩,⟨(R Z1921 u117 117),Z7797,(R Z1921 u117 117),(R Z1921 u117 117)⟩,Z3661,Z5298⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5459 u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1038,Z6983,Z1038,Z1038⟩,(R (R Z2346 u110 110) u125 125),(R Z4348 u91 91)⟩,⟨⟨(R u7 Z308 7),Z5653,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 Z1280 121),Z7193,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2678,(R Z4924 u96 96)⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z6748,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1752,Z7473,Z1752,Z1752⟩,Z3326,(R (R Z5204 u90 90) u117 117)⟩,⟨⟨(R u71 Z746 71),Z6863,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u7 Z1984 7),(R Z7830 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3825,(R (R Z5340 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5509 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z7037,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R Z4428 u96 96)⟩,⟨⟨(R u71 Z327 71),Z5693,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1485,Z7266,Z1485,Z1485⟩,(R u118 (R Z2821 u117 117) 118),(R (R Z4948 u90 90) u117 117)⟩,⟨⟨Z599,Z6768,Z599,Z599⟩,⟨Z1794,(R Z7541 u104 104),Z1794,Z1794⟩,Z3441,(R Z5237 u96 96)⟩,⟨⟨(R (R Z807 u76 76) u96 96),Z6888,(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,Z2044,(R Z4196 u91 91),(R Z5360 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5562 u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1146 7),Z7071,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u121 Z2542 121),Z4514⟩,⟨⟨(R u7 Z344 7),Z5765,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1614,(R Z7338 u104 104),Z1614,Z1614⟩,(R Z2874 u117 117),Z4996⟩,⟨⟨Z651,Z6799,Z651,Z651⟩,⟨Z1831,(R Z7665 u116 116),Z1831,Z1831⟩,Z3521,Z5261⟩,⟨⟨(R u65 Z856 65),Z6911,(R u65 Z856 65),(R u65 Z856 65)⟩,(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),Z4243,(R Z5392 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5439 u91 91) u96 96) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u92 (R u84 Z998 84) 92),Z6953,(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,Z2310,(R (R Z4300 u90 90) u117 117)⟩,⟨⟨Z269,(R Z5612 u96 96),Z269,Z269⟩,⟨(R u84 Z1215 84),Z7146,(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2652,Z4655⟩,⟨⟨(R u65 Z431 65),Z6724,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1723,Z7436,Z1723,Z1723⟩,(R u57 Z3033 57),(R Z5038 u117 117)⟩,⟨⟨(R u7 Z716 7),Z6832,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1925,(R Z7803 u104 104),Z1925,Z1925⟩,Z3696,(R (R Z5315 u90 90) u91 91)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5466 u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1051,Z7003,Z1051,Z1051⟩,Z2403,(R (R Z4356 u91 91) u117 117)⟩,⟨⟨(R u7 Z314 7),(R Z5659 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z7199,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,Z2735,Z4930⟩,⟨⟨(R u12 Z499 12),Z6752,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1758,(R Z7488 u116 116),Z1758,Z1758⟩,Z3359,(R Z5212 u91 91)⟩,⟨⟨Z758,Z6868,Z758,Z758⟩,⟨(R u7 Z1992 7),(R Z7842 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z4056,(R (R Z5345 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5521,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u118 Z1112 118),(R Z7048 u104 104),(R u118 Z1112 118),(R u118 Z1112 118)⟩,(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),(R Z4447 u96 96)⟩,⟨⟨(R u71 Z331 71),(R Z5702 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z7276 u116 116),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2829,(R Z4958 u91 91)⟩,⟨⟨Z620,Z6773,Z620,Z620⟩,⟨Z1814,(R (R Z7559 u104 104) u116 116),Z1814,Z1814⟩,Z3447,(R Z5242 u96 96)⟩,⟨⟨Z811,Z6893,Z811,Z811⟩,Z2055,Z4211,(R Z5367 u90 90)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z5587 u96 96),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u71 Z1161 71),Z7076,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2560,Z4535⟩,⟨⟨(R u71 Z365 71),Z5817,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z7398,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,Z2888,Z5004⟩,⟨⟨Z657,Z6806,Z657,Z657⟩,⟨(R u108 Z1853 108),Z7705,(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z3545,Z5270⟩,⟨⟨(R Z887 u20 20),Z6924,(R Z887 u20 20),(R Z887 u20 20)⟩,(R u108 Z2164 108),(R (R Z4262 u90 90) u96 96),(R Z5398 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5446 u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u92 (R u84 Z1004 84) 92),Z6973,(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R Z4318 u91 91) u96 96)⟩,⟨⟨Z291,(R (R Z5628 u96 96) u117 117),Z291,Z291⟩,⟨(R u84 Z1227 84),(R Z7156 u116 116),(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R (R Z2661 u116 116) u123 123),Z4683⟩,⟨⟨(R u12 Z452 12),Z6732,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1730,Z7443,Z1730,Z1730⟩,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),Z5048⟩,⟨⟨(R u7 Z723 7),Z6849,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z7815 u116 116),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,Z3757,(R (R Z5320 u90 90) u91 91)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5481 u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1074 u117 117),(R Z7014 u116 116),(R Z1074 u117 117),(R Z1074 u117 117)⟩,Z2431,Z4384⟩,⟨⟨(R u71 Z318 71),(R Z5668 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1365 u28 28) u155 155),Z7204,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R Z4937 u90 90) u91 91)⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z6757,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1762,Z7506,Z1762,Z1762⟩,Z3376,(R Z5217 u91 91)⟩,⟨⟨(R u12 Z771 12),(R Z6875 u104 104),(R u12 Z771 12),(R u12 Z771 12)⟩,(R u71 Z2016 71),Z4080,(R (R Z5349 u90 90) u96 96)⟩⟩,⟨⟨⟨Z88,Z5526,Z88,Z88⟩,⟨Z1129,Z7060,Z1129,Z1129⟩,(R u57 Z2509 57),Z4484⟩,⟨⟨(R u7 Z335 7),Z5726,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1554,Z7299,Z1554,Z1554⟩,(R Z2850 u63 63),(R Z4981 u96 96)⟩,⟨⟨Z631,Z6785,Z631,Z631⟩,⟨Z1818,(R Z7616 u116 116),Z1818,Z1818⟩,Z3498,Z5248⟩,⟨⟨(R u65 Z840 65),Z6898,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u57 (R u43 Z2095 43) 57),Z4224,(R Z5374 u90 90)⟩⟩,⟨⟨⟨Z194,(R Z5592 u96 96),Z194,Z194⟩,⟨(R u71 Z1169 71),Z7081,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),Z4563⟩,⟨⟨Z387,(R Z5839 u117 117),Z387,Z387⟩,⟨(R u65 Z1689 65),(R Z7406 u104 104),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R (R Z2902 u54 54) u64 64) u184 184),Z5013⟩,⟨⟨Z680,Z6812,Z680,Z680⟩,⟨Z1879,(R Z7716 u116 116),Z1879,Z1879⟩,Z3610,Z5286⟩,⟨⟨(R u84 Z903 84),(R Z6930 u116 116),(R u84 Z903 84),(R u84 Z903 84)⟩,(R u43 Z2200 43),(R Z4271 u90 90),(R (R Z5408 u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5451 u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R Z6977 u104 104),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,Z2339,(R Z4324 u91 91)⟩,⟨⟨Z297,(R (R Z5634 u96 96) u117 117),Z297,Z297⟩,⟨(R u57 Z1242 57),(R Z7172 u116 116),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2665 u123 123),(R Z4711 u117 117)⟩,⟨⟨Z473,Z6741,Z473,Z473⟩,⟨Z1741,(R Z7466 u116 116),Z1741,Z1741⟩,Z3319,(R Z5200 u90 90)⟩,⟨⟨(R u71 Z739 71),Z6857,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u118 Z1969 118),(R Z7821 u116 116),(R u118 Z1969 118),(R u118 Z1969 118)⟩,Z3818,(R Z5328 u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5488 u91 91),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1079,(R Z7022 u104 104),Z1079,Z1079⟩,(R u127 Z2443 127),(R Z4422 u96 96)⟩,⟨⟨(R u71 Z322 71),Z5684,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z7227,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R u126 (R u118 Z2813 118) 126),(R Z4944 u90 90)⟩,⟨⟨(R u12 Z548 12),Z6763,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1771,Z7513,Z1771,Z1771⟩,Z3385,Z5229⟩,⟨⟨Z788,Z6884,Z788,Z788⟩,(R u71 Z2022 71),(R Z4190 u90 90),(R Z5356 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5539,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1139 7),Z7067,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u57 Z2524 57),Z4491⟩,⟨⟨(R u7 Z340 7),Z5761,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1579 u63 63),Z7308,(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R u127 Z2859 127),(R (R Z4987 u96 96) u117 117)⟩,⟨⟨Z646,(R Z6791 u116 116),Z646,Z646⟩,⟨Z1824,Z7634,Z1824,Z1824⟩,Z3505,(R Z5254 u117 117)⟩,⟨⟨(R u65 Z849 65),Z6903,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u121 Z2126 121),Z4232,(R (R Z5378 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5598 u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1175 71),(R Z7090 u104 104),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R Z2610 u116 116) u122 122),Z4624⟩,⟨⟨(R u65 Z415 65),Z6715,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1698 65),Z7416,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z2946 57),(R Z5017 u117 117)⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z6818,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1899,(R Z7774 u116 116),Z1899,Z1899⟩,Z3633,Z5292⟩,⟨⟨(R Z938 u20 20),Z6938,(R Z938 u20 20),(R Z938 u20 20)⟩,(R (R (R u43 Z2213 43) u44 44) u171 171),(R Z4282 u90 90),(R Z5423 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5435 u91 91) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z950 84),Z6947,(R u84 Z950 84),(R u84 Z950 84)⟩,(R u124 (R u108 Z2285 108) 124),(R Z4292 u90 90)⟩,⟨⟨Z247,(R Z5609 u96 96),Z247,Z247⟩,⟨(R Z1205 u20 20),(R Z7113 u104 104),(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2632,Z4651⟩,⟨⟨(R u65 Z427 65),Z6720,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1706,Z7427,Z1706,Z1706⟩,(R u121 Z2963 121),Z5033⟩,⟨⟨(R u7 Z707 7),Z6826,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1922 u117 117),(R Z7798 u104 104),(R Z1922 u117 117),(R Z1922 u117 117)⟩,Z3670,(R Z5299 u117 117)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5460 u91 91) u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1041,Z6985,Z1041,Z1041⟩,(R Z2347 u125 125),(R Z4350 u91 91)⟩,⟨⟨(R u7 Z309 7),Z5655,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1282 u90 90) u91 91),Z7195,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,(R (R Z2688 u20 20) u60 60),Z4925⟩,⟨⟨(R Z491 u90 90),Z6749,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1754,(R Z7477 u116 116),Z1754,Z1754⟩,Z3351,(R Z5205 u90 90)⟩,⟨⟨(R u71 Z748 71),(R Z6864 u104 104),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u7 Z1986 7),(R Z7832 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3854,(R (R Z5341 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5511 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1103,Z7038,Z1103,Z1103⟩,(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R Z4430 u96 96)⟩,⟨⟨(R u71 Z328 71),(R Z5694 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1487,(R Z7267 u104 104),Z1487,Z1487⟩,Z2825,(R Z4949 u90 90)⟩,⟨⟨Z609,Z6770,Z609,Z609⟩,⟨Z1797,(R Z7544 u116 116),Z1797,Z1797⟩,Z3443,(R Z5239 u96 96)⟩,⟨⟨(R Z808 u96 96),Z6889,(R Z808 u96 96),(R Z808 u96 96)⟩,Z2047,(R Z4203 u96 96),(R Z5363 u90 90)⟩⟩,⟨⟨⟨Z141,Z5566,Z141,Z141⟩,⟨(R u7 Z1148 7),Z7073,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u121 Z2547 121),Z4530⟩,⟨⟨(R u71 Z361 71),Z5768,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z7372 u104 104),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,Z2878,Z4997⟩,⟨⟨Z652,Z6800,Z652,Z652⟩,⟨Z1834,(R Z7673 u104 104),Z1834,Z1834⟩,Z3522,(R Z5264 u117 117)⟩,⟨⟨Z864,(R Z6912 u104 104),Z864,Z864⟩,(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R (R Z4254 u90 90) u91 91),(R (R Z5393 u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5440 u91 91) u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z999 84),(R Z6957 u116 116),(R u84 Z999 84),(R u84 Z999 84)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z4303 u90 90)⟩,⟨⟨Z270,(R Z5614 u96 96),Z270,Z270⟩,⟨(R u84 Z1220 84),(R Z7147 u104 104),(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2655,(R Z4659 u117 117)⟩,⟨⟨Z436,Z6725,Z436,Z436⟩,⟨Z1724,Z7437,Z1724,Z1724⟩,(R u57 (R u43 Z3034 43) 57),Z5039⟩,⟨⟨(R u7 Z719 7),Z6833,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1928,(R Z7806 u116 116),Z1928,Z1928⟩,Z3750,(R (R Z5316 u90 90) u91 91)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5467 u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1070,Z7009,Z1070,Z1070⟩,(R u43 Z2406 43),(R Z4359 u91 91)⟩,⟨⟨(R u7 Z315 7),Z5664,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1358,(R Z7200 u116 116),Z1358,Z1358⟩,Z2738,Z4931⟩,⟨⟨(R u43 (R u12 Z500 12) 43),Z6753,(R u43 (R u12 Z500 12) 43),(R u43 (R u12 Z500 12) 43)⟩,⟨Z1759,(R Z7499 u116 116),Z1759,Z1759⟩,Z3372,(R Z5214 u91 91)⟩,⟨⟨(R u12 Z764 12),(R Z6869 u104 104),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R u7 Z1993 7),(R (R Z7846 u104 104) u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R Z4058 u90 90),(R (R Z5346 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5522,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u118 Z1118 118),(R Z7051 u116 116),(R u118 Z1118 118),(R u118 Z1118 118)⟩,(R u108 Z2487 108),(R Z4450 u96 96)⟩,⟨⟨(R u71 Z332 71),Z5709,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z7278 u104 104),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R Z2847 u63 63),(R (R Z4962 u91 91) u117 117)⟩,⟨⟨Z625,(R Z6774 u104 104),Z625,Z625⟩,⟨(R Z1815 u107 107),(R Z7586 u116 116),(R Z1815 u107 107),(R Z1815 u107 107)⟩,Z3449,(R (R Z5243 u96 96) u117 117)⟩,⟨⟨(R u1 Z814 1),Z6894,(R u1 Z814 1),(R u1 Z814 1)⟩,Z2083,Z4215,(R Z5368 u90 90)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z5588 u96 96),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u71 Z1163 71),(R Z7077 u104 104),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2576,(R Z4539 u117 117)⟩,⟨⟨(R u71 Z366 71),Z5820,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1659,Z7399,Z1659,Z1659⟩,Z2897,Z5005⟩,⟨⟨Z663,Z6807,Z663,Z663⟩,⟨(R u108 Z1859 108),(R Z7707 u104 104),(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z3546,(R Z5273 u117 117)⟩,⟨⟨(R u84 Z891 84),Z6925,(R u84 Z891 84),(R u84 Z891 84)⟩,(R u108 Z2166 108),(R (R Z4264 u90 90) u96 96),(R (R Z5399 u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5447 u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u92 (R u84 Z1007 84) 92),Z6974,(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,Z2332,(R (R Z4320 u91 91) u96 96)⟩,⟨⟨Z294,(R Z5629 u96 96),Z294,Z294⟩,⟨(R Z1232 u96 96),(R Z7158 u104 104),(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R Z2662 u116 116),(R Z4695 u117 117)⟩,⟨⟨(R u12 Z453 12),Z6733,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1732,Z7461,Z1732,Z1732⟩,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R Z5196 u90 90)⟩,⟨⟨(R u7 Z725 7),Z6850,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z7817 u116 116),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,Z3795,(R (R (R Z5323 u90 90) u91 91) u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5482 u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1075 u117 117),Z7016,(R Z1075 u117 117),(R Z1075 u117 117)⟩,(R u127 Z2435 127),Z4400⟩,⟨⟨(R u71 Z319 71),Z5669,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1447,(R Z7210 u104 104),Z1447,Z1447⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R Z4939 u90 90) u96 96)⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z6758,(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1763,(R Z7507 u104 104),Z1763,Z1763⟩,Z3378,(R Z5219 u91 91)⟩,⟨⟨Z774,(R (R Z6876 u104 104) u116 116),Z774,Z774⟩,(R u71 Z2018 71),Z4084,(R Z5352 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5528 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1132 7),Z7061,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u57 Z2512 57),Z4486⟩,⟨⟨(R u7 Z336 7),Z5727,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1556,Z7300,Z1556,Z1556⟩,(R u127 Z2856 127),(R Z4983 u96 96)⟩,⟨⟨Z632,Z6786,Z632,Z632⟩,⟨Z1819,(R Z7621 u116 116),Z1819,Z1819⟩,Z3500,Z5250⟩,⟨⟨(R u65 Z843 65),(R Z6899 u116 116),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u121 Z2115 121),Z4227,(R Z5375 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5593 u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1171 71),Z7083,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R (R Z2586 u54 54) u58 58) u178 178),Z4567⟩,⟨⟨(R u1 Z389 1),Z5840,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1692 65),(R Z7409 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u118 Z2908 118),Z5014⟩,⟨⟨Z683,(R Z6813 u104 104),Z683,Z683⟩,⟨Z1885,(R (R Z7725 u104 104) u116 116),Z1885,Z1885⟩,Z3611,Z5287⟩,⟨⟨(R u84 Z906 84),Z6931,(R u84 Z906 84),(R u84 Z906 84)⟩,(R u43 Z2207 43),(R Z4272 u90 90),(R (R Z5412 u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5454 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z6979,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,(R (R Z2342 u110 110) u125 125),(R Z4328 u91 91)⟩,⟨⟨Z298,(R Z5635 u96 96),Z298,Z298⟩,⟨(R u57 Z1245 57),Z7173,(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2667,(R Z4921 u90 90)⟩,⟨⟨Z484,Z6742,Z484,Z484⟩,⟨Z1743,Z7468,Z1743,Z1743⟩,Z3321,(R Z5201 u90 90)⟩,⟨⟨(R u71 Z740 71),(R Z6858 u104 104),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1972 u104 104) u110 110),Z7822,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,Z3821,(R Z5332 u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5490 u91 91) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1082,(R Z7025 u116 116),Z1082,Z1082⟩,(R Z2449 u107 107),(R Z4423 u96 96)⟩,⟨⟨(R u71 Z324 71),Z5687,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z7233 u104 104),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,(R u126 (R u118 Z2815 118) 126),(R Z4945 u90 90)⟩,⟨⟨(R u12 Z551 12),Z6764,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u43 Z1773 43),Z7515,(R u43 Z1773 43),(R u43 Z1773 43)⟩,Z3386,Z5232⟩,⟨⟨Z799,Z6885,Z799,Z799⟩,(R u71 Z2023 71),(R Z4191 u90 90),(R Z5357 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5544,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1141 7),Z7068,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u57 Z2525 57),Z4492⟩,⟨⟨(R u7 Z341 7),Z5762,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u127 Z1594 127),Z7335,(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R u127 Z2860 127),(R Z4988 u96 96)⟩,⟨⟨Z647,Z6794,Z647,Z647⟩,⟨Z1825,Z7636,Z1825,Z1825⟩,Z3506,Z5255⟩,⟨⟨(R u65 Z851 65),Z6905,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u121 Z2128 121),Z4236,(R Z5379 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5600 u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1182,(R Z7093 u116 116),Z1182,Z1182⟩,Z2613,Z4627⟩,⟨⟨(R u65 Z418 65),Z6716,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1700 65),(R Z7418 u104 104),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 Z2947 57),Z5018⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z6820,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1902,(R Z7777 u104 104),Z1902,Z1902⟩,Z3642,Z5293⟩,⟨⟨(R Z940 u20 20),Z6939,(R Z940 u20 20),(R Z940 u20 20)⟩,(R (R (R u43 Z2214 43) u44 44) u171 171),(R Z4284 u90 90),(R Z5424 u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21245 ok21245)
