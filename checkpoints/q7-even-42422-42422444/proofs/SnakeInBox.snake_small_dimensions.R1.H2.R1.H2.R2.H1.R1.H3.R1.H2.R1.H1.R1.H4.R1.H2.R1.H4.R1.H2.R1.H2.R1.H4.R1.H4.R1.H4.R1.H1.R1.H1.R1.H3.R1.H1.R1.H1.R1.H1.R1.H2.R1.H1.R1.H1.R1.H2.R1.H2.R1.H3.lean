import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s43819 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260715) (lf 909831590682116158) (lf 57349)) (node (lf 1008911880453079184) (lf 119852807929880) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 869299194305118368) (lf 1103489669972656136) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 53332690034719) (lf 8191029983444245594120) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 9740205143286557491204) (lf 112159514787864) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 828759099600830600) (lf 8412670159695316156468) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 98531217821735768226848774) (lf 1130494776001740822) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1108016365720846534) (lf 8781316788803793485836) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 11879587985) (lf 900825487650652224) (lf 11879587985) (lf 11879587985)) (node (lf 11216124835161333678096) (lf 9150566950839874437184) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 130305886871693) (lf 1103486373316771876) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175186096) (lf 7453205264187376533526) (lf 16175186096) (lf 16175186096))) (node (node (lf 50031738724379) (lf 1080987065200279648) (lf 50031738724379) (lf 50031738724379)) (node (lf 1107989973884518550) (lf 9150666041026793046100) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1098997070630109380) (lf 134703731900490) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3162371) (lf 8781505950983259668512) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1204357) (lf 3260741) (lf 118759604682840) (lf 1204357)) (node (lf 11476983971) (lf 125351439925272) (lf 11476983971) (lf 11476983971)) (node (lf 14161600707) (lf 1130485979237498892) (lf 14161600707) (lf 14161600707)) (node (lf 6510338137) (lf 7305658325498614562824) (lf 6510338137) (lf 6510338137))) (node (node (lf 9887797105876965343236) (lf 136348502523928) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11879669925) (lf 9150611980239078457396) (lf 11879669925) (lf 11879669925)) (node (lf 7047028807) (lf 134700241584150) (lf 7047028807) (lf 7047028807)) (node (lf 13282160193960349040712) (lf 891813890684928012) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1220629) (lf 109960491614280) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 1008916274136924232) (lf 1466419) (lf 1466419)) (node (lf 7449731143) (lf 1103486373450989606) (lf 7449731143) (lf 7449731143)) (node (lf 2023635) (lf 7453376400973216923670) (lf 2023635) (lf 2023635))) (node (node (lf 17594132365324) (lf 131948912394247) (lf 17594132365324) (lf 17594132365324)) (node (lf 34088820293658) (lf 131948912394326) (lf 34088820293658) (lf 34088820293658)) (node (lf 53332287348821) (lf 1130534361105285182) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293449) (lf 828755801064947750) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483101701) (lf 3260753) (lf 972886378143219782) (lf 2483101701)) (node (lf 1482917) (lf 9150449837458353291292) (lf 1482917) (lf 1482917)) (node (lf 112713432342723) (lf 1130525561656688652) (lf 112713432342723) (lf 112713432342723)) (node (lf 15504023779) (lf 7305793433487435923464) (lf 15504023779) (lf 15504023779))) (node (node (lf 81605370723245044590002182) (lf 1116978478823964700) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1062946280492531852) (lf 9150539925943575281722) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 110514274869385) (lf 138003608223770) (lf 110514274869385) (lf 110514274869385)) (node (lf 1957999) (lf 6272613642368306118676) (lf 1957999) (lf 1957999))) (node (node (lf 117108525670533) (lf 116557292945492) (lf 117108525670533) (lf 117108525670533)) (node (lf 29140413874196) (lf 1117002666804592712) (lf 29140413874196) (lf 29140413874196)) (node (lf 7584096333) (lf 138001058709546) (lf 7584096333) (lf 7584096333)) (node (lf 8121147479) (lf 101166210138138) (lf 8121147479) (lf 8121147479))) (node (node (lf 4228112407) (lf 1026919677798285336) (lf 4228112407) (lf 4228112407)) (node (lf 1548469) (lf 9150621011627589025888) (lf 1548469) (lf 1548469)) (node (lf 66526963769417) (lf 1130534361642156102) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227925) (lf 891803992664358950) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13221666949) (lf 3285391) (lf 13221666949) (lf 13221666949)) (node (lf 1368227) (lf 8855473069064303984668) (lf 1368227) (lf 1368227)) (node (lf 7822338331541218279556) (lf 138001058529300) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1099008066820260004) (lf 1071931485487693832) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1187857) (lf 918836587893719098) (lf 1187857) (lf 1187857)) (node (lf 11879702695) (lf 8855473085556978401338) (lf 11879702695) (lf 11879702695)) (node (lf 99740291233317385788735498) (lf 1130511269347491872) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131957436235982) (lf 891813891221798932) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 10671546515) (lf 136347495612423) (lf 10671546515) (lf 10671546515)) (node (lf 12819308711) (lf 1008922871206690900) (lf 12819308711) (lf 12819308711)) (node (lf 14698586323) (lf 1103490772168654896) (lf 14698586323) (lf 14698586323)) (node (lf 2056411) (lf 111057654333466) (lf 2056411) (lf 2056411))) (node (node (lf 53330676293657) (lf 981894675969933336) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819325087) (lf 134699301421064) (lf 12819325087) (lf 12819325087)) (node (lf 1794139) (lf 7453115184498247565320) (lf 1794139) (lf 1794139)) (node (lf 3211553) (lf 1071950177185366058) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 548869) (lf 3244337) (lf 909834889216999492) (lf 548869)) (node (lf 2885984291) (lf 131948912230424) (lf 2885984291) (lf 2885984291)) (node (lf 1597507) (lf 1103492968507588616) (lf 1597507) (lf 1597507)) (node (lf 6376054863) (lf 909801896485797896) (lf 6376054863) (lf 6376054863))) (node (node (lf 900799099506311300) (lf 9328836632) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 101166882275464) (lf 981883680853770292) (lf 101166882275464) (lf 101166882275464)) (node (lf 127007486189767) (lf 1130500273559961622) (lf 127007486189767) (lf 127007486189767)) (node (lf 1108016365720617126) (lf 855760899175301132) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1812111379) (lf 1026926277485690944) (lf 1812111379) (lf 1812111379)) (node (lf 16174686383) (lf 1035933474525855808) (lf 16174686383) (lf 16174686383)) (node (lf 129756131049612) (lf 1130512369127571492) (lf 129756131049612) (lf 129756131049612)) (node (lf 974899) (lf 7453232285785140805654) (lf 974899) (lf 974899))) (node (node (lf 85231410240267290920763402) (lf 1035953265466703883) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711688377) (lf 119853881704534) (lf 16711688377) (lf 16711688377)) (node (lf 1098997070629994644) (lf 134705074077790) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3227907) (lf 8191264183819008819232) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1204359) (lf 3227975) (lf 130854232637544) (lf 1204359)) (node (lf 1351717) (lf 1080990361923141656) (lf 1351717) (lf 1351717)) (node (lf 8338874188302428700867) (lf 1130493675819008012) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332622901280) (lf 7453250292487068925960) (lf 53332622901280) (lf 53332622901280))) (node (node (lf 10537246853) (lf 900805696709787676) (lf 10537246853) (lf 10537246853)) (node (lf 11476967565) (lf 9150666023434607001652) (lf 11476967565) (lf 11476967565)) (node (lf 57729259986953) (lf 137999446966298) (lf 57729259986953) (lf 57729259986953)) (node (lf 61030076604459) (lf 7453340366678639755276) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 29139004497941) (lf 1035937874518523976) (lf 29139004497941) (lf 29139004497941)) (node (lf 11289668610479358230546) (lf 1117002666804428872) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 16040714443) (lf 1103490771497566246) (lf 16040714443) (lf 16040714443)) (node (lf 2056371) (lf 8191264178321450680342) (lf 2056371) (lf 2056371))) (node (node (lf 103364831715476) (lf 136348770959466) (lf 103364831715476) (lf 103364831715476)) (node (lf 9224227824150620029098) (lf 8486511200076538052698) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332287348809) (lf 1103500669115629636) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244301) (lf 855785095410728998) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630618117) (lf 3227993) (lf 1071975465952804952) (lf 4630618117)) (node (lf 15369412773) (lf 8412670146501176623132) (lf 15369412773) (lf 15369412773)) (node (lf 125907840311491) (lf 1103464382010146836) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007331) (lf 8781532959386884407304) (lf 15504007331) (lf 15504007331))) (node (node (lf 1433745) (lf 98965106901044) (lf 1433745) (lf 1433745)) (node (lf 1433647) (lf 102261695627322) (lf 1433647) (lf 1433647)) (node (lf 972888033719779464) (lf 1103472079396962336) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 62129856929839) (lf 7969714097152671875092) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 954848892909928580) (lf 116557561544788) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101716973740197) (lf 1117004865827684428) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510157841) (lf 1103492970789290026) (lf 6510157841) (lf 6510157841)) (node (lf 16712130791) (lf 909823886718533658) (lf 16712130791) (lf 16712130791))) (node (node (lf 12819112095) (lf 1116991671687872536) (lf 12819112095) (lf 12819112095)) (node (lf 35738356244527) (lf 9150621013826612281444) (lf 35738356244527) (lf 35738356244527)) (node (lf 103971162662587912732344344) (lf 1130534361910591562) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3211543) (lf 7453277332776530870314) (lf 3211543) (lf 3211543)))) (node (node (node (lf 73735) (lf 3187075) (lf 73735) (lf 73735)) (node (lf 15503515811) (lf 837768493851426868) (lf 15503515811) (lf 15503515811)) (node (lf 8412670172896167501956) (lf 1103490770289606676) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1892455) (lf 6051198665889813790732) (lf 1892455) (lf 1892455))) (node (node (lf 139277) (lf 1026922978950807610) (lf 139277) (lf 139277)) (node (lf 12819226795) (lf 9150666026733141884986) (lf 12819226795) (lf 12819226795)) (node (lf 8043708269824413548682) (lf 1103500666699710496) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1080995317645164718) (lf 101165002719252) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 48929945346069) (lf 1008926172627337306) (lf 48929945346069) (lf 48929945346069)) (node (lf 16577405095) (lf 8265123246295321624660) (lf 16577405095) (lf 16577405095)) (node (lf 14698569875) (lf 1103500667773452336) (lf 14698569875) (lf 14698569875)) (node (lf 2007277) (lf 828753601639006240) (lf 2007277) (lf 2007277))) (node (node (lf 87046201075363972919787536) (lf 1080973869248479256) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 4362584112) (lf 1103472077786349576) (lf 4362584112) (lf 4362584112)) (node (lf 51683154083914) (lf 7305577260705321746440) (lf 51683154083914) (lf 51683154083914)) (node (lf 3178789) (lf 1071957878195994672) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 286731) (lf 3277107) (lf 972886383511928902) (lf 286731)) (node (lf 3422871587) (lf 1035947767908483096) (lf 3422871587) (lf 3422871587)) (node (lf 5570617411) (lf 1103503963624030216) (lf 5570617411) (lf 5570617411)) (node (lf 123710025195679) (lf 7453205256490795139080) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 352267) (lf 125353386082328) (lf 352267) (lf 352267)) (node (lf 58827831894059) (lf 98963160743988) (lf 58827831894059) (lf 58827831894059)) (node (lf 1035941177416278150) (lf 1103489670912180246) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 57731273498697) (lf 7010483400919983849484) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 3422773267) (lf 105562445267008) (lf 3422773267) (lf 3422773267)) (node (lf 1974449) (lf 1116998268758081600) (lf 1974449) (lf 1974449)) (node (lf 647243) (lf 134701181108260) (lf 647243) (lf 647243)) (node (lf 64877763379250) (lf 909828289865531414) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 1286173) (lf 1117018061242564708) (lf 1286173) (lf 1286173)) (node (lf 16711622837) (lf 1035951066443415638) (lf 16711622837) (lf 16711622837)) (node (lf 52232641470487) (lf 138004682702958) (lf 52232641470487) (lf 52232641470487)) (node (lf 3293443) (lf 1071944679627227168) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597579) (lf 3162443) (lf 8191264200311683235902) (lf 1597579)) (node (lf 1315106069256880132) (lf 1117024657037197336) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 55530505183301) (lf 1103478675124649996) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101313184) (lf 792708308187611144) (lf 15101313184) (lf 15101313184))) (node (node (lf 253969) (lf 981870490002604060) (lf 253969) (lf 253969)) (node (lf 12685025445) (lf 8043681238323460374586) (lf 12685025445) (lf 12685025445)) (node (lf 57730333745221) (lf 138000520839194) (lf 57730333745221) (lf 57730333745221)) (node (lf 60480320782378) (lf 7969669061156398088212) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 46732801187861) (lf 1117002668079775816) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148170899) (lf 9150593976835685220424) (lf 12148170899) (lf 12148170899)) (node (lf 1071978770998051014) (lf 1103500667102363686) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 9224480056518695862450) (lf 1071939182069088278) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1302559) (lf 1117024658312331376) (lf 1302559) (lf 1302559)) (node (lf 1126004372998078634) (lf 9150612001129799385178) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 48934106505241) (lf 1130514570432561222) (lf 48934106505241) (lf 48934106505241)) (node (lf 3162383) (lf 972878685722574886) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9463472261) (lf 3277151) (lf 9463472261) (lf 9463472261)) (node (lf 15369281669) (lf 85769021210652) (lf 15369281669) (lf 15369281669)) (node (lf 112713432342661) (lf 1130491477332590612) (lf 112713432342661) (lf 112713432342661)) (node (lf 55531981545509) (lf 891787499989942280) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1695883) (lf 1035926879670681652) (lf 1695883) (lf 1695883)) (node (lf 7449485359) (lf 8486484160886587736122) (lf 7449485359) (lf 7449485359)) (node (lf 118760746287240) (lf 1103475377931894816) (lf 118760746287240) (lf 118760746287240)) (node (lf 7584210991) (lf 828753600833699860) (lf 7584210991) (lf 7584210991))) (node (node (lf 954862087519248516) (lf 119855827861590) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 9002857885867424759972) (lf 8486529206778466173004) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12396716473472877395984) (lf 138000118644778) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 66528373178456) (lf 122058139484186) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 14966841503) (lf 1080966172666970136) (lf 14966841503) (lf 14966841503)) (node (lf 4362592287) (lf 1080990361923174502) (lf 4362592287) (lf 4362592287)) (node (lf 136904298930389) (lf 134705073422430) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326231) (lf 101166479114282) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1122439) (lf 136348770959367) (lf 1122439) (lf 1122439)) (node (lf 11208532105) (lf 7822320306140008218676) (lf 11208532105) (lf 11208532105)) (node (lf 47834058006599) (lf 137998642249748) (lf 47834058006599) (lf 47834058006599)) (node (lf 57731273252903) (lf 828743704692031500) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 3288604689) (lf 102261695397899) (lf 3288604689) (lf 3288604689)) (node (lf 16040583343) (lf 9150503900445091135552) (lf 16040583343) (lf 16040583343)) (node (lf 981897982089117834) (lf 1103512761327796256) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129856913457) (lf 7969903248337021779988) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 18143619751945) (lf 1080983766665396314) (lf 18143619751945) (lf 18143619751945)) (node (lf 12819161239) (lf 8855446078252865290324) (lf 12819161239) (lf 12819161239)) (node (lf 48384216547396) (lf 134701986414640) (lf 48384216547396) (lf 48384216547396)) (node (lf 7986864223) (lf 8781415878990712094752) (lf 7986864223) (lf 7986864223))) (node (node (lf 106113677893777) (lf 1080976068271767576) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115691389105) (lf 1103475376321282056) (lf 106115691389105) (lf 106115691389105)) (node (lf 122610245066955) (lf 666607518621007880) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211559) (lf 7453376415266868084784) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 548899) (lf 3350935) (lf 972888582535184458) (lf 548899)) (node (lf 11208532131) (lf 1035951066443415576) (lf 11208532131) (lf 11208532131)) (node (lf 13624713411) (lf 1103512759717183496) (lf 13624713411) (lf 13624713411)) (node (lf 1008928926708908190) (lf 7453223270889304653832) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 1663115) (lf 126453166161944) (lf 1663115) (lf 1663115)) (node (lf 90068884532267569981440010) (lf 9150566944242804670516) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 48933166964805) (lf 1103492969447112726) (lf 48933166964805) (lf 48933166964805)) (node (lf 66528037642341) (lf 7453232280287582666764) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 14161191059) (lf 1116998268757737483) (lf 14161191059) (lf 14161191059)) (node (lf 12953460881) (lf 954873077937373256) (lf 12953460881) (lf 12953460881)) (node (lf 5302214727) (lf 1103478676869480486) (lf 5302214727) (lf 5302214727)) (node (lf 2007251) (lf 7453340372176197894166) (lf 2007251) (lf 2007251))) (node (node (lf 18143888187405) (lf 1080990363735162982) (lf 18143888187405) (lf 18143888187405)) (node (lf 34638576115739) (lf 1080989262411497558) (lf 34638576115739) (lf 34638576115739)) (node (lf 4353854988144777773126) (lf 1130514569895690302) (lf 4353854988144777773126) (lf 4353854988144777773126)) (node (lf 3178761) (lf 7453277329477995986980) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7158066364012550996100) (lf 3342667) (lf 891820485338775620) (lf 7158066364012550996100)) (node (lf 15369281699) (lf 8412553052910864777244) (lf 15369281699) (lf 15369281699)) (node (lf 97926090784102505085681668) (lf 1130507969470382092) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6913040483) (lf 999900281473581064) (lf 6913040483) (lf 6913040483))) (node (node (lf 253959) (lf 1035913685531148316) (lf 253959) (lf 253959)) (node (lf 12684927117) (lf 8486421110491804434490) (lf 12684927117) (lf 12684927117)) (node (lf 5973286921) (lf 138001863180314) (lf 5973286921) (lf 5973286921)) (node (lf 1974509) (lf 101165002080276) (lf 1974509) (lf 1974509))) (node (node (lf 99516339626131) (lf 1026932874555457612) (lf 99516339626131) (lf 99516339626131)) (node (lf 12550824099) (lf 1035937872572366920) (lf 12550824099) (lf 12550824099)) (node (lf 7583948873) (lf 137999850209318) (lf 7583948873) (lf 7583948873)) (node (lf 2007221) (lf 855771894291628058) (lf 2007221) (lf 2007221))) (node (node (lf 6375612447) (lf 85769020735512) (lf 6375612447) (lf 6375612447)) (node (lf 12685107357) (lf 1080983764853407834) (lf 12685107357) (lf 12685107357)) (node (lf 53332287332377) (lf 1130525565549002822) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293455) (lf 7453340380972290916390) (lf 3293455) (lf 3293455)))) (node (node (node (lf 10000375941) (lf 3309929) (lf 10000375941) (lf 10000375941)) (node (lf 10847144907794593103878) (lf 9150566931048665137180) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125908377247941) (lf 1130496974890811412) (lf 125908377247941) (lf 125908377247941)) (node (lf 55531914428452) (lf 8781559980984648679432) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 1433759) (lf 1080962875944468532) (lf 1433759) (lf 1433759)) (node (lf 4228243495) (lf 9150593969139103825978) (lf 4228243495) (lf 4228243495)) (node (lf 58829979607107) (lf 134702523744288) (lf 58829979607107) (lf 58829979607107)) (node (lf 7449927759) (lf 828759098391920660) (lf 7449927759) (lf 7449927759))) (node (node (lf 84023517438318590189256710) (lf 126452897726550) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9002857885867424645268) (lf 9150621000632472748108) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6107603027) (lf 1103486374122078256) (lf 6107603027) (lf 6107603027)) (node (lf 136905708437688) (lf 909835981346619418) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 35736342732825) (lf 1116998268757737496) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953575611) (lf 1103458883646619656) (lf 12953575611) (lf 12953575611)) (node (lf 123159866671304) (lf 138004682096744) (lf 123159866671304) (lf 123159866671304)) (node (lf 3277083) (lf 7969903260431649685546) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1122313) (lf 105562176487448) (lf 1122313) (lf 1122313)) (node (lf 12416589989) (lf 9150485879449511854132) (lf 12416589989) (lf 12416589989)) (node (lf 56630687883331) (lf 1130491477466808342) (lf 56630687883331) (lf 56630687883331)) (node (lf 61029808136231) (lf 7453151215494289850380) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 10805715085) (lf 1116994970222804999) (lf 10805715085) (lf 10805715085)) (node (lf 62126769446929) (lf 1080969471202082880) (lf 62126769446929) (lf 62126769446929)) (node (lf 42336231399437) (lf 1130496975964553252) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192107185) (lf 747680004065935382) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 396330512580509704) (lf 1026943869671735392) (lf 396330512580509704) (lf 396330512580509704)) (node (lf 1107989974287270054) (lf 9150611997831264501844) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 119311307530437) (lf 138001461477438) (lf 119311307530437) (lf 119311307530437)) (node (lf 7919747166) (lf 972878685319921696) (lf 7919747166) (lf 7919747166))) (node (node (lf 864779649745649808) (lf 1026937269984591896) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 106115557171361) (lf 134702523547656) (lf 106115557171361) (lf 106115557171361)) (node (lf 1126021967331868874) (lf 7231799291609604079624) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3326247) (lf 909823888732012592) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 90117) (lf 3309867) (lf 972881985465417790) (lf 90117)) (node (lf 1008911880453062800) (lf 123151745466392) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 869299194305052832) (lf 1130511267736879112) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 6510338135) (lf 675614717875765256) (lf 6510338135) (lf 6510338135))) (node (node (lf 9740205143287027277830) (lf 116557292929048) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 101166882275492) (lf 8486457135990288580660) (lf 101166882275492) (lf 101166882275492)) (node (lf 98531217821735768159698950) (lf 1103475377260806166) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1108016365720846502) (lf 7453160222693544607756) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 792721505079361672) (lf 954868683447631936) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1369155863667154960) (lf 9150593972437638709312) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 130305886822541) (lf 1130507971080994852) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175169712) (lf 7969714098252183502870) (lf 16175169712) (lf 16175169712))) (node (node (lf 50029859659795) (lf 1117015861950873696) (lf 50029859659795) (lf 50029859659795)) (node (lf 12953526453) (lf 1008926169741606998) (lf 12953526453) (lf 12953526453)) (node (lf 1098997070630109332) (lf 138002266783818) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3187075) (lf 8781532972581023940640) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335429) (lf 3342661) (lf 1071975470918910040) (lf 1335429)) (node (lf 12013887651) (lf 1080989262411497496) (lf 12013887651) (lf 12013887651)) (node (lf 15235342531) (lf 134699569856524) (lf 15235342531) (lf 15235342531)) (node (lf 53332690018337) (lf 7453232278088559411208) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 9887797112474236461066) (lf 136347495104523) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 12685025451) (lf 8855473082258443518004) (lf 12685025451) (lf 12685025451)) (node (lf 4899528713) (lf 137998776467478) (lf 4899528713) (lf 4899528713)) (node (lf 13282196226605860044872) (lf 909828289194442764) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 29138736029715) (lf 981894679258415176) (lf 29138736029715) (lf 29138736029715)) (node (lf 3959857203) (lf 1026930672914841672) (lf 3959857203) (lf 3959857203)) (node (lf 7449862223) (lf 1130507971215212582) (lf 7449862223) (lf 7449862223)) (node (lf 2023603) (lf 8191246163922941165590) (lf 2023603) (lf 2023603))) (node (node (lf 88521223348365) (lf 131950724382826) (lf 88521223348365) (lf 88521223348365)) (node (lf 34088820228122) (lf 136347495776342) (lf 34088820228122) (lf 34088820228122)) (node (lf 48934106603593) (lf 1103490773510832196) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326217) (lf 7453250308979743342630) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630585349) (lf 3293521) (lf 999907975907491910) (lf 4630585349)) (node (lf 1351813) (lf 8412616103305648078876) (lf 1351813) (lf 1351813)) (node (lf 117111478853827) (lf 134699570495500) (lf 117111478853827) (lf 117111478853827)) (node (lf 15369789635) (lf 7969876220142187741192) (lf 15369789635) (lf 15369789635))) (node (node (lf 1187979) (lf 900818890849321012) (lf 1187979) (lf 1187979)) (node (lf 1062952877965000844) (lf 981886979388653626) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 119310502125705) (lf 16442523674) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129856929895) (lf 828750302298767380) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 117110136348821) (lf 116557561380948) (lf 117110136348821) (lf 117110136348821)) (node (lf 3557179428) (lf 9150666034429723279432) (lf 3557179428) (lf 3557179428)) (node (lf 6510190609) (lf 1130507971483648042) (lf 6510190609) (lf 6510190609)) (node (lf 974951) (lf 909818389160312858) (lf 974951) (lf 974951))) (node (node (lf 6375596055) (lf 1035926877187244056) (lf 6375596055) (lf 6375596055)) (node (lf 12685058205) (lf 1117015860944126048) (lf 12685058205) (lf 12685058205)) (node (lf 53332287234073) (lf 1130525565817438282) (lf 53332287234073) (lf 53332287234073)) (node (lf 3277077) (lf 7969903258232626429990) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221798021) (lf 3309935) (lf 13221798021) (lf 13221798021)) (node (lf 1433767) (lf 9150620974244193681436) (lf 1433767) (lf 1433767)) (node (lf 8412634141899923931268) (lf 1103486372243030036) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1099004218327990436) (lf 5534689831825006821388) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1140957193) (lf 954865384912748602) (lf 1140957193) (lf 1140957193)) (node (lf 12819243183) (lf 9150620990736868098106) (lf 12819243183) (lf 12819243183)) (node (lf 113813212455107) (lf 1103490771094913056) (lf 113813212455107) (lf 113813212455107)) (node (lf 131957436235950) (lf 909828289731313684) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 86871553228934) (lf 136348502523990) (lf 86871553228934) (lf 86871553228934)) (node (lf 12819308695) (lf 1035944469373567060) (lf 12819308695) (lf 12819308695)) (node (lf 14295916739) (lf 1130512369932877872) (lf 14295916739) (lf 14295916739)) (node (lf 2056379) (lf 999917870841004058) (lf 2056379) (lf 2056379))) (node (node (lf 87045020344130017658339344) (lf 1008916274136809496) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 864796144299262110) (lf 137997836304392) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 52232909905947) (lf 630578721601978376) (lf 52232909905947) (lf 52232909905947)) (node (lf 3244321) (lf 909828291610361904) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 155655) (lf 3260721) (lf 972885284000301124) (lf 155655)) (node (lf 3422855203) (lf 136347495612440) (lf 3422855203) (lf 3422855203)) (node (lf 4765294659) (lf 1130514566271811592) (lf 4765294659) (lf 4765294659)) (node (lf 6376054815) (lf 999873890375385096) (lf 6376054815) (lf 6376054815))) (node (node (lf 1138699) (lf 119856096296984) (lf 1138699) (lf 1138699)) (node (lf 101166882259080) (lf 1008905279020646452) (lf 101166882259080) (lf 101166882259080)) (node (lf 927851487757353094) (lf 134702523662358) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 9076870067985174806694) (lf 909804095509053452) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3422724115) (lf 1035933474257109003) (lf 3422724115) (lf 3422724115)) (node (lf 132504104607919) (lf 8855473088855513284672) (lf 132504104607919) (lf 132504104607919)) (node (lf 1062962225558880396) (lf 1130514568150859812) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 811091) (lf 7453250300183650320406) (lf 811091) (lf 811091))) (node (node (lf 85232590831888008332066826) (lf 1035953267949748324) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 2039993) (lf 1080983764853276758) (lf 2039993) (lf 2039993)) (node (lf 52232775721031) (lf 138003608961118) (lf 52232775721031) (lf 52232775721031)) (node (lf 3252619) (lf 909815092638990368) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335431) (lf 3260743) (lf 7453367415764194721854) (lf 1335431)) (node (lf 55528894275619) (lf 1117019159478976536) (lf 55528894275619) (lf 55528894275619)) (node (lf 1613893) (lf 1103473177566429196) (lf 1613893) (lf 1613893)) (node (lf 123710025179297) (lf 7231916385199915925512) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 13758472325) (lf 918820095219302428) (lf 13758472325) (lf 13758472325)) (node (lf 15906201765) (lf 864793390150582330) (lf 15906201765) (lf 15906201765)) (node (lf 5973286981) (lf 137999715434522) (lf 5973286981) (lf 5973286981)) (node (lf 58830516477995) (lf 8191327223218675843084) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 46731190542357) (lf 1035937874786959432) (lf 46731190542357) (lf 46731190542357)) (node (lf 1482931) (lf 8265123239698251857992) (lf 1482931) (lf 1482931)) (node (lf 14966972615) (lf 1130512369261789222) (lf 14966972615) (lf 14966972615)) (node (lf 1859795) (lf 909809595080851478) (lf 1859795) (lf 1859795))) (node (node (lf 103364831715468) (lf 1117024657037197319) (lf 103364831715468) (lf 103364831715468)) (node (lf 1126004373065261234) (lf 1008926170412744794) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 66526963769431) (lf 1130525565414785092) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260685) (lf 882806693175001126) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2483200005) (lf 3277145) (lf 2483200005) (lf 2483200005)) (node (lf 15369281669) (lf 8855392004271011168284) (lf 15369281669) (lf 15369281669)) (node (lf 125908377182403) (lf 1130485979774369812) (lf 125908377182403) (lf 125908377182403)) (node (lf 1035953273856082082) (lf 7453376393276635529224) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 1695889) (lf 981883684142137396) (lf 1695889) (lf 1695889)) (node (lf 3288719403) (lf 1080966172667199546) (lf 3288719403) (lf 3288719403)) (node (lf 110514207752328) (lf 1130493677161185312) (lf 110514207752328) (lf 110514207752328)) (node (lf 7584211047) (lf 8191075026037589147668) (lf 7584211047) (lf 7584211047))) (node (node (lf 954862087519248530) (lf 1080980468130512980) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 99517816152213) (lf 8265123241897275113548) (lf 99517816152213) (lf 99517816152213)) (node (lf 12396644405983100600336) (lf 1130514568553513002) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 2040055) (lf 108863999754266) (lf 2040055) (lf 2040055))) (node (node (lf 14966595743) (lf 102260353220632) (lf 14966595743) (lf 14966595743)) (node (lf 35738356244511) (lf 1080989262411546724) (lf 35738356244511) (lf 35738356244511)) (node (lf 103972048137830297584074776) (lf 1103503968992739416) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3227927) (lf 909828291207708714) (lf 3227927) (lf 3227927)))) (node (node (node (lf 188423) (lf 3219847) (lf 188423) (lf 188423)) (node (lf 15503581351) (lf 9150422829054728552500) (lf 15503581351) (lf 15503581351)) (node (lf 1630279) (lf 1103500665894404116) (lf 1630279) (lf 1630279)) (node (lf 61029942616135) (lf 6124985642184786214924) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 2214731785) (lf 1035930175722176523) (lf 2214731785) (lf 2214731785)) (node (lf 16040452267) (lf 900825484362317888) (lf 16040452267) (lf 16040452267)) (node (lf 927853687049044106) (lf 1130525562998865952) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 131407076245678) (lf 7453340371076686266388) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 18143619768329) (lf 1026940571136852058) (lf 18143619768329) (lf 18143619768329)) (node (lf 16577405079) (lf 9150566961834990714964) (lf 16577405079) (lf 16577405079)) (node (lf 981901281160872082) (lf 1130522265537675312) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2007229) (lf 7453232291282698944544) (lf 2007229) (lf 2007229))) (node (node (lf 106113677910173) (lf 1117002666804314136) (lf 106113677910173) (lf 106113677910173)) (node (lf 4362584096) (lf 1130493675550572552) (lf 4362584096) (lf 4362584096)) (node (lf 51683154083866) (lf 7453151213295266594824) (lf 51683154083866) (lf 51683154083866)) (node (lf 3195173) (lf 7453340386469849055280) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 548875) (lf 3211583) (lf 999907981276201030) (lf 548875)) (node (lf 6644097059) (lf 1080983764853276696) (lf 6644097059) (lf 6644097059)) (node (lf 5570650179) (lf 1130525561388253192) (lf 5570650179) (lf 5570650179)) (node (lf 123160269373646) (lf 7969714090555602108424) (lf 123160269373646) (lf 123160269373646))) (node (node (lf 614411) (lf 125353654517784) (lf 614411) (lf 614411)) (node (lf 10994520702000933650442) (lf 1080962874132316212) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1035941177349128326) (lf 1130511268676403222) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66528037642343) (lf 7453205258689818394636) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5570256915) (lf 1080969473014235200) (lf 5570256915) (lf 5570256915)) (node (lf 12953460881) (lf 9150666030031676768320) (lf 12953460881) (lf 12953460881)) (node (lf 647239) (lf 1103512761596231716) (lf 647239) (lf 647239)) (node (lf 2023669) (lf 972878684648833046) (lf 2023669) (lf 2023669))) (node (node (lf 18143888236565) (lf 126450951569419) (lf 18143888236565) (lf 18143888236565)) (node (lf 16711688377) (lf 1080987063388209238) (lf 16711688377) (lf 16711688377)) (node (lf 47834326425623) (lf 1130511271360757822) (lf 47834326425623) (lf 47834326425623)) (node (lf 3318163) (lf 828753601907441700) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335443) (lf 3195211) (lf 909831585313407038) (lf 1335443)) (node (lf 10773348927598900822020) (lf 8412526031313100505116) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 55531042054213) (lf 1130500272888872972) (lf 55531042054213) (lf 55531042054213)) (node (lf 123709958062240) (lf 891813890416492552) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 647185) (lf 1008892087766876188) (lf 647185) (lf 647185)) (node (lf 11879620749) (lf 8412616119798322495546) (lf 11879620749) (lf 11879620749)) (node (lf 48933166948361) (lf 16443179034) (lf 48933166948361) (lf 48933166948361)) (node (lf 58830449360938) (lf 8191029990041315360788) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 83417800140907063963435012) (lf 112159246434380) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1532083) (lf 8486529204579442917448) (lf 1532083) (lf 1532083)) (node (lf 5302231113) (lf 1130522264866586662) (lf 5302231113) (lf 5302231113)) (node (lf 2040053) (lf 747685501624123418) (lf 2040053) (lf 2040053))) (node (node (lf 2214846491) (lf 900805692213133336) (lf 2214846491) (lf 2214846491)) (node (lf 12953559227) (lf 1035947768177016922) (lf 12953559227) (lf 12953559227)) (node (lf 66526426882073) (lf 1103500669249847366) (lf 66526426882073) (lf 66526426882073)) (node (lf 3211535) (lf 999900283486847014) (lf 3211535) (lf 3211535)))) (node (node (node (lf 10000343173) (lf 3318163) (lf 10000343173) (lf 10000343173)) (node (lf 125906229436549) (lf 1080949679992782876) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377215173) (lf 1103472078591655956) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731139018789) (lf 7969903241739952013320) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1302663) (lf 98965375500340) (lf 1302663) (lf 1302663)) (node (lf 3154468903) (lf 981886980462428218) (lf 3154468903) (lf 3154468903)) (node (lf 1663051) (lf 1130496975696117792) (lf 1663051) (lf 1663051)) (node (lf 7449960551) (lf 7453232284685629177876) (lf 7449960551) (lf 7449960551))) (node (node (lf 1237015) (lf 123154362794070) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424759956) (lf 8855464088253328293964) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12396716473472743178256) (lf 1130534359763107882) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 8121139304) (lf 12348882970) (lf 8121139304) (lf 8121139304))) (node (node (lf 999903581619609750) (lf 1116994970222805016) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 4228341807) (lf 1117019159479009382) (lf 4228341807) (lf 4228341807)) (node (lf 136903762026697) (lf 138003608305758) (lf 136903762026697) (lf 136903762026697)) (node (lf 3162395) (lf 7453340383171314171946) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1237127) (lf 85771235328024) (lf 1237127) (lf 1237127)) (node (lf 12416589991) (lf 8412616116499787612212) (lf 12416589991) (lf 12416589991)) (node (lf 56630151028807) (lf 1103512760522489876) (lf 56630151028807) (lf 56630151028807)) (node (lf 61029808365639) (lf 7010429357724455305228) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 270353) (lf 102263910383674) (lf 270353) (lf 270353)) (node (lf 8781505959783715651750) (lf 9150539929242110165056) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1679437) (lf 1130534359092019232) (lf 1679437) (lf 1679437)) (node (lf 7584210993) (lf 8191264177221939052564) (lf 7584210993) (lf 7584210993))) (node (node (lf 48930482233365) (lf 1117012563415990362) (lf 48930482233365) (lf 48930482233365)) (node (lf 16577454247) (lf 9150593983432754987092) (lf 16577454247) (lf 16577454247)) (node (lf 48384216547348) (lf 138000521297968) (lf 48384216547348) (lf 48384216547348)) (node (lf 7986864191) (lf 7453277327278972731424) (lf 7986864191) (lf 7986864191))) (node (node (lf 123705863938193) (lf 1117004865827602456) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115691389089) (lf 1130496974085505032) (lf 106115691389089) (lf 106115691389089)) (node (lf 137453853434066) (lf 675614712641273864) (lf 137453853434066) (lf 137453853434066)) (node (lf 3227943) (lf 891809490222497840) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 111063023288394) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 1080987063388209176) (lf 11476967587) (lf 11476967587)) (node (lf 14161584323) (lf 1130534357481406472) (lf 14161584323) (lf 14161584323)) (node (lf 123160269275294) (lf 738665112659066888) (lf 123160269275294) (lf 123160269275294))) (node (node (lf 1155085) (lf 9329000472) (lf 1155085) (lf 1155085)) (node (lf 12550791339) (lf 9150593965840568942644) (lf 12550791339) (lf 12550791339)) (node (lf 57729259987013) (lf 1130514567211335702) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129454227529) (lf 7453250294686092181516) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 12013723795) (lf 1116998270033264704) (lf 12013723795) (lf 12013723795)) (node (lf 16174817457) (lf 8265096218100487585864) (lf 16174817457) (lf 16174817457)) (node (lf 6375989323) (lf 1130500274633703462) (lf 6375989323) (lf 6375989323)) (node (lf 2007219) (lf 7305793441184017317910) (lf 2007219) (lf 2007219))) (node (node (lf 17594132414484) (lf 1117019160485757030) (lf 17594132414484) (lf 17594132414484)) (node (lf 34638576050203) (lf 1117018059967332438) (lf 34638576050203) (lf 34638576050203)) (node (lf 4353854988144777773078) (lf 1130525565012131902) (lf 4353854988144777773078) (lf 4353854988144777773078)) (node (lf 3211529) (lf 909828290805055524) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1089541) (lf 3178833) (lf 972885278631592004) (lf 1089541)) (node (lf 12148056227) (lf 9150422815860589019164) (lf 12148056227) (lf 12148056227)) (node (lf 97926681079912863791333380) (lf 1130511268005314572) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7181475939) (lf 101164197412872) (lf 7181475939) (lf 7181475939))) (node (node (lf 385055) (lf 85771235967004) (lf 385055) (lf 385055)) (node (lf 15906152589) (lf 918836585679126586) (lf 15906152589) (lf 15906152589)) (node (lf 7047028745) (lf 138001997414426) (lf 7047028745) (lf 7047028745)) (node (lf 15906676941) (lf 855765297221812244) (lf 15906676941) (lf 15906676941))) (node (node (lf 117108525670547) (lf 1035940073810214988) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550824083) (lf 8855473093253559795784) (lf 12550824083) (lf 12550824083)) (node (lf 7584096335) (lf 1103512761730449446) (lf 7584096335) (lf 7584096335)) (node (lf 2023543) (lf 909815090625380378) (lf 2023543) (lf 2023543))) (node (node (lf 2080595991) (lf 1080949679992307736) (lf 2080595991) (lf 2080595991)) (node (lf 12953559221) (lf 1117012562409242714) (lf 12953559221) (lf 12953559221)) (node (lf 66526426865737) (lf 134703462809670) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326223) (lf 7305793449980110340134) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11074117765) (lf 3342697) (lf 11074117765) (lf 11074117765)) (node (lf 1324114368157466630) (lf 9150593952646429409308) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 117111747289221) (lf 1103478675661520916) (lf 117111747289221) (lf 117111747289221)) (node (lf 125909316706469) (lf 8191327221019652587528) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1695903) (lf 1116991672695062580) (lf 1695903) (lf 1695903)) (node (lf 7449468967) (lf 1026922976736215098) (lf 7449468967) (lf 7449468967)) (node (lf 99739700883462732043010058) (lf 138001058627616) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 110620845065368920025317422) (lf 7453277320681902964756) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10256777027746147745798) (lf 126450683002891) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12819308723) (lf 1117004865827848268) (lf 12819308723) (lf 12819308723)) (node (lf 6107619411) (lf 1130507971886301232) (lf 6107619411) (lf 6107619411)) (node (lf 1121531563521802424) (lf 108858631045146) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 53328528777241) (lf 918844280247222296) (lf 53328528777241) (lf 53328528777241)) (node (lf 12953575599) (lf 1130480481410842632) (lf 12953575599) (lf 12953575599)) (node (lf 136354476007636) (lf 5460866824533992112136) (lf 136354476007636) (lf 136354476007636)) (node (lf 3293467) (lf 8191264189316566958122) (lf 3293467) (lf 3293467)))) (node (node (node (lf 9739988966106397196292) (lf 105562444922904) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11879620745) (lf 7822338320538517733428) (lf 11879620745) (lf 11879620745)) (node (lf 56630687948871) (lf 1103472078725873686) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407143526599) (lf 7969660049559096819724) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 11879456909) (lf 1116994971229945914) (lf 11879456909) (lf 11879456909)) (node (lf 1369129474381430800) (lf 1116998268757917760) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 5167947789) (lf 1103478676735262756) (lf 5167947789) (lf 5167947789)) (node (lf 16175186156) (lf 909809593067192342) (lf 16175186156) (lf 16175186156))) (node (node (lf 396334361072533512) (lf 1035951066443415563) (lf 396334361072533512) (lf 396334361072533512)) (node (lf 1107989974287270038) (lf 8855473099850629562452) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 119311307530389) (lf 134703329247300) (lf 119311307530389) (lf 119311307530389)) (node (lf 7919747134) (lf 999900283084193824) (lf 7919747134) (lf 7919747134))) (node (node (lf 1008894837821505680) (lf 1035944469373550616) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 106115557105825) (lf 138001058430984) (lf 106115557105825) (lf 106115557105825)) (node (lf 1826911) (lf 7305586267904576503816) (lf 1826911) (lf 1826911)) (node (lf 3162411) (lf 8781560002974881234992) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 155653) (lf 3178801) (lf 999903583229689918) (lf 155653)) (node (lf 1335331) (lf 125351037157400) (lf 1335331) (lf 1335331)) (node (lf 869299194036617376) (lf 1103490769484300296) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 6376087639) (lf 101164196773896) (lf 6376087639) (lf 6376087639))) (node (node (lf 13490004101) (lf 116557561364504) (lf 13490004101) (lf 13490004101)) (node (lf 96768164659336) (lf 8855392017465150701620) (lf 96768164659336) (lf 96768164659336)) (node (lf 113812943986883) (lf 1130496975025029142) (lf 113812943986883) (lf 113812943986883)) (node (lf 1071983720075411622) (lf 765688905285713932) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1204243) (lf 105562176667712) (lf 1204243) (lf 1204243)) (node (lf 1450159) (lf 1026926275271098432) (lf 1450159) (lf 1450159)) (node (lf 129756131049668) (lf 1130511269615927332) (lf 129756131049668) (lf 129756131049668)) (node (lf 974947) (lf 8191075027137100775446) (lf 974947) (lf 974947))) (node (node (lf 50031738740763) (lf 1117015860944044043) (lf 50031738740763) (lf 50031738740763)) (node (lf 1515701) (lf 1026940568519524438) (lf 1515701) (lf 1515701)) (node (lf 9002984002601856041108) (lf 134704671424600) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3195139) (lf 8191246169420499304480) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597573) (lf 3162439) (lf 122058139566174) (lf 1597573)) (node (lf 15235113123) (lf 1117018059967332376) (lf 15235113123) (lf 15235113123)) (node (lf 14161633475) (lf 137998104739852) (lf 14161633475) (lf 14161633475)) (node (lf 6510338081) (lf 747672311913824264) (lf 6510338081) (lf 6510338081))) (node (node (lf 10537279629) (lf 136348770959384) (lf 10537279629) (lf 10537279629)) (node (lf 11879669901) (lf 9150620987438333214772) (lf 11879669901) (lf 11879669901)) (node (lf 57730333745223) (lf 1103512760656707606) (lf 57730333745223) (lf 57730333745223)) (node (lf 13282196226605860028488) (lf 972878683977744396) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 46730922074131) (lf 1008916276754251848) (lf 46730922074131) (lf 46730922074131)) (node (lf 3557187619) (lf 1035937872303800392) (lf 3557187619) (lf 3557187619)) (node (lf 13893198023) (lf 1103489671985922086) (lf 13893198023) (lf 13893198023)) (node (lf 2056419) (lf 891795196571336726) (lf 2056419) (lf 2056419))) (node (node (lf 103914654638221) (lf 136347495776263) (lf 103914654638221) (lf 103914654638221)) (node (lf 32438948806682) (lf 1117024657037197398) (lf 32438948806682) (lf 32438948806682)) (node (lf 66526426882133) (lf 1130512371275055172) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178765) (lf 828759099599880230) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409392645) (lf 3342673) (lf 8781650087062056714310) (lf 1409392645)) (node (lf 1876133) (lf 9150485866255372320796) (lf 1876133) (lf 1876133)) (node (lf 125907571876035) (lf 137998105378828) (lf 125907571876035) (lf 125907571876035)) (node (lf 15369789603) (lf 8191237149027105013768) (lf 15369789603) (lf 15369789603))) (node (node (lf 1187975) (lf 918833289358835764) (lf 1187975) (lf 1187975)) (node (lf 1062952877562298508) (lf 1008908577555529786) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 119310502109321) (lf 16845176858) (lf 119310502109321) (lf 119310502109321)) (node (lf 7584211051) (lf 7010483405318030360596) (lf 7584211051) (lf 7584211051))) (node (node (lf 117110136283269) (lf 1026937272601968724) (lf 117110136283269) (lf 117110136283269)) (node (lf 3557179412) (lf 9150539935839179931724) (lf 3557179412) (lf 3557179412)) (node (lf 7583932433) (lf 1130511270018580522) (lf 7583932433) (lf 7583932433)) (node (lf 974935) (lf 909820588183601178) (lf 974935) (lf 974935))) (node (node (lf 6375858207) (lf 98963160465432) (lf 6375858207) (lf 6375858207)) (node (lf 1548445) (lf 9150666047623862812768) (lf 1548445) (lf 1548445)) (node (lf 66526963769369) (lf 134703731245130) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326229) (lf 8191264187117543702566) (lf 3326229) (lf 3326229)))) (node (node (node (lf 7231862348606289805445) (lf 3342703) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15503581351) (lf 1116978477548781596) (lf 15503581351) (lf 15503581351)) (node (lf 8412670170696942895236) (lf 1130507970007253012) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9003074083391570215076) (lf 666609712409772044) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 2214731789) (lf 981886982677020730) (lf 2214731789) (lf 2214731789)) (node (lf 16040468655) (lf 1080966172667363386) (lf 16040468655) (lf 16040468655)) (node (lf 120410282221763) (lf 1130512368859136032) (lf 120410282221763) (lf 120410282221763)) (node (lf 1080995317645164718) (lf 972878684514615316) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 18143619768341) (lf 136347495612427) (lf 18143619768341) (lf 18143619768341)) (node (lf 16577454265) (lf 1080980466318360660) (lf 16577454265) (lf 16577454265)) (node (lf 14295916691) (lf 1103492971191943216) (lf 14295916691) (lf 14295916691)) (node (lf 2056429) (lf 7453223284083444187168) (lf 2056429) (lf 2056429))) (node (node (lf 87046200935750735069642768) (lf 1026930672914726936) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1581121) (lf 1103469878763061256) (lf 1581121) (lf 1581121)) (node (lf 52232909840411) (lf 5534689829625983565832) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277089) (lf 972878686393663536) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 286727) (lf 3309873) (lf 107764488405060) (lf 286727)) (node (lf 6644080675) (lf 1008926169741606936) (lf 6644080675) (lf 6644080675)) (node (lf 5033730115) (lf 1103500665089097736) (lf 5033730115) (lf 5033730115)) (node (lf 105784551419033653416149022) (lf 828750301493461000) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 106507) (lf 123154362794008) (lf 106507) (lf 106507)) (node (lf 1400875) (lf 1026919677798563892) (lf 1400875) (lf 1400875)) (node (lf 8486430125394151096454) (lf 138001058545686) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454243941) (lf 1071933684510310412) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1812127763) (lf 1035933476740448320) (lf 1812127763) (lf 1812127763)) (node (lf 1581233) (lf 9150620994035402981440) (lf 1581233) (lf 1581233)) (node (lf 129756131000460) (lf 1103500666968145956) (lf 129756131000460) (lf 129756131000460)) (node (lf 811059) (lf 7453277321781414592534) (lf 811059) (lf 811059))) (node (node (lf 85232590957989897477251082) (lf 1080989264223535204) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953526453) (lf 1117012562409111638) (lf 12953526453) (lf 12953526453)) (node (lf 52232775720983) (lf 16443179112) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260675) (lf 8781559994178788212768) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597575) (lf 3293511) (lf 7453376422963449479230) (lf 1597575)) (node (lf 55528894275589) (lf 131948912394264) (lf 55528894275589) (lf 55528894275589)) (node (lf 46734412128323) (lf 1130494775330652172) (lf 46734412128323) (lf 46734412128323)) (node (lf 15101313240) (lf 7305703361494888349704) (lf 15101313240) (lf 15101313240))) (node (node (lf 13758603405) (lf 954848892238331932) (lf 13758603405) (lf 13758603405)) (node (lf 12684976269) (lf 8855301948771138011194) (lf 12684976269) (lf 12684976269)) (node (lf 7047028805) (lf 137999849668634) (lf 7047028805) (lf 7047028805)) (node (lf 60480320979018) (lf 828744804740546580) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 29138736029701) (lf 1117002666804314119) (lf 29138736029701) (lf 29138736029701)) (node (lf 12550840499) (lf 8412697192288196706376) (lf 12550840499) (lf 12550840499)) (node (lf 16040714439) (lf 1103492970520854566) (lf 16040714439) (lf 16040714439)) (node (lf 1859763) (lf 8781559988681230073878) (lf 1859763) (lf 1859763))) (node (node (lf 103364630315148) (lf 1117024658043895920) (lf 103364630315148) (lf 103364630315148)) (node (lf 1126004373065261226) (lf 8855446081551400173658) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 53332287348761) (lf 134703328591940) (lf 53332287348761) (lf 53332287348761)) (node (lf 3293453) (lf 891813892429758502) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630683653) (lf 3342681) (lf 4630683653) (lf 4630683653)) (node (lf 12148056197) (lf 9150539909450900865052) (lf 12148056197) (lf 12148056197)) (node (lf 117111747322053) (lf 137998641610772) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876069) (lf 7969885227341442498568) (lf 1876069) (lf 1876069))) (node (node (lf 1302667) (lf 1026919680415924276) (lf 1302667) (lf 1302667)) (node (lf 3288719399) (lf 1116994970223034426) (lf 3288719399) (lf 3288719399)) (node (lf 972888033719779464) (lf 1103473178908606496) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 62129856897071) (lf 8781370836397368541204) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 954862087049461892) (lf 1117009264881107028) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 103916265447573) (lf 9150566957436944203852) (lf 103916265447573) (lf 103916265447573)) (node (lf 12396716463577138528272) (lf 1130525563669954602) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 2023655) (lf 111063023042586) (lf 2023655) (lf 2023655))) (node (node (lf 12819095703) (lf 1026922976333217816) (lf 12819095703) (lf 12819095703)) (node (lf 4362592315) (lf 1117018059967381604) (lf 4362592315) (lf 4362592315)) (node (lf 103972048137830297449857048) (lf 134704670769240) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3277079) (lf 972878685991010346) (lf 3277079) (lf 3277079)))) (node (node (node (lf 319495) (lf 9059893259) (lf 319495) (lf 319495)) (node (lf 11879637157) (lf 8412580087702768582708) (lf 11879637157) (lf 11879637157)) (node (lf 43435608825923) (lf 1130525562193559572) (lf 43435608825923) (lf 43435608825923)) (node (lf 61029942616103) (lf 6272559594774731063308) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 3288473609) (lf 1035930178205564986) (lf 3288473609) (lf 3288473609)) (node (lf 12819226791) (lf 8265042170506912530496) (lf 12819226791) (lf 12819226791)) (node (lf 981897982156300426) (lf 134700912672800) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1974385) (lf 8191246162823429537812) (lf 1974385) (lf 1974385))) (node (node (lf 48930482233367) (lf 1035947767908483083) (lf 48930482233367) (lf 48930482233367)) (node (lf 12819259559) (lf 8412724220483030745172) (lf 12819259559) (lf 12819259559)) (node (lf 1744981) (lf 1103503966308384816) (lf 1744981) (lf 1744981)) (node (lf 1941693) (lf 8191102054232423186464) (lf 1941693) (lf 1941693))) (node (node (lf 123705863954589) (lf 112155958018072) (lf 123705863954589) (lf 123705863954589)) (node (lf 4362469408) (lf 1103473177297993736) (lf 4362469408) (lf 4362469408)) (node (lf 51683154018330) (lf 7969660047360073564168) (lf 51683154018330) (lf 51683154018330)) (node (lf 3227941) (lf 7305793455477668479024) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 286739) (lf 3277119) (lf 108864000032838) (lf 286739)) (node (lf 3422904355) (lf 1117012562409111576) (lf 3422904355) (lf 3422904355)) (node (lf 6644392003) (lf 134699302060040) (lf 6644392003) (lf 6644392003)) (node (lf 1008928926708908190) (lf 8191075019440519381000) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 1155211) (lf 126452897726488) (lf 1155211) (lf 1155211)) (node (lf 10994736874783047434250) (lf 1116991671688151092) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1646665) (lf 1103490770423824406) (lf 1646665) (lf 1646665)) (node (lf 62129454243913) (lf 7453223273088327909388) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10134659219) (lf 1116998268757737479) (lf 10134659219) (lf 10134659219)) (node (lf 16174817457) (lf 918844280918343752) (lf 16174817457) (lf 16174817457)) (node (lf 778319) (lf 1130534359360454692) (lf 778319) (lf 778319)) (node (lf 2056437) (lf 999900282413105174) (lf 2056437) (lf 2056437))) (node (node (lf 18143888236557) (lf 126453166194790) (lf 18143888236557) (lf 18143888236557)) (node (lf 1531963) (lf 1117015860944044118) (lf 1531963) (lf 1531963)) (node (lf 52232641372183) (lf 1130512370872401982) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326211) (lf 7453232293481722200100) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597587) (lf 3244363) (lf 7969885260326791331908) (lf 1597587)) (node (lf 1351843) (lf 8855247889082935050268) (lf 1351843) (lf 1351843)) (node (lf 55531042086981) (lf 134702523580428) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101264032) (lf 909828288926007304) (lf 15101264032) (lf 15101264032))) (node (node (lf 253963) (lf 1026906486276390940) (lf 253963) (lf 253963)) (node (lf 12685025421) (lf 8855337977568157040698) (lf 12685025421) (lf 12685025421)) (node (lf 57729259970569) (lf 16845832218) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175177957) (lf 720657306387431444) (lf 16175177957) (lf 16175177957))) (node (node (lf 83418980732527781374738436) (lf 981896878281670732) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1466531) (lf 8855464086054305038408) (lf 1466531) (lf 1466531)) (node (lf 7583948877) (lf 1130525563401519142) (lf 7583948877) (lf 7583948877)) (node (lf 2007269) (lf 765699900402040858) (lf 2007269) (lf 2007269))) (node (node (lf 2214846487) (lf 1008892084880637976) (lf 2214846487) (lf 2214846487)) (node (lf 12685107381) (lf 8855473103149164445786) (lf 12685107381) (lf 12685107381)) (node (lf 53332287332425) (lf 1130522267014070342) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244303) (lf 101166210678822) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11074084997) (lf 3342687) (lf 11074084997) (lf 11074084997)) (node (lf 1368103) (lf 1116978477548617756) (lf 1368103) (lf 1368103)) (node (lf 117111478853765) (lf 1103473178103300116) (lf 117111478853765) (lf 117111478853765)) (node (lf 57181383442500) (lf 8191264170624869285896) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 1433735) (lf 1080962874132037639) (lf 1433735) (lf 1433735)) (node (lf 4228243499) (lf 8855419042361449857082) (lf 4228243499) (lf 4228243499)) (node (lf 50032947060803) (lf 1103478676466827296) (lf 50032947060803) (lf 50032947060803)) (node (lf 7449960527) (lf 828755799856988180) (lf 7449960527) (lf 7449960527))) (node (node (lf 47830836387863) (lf 125353386082390) (lf 47830836387863) (lf 47830836387863)) (node (lf 9002839869819446395028) (lf 9150611993433217990732) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1728595) (lf 134702523875376) (lf 1728595) (lf 1728595)) (node (lf 8121139288) (lf 909831583300042778) (lf 8121139288) (lf 8121139288))) (node (node (lf 1318945) (lf 1026926274868150296) (lf 1318945) (lf 1318945)) (node (lf 4228341791) (lf 9150666050922397696102) (lf 4228341791) (lf 4228341791)) (node (lf 136904298930377) (lf 1130534363252768862) (lf 136904298930377) (lf 136904298930377)) (node (lf 3195163) (lf 7453367404769078444074) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1368199) (lf 98965375057944) (lf 1368199) (lf 1368199)) (node (lf 11879637129) (lf 8486403092794760036404) (lf 11879637129) (lf 11879637129)) (node (lf 56630687899719) (lf 1130534358286712852) (lf 56630687899719) (lf 56630687899719)) (node (lf 65428391780423) (lf 7231790286609372577804) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 401425) (lf 1080966172666970119) (lf 401425) (lf 401425)) (node (lf 1450033) (lf 1008911876090413120) (lf 1450033) (lf 1450033)) (node (lf 5167996997) (lf 1103473179177041956) (lf 5167996997) (lf 5167996997)) (node (lf 7584161841) (lf 8781559987581718446100) (lf 7584161841) (lf 7584161841))) (node (node (lf 48929945329673) (lf 1117012562409111563) (lf 48929945329673) (lf 48929945329673)) (node (lf 16577454231) (lf 8486529211176512684116) (lf 16577454231) (lf 16577454231)) (node (lf 46734747664404) (lf 1103512762401538096) (lf 46734747664404) (lf 46734747664404)) (node (lf 7986733119) (lf 891813892027105312) (lf 7986733119) (lf 7986733119))) (node (node (lf 123708011454621) (lf 116554004594712) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115691323553) (lf 1103478674856214536) (lf 106115691323553) (lf 106115691323553)) (node (lf 137453853434058) (lf 5903633718300100444168) (lf 137453853434058) (lf 137453853434058)) (node (lf 3260711) (lf 7969903263730184568880) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 1071967774337515594) (lf 1106053)) (node (lf 12013838499) (lf 1117015860944044056) (lf 12013838499) (lf 12013838499)) (node (lf 15235326147) (lf 1103463281961631756) (lf 15235326147) (lf 15235326147)) (node (lf 122610177917086) (lf 828753600028393480) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 9887580933094851559428) (lf 131950455947288) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12550758563) (lf 8486529193584326639668) (lf 12550758563) (lf 12550758563)) (node (lf 40136939708425) (lf 1103500666028621846) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500738633) (lf 7453277316283856453644) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14161207443) (lf 954873081494143048) (lf 14161207443) (lf 14161207443)) (node (lf 16174686353) (lf 9150539933640156676168) (lf 16174686353) (lf 16174686353)) (node (lf 7449731147) (lf 134702523793446) (lf 7449731147) (lf 7449731147)) (node (lf 2056439) (lf 7453367393773962166294) (lf 2056439) (lf 2056439))) (node (node (lf 17594132414476) (lf 1117019159478976523) (lf 17594132414476) (lf 17594132414476)) (node (lf 32439015923739) (lf 1080990361923141718) (lf 32439015923739) (lf 32439015923739)) (node (lf 4353854987594686316566) (lf 134702925938750) (lf 4353854987594686316566) (lf 4353854987594686316566)) (node (lf 3227913) (lf 972878685588357156) (lf 3227913) (lf 3227913)))) (node (node (node (lf 872488965) (lf 3211601) (lf 8191264204709729747014) (lf 872488965)) (node (lf 15369281699) (lf 7379562406379015110684) (lf 15369281699) (lf 15369281699)) (node (lf 97926681115941660810297348) (lf 1130512367516958732) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778806307) (lf 7305766411889671651336) (lf 6778806307) (lf 6778806307))) (node (node (lf 647199) (lf 1080949681804935196) (lf 647199) (lf 647199)) (node (lf 846773498378748044) (lf 9150503897146556252218) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 57730333745161) (lf 134703730999322) (lf 57730333745161) (lf 57730333745161)) (node (lf 1941733) (lf 909808493555564564) (lf 1941733) (lf 1941733))) (node (node (lf 117110136283283) (lf 1080976070084001868) (lf 117110136283283) (lf 117110136283283)) (node (lf 1482805) (lf 9150620998433449492552) (lf 1482805) (lf 1482805)) (node (lf 6510190665) (lf 1130534359494672422) (lf 6510190665) (lf 6510190665)) (node (lf 991351) (lf 1071944679626637338) (lf 991351) (lf 991351))) (node (node (lf 4228112411) (lf 1116978477548142616) (lf 4228112411) (lf 4228112411)) (node (lf 1581245) (lf 9150666044325327929434) (lf 1581245) (lf 1581245)) (node (lf 48933972287513) (lf 138001997692998) (lf 48933972287513) (lf 48933972287513)) (node (lf 3178773) (lf 7453367402570055188518) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221601413) (lf 3162479) (lf 13221601413) (lf 13221601413)) (node (lf 1324114368627269638) (lf 9150611967044938924060) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 125908377182341) (lf 1130500273425743892) (lf 125908377182341) (lf 125908377182341)) (node (lf 130307497435301) (lf 972852293282758664) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1695919) (lf 1116991671687872523) (lf 1695919) (lf 1695919)) (node (lf 7449600047) (lf 9150611983537613340730) (lf 7449600047) (lf 7449600047)) (node (lf 99740291179273090748661770) (lf 1130507970812559392) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507192058063) (lf 855785094202769428) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10256777031044749778950) (lf 131950455947350) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12416606375) (lf 9150666036628746534988) (lf 12416606375) (lf 12416606375)) (node (lf 5839151171) (lf 1103489672657010736) (lf 5839151171) (lf 5839151171)) (node (lf 1121531563521802424) (lf 972888576092618778) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 35736342732817) (lf 954873077803057176) (lf 35736342732817) (lf 35736342732817)) (node (lf 12953575583) (lf 1103463281693196296) (lf 12953575583) (lf 12953575583)) (node (lf 136354006204616) (lf 5534653800828964536328) (lf 136354006204616) (lf 136354006204616)) (node (lf 3326235) (lf 909820590197129258) (lf 3326235) (lf 3326235)))) (node (node (node (lf 79791760533807327459983364) (lf 109960223064088) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12416491657) (lf 8855355988668131672116) (lf 12416491657) (lf 12416491657)) (node (lf 98530627489893313900199942) (lf 1130493676490096662) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805726941383) (lf 8191020978444014092300) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 10805715081) (lf 1116994970222805003) (lf 10805715081) (lf 10805715081)) (node (lf 1369155862660497424) (lf 8265123235300205346880) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 130305886871749) (lf 1130500274499485732) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507124990128) (lf 6125039690877872898070) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 32437539397651) (lf 123154631311456) (lf 32437539397651) (lf 32437539397651)) (node (lf 1107986675349635222) (lf 9150621005030519259220) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 117112149942421) (lf 134703463465030) (lf 117112149942421) (lf 117112149942421)) (node (lf 7919616062) (lf 101165808025632) (lf 7919616062) (lf 7919616062))) (node (node (lf 1008911880453079196) (lf 1080980466318344216) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115288670369) (lf 1103486371437723656) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332690034775) (lf 7453160220494521352200) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195179) (lf 972874283515314224) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 286725) (lf 3211569) (lf 104465953521726) (lf 286725)) (node (lf 2617548835) (lf 126450683002904) (lf 2617548835) (lf 2617548835)) (node (lf 869298094524989600) (lf 1130512367248523272) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 6376087631) (lf 891787497707880456) (lf 6376087631) (lf 6376087631))) (node (node (lf 13490069641) (lf 9060401176) (lf 13490069641) (lf 13490069641)) (node (lf 101166211170440) (lf 9150539922645040398388) (lf 101166211170440) (lf 101166211170440)) (node (lf 127007083520195) (lf 1103478675795738646) (lf 127007083520195) (lf 127007083520195)) (node (lf 1108012517094375590) (lf 101164465209356) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1543675923) (lf 981890281211904064) (lf 1543675923) (lf 1543675923)) (node (lf 16174686383) (lf 9150611986836148224064) (lf 16174686383) (lf 16174686383)) (node (lf 112713499443340) (lf 1103490771363348516) (lf 112713499443340) (lf 112713499443340)) (node (lf 974931) (lf 828753600967917590) (lf 974931) (lf 974931))) (node (node (lf 50031738707987) (lf 1117015862219309152) (lf 50031738707987) (lf 50031738707987)) (node (lf 1581241) (lf 1035947767908483158) (lf 1581241) (lf 1581241)) (node (lf 1098995421161226388) (lf 138003206307928) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3219847) (lf 891800694129475616) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1138823) (lf 3211591) (lf 1071978769453793374) (lf 1138823)) (node (lf 8338730055520019054755) (lf 126450951569432) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15235375299) (lf 1130491476795719692) (lf 15235375299) (lf 15235375299)) (node (lf 6510288929) (lf 7305676339897124077576) (lf 6510288929) (lf 6510288929))) (node (node (lf 13758505101) (lf 810733704162213916) (lf 13758505101) (lf 13758505101)) (node (lf 15906250923) (lf 1116991671688314932) (lf 15906250923) (lf 15906250923)) (node (lf 48933166964745) (lf 1130534358420930582) (lf 48933166964745) (lf 48933166964745)) (node (lf 61030076801067) (lf 101164465848332) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 29139004465171) (lf 1026930675532202056) (lf 29139004465171) (lf 29139004465171)) (node (lf 3557187603) (lf 1080973869248593992) (lf 3557187603) (lf 3557187603)) (node (lf 14966972619) (lf 1130511269750145062) (lf 14966972619) (lf 14966972619)) (node (lf 2056403) (lf 7969903249436533407766) (lf 2056403) (lf 2056403))) (node (node (lf 87971467526284) (lf 136347495776267) (lf 87971467526284) (lf 87971467526284)) (node (lf 105015911276715) (lf 8412724223781565628506) (lf 105015911276715) (lf 105015911276715)) (node (lf 48934106603545) (lf 1130514570298343492) (lf 48934106603545) (lf 48934106603545)) (node (lf 3195149) (lf 7453277330577507614758) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483134469) (lf 3178841) (lf 1071965570348154950) (lf 2483134469)) (node (lf 12148056197) (lf 9150503880653881835548) (lf 12148056197) (lf 12148056197)) (node (lf 117111747289283) (lf 1130534357749841932) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007363) (lf 882780300735184904) (lf 15504007363) (lf 15504007363))) (node (node (lf 1302673) (lf 954862086377865268) (lf 1302673) (lf 1302673)) (node (lf 1062952877964951692) (lf 1026922976333447226) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 118760746303684) (lf 138004682096666) (lf 118760746303684) (lf 118760746303684)) (node (lf 62129856929871) (lf 7453205263087864905748) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 810733704834072708) (lf 1035944469373550603) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3557064724) (lf 1080976068271849548) (lf 3557064724) (lf 3557064724)) (node (lf 7584096329) (lf 1130512369530224682) (lf 7584096329) (lf 7584096329)) (node (lf 7986798679) (lf 93465468026906) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805829783) (lf 1080962874132037656) (lf 10805829783) (lf 10805829783)) (node (lf 1564735) (lf 8855473108646722584676) (lf 1564735) (lf 1564735)) (node (lf 66526426767385) (lf 138002266128458) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162391) (lf 909818391173873702) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1105927) (lf 3252619) (lf 1105927) (lf 1105927)) (node (lf 1892519) (lf 9150666010240467468316) (lf 1892519) (lf 1892519)) (node (lf 8412670172895966150788) (lf 1103489670777962516) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1099008066820014244) (lf 5903624713299868942348) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 3288473613) (lf 1008908580441292858) (lf 3288473613) (lf 3288473613)) (node (lf 11745452199) (lf 1116994970223198266) (lf 11745452199) (lf 11745452199)) (node (lf 120410416439491) (lf 1130514567882424352) (lf 120410416439491) (lf 120410416439491)) (node (lf 131957436039342) (lf 999900282278887444) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 13745439023113) (lf 136348770959446) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416508055) (lf 1117009263874195540) (lf 12416508055) (lf 12416508055)) (node (lf 14698569923) (lf 1130514568956166192) (lf 14698569923) (lf 14698569923)) (node (lf 2056381) (lf 8781388857392947822624) (lf 2056381) (lf 2056381))) (node (node (lf 87046201075363972919820304) (lf 1035937872303685656) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 35738356162593) (lf 1130491476527284232) (lf 35738356162593) (lf 35738356162593)) (node (lf 50033349713947) (lf 828743704423596040) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326241) (lf 101166881767472) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 155659) (lf 3326257) (lf 909835988728627270) (lf 155659)) (node (lf 2886000675) (lf 1026940568519524376) (lf 2886000675) (lf 2886000675)) (node (lf 5033746499) (lf 1130522262853320712) (lf 5033746499) (lf 5033746499)) (node (lf 123710025195727) (lf 7305631303900850290696) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 221195) (lf 123154631229464) (lf 221195) (lf 221195)) (node (lf 32438747488291) (lf 1035926877187522612) (lf 32438747488291) (lf 32438747488291)) (node (lf 1035937878814244998) (lf 1130507970141470742) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 66527500755045) (lf 6272613637970259607564) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 3422740499) (lf 105560230330379) (lf 3422740499) (lf 3422740499)) (node (lf 1450129) (lf 1080969471202246720) (lf 1450129) (lf 1450129)) (node (lf 1695823) (lf 1130525563267301412) (lf 1695823) (lf 1695823)) (node (lf 679987) (lf 891813891356016662) (lf 679987) (lf 679987))) (node (node (lf 85232590957989897410068490) (lf 1117018059967332359) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 136902151184565) (lf 1026943867054456918) (lf 136902151184565) (lf 136902151184565)) (node (lf 48934106488855) (lf 134706147819630) (lf 48934106488855) (lf 48934106488855)) (node (lf 3285391) (lf 8191327234213792120864) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1204363) (lf 3342663) (lf 891817186803892286) (lf 1204363)) (node (lf 1315079680977813508) (lf 136347495776280) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 46734412161093) (lf 1130496974353940492) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709958062240) (lf 7453277314084833198088) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 7526974222789667537028) (lf 85771235803164) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 15906201741) (lf 9150449853951027707962) (lf 15906201741) (lf 15906201741)) (node (lf 4899512329) (lf 138000118136858) (lf 4899512329) (lf 4899512329)) (node (lf 60480320978986) (lf 7453160227091591118868) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 46732801155093) (lf 1117002667811340360) (lf 46732801155093) (lf 46732801155093)) (node (lf 12148170915) (lf 9150566955237920948296) (lf 12148170915) (lf 12148170915)) (node (lf 16040845519) (lf 1130514568285077542) (lf 16040845519) (lf 16040845519)) (node (lf 1728691) (lf 8191327228716233981974) (lf 1728691) (lf 1728691))) (node (node (lf 846764701413179532) (lf 1117024657037197323) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1126003273486450858) (lf 9150593986731289870426) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 66526426882121) (lf 1130534361507938372) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326221) (lf 909828290939273254) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630814725) (lf 3211615) (lf 4630814725) (lf 4630814725)) (node (lf 15369412773) (lf 1026906483659030556) (lf 15369412773) (lf 15369412773)) (node (lf 125907840344261) (lf 1103469879568367636) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731139264549) (lf 8191246156226359771144) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 1433739) (lf 1035926877187244043) (lf 1433739) (lf 1433739)) (node (lf 4228259887) (lf 8265123232001670463546) (lf 4228259887) (lf 4228259887)) (node (lf 118760746303624) (lf 1130494776672829472) (lf 118760746303624) (lf 118760746303624)) (node (lf 7584211023) (lf 7453223277486374420500) (lf 7584211023) (lf 7584211023))) (node (node (lf 7822230220957683957892) (lf 1117009265149542484) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101716973625493) (lf 9150593979034708475980) (lf 101716973625493) (lf 101716973625493)) (node (lf 12396716473472877428752) (lf 134701583761450) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 2039929) (lf 118759604551706) (lf 2039929) (lf 2039929))) (node (node (lf 14966579351) (lf 102261695397912) (lf 14966579351) (lf 14966579351)) (node (lf 4362592303) (lf 9150666049822886068324) (lf 4362592303) (lf 4362592303)) (node (lf 123709622493385) (lf 1103512765085892696) (lf 123709622493385) (lf 123709622493385)) (node (lf 3293463) (lf 999900283755282474) (lf 3293463) (lf 3293463)))) (node (node (node (lf 581639) (lf 9060401163) (lf 581639) (lf 581639)) (node (lf 12416508069) (lf 9150449850652492824628) (lf 12416508069) (lf 12416508069)) (node (lf 56629748359235) (lf 134700107366420) (lf 56629748359235) (lf 56629748359235)) (node (lf 65427989127207) (lf 6493920523659648335884) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 139273) (lf 102261695397895) (lf 139273) (lf 139273)) (node (lf 16040452263) (lf 9150485886046581620800) (lf 16040452263) (lf 16040452263)) (node (lf 981896882577490058) (lf 137999447556128) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7584211049) (lf 891794097059708948) (lf 7584211049) (lf 7584211049))) (node (node (lf 48929945346057) (lf 1035947770391609434) (lf 48929945346057) (lf 48929945346057)) (node (lf 12819259543) (lf 8486511196778003169364) (lf 12819259543) (lf 12819259543)) (node (lf 48933972254741) (lf 1130525564072607792) (lf 48933972254741) (lf 48933972254741)) (node (lf 137455329968316) (lf 7453250305681208459296) (lf 137455329968316) (lf 137455329968316))) (node (node (lf 123708011454623) (lf 1008918473160097816) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691421857) (lf 1130494775062216712) (lf 106115691421857) (lf 106115691421857)) (node (lf 50033282596890) (lf 8191020976244990836744) (lf 50033282596890) (lf 50033282596890)) (node (lf 3162407) (lf 7453367408067613327408) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 548883) (lf 3309887) (lf 1071965575314260038) (lf 548883)) (node (lf 6644129827) (lf 1026943867054456856) (lf 6644129827) (lf 6644129827)) (node (lf 13356277955) (lf 137997836943368) (lf 13356277955) (lf 13356277955)) (node (lf 123160269373598) (lf 720650714149552136) (lf 123160269373598) (lf 123160269373598))) (node (node (lf 1400971) (lf 126450682494987) (lf 1400971) (lf 1400971)) (node (lf 10994736881380318601226) (lf 8265123228703135580212) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 4899528773) (lf 1130512368188047382) (lf 4899528773) (lf 4899528773)) (node (lf 66527500755017) (lf 828753600296828940) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 12013707411) (lf 1116998269764829248) (lf 12013707411) (lf 12013707411)) (node (lf 16174686353) (lf 9150503904843137646664) (lf 16174686353) (lf 16174686353)) (node (lf 909391) (lf 1130496976098770982) (lf 909391) (lf 909391)) (node (lf 2007267) (lf 101165136936982) (lf 2007267) (lf 2007267))) (node (node (lf 15944730714125) (lf 1080990361923141643) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638576115755) (lf 1035953265466703958) (lf 34638576115755) (lf 34638576115755)) (node (lf 65427317907479) (lf 1103492972131467326) (lf 65427317907479) (lf 65427317907479)) (node (lf 3350935) (lf 7453250307880231714852) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597603) (lf 3260747) (lf 8191246189211708604484) (lf 1597603)) (node (lf 12148056227) (lf 9150395794262824747036) (lf 12148056227) (lf 12148056227)) (node (lf 46734412128261) (lf 138001058463756) (lf 46734412128261) (lf 46734412128261)) (node (lf 1859683) (lf 972878683709308936) (lf 1859683) (lf 1859683))) (node (node (lf 647179) (lf 1035913683047514123) (lf 647179) (lf 647179)) (node (lf 15906250893) (lf 9150485882748046737466) (lf 15906250893) (lf 15906250893)) (node (lf 7047159881) (lf 138001460477978) (lf 7047159881) (lf 7047159881)) (node (lf 16175177933) (lf 765693303332225044) (lf 16175177933) (lf 16175177933))) (node (node (lf 83418980840616371454885892) (lf 1008918476045942860) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1466515) (lf 9150611991234194735176) (lf 1466515) (lf 1466515)) (node (lf 6510207049) (lf 134701315325990) (lf 6510207049) (lf 6510207049)) (node (lf 2007253) (lf 101165807435802) (lf 2007253) (lf 2007253))) (node (node (lf 4228128799) (lf 1026906483658555416) (lf 4228128799) (lf 4228128799)) (node (lf 1548475) (lf 9150621008329054142554) (lf 1548475) (lf 1548475)) (node (lf 66526963769429) (lf 1103503967784779846) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260687) (lf 1071957877524906022) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13221568645) (lf 3228009) (lf 13221568645) (lf 13221568645)) (node (lf 1324083581831888902) (lf 8412697168098940895260) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 125907571875973) (lf 1130494775867523092) (lf 125907571875973) (lf 125907571875973)) (node (lf 57181383442468) (lf 909801898499457032) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 1695879) (lf 1080962874132037643) (lf 1695879) (lf 1695879)) (node (lf 7449468971) (lf 9150566947541339553850) (lf 7449468971) (lf 7449468971)) (node (lf 58829979623499) (lf 1130500274231050272) (lf 58829979623499) (lf 58829979623499)) (node (lf 7449960495) (lf 7453250299084138692628) (lf 7449960495) (lf 7449960495))) (node (node (lf 10256524826167014998022) (lf 125353654517846) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 9002857884217955877012) (lf 8855473095452583051340) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5839167571) (lf 138001058758704) (lf 5839167571) (lf 5839167571)) (node (lf 136905708437720) (lf 909834881834975258) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 35736342749213) (lf 105560230330392) (lf 35736342749213) (lf 35736342749213)) (node (lf 11732417495893935505438) (lf 1117024657037197418) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1117015867454554312) (lf 134706147213416) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3244315) (lf 7453376411968333201450) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1630343) (lf 102263909990424) (lf 1630343) (lf 1630343)) (node (lf 12416508041) (lf 8855337974269622157364) (lf 12416508041) (lf 12416508041)) (node (lf 56630151012419) (lf 137998775828502) (lf 56630151012419) (lf 56630151012419)) (node (lf 65428391780391) (lf 7305577262904345001996) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 9731940489) (lf 1080966174479351866) (lf 9731940489) (lf 9731940489)) (node (lf 62126769446959) (lf 1026926274868330560) (lf 62126769446959) (lf 62126769446959)) (node (lf 5167996941) (lf 1130494776941264932) (lf 5167996941) (lf 5167996941)) (node (lf 62129789796400) (lf 8191327227616722354196) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 48930482233353) (lf 1117012563684425818) (lf 48930482233353) (lf 48930482233353)) (node (lf 855785096216887446) (lf 8855464092651374805076) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 48384216432660) (lf 1130534360165761072) (lf 48384216432660) (lf 48384216432660)) (node (lf 7449862207) (lf 909828290536620064) (lf 7449862207) (lf 7449862207))) (node (node (lf 123708011454609) (lf 1008922871206674456) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115557171377) (lf 1130500272620437512) (lf 106115557171377) (lf 106115557171377)) (node (lf 137453652033738) (lf 828744803935240200) (lf 137453652033738) (lf 137453652033738)) (node (lf 3309863) (lf 8191264192615101841456) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 999917876880851032) (lf 1138821)) (node (lf 15235063971) (lf 1035953265466703896) (lf 15235063971) (lf 15235063971)) (node (lf 13624729795) (lf 1130484879725854732) (lf 13624729795) (lf 13624729795)) (node (lf 1843297) (lf 7231871349203642138632) (lf 1843297) (lf 1843297))) (node (node (lf 81000833945388945089052676) (lf 131950724382744) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 837765199679471754) (lf 8855464075059188760628) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5973286983) (lf 1130525562327777302) (lf 5973286983) (lf 5973286983)) (node (lf 66528037642313) (lf 882806691430170636) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 945853788350218387) (lf 109960223178824) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 132504104607889) (lf 981894675970048072) (lf 132504104607889) (lf 132504104607889)) (node (lf 6375989319) (lf 138001058676774) (lf 6375989319) (lf 6375989319)) (node (lf 2023651) (lf 8781532967083465801750) (lf 2023651) (lf 2023651))) (node (node (lf 15944663597068) (lf 1117019160754192486) (lf 15944663597068) (lf 15944663597068)) (node (lf 34088820293674) (lf 1117019159478976598) (lf 34088820293674) (lf 34088820293674)) (node (lf 1777753) (lf 138001460822078) (lf 1777753) (lf 1777753)) (node (lf 3260681) (lf 7453340379872779288612) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1409359877) (lf 3244369) (lf 909835983359918150) (lf 1409359877)) (node (lf 125906229436579) (lf 8412580074508629049372) (lf 125906229436579) (lf 125906229436579)) (node (lf 97926681115943860034904068) (lf 1130514566540247052) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 7181492323) (lf 7453340364479616499720) (lf 7181492323) (lf 7181492323))) (node (node (lf 647215) (lf 1116978477548142603) (lf 647215) (lf 647215)) (node (lf 1062952877965000868) (lf 8412670162993851039802) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 119310502125765) (lf 138002265882650) (lf 119310502125765) (lf 119310502125765)) (node (lf 1941709) (lf 1071938082556821524) (lf 1941709) (lf 1941709))) (node (node (lf 99516339626117) (lf 1117004867103031372) (lf 99516339626117) (lf 99516339626117)) (node (lf 29140480991253) (lf 1080973869248757832) (lf 29140480991253) (lf 29140480991253)) (node (lf 7583932489) (lf 1130500274902138922) (lf 7583932489) (lf 7583932489)) (node (lf 8121147495) (lf 909817289648668698) (lf 8121147495) (lf 8121147495))) (node (node (lf 6375596059) (lf 98961818288152) (lf 6375596059) (lf 6375596059)) (node (lf 12953559197) (lf 9150612004428334268512) (lf 12953559197) (lf 12953559197)) (node (lf 66526426865689) (lf 1103512763877933126) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195157) (lf 7453376409769309945894) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11074183301) (lf 3244399) (lf 11074183301) (lf 11074183301)) (node (lf 10847144907794593103878) (lf 1035913683316555804) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8412670172896167502018) (lf 134702523645972) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1099008066820260036) (lf 999873891047030792) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 7600842271574581133446) (lf 1116991672963498036) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879702699) (lf 1035930175990972474) (lf 11879702699) (lf 11879702699)) (node (lf 99740291233317385855918090) (lf 1103489671583268896) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 132507192058031) (lf 882806691967041556) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10256777031044682629126) (lf 131950724382806) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12416606359) (lf 981901273039814740) (lf 12416606359) (lf 12416606359)) (node (lf 5839151123) (lf 1130511270421233712) (lf 5839151123) (lf 5839151123)) (node (lf 136905573990584) (lf 999910174259494938) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 53330676293661) (lf 109956934729752) (lf 53330676293661) (lf 53330676293661)) (node (lf 12819325103) (lf 1103464381204840456) (lf 12819325103) (lf 12819325103)) (node (lf 136354476007624) (lf 828739306377019400) (lf 136354476007624) (lf 136354476007624)) (node (lf 3178785) (lf 8781559999676346351658) (lf 3178785) (lf 3178785)))) (node (node (node (lf 9740205138888510980100) (lf 109960491499544) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416589961) (lf 9150503893848021368884) (lf 12416589961) (lf 12416589961)) (node (lf 98531217785703672605851654) (lf 1103473178237517846) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143297191) (lf 666609717644263436) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11879456905) (lf 1116994971498381370) (lf 11879456905) (lf 11879456905)) (node (lf 11216124835161333678096) (lf 981890278997311552) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 112713566560397) (lf 134702523777060) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507124990128) (lf 828750302432985110) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 50029725442067) (lf 1080987064931844192) (lf 50029725442067) (lf 50029725442067)) (node (lf 1107989974287171734) (lf 1117009263874359380) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 119311307415701) (lf 138001998348358) (lf 119311307415701) (lf 119311307415701)) (node (lf 7382745150) (lf 7453340377673756033056) (lf 7382745150) (lf 7382745150))) (node (node (lf 8265006124671624773776) (lf 1117009263874179096) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 869299194305118384) (lf 1130507969201946632) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6510338139) (lf 7969669054559328321544) (lf 6510338139) (lf 6510338139)) (node (lf 3244331) (lf 8781623053369664536624) (lf 3244331) (lf 3244331)))))))
set_option maxRecDepth 524288 in
private def p43819 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x143c07a82d10ec20bec8788805001a01ac0378783190a325c3fd90a3052a456e3548c9aa2b3023c0488caea2af32c40dd8c88a2ab32bc0dd8c84a2a721a43e351518ece1d94176809521b20afa88bc06b222d453e035804101d605ac8a6c07b21db03048768798a29716540af5149991a362c03585230181450637982fca27f0d846a050f590c21f62871c7670ec6031c07c90e29a0b34145f5849d1a1143663b18221053d435e86c8313a1ae345469e820700da1d9c3b28763062602c405d81b121ea33cc8908d77057e0ba41f1910187ca44ea189d0d71a2a34f4103806d220202541898763227e35dc17182a51aa60244169914122920f8c1f882570fe6219c88d87b501be143c0605149a2020a946a982d3012201b40e88dd521d2451e06091458f6a450e3c587f321e5450689f8d77224233cc0758c1b22820734394871d04fe0df28a0c2e30ec60c341f1513fa1ae345469e82070ece1d9417a82bf05d2331c047913f227a03c467991191b2144fe3b182e92202025414f802b0626143c87480df03a2375289ec2cd222b01b487ed0fd0181444e3f98256a1af440415482b31aa635dc04882cb21ae06c40e881cd039237546538cf321d201ac07880c10f6a1e2c3f990d921e634f2884d1090fdd440e0dd8156a1af44041598d77227a306c076806921ae33cc1548d5305960c4c3b1910307c607e417681a31a7a31d4879803f0fde1e0c3cc807b1b22059c1b18ca6a207440c86bd0d7227a306a86bd11505da34f488082b31aee0aa46a9820f0596444c86b513d84fa364289dc2fb2132095a89bc8690fdd44560ea910105661d9c3b183e3070e101a880d115019a440288acc472262448467980e5011a1d9c3b291371aa60b1488081d1039a37546538cc7032a44540b5913aa22b01ac87490f5222a0304169826d1a79440689882e30ec6440289dc27b1835440688083e2a27321ac3ea5137988e44c48908cf301ca43d4171808d0ec61d84150829f1a2a00dc0238cc7032a02743d287830fa644dc1f180db03a207342788dd5194e372408685e5031544de88091318ece1d943b182c3058e025c174913286271d9c3b287630186031c06483e3062644c41619135858e44ce10d829ea2631d8c06380c907c60c4c6bb83e50196030c3b38761014e03e407b84ed19e6101c60d8dc921ea0d8403480931a7a0b34875512f89e61d8485184ff1b8236bc205849722523754896c5270c3944ae4348824a253144c03781bf01821ec43da87830f1620ec414854b0bfa11f2893c18b018244963ea912390d61eca890c1c90ec60b8c88fc3f507c544763ef81e4a22b04340359114a1fb43f43dc511b8e521c74039807506f944663b181c907e60f8a88bc10d018244563d887b30f6a1e0c3c3878b0fbe1f543e581e5031617f40ac511380da095c3f787830f3203b487a911302d6001403d511380da05ac0ab825722231f34887c8610fe944360ab807b22171f1c884c8690f31441e3f087bf90d61efa882c7450ef5440e67983f31b2144061f88d90a1ff037430e507d813241f287ec25721f71e4c3fb50f98c761ab287bc7f701821e4c3dc50f58366331a05cc0bb017243ce1078256a1af435c65350f185f643be060880521db21a43d850eb8ec203d417d88050f061ec406085110a26439a874c7610a3e146c873cdc121463722872c57f0299438e20383e2a1c31d0c3bd50df8a56187286ec73d0ea5436e39e877aa1b30d846c850d786c6364286ac76305e21bac869c0db07c543463b290cf86361c0a866c69f0ea1432e39b844d0b011d5e39985d30ead0d060908229068143260ed8628a18f06040cd50c58e7a1df285fc739217d430e2ab8572a1831d2c3acc73307121d6285fc32b06a542f60e883e301ba186a3adc74b0eb542ee3998758a173078431450b7843a00e285ac1e107d542ce2ad85eaa163077c1f5475b8e660e4c3ad50af8e661d5a856c1f50c690c2e18f830b01bd42ae01980350c9542a621c801b103621a43c050a78e6a1602852c52b20e941ce28986f520e5418e20f9062a1470264292841f09e12d465a890a30d1a1a645ac50a396ba1a3c5ab4b5196aa2d4c3498b50a14342342508e4ca13f001c00082cd213b096484dc2fd21331fbc84bc86910090ebe3b183b7075d42563b183aea127031c0658614a1230ef43b7508f8196036c0fd508d896e127c728508b80ee122a844c07101fa0222843c009000a0004289849f0b1e11f40ac90859056420e43087cca1030ed41968350843f034406b8038843b087410f8730a0ff01dc292848aa0fb149c278507b869e051a83cc0fd038e07e283bc52f01bd3bde77b8eb30b1e3bb283ac1cb0c2941ce0048001094211f4834854c8ebb1d243ae50718a22153a837c0fd00e21314044506d869e0542101c115029107f610180c703f91d7e2ea875ea0d71ccc3af5069904a419e434883aa0cb0b9437450638132149427450619816179460946178e72092433346138c2e036c309423f84a608fc01c505f878a1dba82ec4d70bd1416e26b86b0a0b31c9c38c86bf0edd415e26b85eea0ab1d04829c5b30ea92dc68298b710b4a2e4a829c5ab0b6e2d92828c5630aca00e2827c7550e120d0a57ac5fd15db156c2f44aeb95d616ac2d78aec95d72bac2e08af4a09b2bec58185a915dd412e29f8547169d) (q (ReplayFast.packedGroup 6 0x1d9442f8dc704b21bc43f782bf0f060ba4402919105fa03c46734da780e21d848518dc70de219b45e391310ca603dc0288da7098202223c3c20f0f0d46e607880ed17cd298686b8a610d5246e4049878f05a22f428aacb090d962c2a5e8c20f16af01b43c3c2950ffa1e1c3f890f294c3470c8dc806d21ae147404986770f1e0b443b3876514c20afc13e8d5117e61bc4076915521dd29868988095238a46e486b851d012619dc3c7800d0eca1d8c3b087250e3a0ba414f9191040a472489e80f119521bf43418cef0de219b45da8a6117a2135c0568b56a39306d40dd8ca8a38b46e486b851d012619dc3c7800d0ec64714642809705d20a7c8c8820518f203c463b81b32279471635491c4a38f1ff48a482fca38b1d94392871d0dfa1a0c65186f10cda2f428e1c00d0cee46028e0c191031546fe0299088a37300348dc8d1ea37b00fc03d51b9a1ae00343c783c72372333c1f987650e4a1c7437e86831a721bc41f58b0aa373435c006878f0cee3204035851d01260b4407891b7836a43bc3788d38a3231ca438e911906f919de00691910ced217e69786791b6119de42f800d0cee46dc8dc8d2ea37721ac3d350efa1de0bf28dcc00d21ae1d848518d2b0cd634e28dbd0d710be19dc3b0866d236e428c6e351b7a1ae466e33c866d1b7945f63b08cad197e19e48518cba8cef217c00690d70cee32b43368cc48cef435c8be81cd10be00341e386770d52466c69a91a91a5646d633a877c8cef435c42f83c70cee1df442f90d722fa1aa48cdc7650ec2179436586fd177145f60e6915910be435c3c782d1001a1d8468b8caf00da19e46a390a3235203d46a58d4d0a3a06fc2f280c10f661ed43c3878b10661fcc12b87610cf2351c8518d4b0a3a006436984e090bf073486b878f05a200343b0917d214646a442f91911a2e35346578d4b0a46024c07a806d039a46a48cd51b381821ed43c587f304b946463b1809705d20a7c11a919090bf07348be90d70f1e003442f51b1812201b41078c5d052a1fc48d6c86b0ff9217e379885e934307d4203485fa3520b448d6851d0d521b6c42f878b0fe6268469a91af80da31724d0c7650dfa1d844d08bb918ba179465651ad812246a43b090a305a232fc6978dc300da317429181bf0fe61e2c3da91ab81ea03028d4c52b22e5469e6978c0b18ba03b484d51a58f6221a43d251a38ec61b1456f4a618ec61d845da8ae1030229828d0c76700a2014c0d6517da2fa44c28cfc03d0f2601fc12c879900321e0c412847ea33b14742908db0a2bb20bc3cbc0c10f2e1eea3c9c7ef0fee1e0c3c98799105a45728cdc25d1a9a1fcc0df91998f16465e3da80c0a32703d416887630ec245646578d4717e614843798bb515c206148c5c0c10f621ed43c1878b0f3220a48aed15d00fd45f600690d70f1e45f48c59192a32b219c414519386c60a0c1548d40a3230d8c141518f8fee214c416518ba30e1c74392868b0eca1bfc8c1518780da01bc695518381220b443b187610a2e1bcc5da8ae105fa20143c187b10fde030462e8185195945f607a878ea2f709646b5c205053d357e1b18d8a98bb083c12c478f801a435c68d806d05b645e4898809522fa03843c78073039a460c6588d3f041e317402880f319ae022424a91871ade45ec12c87f70f2620b48c58d6308fe1204205858b1abe41bc6b5518b9a3645ec3b087250e3a428c6b386830d5217945d95187839a0b6c8c3882d0f261fdc8bf5187a2f201b48b9852b0a4e358c6b38679081e11fa62ec36305111e3e8be80e1016244c486b800d1a360b6c0368c89230e460c69f820f23162fdc0758cd71962095c08687f50f1e1f340ab81671aae31741f9918d834607e28c5c00d2262461c8c18d570ece1d948c4c27d057d461e8be81c9230b03cc66b51818e521c741be517da262025486b9179001a346c16d806d0ec645f406c81b11962023c06087b50f161fcc6b9866d04b20814107829f1a7d45f6898800d1a36435c8c091831a7e461406e820f05b601b48be8cb122f20b6c03687f30f161ed406081bf22e635ba8c2c00d1a36435c89891831a7e083c04a918122f20b6c03687630ec21c9438e83e3070e446c871825701be1fcc658878b0f6a03040df8d6f0a56149c3458d631ace19e43548adf030a2eca8c1c76305d20aa41f18387050546060478cb0a2ff01b43b1825721e6081469f82e9053d45f612c917b8cda35ca8bcc7610a3a14846b390a31ac545de06f802f02c545d6354840f0bca13828b9c7610c3900360069130a28303043d88783100a45028b8d0a31b7145be0868caea2db01ec002815690bb03d428b885ca2d70bfc0605151813a0bec3d3914990d6201a006d15104de4544176809521b2435c00681b103a207340e48271191a355c8ac9148a2af455c060516990ce1f2a585cb0f0da62c2a8b3c595191945963e588670f6945265fd806b05a203b466d8cb52292458e0b5810d22af1edc8418156801b0bb4871809521b201d486b876307c6037c1f283710019217606086f305ff1ee417f880d8f262032006c50f0eca1d8c3b0800d016202ec8aa915705f620143c1885d22c214ac29386ff22c606ec64d86f30d522b940c28bb8a2c732fc65d86f30d521b6c3358cc4a2c3457c66081c318ed457e0dd81bf193d00360068d56a2bb002423f400da2b2) (ReplayFast.packedGroup 6 0x1a40b581b123ba1f3443087f50f8e21a43cc80eb01b60364922910d00f60b6c0038041248e492e12d92498cd21baa923cd5305423452922c16b036203ac921c2d3221949063758d76a47f01a40b581b1247e47743e388690f321f3443087f502d603ac0d880db01b201a4886807b059a0b4c16d8007008244cc12d82a50cd21bac6a9523f82d603ac0d8910d059a0b4c65882a5195d48f669a81d1070148ee034914ca4730b541658d5aa46f036c06c85190a3a36e46ea92358cfe1baa919c6a91b8548c60348043096a01f28edc76123b548be16e8d52a45b0f9c1804d0581b6033403480790ec2342c85184f11a12102420c85951a0a11f2915c49d08fd48a631285509ad70364066876321e6095c6b58cd2a21b01a48b688530fee095c00a80072219489e6b58d4ca2db01a43d087cf22d9489629190e8a447339c8518ce4902b218440a5221854a308290fc7610a36147c64d90a3192d48768b487d6a247006c06091230f09200e4298802a2671d8c67e8d3f012e44ca90dc115242d486617286eaa42b4854663521780e6073c0b152158736354a909c4f11acd48360de808f2419207e433881ea423086c161520f903220ba906c3d70312205c905c8530fb548268d280c0a40f1ecc0605125873603048928188a0cf03042a890670f61481617286faa40734fc1cd8d5aa403025c58251ffa34e078a8fec39b031147968c087a8a3bb04340ab51c387360a4a8aac0910525444e1e683e8a1b30b7c14f4b058ec62c1286ac06901d606d40f1815721a345a43f1509b90c2200284bc845189b20643d74bd19006214c3d647978f2e2112582c22105ce0a7a56dcc9f0eee329a534c5590b7e15ca4e7c7b90181243e191834491e313c46cc485d8eca479a3fdc6f31b410c1614f8d4284ab1fec84b82fa825b04b41828cb115b632dc16787290e3a098c656837900da0e1c12a82eb198e32c416788f1079a0f54487885c91e3331c65887650ec61bfc3798ae48f0f0c8c1d2425580da32bc8ac8786825b0c1412a812d1959095647890d90ece1d9415f826f196904b61828adb0ece09540968911870e0ffa478c7670eca1b6604b8095058504b6656806d060a32c456d8cb7059e1d9c3b087650ec62c1436c8ca912222b4c47988f115fe32d43fb87f3070a214c4338a69139e1e443ff8297195e0a7c01b820504360b1c07c81f9034602b462684ef157604b40918cbf09aa006a488cadb195a0c146588cb701ea0b3c1e6891095ff01b43b18afe922301b43b1891105f6202443387f315ff43cc12b8d6b195d1b665828adb195a01b41828cb1196e0b3c3b081b707ce03c44878aff05f643c4404850f0c0e219c66087f3235209748f286d9198d2c1656d8b09160a071c6544b098e521c741c04b05836232b4036830519622b6c65b82cf0ec21ca438e83e701e2243c57f90f10702181c0e78cc095b70c143b191ef0cee32c48688cad00da0b3456d83e321aa036c0e486690dce32a412e86ed01e2426a56dc3051962434465682cd00da44c404a867723de1d9c3b183e515b6446c87184070392037c2948cbf012603d45e882fb195e202414f8867040a444a56dccad059a01b48f787612386446406d81b103a232a48f28cc101e2428c65f80930a3643c2510c3f119690c161868305224232a48f787150e521c9438e87650ec60f8c0e68c7715b60df413c827f07162f8c662866102d6288451783110d3228b256dc76323de0f8c0e88cc1039a31dc0d880cd224232a4136827523ba43646558be321ae32bc8ac852305ae453a182cadb196e0f34186830506221ca438e8b0904ce0de45828cc496131b8c8aa8cc6960b1c9438a82790eca198418682730e3a2c141888305161e1a348fe8b0895b71d8c1888adb15c947f634186870a5a1b9a56dc7150e4a1d943b18cb504f20e2c662866115ce1a6456d51fb84da0de28fcc6ed0dc547de3a286030ef947d66cc851d1b4147ce1378380a3e3145406051ef85e247b61718676a3d732bc3548cbea0c341845f151e98eca14bc8f3c7030dcd4796392871d23c71a1c37551e185960b3468b50d185ea19dc17891dd04ce4344371516f80d635346a3916f0386452a8efc40f0035477613390d4a3b7147c28d878aa3871d8c8e151d98dc61bac376850f22d5475e17a8676a3ab0fcc07e81f8a393472463b81b318f1474e66981b3195d474614a91cf8182448c3fe51cd90d21fea8e5c7611a96428c6a3513d812e0ba43b1829f040a44f28e2c3e5060146f6107867904bd46de43387f2a34f1f8c8c0c8670f3929863b08c0b2146301a3c7c06d23791e2e69790a31a551e0e03580c122ca057a33bc00d21ae1d843c782d10cee29843c18d2f190203d4851806b1a5614848c091c51a2e02448d38ccf0392446406e8cad0376043406087b50f161f2c0af85950c3a34d28d3c0910a4201ac16891b68f0719dc00687290e3a0df40368a610cee435c3c782d1001a1d94392871d0f0609f437e86832396326c6058dc70de219b4514816b19ce446417491a71a95472e11487630ec2428c8cd82410de62b845518da786460d0a3c1ca610cee1e3c00690d70ece1d94392871d0dfa1a0c3c191cb1a151e0e39287150eca198414287671b4e1e0c8e5c2bf238b02643b1876105d20a7c01b84f101b6470e1c383e28f07081c03682d10ece))) (q (ReplayFast.packedGroup 6 0xe6c3b9877725020a5c3fe886b0f66030493592858a42072c8b85283a146370a940c7610ec62b4c28e85e701821ecc43587fd0532085e10b82150e2149de90091590362498c66e8cb71b42350c6cd81c724ee323c060810d0f6621ac3ea8833161e1aa42f284e10826063c20a87718ee20e743884b0f836249dc3b08d9921463654584c5950f051fee18292011a86456406d80cd00d21d84020820900360a5420486a911e11b3e18280db01b22c24373800d161e1b3c1f387fa8d9f2c2418280db01b21b9c0068b0f24021f1c8ac81b100d243ac182920122b206c403486cf21e143560b590d4961f0c1490080db01b22c24373800d0f8e1d9c0ea8403036201a494091590ec645ac5568b0f0daa48546d0528187ce368428b8305240245640d8806921dd2c263b28b090df949fe0b591dca33b46746e085191b9149d66cd81cf191d476e3d880c09ad7001c03f4b09860a036c06c82670dd51f1e91c82cf1a850c163e381c71ad6333c0758cad011e49d40d88069161234d48ed80c10f6221a441d80db01b20c1437386ed1a72489e31284bb0aa135ae93a80db01b20c1437586690f8e071c58480691ad63304675808f01d6489c06d80d90dd61d84392871d0d0e428c2888dc2a44f06c406087b510ce1fcc06c80cd0ec643dc62e92269ad749d406d80d9060a1bac33487c7038e06c406680690ec21d8c6b58ca901d6145493e829f006e081427890f7012632fa93ed159195e488e10790f69ad749d406d80d9060a1bac33487c7038e06c40348761011e49f46b580ef21ee146c28f92229ad703640668763040a083c6b5527d811e49d406d80d9060a1bac33481b1019a01a4392871d0ec603ac343846b24fa0814107829f2396146c8d9527d8a2a43da17fc0c107ce0bfa93dc4a30aa149e61cd8acea4ef1d8428d851f1b32428c6ca527581b6036418286e70f8e073493a82d9059a0c446ad527581b6036418286e70f8e073469182cf0622346a182c7c7039a0c14939d27305b60b7469152739a7a0b646d0430581de1f1c0e68b090362036406680690ec60c1469e8cc71b423754874808f01821ec443487990fd249cc6a9829f040a086c68a804121ee01fc11886911bb149ce663808f036201a4874926f81821ecc43587fd24b90c1607787c7039a2c243b083051a6a366c660926f1a9a0e6c939851d0a4245c68b88dc2a4e749bc6a6820f1982023c0d880db019a01a43b080c10f661ed443588670ffa20a414c86a91b86428c2788db90812106433c922ba45636aa937ccc1011e06c406d80d901a6033403487610ec60a7c01b8205043613c46878dc30082147487b80c10cd219e43d88db910d249a2182c0ef0f8e073493783050eee348a182d273039a1ddc18252738a4606c4938c069011e43f2937c7c7039a1ddc65b52698f3249a2936c6792455499e1ce92218ee249c28c8c7610ec6464466e521f8d522b4a8c8cce707361aa42f28ad28f8f2c243e381b101b20334034876318ee320464f808f24da487c8c88c85053e00dc9338ca705b649bc87b80ed01c64884644526f81b6034c33486790926325a933c7c718ee2c2464f80db01b2320490f926d011e06c403486eb0dce19a407790f7059a0c4464450f7a1ee09628c8c7c71612327c90f8c8124da31dc04781b101b6036403482d32322329c375866924ce09628c8c7c719020b4c5848c9f243e31dc04781b101b201a43b0876324de326c2f286a915a61dc43bb839d191e464463c80eb01821ecc435883309c249c620984150e2149be9368c77011e06c406d80cd00d21d8485184ed09e2325c2798035004a102420c86791926010c24e847f104a209c414886910d6219c40d87850f6a10e400d80c10ada042407580e3189631e461081a302912c260e781d1161149b606c80cd0ec60814107829f190949ae3b0851d0a42488a930c0db01b21bac37386690dda097484c83009ad70a7c66947c78f8e054c06c926124c635ac65b91911951498e0e581d119b935ae06c81530f8e498493187290e3a35ac1c05269891a125403f525b8cda367a6b5d25b0f8e054c06d80d9232235ac16682db19ae33cc887c3110dcd35ae034810d221e339c28d808f036235ac933c7f710a61ee4932c0ef0181443e0d880db01b203343b08763214613c467280370b2a0a7c0af8cd30f9a0b4c88790f2a4c7366c8c88ceaa4c3054c394871d24bf0f1c1c0525d841e470a92dc7c702a60364394871d199e46441c0507b80be41ea921c0692485496616c910ca4af46044045255821a023c91f8188a4a732dc086808f03aa054c0e9816b01d6036c06980cd00d21d8403e879910d21e0400d840909e2184c6cc8635081a103c6c98d95097e122a182c0d9019a1d8c102820f0609494624a80db01a6128c2578d951b26493e20b848aa49703ac922c069010548fe3b087d510d61f8491ec1e51867187c30947c782d603ac0a981b100d230cc656808f23ba1f1c3e6886910c21e643db923d018248fc67b9243808201ea91fc0eb00d201ec01e8c2d0566346c15491e0a47b1ca438e91db247930ce0b580eb036249346198cb1247e32ac1509243195d48fe0b580eb0362036c06c8069040e44348b682db10a6331c3fb924a986706c4926923f02d603ac03491dd0f8e21a43cc9245186600f403d524d82d603ac166910ca48b) (q (ReplayFast.packedGroup 6 0x45640d880691a86368466e82d7032a030461c87b3056621ac68187850ffa1fea61dc51311e20c149009159036201a491780c10f6621ac3ea87fd199630ec0e381cb15b631f4943818918a233e2943c305240248541cd928895b74564943818f021a2b6a943d21507364a1a63ec3052402456428981b100d223c491780c1199630ec0e581c70f6a219c41487b310d61ff4367818119f209b41498d05041231f2682c3052402456414982970412345468786a91a094a4e06091638f6221a43cc807e99f34a1c6a94ccb91e2036c0668761253213c492a8419197130ee182920122b2144c0d8806911e248bc06087b510ce1f2c61d8c79a526354a61dcc3b060a48048ac8513036201a4478922f01821ecc43587fd0faa0e6c6288188989713cc2764c3b860a48048ac8513036201a4478922f01821ecc43587fd0faa30ec6258c6d18b3334c0c98c58989730ec182920122b2144c0d8806911e248bc06087b310d61ff43ea8c4b18db0e6c0c78c51802a0a4a625c191060a48048ac8513036201a4478922f01821ec4434883b0f321b3c06380cd19a6128c0ca8c2f056601640578cf909e601042a581db00f930ee182920122b2144c0d8806911e248bc06087b310d61ff43678181253a30ec0038041052633e261dc3052402456428981b100d223c491780c10f6221a43cc8c6d0c62073c61d8c4b18f23144251816700f9312e0c99163189530ee6368631039e187c182920122b223c49178513036201a406087b310d61ff40c086cf253a332c0c887b110d220ec06380cd18764a7c8b18c27094602bc950c4f30a95458e182920122b2144c0d8806911e248bc8b180c098db1d843098c6ca53f32146708c7ca32301a40b58158999706546698ccb19c308241494c6d8d9e23c494e8191078e074c6708193032a464463a877718d9464636783050ece1c5439481151876051c139835098770c1490088f1245e144c8ac81b100c201649478c3a99c30c1490088f1245e0f1c28991590362036c066876119e6334c675928f2322338420c84f0a53b09b4182528f80d24a3a94dc59519354a661829201252f04b48f58cc6a52b1aa42705291860a480465781b100d24a42949ccd3195e06c403487771a9a4a460e7927f190948be16a922ea51f030492ac7b110d21e64034922b8086127403f514b82d64952478c51301b6036437386ed0dd619a4182920122b206c406680690ec223c48a58d5105aa128c060928b0f6a153443384f3105213b423f840f1b8d452e47880db01b21bac334830524020334034876109524a3c915914b090211fc2ca8409081e13c464d81c719cd452e8ac81b1105220ac43388610f6a1f3406082d519a632bc0e38c85021a452a915c069019a036c0d883052402456406c86eb0cd223c4254928b0dce1bb494881cb24563532948d28f00d2033406d81b1060a48048ac80d90dd619a447884a925161b9c3768cd324570b542a880c10c3e1eec907922aa51f01a406680db03620c14900915901b21bac33488f109524a2c37386ed0ec24a3c2a8861f245620a443387b501820b543098d4ca45701a43b0847f081e184c915528f80d2033406d81b1060a48048ac80d90dd619a447884a925161b9c946c6ed24514a2e3b0883f108a219c40c88290f7611fc0608409081e0b54909c4f11a954706312906691e30c144788cb706c232d2478c0db01b21bac33481b111e2367c0e481cd03a2128c6778ca32426374a478c6cf01b6036437386ed0dd619a4182920122b206c406680690ec212a44789253251633740e38c8f021a16542408825104e21a4435883b0faa15342a884f30c3e13b46bc8d9907fa17948e081fca5170c141b081c919b5494e9318d9b039233aa478c4a901b6036437386ed0dd619a4034876111e217ec0e8927524a611fc4128869107630cc2a852538012006492948f1860a23c46cd928586c2362a478c4a901b6036437386ed0dd619a40d8806911e207349429213821a484a478c0db019a1d843128551107e219c414847f0812103c478528583aa0c140e9928186c23232920d181107d484e034816b24811b3e18281b101b6036403486cf1962484c6ad81c9039a07440068cd7191235bc375923502d604343348d731ac612a428f92418b2a05648428480a4271b3c06d80d90eca484c8bc91e71aed484e18292010d9e34fc16a8cb1073645640d880db01b201a43b0876301821ecc43587fd2426358c8518d67246a35dc3548ad3042f0a643b985e7042d136616a839b002e00640c784d90531484e182920122b21b3c69f82d5036201a406087b510ce20a406d80cd0ec235cc254924108fe10242079212a483036c06c86690cd64902367c0db01b21d948f386cea4ef12a48c5c069231543a628e92848d9f0c14900800d0f8e1b3c8ac81b101b60334034876124ee4a046638cf3242a071c0e58ca71baa043487480c10f661ed443588670faa20a40c785e51b92428c2788dc1081210642ca847d093a36ba940c069060a1b3c00692010f8e49dc8ac81b125024a2c354928501821ed44338829250a036c06680690ec21ddc369922b0396339c85184f119ca102420c847f093a3382915c0db019a01a43b08dc3214613c46dc8409083248aa942c76124d6148c9425281a2b204b4940928b99a64a260e592878eee3532940c1b10ec2) (ReplayFast.packedGroup 6 0x480491a8d471a0a36541cd808289170c14900848b1876036406d817d229e435c16b913e891730ec18286cf02fa3514610920122b206c403480c118ca0d840e690d72466445c66d876121460c149009159036201a406087b310d620cc3d888690f323084646816b09164a546c1448b81b6034c03484090012122c24a807ca46705f46bf5117860a43a69008d4098cb1ecc43588330ffa1f548ac81b10ec231940c6818b002e33e41cd8d951b42428c94a8d9898cb06c406380cd0ec2064467c8c6d21d2365466e90a3032606546cc8c6518721aa402c84df09e602ba874c7610ec60e6c6658ad321461ddc9194c6d98da368267cccf91a85439e3bb8d5298770c140be8d45240245640d880db01b201a461d90e7108a073440c914f187f1eec0604c2182fa1b3c182920122b206c406d80d900d21d8461081c9039623c48a787fb1a8a03043d9886b0ffa30fc87490a3222e47f4913c7771b8547f61cd82178d52085a8adcc9f0bca326a88bcdd50bca3142874c2731afd30fe182920122b2036406d817d184207248a781b100d2072c6a280c10f6221a441d80cd0ec21b9c91a86ed1b7a36e425d85e50a9a312c6d84c2182fa0c140d880db01b21d8461f81d1039e30848a7911722b63414851923523ea0e6c8ba914b21d145d6653851d193534160e781d102fa0c1490091590362339464b8d0502d648fa8add2011a8e48d463e514fa29e0b5416b8d95246a36828a7d2011a86351c91a922ea22f308461f81cf03a205f4182920122b206c406d80d900d21d8406087b310d61f543fe8d05214648d488b914f03120054086829922b6329a8a7cc3f1842445c3d888690fbe07442fd81b10ec20e6c91e8cdca22f1ed443387cb060a48049488cd29a0b325c6a38d95021a47f2610cc3f039e060461080bf01063412874d0e919e534160be851719c314446284c7da39614746a9408382fa1b3c182920122b2036c06c8069246a36f46728c971a8e12ec0b58ccb0ffe219c0414c21987e073c0e88305240231f46108c93a45e49d2610cc3f03a2073c63e818102fa1b3c182920122b206c4034876101821ecc3da886b10ce1ff43e58c791996428c6108cf31926339a610c181039e1b3c182920122b206c4034819524fe3084159929e999733940ca8c3d056633846844c79860a48048ac81b100d203043da88670f9631e46a14c7d82fa1b3c182920122b206c406d80d9246a339464b8d471b2a065416a8c3d0566453c6844c3f82fa0c149009159036201a43fd8d4518fa074c87390d705ae03043da88670f9630fc64f927f19d530fe61f8305240205f43fd8c7d03a6439c86b82d71a8a45640d887610bca34148518ce71996326a682c17d060a48048ac81b119ca325c665c16b222d30fe182920122b205f46a281b100d21fec63e81d321ce435c16b80c10f6621ac3fe8761030230fc6658db8987f0604182920122b21b3c0be8d45036201a43fd8c7d03a6439c86b82d701821ed443387cb10521ecc43587fd0ec217948ba90a319ce326c0ca8c3f056634128bac17f0362339464b86052321439e18281d306c205f406d80d9246a35fa041c79d010531f6182817d18fa351606d80d90ec235149128db9246e4a0a6a2d2350a2a36e263ec305240205f43fd81cd11e20b541cd9159036201a43b080c10f621ecc434886b10761ff461d8c7d1b723754665d0a31b86324e354829698fb23c42f2877718a31d848734c3b82fa0c1406d80d90dce48d43768db919ca489c6de48f18ec236546cd90a30bca36623fdd1cb0bca35320bec305240245640d8806911e2144c0be8cc7195e332c16b80c082fb30ec478830524021d843b18c7d02fa1fec5698c5103a2350c6d092870d523662628c76118fa05f43b187fb15a645d4478846b0e4a1c740e990d70da61a0456847fb98fa05f48ba8c3b03621fec62881d124c6452c6474c5198fa45d428988f1060a48048ac81b100d2074c86b8c5101820b5c6a2810d1909314663e8c928ff731f48ba851311e205fc3fd81d11a8a314263ed175187623c418292010ec207540e492531a8636849438c8f0b2a366435485e5171105f60be91751876144c4788305240245640d8806924aa4a0406092890ec2074c63e90d6a50345d461d8305240245640d887b310d61f540c5810d2502323a92ac17d22ea30ec28988f1060a48048ac81b100d2061c92a80c11a8a4a260e892759a860b5c6d04d45860a48040d880db019a01a43b081d321ae0b5c6698c851a9a16542f291911a961f34278886108121064415847d093a351292acc3b03621d843d888690fbe324c2fd81d124c648f693a816b2479324e3da88670f9645d418281b100d2074c1b08cdb24fe45d406d80cd0ec2327c2f28c9b09e2495420c8c92a2eb30ec28988f1060a48048ac81b100d2054c0e692751a86368416b80c10f6621ac419928722ea3662943c3052402456428981b100d230ec4788da11a860b5c06080db019a1d84587c4f124aa10646c9417d987623c4182920122b21d840c0817d250e07540e381c924a6323c6a18da10b2a0b5c5c486a9161d4a1e3fd81d111e21fec86b81cd060a48043b08c5118fb0b5c6428d4d0b2a1b5c5c44c518ff6073418283610a2648048ac81b100d203043da88670f96336c64691910b2a362a3fdcc3b0a2623c436783052402)))) (q (q (ReplayFast.packedGroup 6 0x1b9c376831f1a9a1f3405d81bd22be06cc6cd8ceb07c644841b883e51ade34d488bc301213243ca3e6c6eb0cd230846e1851101de023c03490e31b361f346af8db9246a34d416992229abf1444034840f1abd438e37586690a2203bc047806905aa03043d987b510d6219c3ea87fd10521fcc26c8da51b7248d462e8d349b4b01a46afc4a308fd0c7e37380830eca1d8c04b829f0056037c18b8702830730846e180d10a5a36e420784a31b4a366c0c18d4d063e343e6af915e993f43cc3f7879318db21a4334880518da1b8a18fc76301060f8c2518c211b86103c28880ef063e023c03487cd08fe19a437186ed193e0b2c6b78ce187e2362a64fc51101821ec43d9886910d620ec3fe8c9e8f9b370c28880ef011e01a4414882b10ce21843da87cd01820b2c1698d6f1a6a44841b88ceb24fe456a0c1c0830ec60f8c077808f00d22c1414f8d35040a086c687804100fe1e6443487810036060c6704da5984214b46dc84a3081e034428880ef063e023c03481bd18ca353416a80c10f621ecc3da886910d6219c41d87fd105211fc33486e30dda327e2a68c9789ae0a5a632c0690ec62c1414f8d3504360b641828d0e987703b428f867124ed308661d82f10592037406785e50ec230844788d9909da13c4279840918c9308661d82ef0592037406785e5037e023c3b08c21192e428c27684f109e6102420c8c9f0cd21b8437681bf011e01a4077851518ca03046d287b1095e21a46b5c83b0a99351624e918a993f06fc047806901de145463292231a55325e0348d2f01de31f628a9146984330ec17580d50bca06fc6104c3b81061d843b28c971876026463e4c3b992e1b9c18f8c3b0bca020c3b18d9907c6327c890830b0c62339c682c62511cd327e3b2870286170c2c1f8911a992f0c7c61d8c9f0bca06fc04787630a1e14b42948db11b32325c8ad80ef021a16542ff8783158a0b2c31891211acd327e2f281bf011e020c3b087650ec6327c3738d050132323c2788d43005a0f8c18587029a0b020c3b18d991a960f8c0778515012e2c146978315227a359a64fc08f01061d8c068850f0a5236646a583e301de2c14697913d061a359a61dc0830ec21d9461d80990a5231f627684f1005a341261dcc3b05aa17940df831f193d30ee2f281bf011e1d8461d8c7d013214a401684f09a0b037c20c8d050a19327e047806901de145406087b10f6a21a4433883b10521fcc64f86e70dd61bb43348cf91b6248d462e8d2e99f314540778069094615442fe8480993f023c2f280ef037e01a428a80c10f6621ac3fe87b110d21e642968db10946327c1494ccb820a058a64fc0691ad531f62f281bf011e30ec6478c219842472a61dc7631a96145404b8b05053e1b3c1028c7c863f06140c08187063e30ec64f82f11996366a64fcc9f01061d8c6658d9b07c60f9486a8ceb2232362a636c6ed060130ee636808f0ec233e404c852909da13c427984091a8a0b241788c3b11e135163b28cf901321d8429484ed09e21064286802d0106037c682c0fb10b933e663685e5063e061c0c080830ec6456c6cc82f107c60f9486a8ce72232360a636c5e50ec21d8c1cd8c6d0056009c01680d501ae0a7c909431f830e061418f8ccb1abe366a670c08f0a2233846a682d3228d3386288808f227a0c346b74ccb811e1d8c1cd8d4d012e2c141758c8f053e34d46e1820504360b64687804100d203bc28890f7018219a43d986eb10d614b43c291df1b710c7e3b1807318da332c47882f101060f8c1b185e50ec21d9464b80990a5213b427880df0dce106418f90e30a19332e2f2807318da1d8464b80990a5213b427884f30812332c1648c6499971d942f28c9701321d8429484ed09e21064286807301061b9c06f80fb0e05325e6cc83631b0531b62f28185011e1d8c1cd8c6d0ff6025c58282eb053e081463e8c8f8ec6025c175829f006e1d8429484f098fb01a46d88d2f0a5a03bc28a82d90dd631e633490f698db0e6c0c28c218a3e179404780830ec21d9461086cf80d21d8c6a58097160a0bac07786ce9843026429484ed09e213cc01b8409083214346108c65811e30ee07784a3225130863b182c9059e037c14f80fb1a7d1b3e14f84a31a5e086c16c8d0b060b03040209162810703bc041417d9baa16546534083860a036c06c876102fa020c65d90a3246a4a62041c17d060a48048ac81b101b603640348c210106071c0e481cb229e351406087b310d61f543fe88330d9e48d43b086cf214633e42458c7d021a063c1cd839d1b36366491092948917329c2458da08d9f325c6a38d95091704341cd818e810730840be8305240245640d880db01b201a43b08763091607440e7914f01061b3c68290a3187631943ea886b0f6603048ba91f507362b4c8a586d519e531960c5818d021a0e6c6474c3b81b2036c182817d18751b3e041848b03a230840be87610ec631943678c6d214647d41cd8ad30daa3382636c5171b811b3e632808301b2036c182817d091607448a781cf18421b3c9009159036201a43b080c10f621ecc434886b0f321f543fe883318da31e48518c7d021a063c1cd8cdd1b3249440b59295001201f263ecc8f1936136494a4c799b2a0e6c6654c658106036406d830502fa122c61dc1d1229e480463e8c788107036406d830502fa122c0e8914f039e) (q (ReplayFast.packedGroup 6 0x1fc084833d094e127462b8d3321ca349a26ac09700d2020c3b087630cf2187406e829f040a43da0bfc097011e01a4060818301061d8c16f82a1054a0a7c102817f235236c43d9886b0f0a1ec443487a5011e01a46848c3d008213520bfc08f00d203043d9886b0f0a1ec443487a5185201046858d2f185a103c0bf4d0b80d248aa614c7b310d61e143d888690f4a023c0348d0b1852103c01e817f82fe0272931c2dd011e06f403480c10f6a219c41480830ec2352c68b925324ab437c6a352538cf2357a582c1830ff6020c5829251a3524672582cd53012e2c141e39273037a023c04180690ec203043d888690f32491c86f8dc0a48f128c034807f007a010462382a91a2948fe3da88670fe6354c04b8b051a7a0f1c9398069248e48f61038256a46f144c2888db0a4670b3c16c8d1aa2f71d9417591e69a8b01a43b18d2b1a8e025c175917a8ff71d8404187fa9a1f1d843fdc52f0c391f36086878283071d840c187cd0ff6428c6dc8d4501de462c6cd8d0f23fb37548fe82d70a42023c034820f245719e487b518b81de023c0de839b231548863b287630de61bfc3698ae4a3171d8485192211baa36e429082d700d203043d888690f6a219c41487b310d61ff441d918b1b4a19ac6e9518b85ae02643b08409003213bc14c84f30d8a15326a2c1830f9a37543b087fb214636e42908099011e35345828d3505b619e40778d451b3606f491087612146462c6dc52218ec2428c2518db88ff703bc3fd51998cf22b7a3fdc7cd1b861fec8cc8d9aa3fb4a1469a519983061f3433b8ce181061d8c1718ce107c53516047808300d21d8c04b8b0505d234d414f83e305b608141f282570fee1fbc42988690f72201406082fb036635bc8908cea8ff7060c3e68dd50a3a023c03481bd05ba03043d9886b0ffa1fec90091fd1a991fee0c187cd1baa147404781bd00d20b7406087b310d61ff469a87fb1a9a1aa41cd820f05311fee3e681831baa147404781bd00d20b7406087fb1ade297e52f86f11ba5297e16e90ee8ff7025c3d9886b0f0a1ec443487a50f9a023c034876305be0a9414f8c41040a00f426ad163013a13540bfc17f00351f3607787fb03061f348cc8d451b420b5c91281bf011e01a406087b10f6a21a4433883b105248840068a5f11e148860c19225011e06fc3fd87cd233235146d082d700d203043da886710521ec4434883b05c24882339c6750ce61c42911d2a109dd47b637a8dd8a33303bc0c187cd2332488c04c876101ba13c420c8409059248940df808f00d203043da8867105247b40c18da100d223c4691926d1b25488e04c876101ba13c420c84090592428c91281bf011e01a493287770f6a219c414922500d237046d7849d0c0a11f28ccc0ef0ff6060c8cc87610f9a428c911922b244a023c0df8da105ae01a406087b510ce1fcc8de86771a4548ae33b8d94a447060c912808f037e1fec8cc8da105ae01a406087b510ce20a43d8886910761f34910c7612146020c3b18a5f242736541f183f11afd47be041876322b7348c8ad83e2a333060c3e687fb1a8b06fc04787771a89439e07d850c9a8b03bc16a922500d203043d887b510d2219c41d88290ec2428c6e0922514bf01a42518a5e959319c46ec4a5f81321d8430285ff08fa152c20484f309dd1fee0c19225037e023c041876321ce368452f92010ff6350c17683e3001a03bc1b883e522423214669810d0b2a43543c181810dae2b2252fc18321ce36843e68099244a06fc04787612332297c06e82c905d20b7c27888f11a46356c20c867901da35146c94a5fa332060c8738da10f9a020c3b180ef14be49cc16882db07c6346c8adc3f11a3d297e3b080990ec60a7c01b84ef09e61c7485187250d1648940df808f00d203043d888690f4a20ec8b1915b015a17fc2a786c50d96468c0c08a5e9b43435c6d05199a1ce1d843e690a3030648940df808f00d2354c68b8d4305b603bc8cc87cb22de32141b18d40a1cf439c06e82c901de060c3b087cd214602642788419244a06fc047806901821ec443487990eee44ba8efc679236544be0348dc1245636ba873c18301de44bc90090e6a2eb19ac6a8512f83060f1c93987cd244a06fc047806901821ec443487a50eee44ba8b1c03d0141456e6168c3d0946452e33c918aa25f026404780830ec21d8c6a9829f006e086c2778d1509e644bc02080a1188d36ae3358dc68f9b060c2f287cd1b5647bc6cc47cd8bca03bc0c18dc9244a06fc04780690f9a452c6a582d701821ed443387cb0fe6458c6108d99001a0dc4890915b24fe339a8b1c2d72237446c697514b80d21d8c04b8b05053e34bc0158037040a086c16d8d0b018201043d890f710d219a4934885e8f9b179407781831b9248940df808f00d214c423587cd1a960b5c06087b510ce1fcc6d588f1223634bc894c3611b05446e03490f29b571794610c7771b911f3606881830bca372491281bf011e01a43b18b05053e34bc10282db21f9060e3b08c2103060264851852909da13c46dc84f3081210646d58043093a1f32834d1810ffd1f36047806901de144c3e682c905e2366c0de92928f9b144c07786e70dd61bb4334854d20d2369218fc6711ba5060e6108dc3011e01a4077851103060b2417782f105d634d46cd8d4d037a451a0c1cc2101de020c03487630306) (ReplayFast.packedGroup 6 0x136c06084f705a630e41528d4282fb128c289846b011e020c03481bd0d9e49cc29880c10f621ecc434886b10761f545a5817d189a035c068876102c620bc01a861f2445313606b817f010631620bec08f037a01a406087b310d61f5406e80d102fe1d8c56d817d18ca0a7c2ca82051a1632025a5c7b510ce20a43d9886b0faa1ec4434883b0f3206f406580d10946144c0bf808f010601a43b0847d09021024004801709de01f40c7818b09e60e6c0c8854b247e187c0ed867903f6333a367c1bd01ba035c0688513011e020c03487630d9e2d2c06082d505b234d468b8595053e3204019816296972d2c29480dd0946144c04187b10f661ed4434886b10ce20ec3ea8829185e369433486e30dda154430f882f81961ca438e820107fa0de2367c529037a128c289808f00d2328c06082d505b21b3c68b840f054a11f4616882f09ee31348b14ca380d21ecc3da886b10ce1f544148c2f08f92d2e29481bd0a2605fc04780690ec21d943188ca301820b5416c86cf1a6a345c66782a50c4a142461684f71695328e29480d70946144c0bf808300d21ecc3da886b10ce1f544148c2f08fa369462c8ca30ce234d42ca8c809947374c2ca8ca2992f035c62cc163037a0374068808f0ec600cc0828115053e063c0c5839b18b130be0de817f011e005c207818f07361b3a0bfc0ef02fd309e060916502b12b963b2818385e2479a0bfc1830ec2020c0bf861c95c306cc8e4837119b913563b08187813213c20bfc4d5030614ac297817f1b2a19dc04180dd0ec613540c1852b242605fe26a81830a5e3684293850f0bf6023c03487650ec605fc16b81870dfe2b840068d991ab61aa43798ae5030a03043da8867105246d46af4ae1830614bc3b281870dfe13546d0817f05ae149c295850f011e01a4392871d0ec61a2c57086a90ce603040c28abb0d962b92570c0691ace217c8c146738f6a219c41487b110d220ec25187611abe19e468d86130de6325a0c3c4d50306149c5708187225236620c3c18709aa060c2978da102fe14ac3b287630d5219cc56f86cb0df62b92339c7250e3a1a020c3cae10306149c06e84d501061d8c0c081870ce636641f1912106e20f9467390d5193519ce287808f09aa060c2978da102fe0b5c034818501821ed44338829073a179c3398d5e95c313540c1817f0a4e0374041876315c2309c6cc83e307e2360a613c1830a5e1c7429587250d1613546d080dd01061d8c3548adf0cf2456a570c4d5030614bc6d0817f05ae143c06e808f00d2061406087b510ce1fcc8de91ee82ff060c29784d502fe2b84900800d1a852b860c1852f0eca05fc37f84a309aa3684293852b0a1e1c9438e868b0f4e08bc0c28abb0cf2488468d4abb8ec6468c570422f9572023c034822f2282359a55cc2d105b6346a3d3c06900f234fc68b8679232505fe26a817f240244fc6a1417f89aa060c2978da10a4e14ac28780dd011e020c03487250e3a1a2c3d38abb157205fc1528d431a2e448416d925323a645720bfc4d5187205fc89081b3184d2ae63b2809b09ee142455c4abb8ec6217c6cc91a307c60c545704ab98ec62aec3698ab88f4f13540c1850f01ba023c0418763030a060492887a702fe0a946a183e307e235020bfc4d5030614bc6d085270a1e30bc0bf8c2ca4a313540c1852f1b42149c2878d4b1a5e05fe16d817e8f4f00f427b809f0f4e21ac41e8b0489ab03bc26a5235a35233928f4c07505c2037a693c7250e3a349a10bc7fd042d13563b08183010644b426a51e3895e152a873c0990ec213c420c802d09da1d9417090e701bd13560c180830ec21354287861c98af0bbc91a4aab87ce2aaa619c7250e3a0b9437591a90d0d135626a82d5037a060c047808300d21d8406087b310d61ff461991e3042e315a8f1cc330306020c3b08dab0c3945d63b080830c32187c17791e91b7b0b8491a86e70dda154425d8dbca1ff01a463c47cd837a023c3e64dab8a5614bc6e04c3389aa0b5404781bd00d203043d9886b0ffa30cc10b84a3011e06f403480c10f6a219c41487b110d21e646998dab1b4934ce034800900fd325e30f8550842f0e6c16a808f042d30ce0c187651a6630cc64b8dc90a5e439617791e69867135416a808f037a01a406087b510ce1fcc6198d2f18ba19c46e34d3389aa0b5404781bd00d203043d888691076060c04187611a660b8464b8dc90a5e1b9c30c86ed0c3e49ea64bc4d505aa023c0de806901821ecc43587fd0f6221a441d839b0306325c5824d3388d6060c392871d186637242978d2785ca478a619c4d505aa023c0de806901821ecc43587fd0f6221a441d839b0306020c3b08b0509ae0a6430e820f0a5e34f2582c761094630cc2a544d583062c1426a4a3d87ce28f2582c761010644b226ac18301061fec9288b0505ba06f40c1808f010601a43b080c10f6a219c41484d52402352c61492549a13020c8b94c29a40245d46af44d5960a060c93184d51851315e86f8db09853060c0de808f1852020c3b090df1a5530a616e80690182020c3b090ff012e1d8c14f82050f6a219c3f982dd00d2095a26ac2dd011e06f403480c10f6a219c3f9846b045e34bc42f825c845f023c03480c101061d8420784d521fe025c3d9886b0f0a1ec443487e90f32023c0348763053e008c0198205043633dc020801b045e))) (q (ReplayFast.packedGroup 6 0x20c1f183c7188a30de6d0831b0dcd097e0be8083224230dc12f81b3246a30b212fcc3702fa097c86b876305c6020c1f183f11a3e1d8c171808307c60fc462291a91afd311662691210c6231146704c4d81060b8c3b183e307e2448466d4c45811e01a416d817f0ec218945d586d3236530de0be808305c61d8c1f183f1224230dc0d98cda986f097c0be90d70ec60b8c04183e307e2347c047806905b6477a12fc17d224214bc616852d0ec60b8c04183e307e2097c6bf4c2d837e06cc675425f82fa1d8c171808307c60fc468f852f02fa1d8c171808307c60fc412f8d8a95b70b4c879425f82fa14a43b182e301060f8c1f8808f04be0b4c5828d83081e2b6c6af4b058cd20c543714adb8ec60b8c04183e307e205fc047882710d620cc26d84f71a820a9461b425f894601a406087b10f6a21a4433883b10521fcc56d8da50032097a56dd12105c619a433886e3251a33ba209c18f0d561dd4088c11302221c420bec17d0826143c68444138826348c0be80830ec218740bf808f0a5614bc2938d951b42366433c840f1abe3164568c8270d9f21ac419441382fa020c209850f0a26145c2888c3318a1104e0be80830ec2104c30e44e1812e0b7c06f44df813213b220ac39b11c9104e0de817d02fe023c034852b0a5e149c93980c10f621ecc434886b107620cc2098d2b1a5e34f42078c2d1609104e04781bd00d203043d9886b10661ff43d888690f4a149c295817f0826128c6d58db109c2137c26d86a900121b3a209c08f037a01a406087b310d620cc3fe87b110d21e6438e852f0e4a14ac345852701ae05fc2098db109c234cc26d4413811e06f403480c10f6621ac3ea817f01061d843b184130736063c5688105021a19e40b18ca68827023c0de80690182452c91f417d82fe023c034876102fa104c24584151b36348c6ca81bf00ee428c6cc8adb24e6368406087b10f6621a443587991066316420480191a6612546264adb81060b9437386eb22b619a46cf8d4309760b4c564448b8ec214542889170882b104c0be841524e62b6c24591289883040406f448b8ec2428c04781bd00d203043d9886b106605fc6228c79188244fc0de808f02fe1ecc43587d50736063c08280770106058c2454c79892a01dc04781bd00d2102400c8c4d98f21232622c76121461ecc43588330faa06f40bf808f189a34e41cd818d032244fc0418b4b188a364269cc761214631063d9886b106605fc0478c41247d31160808c3c882b06f40bf808f010601a43b087631a4e0b9437386eb00ee428c376866922b610546228d351a72345c25d82d5073603043d88869158620ec8c1c6030aa131160de817f011e020c03487610ec60b6406087b310d620cc56484bb1b8e354426d84f707363114472916581f6037a564c06901821ec4434879900fe001c87b4415837a023c0348017082a34d469c84bb1a2e2b2416a80c0a2b7025c18bc31701bd2b260bf808f01061ec43d9886910d620ec3ea85512452062c30f8ccf03221dc608081fa882b00640de808f00d20b6487b441382fa05fc04780690ec2143c5648d9b1b2a06fc851852d1b3249cc6d080c10f621ecc434886b0f4a1f544198c590012005c2098415031e456c3b88d42a2b70a9461c84f70141316694a84db1a8613dc1528c389593143c0be817f011e01a43b081bd159249cc06087b310d620cc56d90a3188e3164620913fa52a489a620c7771b86353426d82a509ee310262cc17d00d205fc564850f011e06f493980c115b644a462c84950f6a219c3f980d708120064247866904b1311e3d9886b0ffa1f540de808f18a248fc26c8c46a25334d4632c7771a7931663b090a30f6621ac4198c4d188e1ddc0de850f01ba03440bf808f18b1311e3d9886b10661f540de850f019603440bf808f18a248fc26d839b09e613d427b818d1b5e311c0c8805d015d31666328dc3252a3532626c7b110d21e646994c3d87fa07e256dcdb90eee3702564c1bd0a1e023c294852d1b6234ac16c80c10f621ecc434886b0f4a1f543fe883309c2136c00484d90d9f351c15280a11879138616c808f09ee30f4152925d1a8d05f60bf808f00d21d84392871d08d6144c251817d1a4e49cc34584e11b36348c6d081bf0cf203045d987b10f6a1b144348867107620a42a886030d9d1386235817d1a4e49cc289817f011e020c0348761037a03043d9886b0faa13840808ac9013213c4016803501be0b7c0b18ada95931ed443388290f6621ac419846b0a2605fc0478c4d1b4a2b2442f867909b630b694a84f71a2e0a946164ac98f6a219c4148513189a36945648d3c989b103c417cc211b8513860348513094611ac69387b510ce20a436787b310d620cc3ea87b110d220ec3cc81bd0e3a1c9434587611696138404c84ed09e213cc204854d0d963692270c6310946144c235817f011e20bc6d2885f0cf2138469a8ccf0d8648a25a5c63102fe1d843b18dd519e648fc3129278905f05fc04780690ec2002400b840f08f201f40c58ce703b62ea2367c46b08fa1204204840f09aa217c6e4417d8946144c235817f011e01a43b087250e3a05f46cd8d23037e1b3c6d092730d1619e40608bb30f621ed4362886910ce20ec41485510c061202367c51302fe023c03485291b32103c3678d5f0ce2367a367c827105221ac43388330f6a) (q (ReplayFast.packedGroup 6 0x81c685430581ba128c0be808300d21d8c2978305017606fc6268d351ade0f8c1f2830b193e3532185c0dd01a21d8c14f820522750c16297817d011e0c141858d351ade0b34276430b82fa0c2c146879d23c20b4c68d479d8616020c06e8763060a0f8c1f28529094605f4047806901821ed443388290fe61e7488d8825811e01a406087b510ce20a46af866923b11e760348d67081e11f46ab859506c63222185c76301ba020c18283e307ca14a406884a302fa023c034830b053e00cc10d84ed161e0b346978cf7008201fc3cc879d10d2219c41288091abe0c0c33491f8961f037406b817d010601a46b39133081e010403f879910d2209423e859502c63222276c0dd0ec6020c1f183e500d203043da88670fe643c418fc0d122fe346a185c0691a7e345c16680c1159231b43d843058a5e128c04783051a6a366c16c831f15910c1629480dd01a2128c0be808f00d21d8c276830b053e086c5708d231ab6340c166830495c305f404780690eca48cc558c0c104be1aae33487030dc513b629480dd094605f40478069247203043d8825f10d219a441d86e30dda154462290ef1ab50c2e06e817d011e01a469f8d431a2e0b3c0608ac90f6219a443486e3100a1bb417e417d810605f4185850f0a26145c2888c5118ae439c6d8411187360442185c17d01061d84355830b037a2b8489084418c3a3132185c30b02fa020c170876306e20f8c1b09121078e1aac9008c29186d0c2e355817d05c2023c04180690616453c06087b110d220ec22084ed1562366c8d48d94956348040bf80830ec224d630e87758ec21d8c6dc8d4d1baa428c1cd921f1b8513b662b91751b71110604780690d5605f4170830b229e03043d9886b10661ec4434883b240205fc3b08763088213b46a18da11b2a428c6238d9888831aac0be82e1240201d40bf80830ec21d8c62b8dbd1b2a351c312839b19ca2394620430b8d5605f4900817f011e020c034830b0882324c06087b310d620cc3ba8d431b4231648738d988eeb1ecc435883302fa480404187610c3a05fc0478dd51a9a462c62c8dc28883128c235817d05c248046848d9b02fe01e43b087631a9a438c1cd84411b850c2e355817d240205fc04780690ec20c2c64980c10f6621ac41984ed1a86368462c8d9901322c3a276c6ab02fa0b84900807502fe020c3b0876309da040406f88e50eee4852276c5fb0eee2d2a185c4a30d5605f4170920100ea05fc047808300d21d843b286e70dda13b41858cdd0202037c04a8099187214246cc84f189ee24d2185c5fb06164702276c17d05c21aac37586690dce1bb4900807502fe023c04180690ec21d8c276810101be0264472825f07a60302276c5fb094611ac0bf808f00d201e43b087630c621dd46168cd301820e6c12f844191ca2ac427684f10882132a3bac7610c4a48a44b4928a8d5705f490086ab078e44841b08ae106e21dd45d590d71853023c0348d4105ae03043da88670f9632348ee816b19b52eae2968d7e960b43440f447758d5605f404182e10ec60dc41f183e5078e44845708361240205fc04780690ec22c1486b87751756149c61482d701821ec43d9886910d61f7c41986130c3e31646738c9b02d607a262cc40f252930be23e8017081e057c64d4c2982fa0d848744baba3fa35323bac4a302fe023c03485fb0eea0b5c06087b510ce20a48b38761185d2c16355817d06c214bc6c586ab02fa0dc429791210c620f1c570920102fe023c03487610eea2c140608b8305222eac3018b8897071d843b18acf0c062b0a582c5290d5605f41b883c722422b8403487b510ce1f2c5828ce7193605ac086859502b12c163da886710521aac0be808305c21d8c1f18b051abd1dd6318876119a63214312859517051aae3ba86ab037a31342958d948d571dd40be92010d56324c0bf808f00d21d843b180c10f6621ac4198c291a8636546d090a30a5636646cd8c478d5231649338ad2985305f490086ab1926023c03480c10eea05fc3b087650ec6311c3bb8c2907362b4c36286fb15a930a66a6852b1a8d1dd60be8775037a31d23bac17d24021aac649817f011e01a406087750f6621ac4198c291b3636842938d99081e3162614c17d24021aac649808f00d203043d9886b0faa1ec443487990eea128c0bf8c29073631e60c7800500fd30a69008d4d0a4e1ed44338829240248fc6148d4a8eeb1aac0be877518eb09cc6bc4c2f97121b4c2404775811e01a406087b310d61f5423585fb0a62128c068817f0ec21d8c3ba839b251e2ac40c6818f0eee36bc0c881050212106463a84ef00c211340a447758eee48fa355c17d240205fc04780690ec21d8c29785290a5a31346178d951a8e36e46d8839b05aa044656980c10d561dd43d9886b0faa04440c74c4d837a06fc6cd4c2f811e01a462680c1185e31e416a8d7898f305f49008c2f1a810c2e0ea86250c620c2a626cc2f094614a4297817d05c21ec412f88690cd220ec37186ed0aa2362c29484a31af231163018ca2985f09cc0be4c2d99ba0b54669430b8ec21d8c5678bab05220f4c6a1425f8f6a219c41487b310d61f546af8da5185e36620bec08302fa143c2899173091505f612f876302fa0b8c04183e3224205fc3b091730c6230b46678d350c4a2eac4b4830b0dce2eb436290d6985b4484616876305c6) (ReplayFast.packedGroup 6 0x345c6a880930a220b6425d91a906162b2218fc0ef022214a4297852d063e0e74189830b05b2143c1728304873b044465d431f822232b2189c111197d0c16088812d09ae0c12185c1c519810c1604984a300d2097c06086690f621b8c43486ed1ad5097e034809322ba357a088c0ef022108be6918da10ec21c9438e868b1b2a19e45d9418380d2445a0bfd1791aed05f6287917a8223044428985170a22122c3fd8c50822305f4088867702fa1d9408886ff030605fc0418761045e0c2c12f9201073a0c143bb8934860b044412f92011926023c034817f030605f43b286ff045e0e740de80c10f6621ac41987fd0faa1ec443487990ec21d8c182425f8616020c3b08441022249cc117808f00d20c7c0889273011e01a406087b110d22014117817d0eca1bfc0bf87610ec6097c3798ad5079a0c0212fc11124e6023c03480c10f6221a43cc817f030605f43b286ff045e097c03b830b1a7a0c4c03f8495095e493c6d74313800e49c2185c22f02fa1d9408886ff030605fc189920119260e740de830a873b1d846d08d951a861bcc851839c8617023c03480c10f6621ac41987fd0faa1ec44348799240205f43b281110dfe060c0bf87610ec61044295830a88231d843b18dc11a8e1bcc1cd8ad4862708bc0be876502221bfc0c1817f04be14ac6268111045e49cc047806906260c7e8a08da0862705fc0c1811102fa1d9437f825f0a560374068876306260a7c102927122510c4e047806901821ecc43588330ffa1f543d888690f3205f43b281110dfe060c0bf87610ec60c2e3ba8777060b31446a9921509b20c7c56a853f09b5097e392871d1b821a2c353422f82fa04440c18d5b1ac635dc1178d0904bd08be0be852b04bd04460c1817d022208bc1488361175508be0be822f15ca023c034852f0a5a34ac6dc82cd037e44f406091451a8d08be6b1852d15c904460c1817d02fe023c03487610ec608bc182920105221f1c29785290a5a31346d88db91b2a04446a34305830608bc0418761060a11040c1822f060a05f404780690626348c8bd82cd1a86083c87f830b0dc10c4e0be87650e06023c0348183045e0b3c06087b310d620cc3ea87b110d21e64182817f0ec21d8c370831307360c7c0c78ad5002e005429f90ff09b61e2a189c183045e0c1437382eb082212ec6a84305811e01a406e852f0a5a31346958d9505b203043da88670fe60c1433486e306171bb487743059a5601a462e8d44845f05f404787651ab6358c0de852d22f6315c69f8d1b2466083c87f87030dc1060e0be817f0ec21c9438e876508d6060c37f822f001a0c4c34586a709da346c33c86c5176508be11780830ec211040c183052402324c0bf817d0eca1bfc185822f0946023c034876101821ec43d9886910d620ec41986191b42350c3798c5912e215346258d988c33060c18292011926023c03480c10f6621ac3ea87b110d220ec3cc817f02fa1d9437f830b045e128c041861907360c7a30cc7611aa61bcc2a887770c3e18646a6430582fa1d940c186ff045e11ac0bf808f00d21c9438e92730d160c1406081bd1b421a9c6ad430588d61c74392868b24e61d9437f84a301061d843d887b510d2219c3cc87f30c3a19cc18286a78de613b2182c069060a34f2339cd5b0a6335dc12fc7771add060e117817d0eca060c0be822f0522020c3b0844104bd0a463b290e484bf128c0be808f00d2097c91c80c10f621ecc3da886910d6219c3cc87d50fe60c7c1cd90f31a45097e0be829104be48cc1668d2284bf08bc251808f00d203042088c8f05d6492412f4411811e01a406087b510ce1fcc3d888690f32345c182c07f000e095a148c17d1ab634fc64782eb15c108be0be817f0ec21d9411792010522003437f830b060a06f46268da11a86149c379839d9b321aa45dc430582fe05f41179201052200343b286ff0616324c251808f00d21d8406087b10f661ed4434886b10ce1e643ea8829060a0c7c1cd839d1b421bcc5dc86a70da63694240874508221c4218fc17f011e01a463c430b8ec21d8c9018d7715a61b1456a43058eca1bfc3b08d431a7e354c3798bb90eee1b4c6a68d5f0a4e352a148c22f0a5e0a44626837122bd0a46294852f045e480406e84a302fa05fc04180690ec21d8c18283e307ca0d841b8830b0a620b2c18f8b8905222b0a298c4a302fa023c03480c10f6a219c41487cb185e0c7c6c5882525350c7e6b7859519110c2e2358d4d1a963214207916f0b2a1f44907847c860b14a406e817d011e01a43b2830524722ac2182c529045e480406e817d011e01a43b28d431a7e0b3c558422f894611ac0be817f0e4a1c743b283050dfe1a2c185822f037a368427686f3063e356a276c76117721b4c5da431f80d2346c18f86790f2508be0be83050cee05f4182830b045e0a340478069018211ac38e87250d161d9437f84a30a6213b469a8d231a7a149c1cd867310be2aea298c28d02fa0c2c2768c651a4513b6047806901821ecc43587d50f6221a43cc817f159201fc33c80051b4248540c7430ba4e62ae4189422f8eca1d9c0be80dd01a21d8c251830509da0a7c10d82c7006e11ac047806901821ec4434879910760c2c3ce8531045e491a3cec4a308d61d8427784f309fe1534379912e89db11ac38e87250d161d9437f87a71aa50c2e68d91331aee))))) (q (q (q (ReplayFast.packedGroup 6 0x2b3c3128cf2822300343b087250e3a1d8c5f78bff1816306c1cd86a915a641848d4868b2332301a041c25f00e6003417280830202044469380df23520c4c5f1800d0ec21d8c830841517fd0446006811105230c4c5f141118a5e003414881110626304a148c00d0626302a088c08304be04448ac829110d61fc41898304863f1a1c37143138e521c7413f8378860b14b48c3800d21e62fba148c5e50a5a14bc287810110660a441828d95081e136c27b84f51872364c028906f061a18b410043058faa17943b087630736104c56942918ffa1f542f2800d17de2ffc107839b08260a62041c2e500e604440068765052204b465f8be3195203fc07980831a4e037c8d4809509e218c4660850909ae189449b429185ca097c08891590522349c37591a90cd20c1469a8dc319d601b4107851101e643da182d1a90c6211ac1728073001a1d8c182906111e2179407f839b19ce341406f4305a35218c41728073001a1d845c1839b17fe337407f862512d2037a148c25f022214bc041829106260c140798cea862703cc6734305873618c42f28b82852303cc66e425f801a2fcc13f8d408223044416a82d31a45044626c8d42810714b48c3852f0a1e456406081110105060e5f1827f19690446287852d230e03043da88670fe60344172811115fe32b2088c7290e3a0de4287852d230e03043da88670fe61ecc43587d50a5e0034088839b030609fc12b8bee83070054107818f1a5e179469a4111801a09fc5ff40838f6621ac3ea8d431a9632bc6a685e5192d003612f831301060dc40069121239100360888083001a097a088c25f01060dc49008313239245841ce91210521020e18f8082817321843e14083860a0c4c05880bb04be044404180690ec632b465880b9012e0ba414f83e3040a440205cc111197e0c4c05880bb04be020c3b1839d195e0bc41f183e5030602e437687f70dce1b8c429852d0cd220b46af8cba888314bc693400d8f3a0032189c25f08820c4c18fc30504be04446568cb1059a0c7c33b431384be0c4c220c361022232d2189c0ef06261d8c12f808305920f8c0888cad059a28846584313860a04446588cbf195a14440888cbf0126097c03480c1227a1ed48a18cae860b097c08880830ec60b8c51083e284bf044412f8cb6852314bc148425f860a0444041876104be122c03a920106261e743c587612146044465d87a708811f1e379854c8883044404180690ec232c463b9159198e03b429080c10f6a219c414844109aa102420c8cb9093a11f42ca861d19811e9e041844109aa00d40b1479d8a520a42245c76104be0444041848b0f1744b4185448b8ec2097c851811119760c1412f9233063e134c0888069198e32c4656917d0a4203b422084d5083232e424e8ac90f26004412c44418a4e110218fc761214604440348529191e135420c8cb9196232ec6568caf00861274076807f0f3221a43f7831f18b9097e12f878b04be49cc182848b0222020c6638cb1197e32ec65680930a3a1e748d4830a8f3b03b4088812d00d246cc36190ee8917097c245878ba4020e723bac3e703c519ce6b38d3f0d5235da245c25f060a49cc235871d0e4a1a2c8ce81110eca331c65f8cad0cf2122c37f861987aa2aea245c6790126044465880ed24ee331212fc30504be0a44182825f246604440418761197e32b430e811122f632bc0498cb101da01a41858c7d1981097e182825e862748e43e38d3e84bf0444297830b01de14b428780cb01ba020c0348cb1197e330465d82cf0126097c25180c10cd21ec437188690dda20ec2a8922923b2187c65483e504010c160888cb70626020c3b0861d060a11021cec111252d0c4e182811106260e741858619240248bc245461982220c4c1ce830b060a49cc245439d810646a41ce448b81de143c088812d00d21d8465d8cc7214647ac65f82a1054a024c6558c250182010427b91a501410c4e1828111025a331c24592010625122e0888cc705ba128c077850f025a32b433c848b062747ac29383128917044403482a5233e3092220c111198e0c4e3bb8cc0860b044465b8313060a044404184f10c32110469386732352122a220c2e508821b9a339c2e506261b9c375866901de044404180691a4e01dc8d4915b061632b416c927c8c330b94373846b0882349a278c7610eca025404c8c250a1213c465f444181060c748f44313862614b41ce43138a520c4c2209201022214bc185850f01de0b9465782d504be19a418886e2888314a4220831289b30b6468b4441822214bc185850f01de32b416c825f063f19c46624305822232dc07783050222110418f8c5719750c7e17280ef060a1bac334831f05aa0a34088812d00d21d843b287631a4e428c26c8095195a32fc284851109ae23841ea927c89b31d8407783051a4e428c03b844105ca1b9c3758669063e0b540488111010601a461980df0616122c08080c10f6221a441d84d91a5e371c25d8ac889b31bb40778111025a135c838854d0976374c3128cee88830b9407783050dce1bb43758669063e0b54048811100d2144c684830b01821ec43da886910ce20ec4148cf919810c16088852f061614b4294850f063e0b54172839d02220c1465f431f82220c7c9008cae882344ac3cc431f81de0b940888083063e349c37586e700ee11ac334915b2396) (q (ReplayFast.packedGroup 6 0x4b40bf8cc70a3a43c20bfc0f1196e0f9c656806d02fe146465d9261235105fe049821701e206dc03682fe825b020c0158cb70ece100c6569233196232a40788cbf012606dc0368cc10a2a03043d8886910760f9c6608ca901e232fc09687610c62189457e84d720e2044637a8cc48057020c3b2808f005636646918d5b02220a446d091f502fe072c37f80f5030a0c4c6bc41859b42348c392871d23521a2c6ca86a70cf2061455d4313801a2ffc13e8d03040e0b34036925b21ed05fe0bf829185220bce0e58d0e8523348c0478c4d1b36146c6ad82cd00da356c07a90ef0dea367a088c02b0106366466e811123ea36846ad80f10366348c166806d011e367c33691b282ff366c2f28da11ab61c9438e87650dfa1a0c6cf86f109d904466bc8d5b19ba03c469182cd00da00345ff81110a5e09f4681820702fe1bb48b980d90dd619a484e417f8a5e1d840bf42178a5e1d84376817f8dce036430e411199ba06cc0478d5b01e201b41668d9b0a3603043db886110a217943608625220a1832015c08f010600340de92330056044410b81cb02fe302c6978d671b9201b428b80f50de603043d88869100a20ec148829381fa01c40fc82012342187c1894291a38a359a0bfc0830056044410b81cb02fe0e64148851d0eca1bfc91981bd011e00343b1829305e62fbc07a807101fa1bcc0fc82012342187c04484950aa2211440c87bb09b20f3447a42f3810600ac08882170eca1bfc0bf81cb07320a4414987250e3a1a0c8d4919b05e50a4e392871d0d060a4a148c2911aad0e6691981bd011e35dc69e806d0a2203d406087b110d220ec07a800d183603f403881f9040237648d0861f0dea0c4e04484950aa10a463b286ff001a1c54392871d17ee346c13e8cfd0d0619846b9866d0dde2aec5e384ed07321dcc32785e70e21085e015882f042e04440158083052214c43bb8d350e4a1c743b286fd0d06374c378866d16160bce1e68aba852348cc0de808f001a1ca438e8c1b1a7a3754038806d0bca110413e83811a2a071c83c82070322095c3fb88530fb6332c0c54217810605fe3b38910822300ac394871d022205fc610878b1b8505fe08887290e3a1e2c041802b042e14c2088c083005648cc0de808f0ec204446978d6719ce0f9c0788c211b86187428782f282231d9c0418403005648cc0de808f022205fc10b8291199e0c4c679439d8ca62f1a189c06d24d603d48a04291a4661d841f382910c3a34f4392871d0eca14ac37f868b05250a4607883e7037a023c148851d05e701b4878429187ce06f4047806d21d5085e041802b05220bcc10b912885e733cc3bb8cea842f085c07887770a3a01b40de808f14bd085e078806d246606f40478dd5244a030422087b510ce1fcc13e8257040e34520bfd233037a023c3b08d1b02fe35dc3bb8d6f042e187212fc06d04b1085e0368cd7012e1d8c06e852b053e358c10280f32455060e04b87670eca1d8c89a41118ece020c201802b246606f404787250e3a1d9417981110306097c0388313012a03dc06f852b0dfe461c345839d073613643d9886b0faa1ff42098015041e063c10b8d3c88271d8c14c86a919e60f9c8f68aac873b354c66983e705271bcc585425f801a1d8c60d8bf317ce1aa41cd8aaa8307020c01587670806104c919818304be34d2088d2330ec21d8c3398d1b1a7e480c6bb88ef15a61ddc10b8d6f10d61fc48d491bd1ac500ae04187670eca1d8c149809705d60a7c015821b058e0e7407c8415073a1ca438e8110882b037c18fc52d0e4a1c743b28703063d0e761498083246606f4047839d1a5e359c673806d07ce03c40be90f0873b020c14982eb073a036c42e439d8eca1d9c04b82eb0ec60a7c10d82c7040a00ac91981bd011e00340be839d0a5e037c07b87a717ed0e763b38403246606f404787610f3a1e9c07b80df0a5a18c48c38415199e0e7469a4415811e06f491984150f6a219c3f987650d5609623d3c00d17de2f9c8dc806d07ce43c23cec7610ec6335c6b785e50c62189457e83cd159d1e2e0e7838088271d9c041840308250a4e041800d0ece1d941498c0b057e09f46c144f181ea47c2245c7b701810a4e041848b0525136628891aa89171d9c3b2918908831ca438e8378830701b40de808f08260e6c1078183082b144406080f52309104e31887611a7e334c6a6839d87ce17943128afc8627020c3b3876505850a4e91981bd011e00345f78bf317ee01b407a851124dd060e3d9886b0ffa0a4a088c1c70701020e08887290e3a0e0404181cf03060c4c148425f8bca097a148c00d18361ddc609422f80da46ca0c1c08301b603648874111801a0442041c083001a060a041c083001a104a041c08f0522020c15282a1037a0c4c0068c0b001a306c28e8bef00da08ba182c55b20b90a46006829101060e74296800d060a104e1898bfe873b1d8c04b82df053e00ac8ad86e6860b023c1828083054a0a848c3923706260034605822f801a2fbc5f58bdb05b2011c27b80e924120282041c7250e3a1d8c0418305252e06f46268d991a46350c6d091a90d521a2c6ca822f0cf2061456f4305873a32dc182830a873b3134182d1a9088104460888bfe81071ca438e80830701044613f8d788107020c088929684bf18c418241118106097c1898110860b1d843b1839b0eee) (ReplayFast.packedGroup 6 0x1fec76b8109007e11b41098211040e3e5c02d87f703222f8c0ba8fcb1fb219cc12e822f21f62f9c3d0820100fe0e245f7c4950bbd19ce07c80ed17de465c8c0807f0ce643ba5f7c1c717ce2fae1c3820097cf18ac28a8fda88e7143c334849508e612447eb4be3807e04247e981bd059a1e3c3cc879b073244dc3df818b04ba04d4584c5590e2219bc7ee446d9a92071c3fd8ed7007e03b4166806d04ae1fc487d87a1139e143c03f8785092a1024236882fa1163f5a3fdc059105d1fbe07c8fd3037a023c6a4802b06ee3c2c086910d02ce05bc76b8fd900b2068c3b987fb1fb6036c3f78035066e0e043a684931fae147c584435f822a01cc1b5835f069e05342bd8731043a108c01c4813853246b44094bdb821213b23dac78b0f6a2ee67f58f491f922ed616a839b041e2ece14c87ff06ff46dc12b437786ee1c8c1bf47b597121ed47e94baba31e11fa5c4c78b0f670b343d9478b9f721e2c7d34607838a181a12ac2cb04a92e0e046915096af01b487b4b4b859a30ea3c9c06f0f2513b616a84ec961f02448e14b0b81de478a57fc51524512bf6167922c8f9b0b643e64aeb81ea41ca435caeb20990bce0da82f2863f037418f4869836a4642433c1b524992196046916290c70b4c8d848618972423242dc05f20d91d7e399875e80ff01a403f407b80d201ea040c069010101f6034807c8313023c0c4425780da095a050c08d01410a5604882948317023c0c5418f811e063a23fc06f08fd0276046809c89bb024c26e447d80de11f2241c06f090512060378480831b023c0c6425b80da096a12ec06d04b9057e035815e82b301ac0ac415b80d6056a0aec06b02b9055e035815689b7024c26d409f811a027a051c08d01450a6604882988f13219c3c4485790ce215a424c86710911fb643387ec8f83219c3e0485990d2476a3c0c8690f0120c643488309033206443248559032216a429c81910a9213640c884c908b206442248239032208a428c85310c5212e429885886532184194481d90c22142408c86110951f9643087e48f0b21ac3c247eb90d620723cac86b0fd50ca6408832880371e5400d47918f22006a3c6c78d00351e263c4801a8f0b1e1400d47818f02006a40bc0eb00d2205a572c39b037a0b541eb4ae180d206cc0768171007e064c40b4adb80da2b6a56fc10d00d6440a3fec1b30ff92b560e491d495a71d243ab4acf8c5642923aec7330eb913a604c84e88cc31cd433043558e720d521abc73906ad13ae04c84ea89df0264277429f812e0a7a1d5c7630755160e39b85828be71d842f945f58ec217d22fbc7610bed123603b848c811301c404440af812a02ba0b1c07302c5197e39a865e8ccf1cd433346638e6a198a332c7350cc9162639b85888b0b1cdc2c245818e6e16022c3c7370b0d0d4e39c835286b31ce41ac43518e720d421d8c76307610eb63b183ac87531d8c1d445f98ec217e2247c077091d124603b84908523025c148430b837a0c2a530c00d14c12aee3a490ae95731ce48404ab1883e41fa556c05720dd2aae0068c1a94bf00346094a21801a303a49ac00d181524460068c0691eb003460148f1801a2fda477c00d17dd217e0068be690bb00345f14839801a2ffa419c00d182d20be0d187fa84ab095414a48298d761dba412c17703c9205e8ff807a8ffb023c084819303111fbe0638059012a051c057834f069a1fba3c7c0ed0f1d1fee07c8095015e07e43fb86bf077a0afa3fbc0f9012a02bc35f82b90edd1fce13e8f968fdf1afc15f425980da1ffc12c87fc8fb3041408a84ed0fab1f540ca81931cf11f5674981971d8d1f2e16787ca8fa73ddc0c98ee28f9703c41f382fa89db02440de839b09da06223ddd1490ff91ee63fe886b100e1eea3dbcf9704fa3f2a060c0e700da081c02382570fee1fbc42988690f721eb440280c1014214d417e47b5859e1e2c3da8fcb01ea1eda3e1c6bf0a091ede3db8fdd0fde21a440287bb8dea0bf23dbc06d04fa48f47cb47b5859e1ece10787b181222d5a3d3c6711e411e2e7a180f51f460e6c3c5479d84fa3eba3c5c2cf052e1ff4435880705fa1bd47e3468b811e1a2a14bc091052d181e30286070f051dce0e5862b03f51aae31581fc88ef102423b86690a1e3fc4249c07709251a9e0e5861c8d17063c276c4ed053119ce34a8fdc8c3318ac298c1cb0c3513c6847861a89db426c3ec44d990a6205a220d20b0fed10560e0910c8827206441c439990d21f4a189c27707010966433886b0fda1fcc403823104b20bfe34682fc85e7041c0b28156852700d423342918ec643620c2c00d17f504b6035806d190100ae01592010ece1d940c2812d030a00ac900800d052209bc5fd42918ece1d9415f4185805609d40c24217838e037a0c2c00d04e62fea096c271057d04468e7829880571d94041802b196e32fc6589233012604b4088851101ea0bcc37f8cb5198e32b4036800d17c61c9438e827d19561a0c66282070cda186487b4111825a00ac65f8093010632dc66081110eee331a088ccc10a2a32dc1858cad00da48cc658800d17c61d9407a84f10f6221a441d8111196a09f46558703198a081c37a90f7052605fe33480d90dc5044665b830b196201b466084f10f6221a440280f507ca0444180412d805632b40368cbf0126020c65b9233196232a40db83e701e2))) (q (ReplayFast.packedGroup 6 0x31161b18f0a987300f43374c2181ce0b3413e8ad51f2e06441038047013a1ea43d687ed236e2034118825f05fa1a347ee435f9e860d7c7d1479d818230e449a879d1f4e3d247e48e2f18423dcc63a8c4498ef023c23bc10d08ed31d60b58c74988b03ac0d98c4518eb0d8c7864c658c4e0792622c10d011e11dc0218fef188a1e6492284bb1ff13116169806d226e21648d7850f0a2619a46148ff088ef0b4c107806d00f61e6489b88590f0211dc8d74c219f9235941b18c451e1a3b6c0b3803f184131660ac90830f19308607782d318ca01ea3cecc39126a03043ce8fa31a9238a46108ed706c63c2c62288671edd315e25d8fdc988b07243fd4c21807e3d1407683631e16059c33747f3836603c4107806d0596024414a8c2110c61ffc8d68f2b0cd246048b49207021a21a4922850f08f61254248903e8f3b1fcc07c8c451872030462c879d1c120d8c77d816b18ae3d82636c4172115315e0708c5698cb30943cc4c5984aa3cea3f9cc45187203043f9879d1c120d8c77d816b18b23d8262ec00908f931660788c5798ae12ec9224c57841e0b2c5fd4c518e661dba3f9cc45041e0b2c61c89350182095465e8e091e7607241f981f90ff6064475e8363007e3bec0b381070fe61e3c3cc879b239a1efc14c8da70265312e311858d03ca43440ac4c4586be3d0a61cc0c118723e9c04a807101ee3d240478fc91ff2312c7b981b301e60b4c107806d052a218c8d68c45240e074428a8ff6989703dc7fc8fc900e202540e48c4510c5311e2ca815e988b19b43388ffb16963fc261ccc3718723e8a620c859223930e607a805101ee022413e8fdd1f2e1bd461c4c3b90b235aa61cc207059a0bf440487ed236e097c3388fd709823f540278653046130de3ce8f43041e03d47b086f5161130ce09c8237007130be2b7813495c3474428785150a26145c72a8e4b1cb2074403b8ae0985b074430a4c29882e124a612c20f17ed3086076820f0596218c14a8b090ffe1a5442d4c1b8a2a474260bc66909252ffe15c8bfe982701fc607d10915b5302e8c0807e980f06ec0b792071de214543158ef2980714b420b848c97ff0aec3b747f381da0b2c3f94bfb8f322fde89b825684ab0d7c06080f5041e02441e3825497e719c45d591ae97c7406c338900e9773083c0488ee320363c440dd81692032130c80786711767144c5ab4b898ce22e0e205847e96970bc4160c52d01bd0af6160876d05792c56226850496130b2c8e3829495c30bc406f479d8f660d7a3c5d15315bd0d7e1af8f6b01821e74711878b1f5d216e8c09244905f460403d48058366064c01f88168f170d8c3c58f088fef12ec7e347f5882e11923c5c2cb036603c40b5878a8fe70824020829520d201ea3cec35f0f391ee602382090f6f02745e882948f3b3dac0788faf059609f47ca8fc704121ee414a435f81820d7c74c80e7078e1edc7ca87f31da6065c022809d0f5246043ce8e2300f6059c7d783631e111fce7d783c71d321edc7ca80e703920b2c04883f306c609f47848e2300d606ec01e87f5019619bc0b78fc30fe609f47118e9920f6216c0fe80350afe173c3158fbd0a0e422c7e284af09f63efc2ca8b148feb00f403580e7059602440fc87f3832202743d487a50f5a460442c880d00fe14e417e47b781ce0754048820904ab0fac12a435f81820d7c7d7441d883a106c39847b5837e21623c5d16d15be200c84182950f3e001c03d435f839234bc69683630ff63c24769835f1c4603b40b3803f0cdf01ec8858ade8bc71fb43ff435f859609f47ca8fc704121bd414a91ad100e03d417e40c18f1603045dc421387362eca108c19717b503061af878b01822e247e98fcb1d363dbc1f38f45032a039c16682111c5200f45c142119d363dbc1f38f45032a1fcc09bc2cd01ce011c5c140c18f162e247a2835f1d3603047e985e31c523f2c09b803d01ce43ec3d0807f226e20143f891bb059a219429f82fc826f071c0de82cd04ae097400a82130422081c7cb866f026e3b5c239c11502c504de01e80e7011e0b340368473240e465c8dd87bf2272460404f8189031601fc03d81751b4e04dc2ac842f0ae111ce01e80e708e61e643cd83990f7e06240c58da7161204da239c47300fd19be0c8819708da3b5a2f1c7b701ce0b34023820704ae1fc489b91bb100a027417d819107ca41e2060cfd306ee3c2c04781bd018238a401e80e7059a44340b3816f1dae3f642f1825d045e43ec5f387a100fe12542ec857f1faa12d47ee45e381ce0b340de808f021a0304714910d02ce3b5c01e8673040e3e5c0b78fd90422084c33483870f6a3f740c8866d0ce219bc7ef8fd70a5a1fd43eb818b0bc22b3c7ed85e30e211fd68c0807f0fdf125424847b5a0f607f442d803517ce173c315848f0f063f6c2ca8fd68ce701b412b87f521f6420c3d089cf02be143c03f8791092a11c4204882e81830b3413e80c11f2d11b608a907a86bf1e2c1af8bb8871305ac56f435f8f6a1e2c5c48f451fa638a404781bd07123dbc1f38ae11dae219c785811500b203b46a482cd012a01b4015846d02ee3f647e592171fb619cc12b82071f2e0d7c7eb8b4b1fb919ce87d8515139d11b67e980ed059a11b412b800700f61e8440687ca88db3f4c89b88050f950e2616680ed0fde071c07c8fd3037a023c6a4806d0056) (q (ReplayFast.packedGroup 6 0x3ddc0d9825890c7095407f8053011209fc13d8cb5041e01b443184c11975218e800900f0a2604423e9c2d31d463ddc7cd81950f710956667827b01fe0b4c13f87d305c609543ea8c9e84ab1f4c169820f00da02440288089052a46b47bb81b304aa335c90381cd19d51f4e3e98cca8bc70304080846d05a6083c0368bb90bc63824653886303f206440d18de10f72386413c8e3490c70fd471f88138736204c65745e388da0b4c060827b237e341465f8cbd1e7e3d846628e8b008e178c43186530ce23d5c2608f589a0b030413f827b08da0b4c04181910346327e75187b91f35020e8df827b0202020c5da8c9f19fb0b4c7548f9f2066011c2f188630ca619c481584c12059020e13f805304f604046a282b50106323c39b8cc49773030423682971a0a38d4060829708da34147a680c1052e11b46828d63177234fc67e4bb981820a5c2368d051ac6064408082d300a202245dc81c71aca0b8c1fa8ce09acb332c2364d638202358c64f8cfc9ac704041698051061a022483c8bb89a0b34146adc27f1c1134161fe8101041e01b413f8deb194e07e4100819117b60d8c6fe81bb02d2394c3158e551957145466d4ca7836207240e58e3f1ab6395261bcea90f723e7a3fbc4ed1a0a04243dc8e7888db0a5c0608f43186e388c03487f71ed603ac0b8816b1f5e3b4c784811506c6485c7dc8fc50a2a11b2211c42308421cc2236cf6b0366044400a82091aae3e54159846c8fef30dc71180ef1f5e30dc71180c11e8601a46558e9907fa040465381c903f2064401e809d0f5246043fb807e994f32ac74c83fd02023ee465381bd05aa08243dc8111032214540fc81cb1f89356e28a81109aaf024416a91249aa30f0c1a8411181220b541cd81108f6346b414c4297852e1ec46a880ef1c51354e884825e9aa303043d88d1a9a9b0fec3b74d47834a1dba6a2c3f51a8707248c64d4181e63dda69fc3f5039234f61718ce09a7320545724cfda002083c67e4d2d84fe2f6e71f8bdb1bd5348e6f581931c210a5e06087b11a460a5c7e58d2d1e8934d61f88191032a3dbc0808c9a9a5b0d8c78582791f2e010433742978f623f2c3d882971a4603046968fd29a6706440ca8f6f1a5f040461e4d2d85b209e47cb820717f6490a695c32b06a1349e26180889a471ec40608e291a3709fc7e54d178f32345628a88589a1f12ec79543f787ee1dba685c03d095e13ec03e8d09a3ca027a236c7d508da3a0c0ca8f0099df1e8c422855088db0644684846d19de3a8a684ce95032a3d9267eccfd1d4530f60e38c3c9a0b3a541088ece9a073a0c1088eae99fb08447714cf99bfa0d8c71a4cf7832a1ee413c8e1899e745a456f4cef832a3dda675c1d119cf14547944ce5836606ec7804ce187c633761dc8c9699b70b4c10780912229335e0388091012a037c28791d099a70ff47a64ccf84fe3d32109c2131c7d332e800820f09da042477147b18f620a5a663cde1198b0ad4660c2b70edd1ec610782d30f6132ee169827f1f36406c8048653009e178a10bc073042d32e60de81bb1e3132d60de81b31efd32b606c81f8852f03047a18c371c4632b474c8297196a038c01e807b196f1e6c8dd809c996b06440ca8f6b0202327a658c2d7232d0a5e7a18fa3186e388c6568e9901c600f403d8fb907360b543cc91cd052d32be1f28ae4995b0304655c2b5056e34bc696876e99531adc3b74ca784f23e52651c39b037a062264fc3f5193707240fc4c978666425261bcc371f5d324e0e887f28bc7082414a85e30461323e0a48151022e0d42646c6270a953206205847c986f09fc060c0c1186e3f8a63cc669091931de0b18035211531d60f2809f188b46ec3f04c37818230dc7e54c2184be006423f437586ea0dbc3984bb38a56124a56ac2cd0cda1bc436d47f385e241da3dbc52b09211ece92292410a951e760e6847288ef12e4313924508df469c0f2435f882e0bfe295908a84b30954038809100da3c440e68adb21f6273c28780df05e2145c80e4255841e02440b6901909862f8c5d9900e818303043ce82551f4e3d247e48e9d011e09647b981b301ca0bfc7178c75007a0d8c23b8f0c85ff3a747d382d31e923dcc0ca80e50f7209f47cc42599f92083c7a4808f05a63a741f982591c5e038c01e83631e1a06ec0868c7702de3fd41af819105fd0d7e0e4820f05a601b40fe81f90c56032c7fb8c250a2a1e648cb8b5700fe1e24334849508de10242468ff085ff00f407187b684b33f241698e9d04fa2b547cc819101d21ee212ac79d01820d7c166825501e20bfc7a28e8b041e0a543ff918106c63bec12c8e09007a05ac03d425981e23d1410782cd1d160a5413e8f3f008e09647b042ff85fe1ecc1b188671e150e7e191839e8f670b3410787b3007a30823d9c3631d0605ac3f942ff81e21ecc74d8e29032a09f417f80471f2d1eb627d809e85ff0b3413e8fdd1f2e081c04e87a90f5a1fb48db880d04620bfc12f4c2181e206543db425586be0b343ce80c104aa3d147458f3b041e039c14a87ff100646043d68c211c1200f403f88650a7e2c22610c27d15aa3cfc0c887b884ab0d7c166806d0f3a030412a8e9b1ede039c6108e2918f2311404781bb02de3f6474d803d1902322642c879918ae01fa642c6bb0a1132060e4850f17ce145430d8fda98f3308471480e71872) (ReplayFast.packedGroup 6 0x273c26c83d68bc7039c27c8049014114ce021849d08fe11b6208807c869b014405742978d7e142a12cc09d188a079212ac1c102ad0306074804909f60282041c209161100360608297001a3e8c68d8e2901063dbc0b8816b1f963b5c78583631fa60b640758f450366023c03682551d3600f408a92171fb61454644425586c63f4c16c8f450366023c0368115242e3f6c075851510b21e6462b807f00820acc7cb408381063f2a089c10115c24632041cd1b1c52020c6a58d4901c6331474d408384aa346c7148f4504b23a6c01e81131e160d8c6998fd305b209e47cb820704ae020c3f890fb23761e8404f853300fd044e68d8e291e8a095412c8e9b007a023c0dd810d069a11b47e98d351fba02743d49181022511b616c8672869b081c13c8f9684b30ff4080808f0346350c1598c3d1fa63e5c7858cb905b2081c020810d0ce5095668d8e291dae059c0ba8f0b1fb23d1408083fd038e08043158fdb037e03bc5f38ed7007e023c03683631fa60b646444083811e01b416c81bd21f9003600680ef0105084e0e383f50401084639b876e8107020c00680c11a8203cc1a64083801a03040418cbf197a33140748e8a8107030423682550426020c0e48473042109561098f4d001a0304108825501c2071c1fa87d284ab03041098e35042209540c88d6484ab0c3483c421388da0b4c10780c11ab608441b1827f0425084600680f301822ed41088255001a038423680c10fde02c4070827f07fa37f408680e91bc2068c6a187730d15084612a80c1176a0034070846d0182084440a8e3501c21f64028808909860962108c0b10bc6181c08482110392072c13f868b85a6083c71f8e5507360a6434587ff22d218140af421187fa038410887d39a7a07e212ac00d08da0a5c06082550fa62ed61a68f768fa703843e987ef81060fd40e481f903461f660748ea2810738d413d8083237e068c5da8cfc8fa709fc49a8c0901d2331a3d8c58d02bd095612a85e30c0e05a413f8e528c0f09fc6fe45e384fe37aa1a6c27f1c210846070820f0421095680c8ee302d23c42108c3fd03f20644696400d88da0a5c12a85e3001a3cec7a681711d7a05ac77d83631eaa06dc08a921719563d7a006c5e304aa11b414b800d018104460e68162801b0b4c107806d0122044400681b1039a0744108816b19ce4742108c0910fb23ddc8cb918104f23d947c58041022712ec03f400d842200342398ce5022605ac6738cda82271f6466d400d8422486c088821105a6083c6728cdb05c60034287811302d63c4464c8bb907e2144c67083e31e420d6c84a861d10020d342fb85610295044e2878ce505c63c040868f7707e20f8c30e83950f61044610882d300da024465a81130222073c5da8c7d2061074e28a851320790446108811301b632d4169820f00da1f4c0e9839b022217ec14c87ff230246dc303816b0a263c848d787ef0cd2010c24984171e391fbe16991af00fe19a43f74801806a045c08c84930f7319ec33e87308c0f083c169839b05321ffc8b48f010a2604340b7868b02be13b63a2855b0b31044e2398cb505a6083c03680910fa60e6c088811319ce04340b5868b0c0e3e22089c20f05a61f4c1cd8299100243d465a806d022217ec3dc8bdb03b213b40c681130bd12f6e10782d30736143c780810d0d16204e2f0861c8fa73dfc0b58f188f730b4c107839b053234e440047b18bc21a2a108c06d041e0b4c40987b906c61ee465a87d3022208440e787b102e21f6628a8f888423143c3dc80730fb205c41088e930a2e025407d8f8d05ca037a3ecc50f0f7201cc3d885171dea485c172802f22ca1f62409cee302e23dda3e9ceeb02e23dfa3dcc7b91e0205c475747b982ce05ac76345e384aa11b414b80c10bc61f4c75e82d319a6204c7aa81c90f71204e66982d310261ee63dc8f4c9027072c7af85151026071c77d481385a601b404881c1228d1ee608081f90322068c13c8e8b0f723cfa3e9c10102ce00fc0ba8f4d1df63d741fe81c7040218ac7af87d306c63d523e9c51505a601b404881c5232e460403f84bb1ec1178e060829708da09542f18101102a1f4a3fbc64b0e611f4e40987f705a6083c03680910fa606c40e58bb5183640c23e9c10105a607e40c881a3176a1f4a5dcc5171e59204e169820f07fa204c8004ae187f60ff40d18059056e0acc64787371a99218e431816702ea3c9a431ceaf02de3bc22f1c1010bc6205617183f5039233840fc45e38bc61fde5da90008bc704041fe85e30392080416983630fee3abc01f8c250f32343c03f47f78376059c0b78ef10c56336c3d8c5151de5178e169820f00da1ec42f18eeb1d52065c3e9c279186d178e1fe810107360a648d685e31a0630f40c882790fed178e04881670bc6064460381fc8f6304040068bb51dd6365c0b38f19187a069466045e3821a059c2768eea84ab11b410782970182178c12a8e091c221ec47048e350fa638fc169881501f6218a40ac2d303662054431ccf71bc12056169820f00da024404a8ae08fa706cc107806d0222145472a87d3243637f23e9c20f05a60e6c14c8801102a043427681d915c91ec67088deb1a46059467c8bda84b30b4c1078be3200246bc1cd87b10fe10956060827f1e9a0304236827f04f61f4c060829708da03fc12a827f012a218c029808905a6)))) (q (q (ReplayFast.packedGroup 6 0x1de27aece3702da37da7aacec31eaa379c03980711eaf05946fb4f5580e63b0c0388e0c9d873b0c0b581711d593b0e76181671dfd3d360b58f7a9c2b034c0628201077e07ea6f7c07300e2380470a81651bdd3d2671c8f1502ce3b9a7a2c38b02a106be1e281ae9e870f0c3b74f0f80ee01cc0388f0f1c6605ac7ba4f3f912a21f423a88869e7301d4039832b06f93cde03b80751e6b19043434f2d8f3e20ac251847d001201f2795c2cd16ad1e4e3c9825e9e531cac39782269e4f0ccc790c3b707553c76205849908f93c661038f1185b6097a786c54b1817302c41f4f0b80a203dc0444f018a2213d426d8439103e20d277dc52d09193bd606d80cb04013bce06580c90dd53bc620c84e89a4704240cb818a8fb70e6c3ed8189000a005469147db8fb643d440187ab161e001c04e4eeb87721dba76dc5e5031d348e1658d229daf06ec086815e9da701ac0e189ce9d9f109c3984ec780c2118c233857f099d3b1640c86da9d8314a421384ea9d771ffc2844eb789a61ab2757ceaf1d6e26dc0978a489d6f04a409889f89d5f2704519812b15013aa603991769d3b1d8c1d9876e9d371a6486e46558c76195274cc6570e0a1d4a74ac1c91a093a3e747870b8e161ab23a8c73d0ea13a4e320865e9d231b1487c4e8f8bfe17a2744c6c30c7e1ab222bc3c50d7e02b41614445888a115c01c429380420a4a24ece1d1f5612747d64e879f423ebc3548fb6849f025404b86bd049e0b12741c095012e0c3472cc2410579354e6a9807e9ca704ac6e04e3f813217d271ac749217538be2079122911f222c2fe888e9c5316fc44d4e238d6e376270cc5cf0b01384682a89569bd7091415e4de1877a025404b83151b49374e1df80951ba5376604c80950a11375631d86569b43025c6d08dd5032a065c7604dd59b42025404b8e6d03263a3a6e9c1f5035537262dc8d969b8f02646d74dc39b86371c43a81311109371e0958129118d370e43988a7025e22b26e0c5570b4e15ca6dec4d70d6536e609785729b6302540d54daf8ac217da6d5c3c11b25369635c82c29b43025404b8e851e6a066475b47d98a321f626cfc30d0585364e12082c49b23364c6c88ec5032e3a426c9cd931e71366e04a8f371d0e066475c43a186460e826ccc03d00fa47944324897877a225a6cbc5590ae5364e75d81991d1136460c981951ce5360e8ae847c9aff48c46bcd10b02ad089636990e08447088c11287309aef024416589ce9ae719e42404d6f8126146c42c4d6b85b207148cb4d67820235960e480de9ac713f43b74d5b8202352e0e580de9a9301540444d458d3a1a6459d4b358d261a5c3478b349a8718ec32c4d419a0a425269fc4f709ea39d2236c46d08f934f673d816f1cc534e628984a30d161202041c6a9010534d601e84f7013d34ce2f284da9a5b017c0a64d23813a2f448aa4d1ba1ea1eac04f4d0fa4821532417c82f0f5130be0268c2e9a0b025c17480de9a0703b403d4cfd820e04347324cf98f0a1e6a613c06b184d33de0dd8189243a0562675c0630071339e104915499cb191c66bc74d0e61334e06580c90dcd1eee16582fb0f764552667c2cb04120a52665c5210cd611fa663c6f30601301e2928cc6933b0cac1e18352932f1abc4bdc3c712b70a341d441af815a06ba4a3c5570b4215ca45bc6390cad225e18684068bdb09041a841518e9642ea0a5c1510042052a1d1c6c50ef5067e2f688b7011e02340ce81d5033e265c31a897a833f02342f688b7011e06740cf83a3112e25ea1d1c5ed116e0e8c4ce85d112b6251a4cbc5ed116e023c0468897033917b61d1899d0bda26263a590ae92db10ac2b848cf8e56197a2f6c8cf12da023c04989890bda25ea4c4c3a3133a233c4b6808f01261744603490b8ac2432a475c5610b01233e485808f01220f0c1dc88cf0f0e23aa485c76107462674399890b132e26243b7489783b6225a663c41f091911a635a870288bf117c012846898fb1c943b7495b8256225a1d1c3a312b6251c655859f18fa160a662c5610b05256e39e895b0ea933061969094997f15842c34cbb815a06b264fc4530b11322639e8c3c97cf1cac330865f00c6106c230495b8b4a256a5dcc32b06a90e9622c866487470e8c4b68121011e024c0468bb90bde067c4a3870f193e22da1d1c3a312162f9a1d1ccbb191225ec090808f011a067c45b83a311d60e9486285fb0be5242e0498091121532f62cf862c997704842aa8561128e256c4c9c5a50ae5242e4c986b18d8a1ac21d2c3c70ec20ee41d5871b0edd0e8e0478091074a0e8c19183c7079a233c4858383078632e60fa8400991332246554cb586420d122f6c5ff0bd931f604780930aaa158463e4cab8e7a1d52653c31b080d1c1e2b987070ea9327e0a18345119d32660a08586991f19143218038991316ac4ad43178ac217e2183c307062d31f62f7896c98af1d043aa4c4583e607b406f4c3d8b3e1d5261bc14306ad30962d2875498370f1c1f54c079772251a5f3c989132d2f8e39d875497b70c341ff49898126024435a8989132618ec3594bb98ab217ba5dac06d105a465487d91970022097a28ec0930a3a2162584c09501f2037a570c417097e422a40ac05d015d1ffe26f8187083214323f7d1bb104d1f6620784a90fa711fc345c41100fd19ce02180ed096a01fa303c2cf07ce) (q (ReplayFast.packedGroup 6 0x6d420a84a109463fc47cb807500e213cc32e8de31c4a13fc2818e5704aa38c4033804b04f2386a12ac165059a345a033c415081e01c425184a100ea38946f48165106621b40838f9700ce38c41fb827910f2386c103878d210609541f4465d808a31d21bfc4150942128c24a8f9706fe197470b8ff1005a007480d8e150f1e3dcc231478fa0363fc4038876f0a06378a32ec37f082a128425184951fe23e5c0388d63203619746f1878f0a0607d44bf465d9f2e125420a84a109463fc4038802d003a118c6f1901b0f1e07d435e897e87f31fc412b437f882a128c7ed8de91f2e01141fc837f1c2e18ac32e84a1094601c472b8e5f09ee1654499465d81361afc284437f892a3fc4016801d1ac6406c7e98e1507fa1dbc1bf86bf08c50dfe07484a1094601d4038865d1c4a395c7188e1b09ee0dfa6b1c4a31c2d0fe624a8d6307f200b406b84d5082a3fc43b784a31c2a385a6b1c0d7005a13f427543f99bd210547cb8fdb01d2011425184951fe2041c06b8071005a385c3158e5f0b2a0fe4275437f840e0b341bf80a087f300b406b84d509e6034c06280710c56358c1fc81f90322027c3d491691dae057c0e18e0a9a2f03cc0da8513020e019c8ab4befa2aa200c6bb49259e8a228244ec7210e5e0e0229cc1c30b2a056220ac53900ee3f8c20a8ffb0a71165e6628460882b37a429c84150b2d0dfe1bf87a88f1f034c062801d03f202bc2819090882b249444e816710da10541f98fd30c5612ec0b3807700ea019c7e08ff320860b34077878f0386345a20ac89d00ee01d425d8fc11fe640bc16680ef0829227603b8073113924966d1892517dd368e24a80771b46383e2578fde9b4700b400e86bf0d7a118a5f7c3fd00ee01c448880d3018a417c0fc497f81a603146a381f8924b125403b8ff11b7612d46d145978a72165c03b84bb1f0d227625d8f248b2f257429c84bb113a37a4075803f0b2e24924aec61f17dd249603b80731e49205e0da8816913b37a429c84bb032601dc7ad4597836a3fba29cc07700e237a471985970a72383c492861f00e201dc0398dfb02ca40c2437c19901ca027a29cc86f1fa601c403b80731bf60fcc71e80751c420ff471680f50a721f3470345399c2a01c403b8c05122214dc28885391c9625fc7cc876e90df01c403b80731bf6041c7a18e4d092a18ac727889d10de258c8158fdd1c5a394434e86970d3e25544ac895d04f219047dc86609fbb01c403b80731bf6070c28a80751c420b3407a87829e8701c403b80731bf605a4443459780e201dc2cb88611c99165e03880771bd201cc6fd8e33180a244424a802d003a165c0b28e0f1e861dbc35f86bd08c640aa7a1c0d3018a3d0a44ec07100ee3014488849501a603142e8902b1fba40e22cbc59f00e201dc49280731bf638cc06980c5206a18ac7278597113a17447a19032913b01dc0388e33180a244406980c51142227481cc76f1e870fe41e281f8913b125403b80711e8639048668fb9113940d66f4807100ee249430f8e0f206303cc818503380e201dc6028911092a40ac7ee876ea06301c403b80731bf606d4033903103ca1f8c8b482f2a06301dc03881931c0d31d60cc8c749f7f116446785869e8710ac815492580e201dc24a89251f7e39326f4cf431bd240ae03b8071205639042568e50a05701c424b84a11c8d1fee08982af0ff5380e24d8e029c3f388470f849b1c493fbe0b5846f00f53d0e25784a31bd201dc7ef4df18e9a3cda6f4cf971fb612540168029003a37a42bf8fef08ca05341a786610e4a3d0a6f4cde900e2128c2508df08f2f1e5c2a74de980ee01c48158de8a05b081c12b502b80ee01c44888fdb092a3d0a7e5cfcb1bcd3e5e81584a31f2d40ae03880771fc638ca80ec0ed059a21646138799000a01ea80dc0d701aa00b426a911900553f6e03b807110c23f6c2518ffa9fb701dc0388fdaa01f083c5ab500185a646ba7fdc0771ddd3fe63ca88069fef1ae43b74ff5877a0b1a7f8c02d003a1cdc39a84649e8715fc7a18fef8afe3f727f5c33307553f8e25d90149fbf12ec81c4fdd805a007423286bb08c13f6e8508e5c9fb3393481a84b520813f5e38483449ddf12e425d90409bd337a425d8eee801f20ac8ca9083232e003c0ac4fd58c8219827a1c029003a05340a487391e851a260da910c8d0b1a2438f86849fa7034c06282009e6706d47994fcb9dc212a47744fc9897a129c80a4fc5895240825f7cfc5097612e45f784951e8a01dc2ef90408b331c3c38485989f8f1cf43bc4fc59e8a3f142e085a912c53f1603b8bef00e2393424a8fbe9f871afc056850c9f7f3d142ef4fbd840e3caa5f7cf4517dd3ee6016801d0d6e1ad42314bef80e21284251849f17de39727d3cad109b53e8e1dc83e29f33035c0168f989f3f103c26d4f9b81a603141008f549f331adc2754f9780ee01c471984a11c751f4e00c80070fa53e561c590ba9f1b01dc03980711c0612846fd4e1780ee01c470b84a11c1d3e2e1dc81a89f131ad432f4f7f808601f421d8f778fd61e6a7aac07300e23d527bac7ef013d397e25184a11cbd3dce35e876e8aef04bc2bb4533881614ca7b7d25705f924967b7892512a6170c48f49258b5a16c44924f6f911a21f42d488869ed71fac21c4f6580ee01cc0388e5b1c02163c7274f618dce1a227afc7430d96) (ReplayFast.packedGroup 6 0x480e29384dea3ff1efc41351fd8b4616f450151f98b52170c4fa51f5825e0d128f8c0cb0c3547be29384eaa3db16fc8ba51eb8d6a3f528f3c6b50ccd478e1e383aa99af1cd43208cd6a3bf092c333487d805a21f2013c02723a547760b18376a3b718fc36186aea3b3149c30d4a898c0617fc54451d5952641544e34a758d3e29d28e9c3ab075a025c19c45c18b8a16ac2e089dea3a3030c06682011b610cee19d85b30b8e2c8219dc9e30b5e280a19cc339067600e28e7c0950359472e0d481ad01f208028e4c24b0cc510a62148038a38f10642754e8f89ae3a3a8e2c5a90c51265e31f86d3132e43828e1c6031e49256e31f86d3044a0f1c4ad51bd8b8a32aa875c74d04ce1904341470f8aaa1c3c87551b589ae44ea8b1c74122c546ce86691a0a363181479251af8c0a3f1a8d5c7450c0a468c3be5039824240e24adc6af0666256a8d4c6870d064696296908aa1431aec85051a3878e4682875d0eb0b0d468619983b907553a4e35d84591d251c1636286ad0e0a1dea8cfc3c723ed46761e38feaa337180c86444ef883213ba8b2c7430d9645925adc54116b544662ad9118a3331d043a9519388b2294635d865e9373299452890551371464635c9080a31f17443164b858bfe2e128c6c74d0c921cc28c5c6050bfe2e5264bc3b7192d462614686b2a2ff036c8bf4fd79fae1d528c3c645047a19826a1c42b1a8546163a68267070145fe0659104a2f70ccc1ef83a8996b048465a4b6fa2f62dba8bec333076145ee2d58b62a28b0bd48a24eeb8ec63baa8bcc06308c945de3028b8e9e87099c7a15175825e1c1a8b9d0410d5945c638987170d0145be35c8ff2a2db212c4165167826210d47f751658c061de28b1c5af0ea945863608700a2bf0c6c1ff515ba40a1c0a8acc6fb24321c0a8a8c333229f1d341be514b8c8245263a69132a28f0f1c3be4575868e0d1438787090aea194c3a94aa79e8a2a9a8a2c1d507d942be2ea90aea2871b0486c4fb987723ee28a0c59f21853b3e2128ecea27f3f54342826d0e0144f61148fd4997b32f43aa513b8c7e1b4c356513587660ccc1ec83aa9e871d347a1405b80b602ba899c2670d0d44be0988feea18b180c862512d85160d341634ecd9d7e3b340ca8e80a25315a42f94fef9fde15d2892c6030c51448620f852509d5447612282bea2370bc437f504d877a413288cc6050bd1445e3a286050ef92e163018b84a22b116c64c510f870e0dda882c1f90c61440e016892e920300b448050ff889a43fa880c2a9054a0a0287fc1470b0d43f616f829ea1ef00cc01a829f01ba061a879c121121d43ae0908344a1d304842b950e78e7a43962df8754a1c707541f550d984ce1a1286bc035004a0532868c5571715426e213909aa19b0f1c3bd50a1889e3a4a84ec5fd0c51426e20c865ea11b113c817502b861a40aa840c3b70ec61dba83fc28905420a1a59dc6c50da62cea5afc5ff0c062d7a2dac5b90b6937a6188870090c337a44304b918c0a2e4283dc1df0c5141de07a8c3aa0e714a437f49938aae264a838c0d9040141be2d58c56a0db0f3456550698e8e1c42833c3cd15b941861e691f6a09b0c341634b3f9be22cfa821c5a518ad19963588bce84a3094433250418e1a0d1281fca6702622e0281ec6cb21c140e61148346a06b04c41a2503382620d1a818c73f0ea940be1228666a0570914163501b84420b9c14f45b58b6a16844ef4ffb8b5627d27fbc4bf0d093fce18887029fe315cc7f7c70f06893f8e17586e69e1b03bc78647db859e1f6a12cc0e504b130ce1238c32989706e46254d57837a355a23bc0ef08ed105634784148cbb039432e4f2d81de3cb23fdc7650ff53c062068f00998f03d46634d6b80da35aa412c0eb104934e60778d38900314b440047f3812a1fca109c10104253f7e02380a09d1f1b147474edb837e3b6a3d8c1c30f6135ce2908d729a8b1a3c6a247ad81d21eb26b3c2e31acd33de0868cf69fbb1adc3814d0b81d2342a402c17110092c3e16a8b0e95ff03cc57f4afd81e22bf2681c5111a0521be022886e9fb7071c0b148b78d1a22da179c06b05e521960718864849f0f041274fc18cf21e4a7dcc5f30e5e42527ccc08f01221e1a7cbc08d0126023c7454f958a5e0bac06f4f8d8a562b827c3c5cf0c593d6e0fa86309e870ccc1bc4f3f825e3702792c7450ef11d663a487589e231d247ca47d38fa6096a777c72d0d0d397e0b592589caf1cbc1be4e4d865a0ed41d54e258a52388617586e48f271f4c3c94c2d8a5e30b270dc4351a85221645288850b4a222270bc74d091d3856302830497931a6c34a869f1791382e2518e0e9be31b2c3628b389bd337a485048619bd2218472e4de989463bba6f1c68d0d361a6459e4b33966e2cd459947f380e203dc3f94da3840e0b6412b434d81ee0d326bbc0530405358e2b085f29a2f192401c4d03881a13d426d4c75838e03e48c64b73809e12b4329843a92ff0f147fb46e3807e340a370c6e101ba1b8a4aec2cf01ea24ce37a906690db023c08681bb224520ce2d385ad0b662dca3c7d09103f1105639f875286ff19e4788402d805a0dfc7c643f78f521fb4118437f89461052016c415094600b481542558ab215c2033c5f3030d00b624a84151bd200b400e837f02ca019c2318df11e7d019e24a8de906fe05944ae886d01e6))) (q (q (ReplayFast.packedGroup 6 0x10e247dc0ed00fd0cfe19f871087930f241f440d592a2322497592e111f6249406b80d30c36035444680731e8a254c4b98beb18720e1c78a4c3980e2059c1c38e3897d737bc03a807317d60fcc61c83809bdf01cc6f78ef71d9605ac7594ef782ce05c47824973911a034c06280730402245c6f781e11d96059c78248fb92a200a400e814d0242167c06b80d30c3603547a288db11f601d46b18333248e25ca61cc33311f7243c47d4beb80ea01cc8cf837692a3254465592e512a322344a892eb0b5a24924a8c95101ae034c30d92eb111a01dc03986031e8a3d947978ef702ce22824a8c029003a25440a6499b81c630e24a8c88d1e8a25444b192e3195525464cd89511eda035c069861b1eca3d1444680c500e63e1445085ad1e5e05ac5f58f8e9f0b01dc0398f15203e163c8094f6da0de22324cdc0d701a6186c6b140d59e8a035497280d512c622342d688a081ab266c06a8be325d2035c069861b1e8a4b9c44680771eda3e140f088a09edb03547e9499b81aa2f8c97480d701a6186c7a292e7111a031403a899b114208040f08f6c93372f8c9748f4513354bae7a28962a5d32f8c446874b12a54b9e7a289169e9b3c547a68e38975714841038baaa5cb4b9444640d5911a4b9c06a4955882a2552973cbe325cb16ac971c5c5110d4b867a288da935b03ac0f191a700f9266e39d87790cf21d344cd4951911a180c2ff895081ab3d141c3888d01ae035406992e1135a186c4a9874d13361ba43659026a5c301d4038831b0511254e3018962911b22344a952df8e9a0e1479c49838e5a1c7c1be488d9e8a260c44685b30e823d143aa898299f333e403f52dda43e08a414682bea5b702bc163502b877a40aa796c5131e591fee3b487fa998f0b4466341d38bf6074a14bc0ad052d498e1dd9262a05f1af481743a58d760e923f9c1d10fe53f7e0738fdea5b31af48c352d7822a3f6a8abc06b22ad181e0db8606801f01ac0074bab8cf22eac1bf4869895e010c03e446d82d63cb4251908310d2005c002846ca5ab015485b46478d0a1a0c323908aa5a709147ea52d180a602222f6c3c10bd94b3e1328682a59b197c8c38444a5970f043b752c980c21182963c29b07594b1619192c382520d128e4c2e51ab53cde19b83350e9a3cdc3209237088a472493f52c19dca38dc0b38f129f3b036406d86e6826f3f947ce8ea5026e3ec2285c0950132142a95fc0990bed47ce8f9837a8dbf09c41be430986121b7c38052bd8d6a433a013c3b9012e03340678ce1004d31f635a8735078a091463e8660a57719048d4c74d04ce46a295cc6430896197a3edc0e70fb54ade1148da692431cb438f837a8b8f16cc2e38920a56b44e43cd52b3819a186a936c73d24d94ac60e883e2a55f1d343435071819241c2948c0610299094e1299290a55b0f0c0d54f57865633921b5c36b0e613b0e7618e0d1eae379a955c44b0ac6161a954c0972129384e04c8e129d930f0c09c81ac9d631c848d447ad80921eb2709c419007137b67098ec91bda05ac75852a7820e0562781c315058d384e7098dff02e23c0a709c16502ce384a0e9c51b03a54a96174829e852b1aa414a44d589aa00aa951c42509d104461be811106f14a868c58b8d0c062eba94fc72b0bed1e36063878ca4db1d14936520d85aa4832948c3c3252148361cd920ca53b0bc4375529b879a0faa94cc5690be647bc2fb5297a0e6137a948c23f06624a4294ac74d24fe1cc2948c13906a54a3e56c86031599170601f807c8677170419d528d86fa4a2e08e8730a513128425d8e3286630cbc1988038a4ff0cd493f527b80ea035493d527f866e00e23a1c7790efe1d0c57183cd16194076036901c96bf49fc8e5447782ee11da506cb5f14194a1e82880390276160a8fcc0ad0a112da63978378941b2d843028b68940328045068605140516d62da91f8a50b1d2c9405283822e04643985281866e0de293fc1cb035149f61e6903ca4f701cc06983e306ed49e605281aaa4e70f1c1d1507d8a56133a2dec5b313f9168e93985a30b7a169c59449f5970228c42d38ba489c714243ff84e320f916ee2dd89f4a4eb00bc93049f58b8e27d2939cb6713fe16c458e45a393d6168c5054f1b9bf2128c78d52718d1e1a64551526f83aa18d2359c28d0d6549b63a18b9e8d67134c359526b84c20df2934c417091d499e1448d49050549963488bd4a48f1d1492350d18ab24342931c38d194d495621a9254a4c3007c0a691cea4bf17ec316525d8d8a46c292dc6cf107942be3a490ae8f1b032c30e432986521e3292ac433162d494e2d98b8ea4a316ac2e28a04a41b0424906524f8dea43ba68bc6471a2d2c5635b8b14a28f1d148a351e3a3c6445a926d18d0071491e2ad86050b361df40a9925ea47f111c2c3523d870e457a91cc5fb0c5108de11b8247007148de3a682670c8e121c34352358d6e1432919d05d16a948c684b854aa45f20c43d24bef85962fba916c0f50de60b44877522b8b7e16945015229878e445a40ec48b103a1832913c5fb0ef93fc62dc812f1fe148960978346a44717fc3018b8aa4431b1490f4a018bfe180c500521f8c761aba160c07705814876381827b099548662118492a42b06a40d5921380b205328fcd1f9163216b44ee51fda3fa2c842d389e2a41747c410051d9a3b217da902c61b0be9) (ReplayFast.packedGroup 6 0x2541868de11fea0a244d8899104ce1a344cf49319e8a237c04a80971262348c1888e0f11fd24c67a289b112622644346899f04ce1d346ee80d1019e03340618e2f078e3302717cf451a46389c47f49318d7a09147ea89309c4f237c04a809707d2369c17a82290579383e95b82bc9b4b025404b8da49c0f12a47074e018a3238ba6ecc6bb1bb137e619992a88c3b18746f58df90c3a0c44498cf45133e26a406880cf012a00bc00f80970dca26c412786bd26aa348c12286950d86237c47f82c50cce24c41e2844f08a6109c460814f129e25dc09881811d7d37fe1e28db09bf3452c30e4df384ee1a1a6f5c095012e37aa6eec7231ddd1d2673486531ce918767a289910c3a26c4346899f0e9a1d2230ecddd0c3937961c2832b0bd937766ee827b2725377604a8097106f0c4415e4835812e325c1f146919d520df230ec61d106a348c348866b106e1a347a289b11bc223fc48d83cd21c1348e04b8c96906f3d144c848359e8a267a30ec74d0c3a1d2613380d1019e3d8230ec7491c4e18743488f45013225dc4d489670b2a395426b8e23127d1d2604c85f70e421cac899461d9c0e19a434880d1019a026404a8031003e1d2430e8ddd1bfa389c2f08dc70c3617dc390872b0d0220d46fc8465272e4ce241ac40f0a32126c27c8fa708fd187630e8e068eaf06540f2461d81a2033404c861d06e24a7c95747498e92033401781628e9319a43488099012a00c400f8df31bba38046fe85e50a3e06fc207874909b620d441b919521ea120c23f8d230b16125424d8de51bfe37e42bf84648e93380404c8dfd1be617943a48e3f12ed1d263a480991bfa02546ee8031003e13cc27c8df908c61d5c2334e3d81a24aca703c0d1019e0334061874d1c0d2f6e1de8bda9c0f099c343872d19833aa41c043b5812e0ed466046918d223c4471993151c0e4afc713c0d1019a1872703c7210e561cbc34383611c0e025c7138e3d0762392a98ace0701324c52725c39b11fd1a469ca8f450132392c4c886910d1a24c44d889a90996026404a93990d6e14229ccc031003e24fc23384d71b8e25da9cbc031003e388c267934d09954c562fa931512ed4e564cf838b1c654b9e38f872325cd4e4e35c8702a7231ae4628538f8ace17da9c6c50909a63a429c5c3b723a5094635e845d04a108f6322823d07490c9e193812706894e2634986f6953f2a7c60a53618e661cdc39c8aa926c22e029c3c0fd1a9149c625184af24e14e1639987370bb94df63b48702a4e34df46dd4a9f894636ea54ed271153a1a4c54f5383a3d21a0a0adc10702b54e06103825aa6ff1c341a14fdd86223f729becdad00c64dba9bdd12b10354de627f84669eeb03a461c84f71ee921a60778868a6ef086c7c753758062124a9b9c4f71e194dc602b87f4a6df1cd439b87f4a6db1cd4399873716f54dae3498a22a6d316dc2df8a18a6cf29340978a36a6cb04843b587370e72473c6e14b7b96f22e043468b7c96eb1cd439b8b7b0d261a645ba4b7b8e6a1cdc5bb868f16f54d8e531868d14cd4d860978a308933013424c535f8e9a0e029aec38d22bd4d6e1c98bda9fa70bd47e953598e6e417a212c4250be2061a946c37906fa07349468162a6af0a741d74ff5848a1af47fa5355848a4d4e35e8660a6a311642c051c98a5e47229a7c7350d7a351a9a6c4670b9e118a9a5c03d1ec94d1e0349346a6930c941a2534780d601bc6fd4df5837606cc6fa53458c4a079a9a1c76d03554d0639b933f8ec21dba99ec0610b014cee36286aea5a71af496953398a5e4c8a99bc6bb0ccd4cd608c85f2a6670e1469553318ed606a2997cb9f1456169c5be532d85b209725b4c72116d14cae1668bb58ce22ed27a3c091011e3d1a7e0c5211f814ca6071807ea64f06dc0798c3ea64b0bac14f506da0da2be21fbc04707ee3f7a991c2f10dcd202e0f387e510153d767ae817702d63c4a990c033028d4c7e01e809ca63b04340ac531ba506051a98cc10d03154c5e1df81aaa62b393c2f28e4aa6271784988c5271de14c3e16582faa4af495c17d530d88c600d40a3438f871e41aa985c40f0a3211fa984c03d00f94c1e2e8875aa60700849815305901a2bf23ddc2090f754c0e01a8462960b06d45828156a603059473852ff81220b2c87852fd90461eba97dc0fd038e0802632c0f318c9472e8e581c703514be6029814ca5ef03f41004f198a4a107c24948558cda3c643fc88550d412ed65da847f002600645ab4c8d893e323297ac41923dd4bce7858280a5e3183c3164f6f81da3dbc03f52ef8a221532976c5d113114bae1da8356a5d3092432092e786a21db433044278e5617cc2fb842723dd4b9629384e89eaf1ce47ab484f8c1a062c89c884ea5c703f40fd52e1870e099c3a692af0d0614b437382e507b60ffa96ed0510b014ad6304848a873f0a341cf529387ba101288fc3bb223d491e1dd8249223d467e1c190bea23f0e0c695501381ea14548784fd38c764b7432b4f8f80c6384a74ec6b91d391f1e07a87c69f0b072488f4f6580d24a4a78ec0f505fa1534422880e9e2b00fc084819301d63c160c592b500f93bde27a8b729d67070c2c692a69bdf147c78e4c478a26163c78e4c398a32103c23e4beb821206cc0c546238c4606e44124973837605624a9c3ef0edd25460e18c468933102c24c89258ade)) (q (ReplayFast.packedGroup 6 0x95443a83411b8e439c463461d83b20f944608da1072a230406780cd012a04ac75a839b07c636422bac5750b8f025404b86b91b5515d67118255001a00bc00f81471196229c46288d309ae171a12ac255067a00341a08099005e007c2ba8dc70c3a06440a385c710e61f5435b88c3162a224c34e887e90e71874094834104aa15d400f802f067a06440a3800d0b8e3f5c6e3800d0682388c3ea85c5106e25a44be84d7126d20de2cf86348fab222c44084d71135171e04c80950faa171c79d81991d1518760068341012a187441b81a71b6204841dc8873121e21da439c341001a187441b8db1077202540d381210b3e171431a890f11cd20de43985b3115d187630e8254906b173c31a461d8682025404b904f045220da2bac33d003e00bc0a68835001a02540d38dc3068218744688345064615d469188e2906b18741a0800d04aa0cf400f802f029a02540d38dc3111220d443985bf115922267148948906b171c6d080d1019e02543548ecd068e08a48f586ea8c3b0d04006861c8b8f026404a87d51d79095600683410b8e095430ec33d003e00bc0a68095034e370c7eb42558682095434f86930b8e20d430e8dc7067a00bc00f814711623f5c4548129113621fc44c90a111c22224440888f060922a645488bb1172428447088ab1166135c57a88ae916322c444588cf82523f5a442c453119e386241ac5c70682095434c800d11263f5c04a81210252069c45a45c786821d3c2e388351109234644985bf1289171e1a082550d3e1a6419e802f003e18740a385c7112616cc4ab45c78b3e327c2e3887e91871164285461d86820954349800d012a4d0c0d38db102420ee41a28323068e23b489e88f684ab0d0444f88f3001a095404a8121034e239212acfd7068100364bb800d0682227c82a895e801b240c4bb800d118618741a08099012a1a6434f869304aa224c49388d1128a113428348d1a3da0d0212acc9710fe24ac491864114a210ac22c82551239230e1a088d90d321a7c34988cd11864284468400d92ee240c1a0800d11b21a6434988cd07f74b4c468400d819a030c1fd81f9001a04841e291ce801b25dc1fd80cd018607e40068345064626a447b487b868225c434c896a801b0d044bb861d001a21ec474893d0d264b4c49d48e98682135c4d1869325a6265243dc34112e21a4c969896e801b21ec1fd834112ee026404b88e9134600343498267132923a61a0897711d23f5c479c5b312bd23a61a081d50d2623a41f692d3121923a6378917290f725dc1fd861d03aa21ec44f888b1102226c26b834507da1c3437886ac87f724e40fa88e907f6007c0178903028e25dc1a08dc311c2239434f887f025222a2472c89f025222f2470c5cf193d0fee00f802f120624e40fa81470c3a026404b83871d723b547718deb07ea0fec1d68edd0736239447084d711e523a600f802f120624e40fa814712ee026404a88e9113e24f445e8129070e3b8c27b8e7091d324e40fa861d03aa0d0434c8893116a25ac0948345218e0c8449888e892730d044c389810d3225e42a08938930325dc1a0889f237a26024c3c0cd0186080404a86bd205525de18880cd018637840fc83c51b49253e04a8097057924262e7858284ab16fc12a49078682242434c89129207187406680c31d0607e41e191cf028604841a0894f10f6241c5348902929f187474180cd018607e41e191cf0242050c4a781d52535253e1da834111c621dc53488e491ef0d04474869911ed250e34786991331237e1dd919e8c3b0334061861d03f202642fb872f0e561c8438c85f50ee600bc0b18dc70ec20d0406880950062007c04b90911bc20ef435f86bd08ce0c3415e838725c20df4249827111bd20d62d985bf128518766e3834101a2033c0668099012a00c4017801f1c7e17dc0b187210e561cbc41a81f50c56009c1f1861d24c21db4284838106f647cc13382770cc2124c8ac846711bf21842668b351255187606780cd106a07d4018801f004e0f8c04c85f70e5e1c840178163070a0dea1a0c61d1e8a0d0441a89769183371c04a802f003e0524956814c8c2b025495643419e8a185446088a50c3a261c1a083c3129e467c090814311bd253e1e191d091bf37244a743419e8a18544608dff0c3a03340618201061a3d1430a88c1019a030c30e8201077e330447f88df0646025404b82bd0682473a660c8c113530ee46fc46159e8a26a47a288a50c3a261c0ed80cd018606440fd8cc1012a025c26b893f0c2a367c1e086bf1b25367e0c888a5005e007c46f814702523ad230ac8a5130e076c06680c3032207ec66085e101a200bc00f85e5030223fc1da88df028e04a430a8eca9983064404c8095005e007c79d81810faa23fc1da8146992f026404a844f0a0d20d606880cd0132481230ec61d01a200c441a908b215e124a498c3b3255120d641a8e23127e26a404c8de112621b0464b85f512ce17ec7924c979236025c4bb84d71982325c47f4cc1879a389a498cde9106b24c441a83bd012e02546cf89b113521b141de86bd0d7e264449f90f925c2135c2138976906b033c06688351981389e3608e2721f22642713c24f1c4d330648d809722fa330447f4e0f8d7e417a660c9a913620f341d1874512cd24c630e80d126e9104601e8411265118766f2861d1e8a24c448d838700f2) (ReplayFast.packedGroup 6 0x39bc07a88d98dea21ca12dce6b1cfe19c44688e7b155a39d424d840b121a39f428f847f105a43ec415908304b600544a848d191a221547358e7f001a03f403888d91cee14b43d88e6d05a6083c4ab80df042e072c7318e7d1cca1634924894892af21547358e7f05ca39bc07a86f5117a083c1698e751cd21d2402782fd1ff208c23cacefb0cd240043f887950461215642a88d1955a39ec02b8e7f01fa022426088d91ced215673f8e6b1d0239d44ab88d11cf612c445e885491a33a044ab8e751cfe39ac46884ad10a9234673f80fd1a92130c4688e7692af39fc37888e890ab39a43a488548d4745b43514931892a12d424684171ce91ec629680fd00e2025c74a82eb1ce6037c10b82d90396398c73e8cfd0f621f3c87d902d12611ec63d88e7b0986422401291a492970034338866d1cee2d2c740494984be444476b49458de641da49ec93d1cc5250e08d928a927b0dc4739493ba21201fa49cc4a91cfd24de28a91c0926322f4734492b80e203fc06f4927836e0b3c42c492381220b548cb4451816602f428985110a2a145c73b8e791cfa3a0404c8f1923921144737491da212097220ec41d19d5244e73883671cc5243603880fd155a072c3158e7525ee243473b840b0a26125c73f800d11a214bc06f82c905d60bbc7368bf31cd5243626187b70eb2177a483c4a11cfd240e23f88f78ce239fa479c04111c523b628b8e8091c703bc03f46a18d4211fa468c8d91cf62ab473a840b1d0222bc3778e6f04f6234246cc00d01fa2364038851300de23b40098019081e39e447988e30a5223dc3388e6b05de037c0d881cb039239f4739862112ba23a247bc0fd11b201c428984810b1e162c7318e7d038e3aa48e48c931cca0bbc7378e73037a39ac07a8f2a91db23b4479ce81115e23a2476c0fd11b2144c471847f08fa19c42c7858b1cd6398c73e82ef038e14bc75448e3801a03f446c80710a2620b48ca90fb107e23b44738e6f11c62392476d195107e2364289852f1cfa188447288e99cde239e13f8e7091cb03d437a855091c7188473e81cb01be0b2417582ef1cda39ac107867104bd23864578e7e91b3128c24f84971bb639ec5568e7491a70d9c73848d18cd639d43a4849b19961a868b686a0919b486473b44258a4e1092465c3611ce1231e048900e918b426412e48bb801a39fa40cc66d20021fe440c88c50d5222ec73c48c58a2e2b52460c6f11182230e0478e6491830b3403690ee917b09f473848bb915e39dc85188af1cee107c03b866d017a06c400682cd183e307473281bb037e398c73e85f11e32058c010929504ba1fe4213884509e61f1a45cc3631ce1121e33482cd0ad6003403c82f5183e307456485130a2e145473b8e811cfa01dc2288e670206324c73988671cc6073c2438ab08ad7000c0088d5288a319a40e5852b00ee19fc7358e7f059a00342b580df01fa376c25d867b1cf21144558467b8126144456444519cfe03f46ed84bb0cfe39ac33481cb183e307445c8e73090e114473a932d221219ca243c487001a19ec3348077265a44dc3cc807f0076058c08e9294917303f42958c1f183a18643c684d10be211441b787b88ad739fc33f8e6b059a19a41758e6d0122083c8008b570ff221142b588b58a2222ce5588e788ad7072c29584950c36187c37a85110aa639e427ec4f32241114620b8e6323de19fc73580771cfe00348e48e6f059a19ec33e8c1f183a13f407a856b1ce60704228456b83960bc44a983e306661cc42f890de88a319fc7358f8d0832149c60f8c1d0ad611448f7456b9162376c260908a88a30d7c33d807708320264228844d252a04742f8856a9163398c69e910c915f1bcc16880f505fa19ac25086f301ea144c404880f232a211466584810f8e1544204840f0c0613cc73c91ef1cf9202e73782d101ea128c7e08e6b1016212e1378e70901739bc73f866b09461bcc28980f51cd2010403f8d390f421e8c42588450d4641bc2a8437f86fe39da3e5c7cb07ce06dc40548ad892e128c72148ab86a242fc02f8148915316fc2e28b6c914f419c583489f9ef238340b78efe913713ec27a8e78913303bc60588729127102c665415d836a163c0ae488f8a26189c24f85509117041c8ab48898346053a440cdd71b7619e469b487f80c6119a43dc0e31b31053e02c814e90eb017439a873710e921de27a88730d5220f436784dc90eb10649bc487389ea4bba2ebc61f0bad1f5607784b90aa21a46920807c8c3b187433686711b7d187669d866b1a51185684b854c8b8f01749b74575984e003c2acc01708f90fee2ac85e8876b015c04443418946125c723425586360a2a0cdc1430335093e133828883370f0c8e7400d868209542ba800d0336236434983fa8337093c00640d184924cca006c5750682034406780cd0186171c43983b511ee187443d87d50d32227c30a88bd03020034090819b12260e34195874d04ce1a420cdc1d9033500362ba861d10f621cc1da88f706821f5434c8615117a060400683851b351856439800d0c291f561a08e11112518762ba8873076a23dc0068341012a371c46081a70faa237c48388750d3222d430e889290eb025446081a7113e187445e48738aea09541a088d90d3223323eac34112961a644a245c78682171c4c686931315171e4a183408aeb00346ff85750b8e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39ac08e811b0066307c60e8b570cd21ee473b8981118f06f44818105006a0e6c4638b89831e14645b6c5e1030e39e25abc6eb13512d2e73c8edb0736260259ac8d11ced2c562898e7695ab26a41c48e65037a234c735806d011e047408d8903183e307424585130a2239dc73c87b91e3126a61c489a89303260473649a99d02234c73589a9159319b473f49a99cca06f41e388d31cd6046c4818033130239b428b88c693033c8414f496f872a0a7a0afc15d12a2055c0af8e7d0b1e186c73d862b12de399a481c90312be39bc1678980921b00d4486499982be421461c4903859200a4017815d1cd60b6c1668e811cde240c18386e6920739ac1698e6d059200cc14f82db1d0214a473c852d1cee103c2978e7d017e04141ca8e651db61f5c8ca8907120526360df8e64931705740b14973837224da1b5d20f1cea0e240ae8c1f183a25a473b8513111e311c64686f31cc613cc7408ec102c639c419b811d06d525a624a8627071239fc37a84fd0aa5226e1c48e79113614442a548bb8a5a057417288bb125522ce16687951cce03c429681b500da130c4598669091a301c3db8409082e39e473e8e751ade34fc40d8b731cfd22ce16680f1040e097c3f890fb0fd625a473e85151da6024c45949698a5a2ac47c6908b1cf239d42048ef71cfd252e075829582ee01f212dc2d70529003e007847c82ff39fc17f841f082e39d4283889b095a276a0aec25b1bb605fc24a815d133239da12dc17f02ba39dc06d84b9095e252a0bfc38902fe145473e825b131a376a12dc17f0a2239e40ae8e7704b639ec337c4c31561096e0bf85151cfa074473981cf1cc6072c7338cfd0712189c0b6898b160905fe1c4866f1cd606c40bf825b1cce25a46ed88c312e639cc0e681d11cc633f473e862513522b2473d858d184e056416d87d1109a436c2e54ac992d2376c0ae8e770986266606d80c7133126a6461838902ba39dc3378e6b0362031c0b693011cf6130c6a4827f1cd23ef47374973871205fc4b949a3898626668458995804a02224c5c3e711d125ce3378e6b0712230c0d882d9045d25c60b68e7a92d3230c12d8e67071205fc3378e6b036226345648e7d05b20b343128e73133249143cf87e507d207a23e6c8450a95096e1c4817f0cde39ac0d8825b0392376c7328e73011e0b64564438981de03cc4b4417f8cd2057473b817f1bb61e5473383890982130c73f8e751cf6189c3e6815d1cee3c643378e6b00da06c473c889b081a152c41f883b103e216477b82d3059a39a473682a11cdd0e260ae8e7701b612420bfc66902ba39dc0d880db071225c42468c07082e39e473a809302fd0e263378e6b05b239cc4cc89a3071125c6334898b1cf625c473f8973000626524c5c15d1cee06c425f8e7500863d943e6c093131505fe0218f6482bb19bc735815d1cc6073473982d9038e399c07987cd1bb6128c28987930cf23a040ae8e63038e399c0798e65011e06c43378e6b00da073473982d9039e39f43e68ddb094624dc376817e8f9b19bc735806d02ba398c0e38e6701e6144c732808f0362073473982d9232e46dc3e689a891cf125c64047cd8a2605747318e65011e06c43378e6b00da071c73380f3039a39cc16c9197232a073c73e80db01b2125449b86ed15aa39ec2c584811ae619a43748e8082bb144c3378e6b00da06c40ae8e7b0f9a399c07988e70b2a39f40e88e731cca33f416c808f232e455c8ca91b702d6376c4d48ad5892a131473f8b891ce926a63378e6b018e35244d448e78f9a399c07985130cde39ac03681b11cca023c56a88e7232e4654483848091cf19bc73582cd1cde1f34733851301e611b44734ad58cde23dc73547cd8a2619bc735825b039607246ed8e651cfa39cc07785950f990576289866f1cd6163c0ae8e6704b607246ed8e651ce603bc3e6415d8b1e127c289866f1cd601b40d880f30c4e05b40ae87d122d2483c422884d08fa12046b9888f0b96004c8cb82cd271105760b6815c91cf239c6ed4a69892239da4d4cda31cd1268e8859244933307240e68e6702d6398a4b9c66f1cd6263473e84bd248a1e648c091531ad639cc0e68e631cca163467e8972932b25c43378e6b00da06c4461914c8447088c14f498d8cde39ac0d881cf03a2072c7318e731cbe399a4c5cf191cf119be0d8866f1cce1e540e581c91bb6399473e8e73011e39c4139826f1cfe39bc73480ed059e01044bcc4bb12f119be4b5866f02d6244a4c3c0f101da25a673387951bb5255e168895690972b8473b466f909639a44b487491bb601040768e7106ce398c3378e64871307240e68e670712398a4c0c8cb1ce525f625d80ef12f314547b249778fa2483c24049719cf634f40bb81c71ccd25be0b5896b8e92376a4b4c95f1cdd0e261c48e6492bf09cc73849578de20c024a5ce7b15c239d240cc077001a037c68282ed05c639b47358e6f0122083c4a580ed1e5612ec40c494981de3d92486c67f11a314b424947d3895219c43e94855878242fa3d8c101042d1376288840d09b91e5612d874984ee39c212dce7f01fa39ac42a88d11cf62ab412d8e7709861ec48448d491cda009401d8e690e92083c3ca425b91a239ec4868e7d155a39d442a8e6b1cfe003407e86710936102c28f847f105a465487d883f200239b4175825b1cc6085c2948e7911ce) (q (ReplayFast.packedGroup 6 0x2dc6ed815d05ca037c1c4850f0a5a14a473b8e791abe20b487d87d9008239a41368e6b016e1f4c6ed44878072105c20f8e751cf212b443942df85a2465a05bc8e905be02cc0ae80b7031d05fe1668513094219c4472883f232a46dc61040b7859a261c73f87951cce06d405b8e770a2612845da40b7890e1e5473381b51cfe261c05b8e7b098622d473888c104fa3a044598e68816f02dc3ca8e67036a0b340368e7f0dea261c0068071096e24dc73e817f010e1aac28b85111d0239e464989691ce64c1442146ab859a01b449940b7859a39fc04980b7002239e420f85250d5639ec25b88e5107e46dc60b825e8d57024c3378e78890f230c3ca8e67036a22f43ca8e670c4e39ec3128e7d0c3e261c73f8e69040e121c73b8f8d0a56130c84585d90c0f10842c344878a2619c479542218a26125c5c140839cde1bd44c3852d0a4a3a0473c84870432088473480831cd9121e2928e790a5639f42968e81130e02cc249896b0976121a249c1c3038a24f2243c06901260b4428789451eca34fc01d8417043d0f5e4af852b1cde124c20b8e750086107c73c83d71cf612e444c86f51cfd0f5e7c688191cea3c640218e791cfe257c73786f511310dfe1669181236e24e21b5c2cd130e19a433d8e79090e39fa107ce63038222c20c7c1631cc50626059898a82bf057403a87a1101a1e64034800d01be47a417782ed1cde3a0473989870a3a0f444ab40b39cca02cc73b8513011e057c735818f1cc606ec1078e6f130e06243348903045d083e1eb8e81031e398c0dd808f016639dc4818105005200bc0ae82e50712083c06f892b0202376c733816b0a26455a107c3d71d02063c73181bb011e02cc73b806b1206143c294852f187e39e473e920f081e1654483847c831302cc73b85131cde0624739898707ae3a040c78e630376023c0598e7712060414014802f0f06165473e8ef319250626107898700660dfc1b5818912de39b2107c98707ae3a040af8e6b031e398c0dd80b31cee240c082803501ba0bc41758e731cda0e6c1078b8906d50f5e0598e770a42057c7358679031e398c0dd808f12060e24117415f87120dfc0c78e630376023c0598e771206057c7408e7104ee39fc6ed866b24ed057e047818f1cc606ec481806b06fe122c84180b31cee04144a88e7d0a5e057a1bfc0b3162906260598e77031e398c04781bb020a240c3c1858f1cf6165473e806b139e136490391390c0e0f5c0c48e6707ca0644355436b816639dc0c78e63011e06ec08289030f06163c73d85951cfa01ac4e784d9240e44e4651839b15ca064430383e50d56399a16fc7491cd50a663cf92448167063c731806b1206041401a80b30a1e14ac292852d1cfa39e474081c301260e2461f8783108a163473d8299091e125425f8e751cfe1bbc4394299816614ac73e818f1cc6143c0e18389020a240c2928e7901261e0c0358c3f108a14b474080cb004212240448ddb1cfe12ec3779182816700d4059908a82ff1e540bf816d1ccd02ce0c7849506fe420c3cf836b1bb602cc73582df1cde1eec69e84bf053239d23ddc98724890b7e16f85170f7502ce1b58ddb06fe420c3cf87cf21f61254481893912e239bc05982de86d70dfc3e88845092a1e5426084c31cce39d473d862711360dac73782df117623b24b8c4951206243403f493991f62436003825686ff063c731837f118f06ec732437f918e39cc24a818f1cc6240c08280350052055c1bf84931bb619a40b58e671ce20e2422888b906c239aa463c495031e398c4818105006a00a40e08157092619a41bf8ddb02d6399c22883891172099c73548b98ad608ba1bfc795098625c473342df831e398c0358903006a22e417082e305be39ac7398e6d038202441bf8389232d22e60c78e6312060414014802f02ba037c49580e10202376c733816b036a055c8ab908300061e7c03e8819897639fa3f8c95f1cd51eee4868e8088830404733816b22190dfe8db8c1720010a663398e7e841f1f5c8db820f04ad063e01a818f1d020a6459a88b9031e3a041778e6b05d639b4107890306fe23dc12f437f9172063c74082ef1cd601b473282f11ce60bac736839b05ca39bc4c3881901ba023c4818105006a1fc48db91391712465a14cc8b9031e3a041778e6b05d639b410782e51cde261c1788e7301ba399408e811b1206307c60e86690f7239dc463844104bd063e45c87bb1cde0b7c1708e6d1cd6063c3f882990cd2400214cc18f0fe222e43dd8e6f05c239ac16f8e6d041e0dfc45c80dd006a124a0c7ce6511721eec73782e31ce60b7c736839b05c239ac107881901ba240c0828035235a44e414c818f0d522db23ddc7bb1cee24e473588b901ba00d413284928f7724e473587bb1bb601a473288b905da39cc1738e6d130e2064064808f120604140ae8521139e355c406819113020f941f381f91ccd26064c389571cfd1eee73288b9127239ac1768e7305ce39b41cd8e730f2a399c1f389870f7609c473449398a2e20644c388c11cfd206645c80dd019239944818029005e02c405e81bf036606f473e8e671ce6324c3ca82ed1d02376c73588191cee24e47e0481982ba206473f48d39cf219a478c48b991a622e473948d39cca046c0828033078e26a456a90f511a614bc2948b4b1cf9234e56a90f513520e2473283c711a6) (ReplayFast.packedGroup 6 0x4d023f8c0f90fa7016405747bb8846123a041c08317921eec34e8697178d1eee5e48bcf0c9a2f2493247ab912614848ae4795809203940ca8d1b03151e4e6478662802304fc00847838ac646a2363d2cd230e323c22291de8d131ae4867467f87820cc41ab46738cc6199c396876d06ad116e22d85868ad703ec144430f861e0a1226dc3c50351124e330876d1a550e0e1dd832b223e0e0c8fd83fe849b10640c34011849a0042243c73126be04740b14451806a00940a34441888204ac0978a348883292c0948a84871320cc1c485bf0b8a2d8220ed36916dd104e04c85271a950f5e533812915510f2e3b683fe871320cc5ca88330b722d9a1b5cb870c062ea21b4d22317590d962c385da86b70d6c50e89ff0b42282a1aed2c106ba3ab40ba8df686bb05bc0b48de686b70d6c91589f686b716dc7fd42ed877e32e2173c08d059643ba16fcf5d113d097e39c92ca84af11342c44219878630da107c7c1026908160e8861a838b09340a28356833f1afc8fc418f8e5a1c7c1bc41898a2a071442c415f85e235920aec071098a4a1a0aac4ff09dd033e07882de817b014c69340b78a2a03a427b85e503161f7487a84130f56136c004809e816b03cc68a40b38d7e1432041cb331a8a378c5a1400780ba384a001c0070fe239c40018e7f0312398c05b8ddb0166399c0b5808301c202d473492430f3244dc16c8e73017e032c60f8c1d06ca0d6c9c087d30cd2233205ac003059a09e473740b381060404003ce6f00060b3c73982cd119639aa001c003017a0624731808301c202dc6ed80071cd611040018083018a02dc2288102800f144c73b80b71bb6145428b8e7d1d0219fc1eb4003800e39ac465800280230cb49754007800e39a41038bfb000e39a405b8ddb0082062404180e1019601ec69e822f0d56212c73a40078106031405b8ddb016602d40088799045e39d400387f9236e43ec90780cf0122024c73693771cf1033e05b8ddb01060624731822f1cea34f40708069232e3b4c0aa8e7d1f1a39dc2518c5d0d55001e05b8ddb00221e641178e7500c6095c05b8ddb045e39d404180c5018602cc102800700721aac20b8e76802302dc6ed81891cc6020c0708069226e004446388588023004412b40b58312398c05a88c7019e39bc0c48e630106038406580b71bb601a442c9197229a40743cc91b7000e491412f849508ea19a453440b58312398c04180e1016e376c05a910c819f0624731808301c202dc6ed81010d12399a001ce73000639ac46181891cc6070404180e1016e376c03488590f32033c1178e74819f062473181c1016e376c04180e1018a030c0598c1f183a39c41ae8369019e39a402088191ec9033e10c841c800706247318e730382020c07080b71bb649640c48e631ce6070404180e1019602dc6ed8d3d02d6399c0808e6f02ba39d45708e770946033c001801117f623ea0aec043045e12bc7b2879900222fda041c0830312231c7314083831e057c73b8389010639ac16680b71bb6261c0ae8e75008612bc7b2856b0126234a0aec2e71cda025c0c7815f1cee01dc1c480831cd60b3405b8ddb130e01a40ae8417041e465c0498e790a4a037c1758e81033e19a42b58265892a2ac20cfc0831cd62b240cf420f82be39dc132908b04ca057c73b85251cf2024c2478669041d0b9e0c78389010639ac4c38cda84cb02dc6ed8389010639ac24a837e845f010c25788e2841f063c1c480831cd60b344c3822e831f145473e8389010639ac1668987016e376c0c4818f041e39cc0af8e7700ee145c2888e811cf20264649418f831e145473e418f82be39dc7c68e75016e376c05e815f1cee0e240418e6b0a2212bc73c836b1e310556059815d02aa063a0afc389010639ac16680b71bb6261c251851311ee1e4a067c069232e3d948db890c81070e2417a80b71bb6020c1778e81019e202c73b40cf819e020c1778e8107120bb473982e71cda0b244c380b71bb639fc25d83cb04ca39a4603815e819f020c1778e8107121bcc28b82e71cda02441768e730592033c03a8987016e376c24a83cb1cd208644708e771cfe121c73e826b07ad121e05b8ddb00d202cc0e2897910b200ec41d8486879702440348041041201fc3cc87a1239a203466791550f060bec1e586c710b1057e10c8389016e376c04182e71cda0bbc74082c901ba033c03a80b31cf21aa40af86731cea018c01c84171cee12a433582651671020e03a838905ea02dc6ed815d1cfe003425d80df010639dc4578e810a5e14a473e8e790926244c2ca89991872001490787a30d551e0e16582fc8e93010c257889887130e2473746ab8946238a1c4c3891cfd19ee67788e287131fc41c4800d02ba19b43388e811cee0b0617282c0871319ec05b8ddb00ee39dc25480751cd60e243558e6904f239c2355d381008224ea33dc6ab1d02003405b8ddb02ba1d243c18e6b0d0a0b6c33d84e101be39b41c482e30122400473991b70f2a062473181c10a2e22e23cac0b71bb612d425e8e751cf63e3428b8d6b1cf91e0e13387498fe21aac74080b71bb6057416d867b09c239b41c49001226e1e643c18e770a421d223c1c0b71bb624c405b8ddb248a01fc02181891cea34f420b84bf091919ee16d80b71bb6143c1c487491cee14ac2928e7d1cf212ec4c6867a8e9312a43c946ab801a))) (q (ReplayFast.packedGroup 6 0x1dc01684cf125d10567a2910281af035c014887c81af00a439f802d20a6247a062c1430b1101ce1e280ad0d7e0b1a014c07700e2133a00ec90500ee01c400e8029110603142e784cd02a2007445089050052220c2298891082a225403a807322a249ea062c88d003a0544450807300ea0ddc1e390c5110d00a600e81511142410c443401d82a201dc03980710052007406b80c50ada05341ae8ec31f3618ac30d88db12c604bc7568ee10b2a3b9a30dc07300e20074014856d029a0d742cf917520aa2322062c0d7120a054443c807300e203144a680d31eba245a062c0d7120a01cc038861b018a0b7c069c5cf01a9031606980c500e6241410085cf00ea260493d858122a2114c39e87550b6625544ac461b80e601c4014801d029a32241ae40d78c3601c40398d4502a2035c4a6861b1eaa04846e089628c3705444a0896302a2035c4a0894d0c3604846e0494181ae3ce439d87550b7e16cc4a0461b81a603144ce81f881af241406980c500e601c406b820103f2173c0a1835c81af24140a8887901ae034c039807105be3c3c2e7888d03c23bfc5f189630b2a186c7a64be380e601c416f859f17c63ce2482c90502a2440c43e807300e2351664482de975b050c1e185870e5e0d4a48bc07500e6306c1bb490580e601d41bb83c703aa0fac43c49018baa035243ccbad1202245c39e89051a8a16cc43c4d4592021d5448b4bad9e8a245c7b689049203240403885d517590ba617487288683382c1a08e5098671aec7df444f889e2942613c0350052309c619933299731bbc37a8ffe952f1f0c1a64a8995d21a6c55b4575951232e454b4013882e1304065908a801f15d4009800e9a7f17c429392a292ef25dc0ac4d3d8a42120269cc51109ee152c699d097014134ae2e78588871341442c3435b87120d6a694c7610e62349e2b485670071348e81186f31fc9346e28b86f30aa1345e31a81cb0c592e0e5188ae917062c4a68acb7119fb2f145d285a1170133be37786f31c6133ae67581b303763bf2675cf331df123660e190128b7b16942de47ef81ea12b446c40c191ce1fbc0604cdb812e3e523dac08f0f69333e0479126998316344c64cb98c0a2a2a656c4f50d59327e02b8466992f11044dd8131138d01ee01f80eb02e201ea62ec0910596465a625c33b166216b44f54ad196722b4461c4c378d7a1b1a613c3851339308639785630aca08dc10c4c1f8676282c59485c317293076391872d0d05305e06580db03f1302e2948ef097f714a42754bf78eda3fcc1e283b714760ef45208a5514ce0f343a283a314c92fce2b2814696eb15945ba43a5a6a21cac1d247e98eda3aea118c7810fd208c25f5c31108d10f8e1f182e322350bc617883e297930d3415e4bb5878a1dac3b3876d01fa1e3a5d6c077099e24025d4c08320412e2611a8243007104ae5c49367025604a45434b8993fe26f409889c887af0f5c5184b87864647d25c1c1d925352dd6055814696df0a7c15e42d585b20b547d04b6d83264a6a5b3c3cd07411ca6391871b0e521cbc111475783661d5a45ac1b3116922660218898911f03cc447434189420d02272c4e5271d2d86073930e96af0ef49ad4b4b81da49123e3c5170f8d27de39589f68fb706f43ed4b398a323e7a26ec4f509b923ce25d88f2966b1afc84648e78a26239a0e2c3c103892cce5ba936c9657038c9844b1f807a4ca258dc2e31f092c662948fe2962b05a47594ae58b1637ba56ac19317d5007e018801e8b5f1ae42d747f183461fc2564c71d0e4a1b84343852d0ec2428c991802a954f36543b090a300552a4603892d48e873f1c3a14a698772474a51ac517245921b6035886c93ef159c75840278ece06aa00fc01f004d16be1de8f028b4716bc2d149cf866a4632303c4170c0d271658f8603165514265588508935303e440a499980be42da3abc0e50ead264e0a3814b00c223aa4c6c1bb2639262e28d84f50c4a340c92d8b0a88c7017420c84ff08c5261e0b68c4a9127126c44949818e42395a36ec6b50dba122489f48ad9302127c45649819fb212ac25c8e4092f3050409d8d1692e31aec227850492df174c4c4496b8d724d624b4c6bf1dd5257e1df831903e2101a4abc4d11852133a278c1cb09e125161e29390920f241c553493d8a0247ba2f5c1810bd5241e4838a90927704840d442ed870e0bb249ccab10f8524de133910e92670f3488b49318d7e4202495c7351ee5244e35c9090921b04ac4c94907a0aa2712481c6bd077a0c3488e48f7877a457a2ddc5bb17aa1b4c5eb45bb8d8a1b2c5e945af91ee16bc2dd48f791ee16cc2df8b1891ef27742d289de8b6b16d48fe8b1b13ee16c45b048ed870a052a474c101040123867b48f0702d63872469c5130a992336024843925fa027a465d37f0cad231e26983168f5701bc3d5418f831e1a0a461c319080d10a60a0857f08512306881887d195616cc48f48b985e2074445c48bd8a5e4a72236c51308d922ee0da81e4917306ac98b8fa2902f05ac40b46f98df21dba45ac1711e2911163968337066a11147c448b388a2192c8558023028d22c62279336915f108c845489f819232b21a7c34f1a59226e32980811eee10f244cc4b30c46469c4a5484b82e631948838c2e9067146c699482d835601640d4481981263802405c32b1eae49323fcc3bd0d72) (q (ReplayFast.packedGroup 6 0xc663a680710d32232439e869d04ce0c642ce8b271526282438390e516c9167682a859c8e0f0cac1c2837906fa07340b18115023a24222cec31900e21a646f289c686330c6403886990e0e366c2ce8acb06464b0c504470786320cf40c8874d119201c434c869d0b3a2c9c57c8a090252076438385bf16ca309c5c590c7147e2b2a383c699119e28222cec0710d321a744e680710d32232418c833d03221d3439e8cab0b3e16f42d98c2714261c1c4e883330c0a156c13391af0efa1b041e390d926be11ac0a9859c8e0f156c18c8d4111910c6646480710d321a7400687071376294c18c8b268e0f01c434c869d1376294c5938a09195616fc5b287070d821cf48d9869920da1dea4ddc0710d32270482a89ba938301c434c869d1382273682a89e893831a64006923718ae167c2de85b31b561c1c50986c1235d26de29782e501bd243622a8c98919301c434c840119551c1e133874d001a4364341872b12f2160c25f8586880310045c985b3143510062e285ab141108de82a8b6480e301c46d2413d827a00e2038c693151a1d3434f8401001a01c43838a4f1646099c1c38d9b246e2b1c11b8d728e0f01c43a6869f08022e3c3a7800d04ce0e1c6cd8707148623244f292c514e60cac11b890d13aa2cb2486c76113ee3d5a383c38704ce1c1c4868d9b195616cc50785eb139924363a68a570c0a27547e386c118391c1e00683870e9a099c91b82371b36309c75789b70e0e27044868a808e0f1c1c2d985a513f11c1e6cd8707121e2afa4dbca49146626dc5c38a388bd7156c30285ea80e310040388a4f15ee28140ec929b158e28fe60d8f2680e301c434f8c3693ab18148a3837880e310046f28b97147e29b403889d4972f2e5c62b85b3141e24cc4e692291e4d063e3a6818e972f1d342008b8f1bca410c5cb8c278ec21cdc2e7890b198a264c2139282972f41544fc418f85c60b940c74401880236943498a8d972e1a4c82a8a1e880336945c78a8d191242b218cc3bf03ea0e1c20083dd07b60c642034a8d971e36846d88a8d20aa2bda546cb8f1b4236c439e8a8d23420f1c6af83e8951b309c65585b3151a2b1c1e6832307d605cc1a24db18d3e00344fc89e5140a27542e792371b56283c49991ab139936ae39b87610ac236ac4e78141130136868738da086330c6406f84891eb624a486c4da1a08628125c7cda1171d09a613492ae984f1d341e1832b001a309c1c28267022136ae39b87610ac2273c2c38455089a110c94c80389b4b288c82a8b989b4349446554d9f898a161a187c087061d366e1ec83871e8536661e3828d076136567ce82f0846f0cac46f82371b2704541be4d918c063f1a6b9ca8d06464b0c5024237846e447a5c7cb8f20aa285a6b7c1f7118535ae196838d0bd92c861dd935c938b27142ff86051641359e1e280ad03552f465e885829acb0c34979904c9abf1bc43bd4d5b8d8a22826a9c3bd0421352e6d38ab69a932d0c4f48d45a0aa2c9a6a0d25f0bd534a699a89929a4f047c22d803886af0f042c383570aca158c11b47d981de1f62060d0151d4e409478b80c120192b462f28ad09a0b341427b84f51d3d341680484fb1d45336e11d891e9927243c53c4c8f835e451403948c1878a2302625c2870506311607f80889193232455b47838e561e0a59bcb37186f279482a8b22871307dc31a401d803a0e22610c01d19b5307e00e8d2897c700746934999803a26625e8c01d18412e2600e8b889757007461b4b1d803a4b324bcc01d12f110a600e84288f2700743c94445803a111233fc01d0cfd104e00e8412901700744054007803a001a587c01d1f1d057e00e815e961300749c54abb803a4a5255ac01d191d2ace00e92dc94d300748e446c7803a1b1a4efc01d14d1268600e8e1284a700741294981803a4a1a198c01d0661258e00e927e846f007411b4339803a0ce2270c01d09c1256600e8d5a92ab0074682494d803a35024a1c01d1acd0c1e00e830692830074584492f803a3112494c01d192508fe00e823e81bf007406f4039803a00e248fc01d20a1245e82189de920b1afc12f49018e720cac45748db861a01ca464cab30d322ad2460c6bf015a0b12450cfd30ded225626b90f89123156c834488d8e5e17da443cb1d24aa2cda441cc4b183d0a7600e8fb90be60a74693414f803a02540a7803920a221f6223858090f31fc40d1814702960464865473f808e082404e8bd1161d03062ca80c08c37250c0b140718b66233a00ec071061a007220ac40b087101d62058baa80e301d40388415051113361c38288882b0e1c00e438b877e26821abc4cd06ad035e0a184cd043103560a182190e5e160a069d0831e5901de89b879911f500a60868028805b144c23e40298bc2062a00ec02d003a01dc014859f01ad00b60148415003b00b4014801d01a600741c588a101aa2534097838511b503560168029003a03544a680292282258a069c38501a513363978586805b01dc016892900523d14016892f082b167c81843918d7a4d6203bc4cd00ee105206ac391120101de00e861b01aa0e44446807500ee133434286c12386258a30dc4cd0052167c2ea85cf12c625342ab92df129a22846dc88da899b322401440d798ae2562014c0d7099a00b401488c0899b00b455d80291251035e06b838b8716007206bc0d700e2) (ReplayFast.packedGroup 6 0xe9c17442c58ac648fa148c7670eca0b1c14882c4885315ec214473d8a2221da37dc06919f11b7e020889a85cf01bc40c40e781ce0b9a36ec73910151b4e19588aa82bb015c0ae46c7837e213a35ac0f1124d02d60dc80b48d6703c43e540b7837e02da358c4bb24e11006524932e8633144c646429783724d12129c2530801090646086b3052d05161c68855028a35ac186824120360c622f6c6b904210a0616390fd058909062f6824105023c2c0448e5901921ca234bcdaf141e13aa349c06108cd0c6612083191cb10e1622685de81af066c06b842d04310df6195874d070a099c1bc837d039a0eec46746738b06168a225c19b08950cbe197813d08b60cc2331c59f0c6a0d6a31fc35b0bb6408230bcdf30995171603887528b7b1b148e145b7871a197a2d9c5cf11d6242c9788daf088613aa21ec5bd16ca16fc504401b8036208c21e45ab89a61ac22d2c5a50b8a494a2d2ca050b56285a2cec453205d1616226850c8ae7051c01c8443003915c65c28a128927008c11a92da890f1a3c502436b86d617fc5c8441d883a1a3c45485b68897050c5e843c382860f0c5d68353085b1154221833088030f0c6a88359027e0cc21d2c05f00710e5e2ef9350847f050c95580d50b06159411f43618d7e084218ece07094212b472043199e160a2a125c2e5051108de9418148844b2ecc316421581b2186a0b0c28b06c20a12085c44b063101c60388161021608dc1128453072e0c7439e82150d262a3c82989c2844b08dc085816100e2092c20087832576112c112424b870a09245dc8397049615fc1d2440188021a4c53a440194ee1a5c55143978492121a11bc10b00e20e5c2298c89001a161411b8580872f0e5c10a869f0d26042c038840108964aec5194401872e085434f8693146601c4085816104ce43ac3c18ac919ae32d42c34397842a1a4c085816100e20e5c18e8a070d26114c51386c5238628642e791af11d628421cbc2150d3e1a4c0858071072e112c95d89e6872f085434f869313ce01c40858783044b3224853421582c20e5c038810b044a0854229873d08021d542cf85b311d62e845a391b51715100635d888508021d521cbc22502c2085434b8d44842b0584112821520aa2e72112c21502160584038800d044a114c5168a2914121b4c6c88a1b0653173c70c8585046f158c2b28238844b08540b08a290d2e27a210ac10b02c201c4320831d0f061cf48d4844b187a429a085c215046e0584038810b0d261a7c1128329070a0cac974905516c50ca6541831d14e108968738214821708dc0b0866302c2085403885bf02160e14195924704922ae45dc8d5101a2124c973876d0e56185c215806102920454490837d04c64ac42f990d10ae1042e0388161046e0854969873d15462a4c34b8a770aae16fc4b685571546241c36985bf0d8e042a10ac1610b3a08544fe869313f508562ce8071046e169434989c31492281c1c282491772155c874410b920e18fc46a88d714fa15cc38886af0ae208940268397042a042c21683288b3b08dc0b080710e9a099c875831d1e6a2b2429689010b3a2a1434f8a708b3b01c40b0831d0ce6058403890eb0e9a099c79a852d159224044e38237846e1a4c2ce86b48d8f29444b886371d6d1ad65248caa8b3b1ad419e816100e21cd43a7874d0c82099c875831d1e6a2b246698f9d235217742d1852d0c36009486b93230112443c6f682010b3a18b235ac6b5046e1a4c4fd869f02c201c418e89dc8d6b08dc339873d184a1a4c503467382c201c4339831da1d6099c564800d1e6e0c72339c69f122d08de3398161046e1692339d1ed0b4b05844fe81611956169450446639bca2a12330c3870cbf0c341c543558d7a4242125c3550eda4cca11cc24b047200e218ec6410e9a1cd479a868309120c72322c11925211616331872b0b01121e00686630ce6190c322813c88bb1af458e44458e3e0e0218ec74d1f3a4c8c24343198c8211744bc416180e21ad418c85850e061bec006844522b6058439e91590a5e32f20b0c31d0d6a1b1c3a691eb0dba099c13c816101bd16162c2807118fa0c6435a87030df64af418e865f01b614bc882465f8d6a456435a92b9257505860b0837c8b0b1d3c39e85a30ea90c6603886b5001a0c648c386c7004228e4229891f0b0a04ec2c3458594720c6403886b5001a1b1c0109187123e114c32f861714a632242c2465f94720c64038800d088a114c644865e85bf0b7c50086608cbf479c268827d0d6a197c8f384d10e3e1b7a330ceab1cb63cbc4cd8f6286ab461c00683850656092430b866106aa190c09e92c894a704540a3805f001a199c330845d1569293e8559282949329245b185b313f529262df85a5140d27e6794801c8b6f285c2db89f89487110c4c043b387660f6491e4a398e9e0d6c6554a33a0aa2c92509d177174d283e6b185271b5d27de96b837693cb22cc98d49d5919e0df24e8d29125f213424e6c0c723e109ae3a6837906f609ac0b08ea89383071466d49bb8e6e1d842b0873092f31cdc48f8aba87c31db437e43df87be0f8406f48cf86560d8c0b1811506a504f60a2813c9193105c8d247078e5625e42c14647a67a160a2cec2670bf63f1c36086850a56099c3a6864680e345bc0384319867632aa038c0710d1e1a6418c8b9d20aa28a21c4c38901bd)))) (q (q (ReplayFast.packedGroup 6 0x24dc1ee838704ce3ec471b83e515b646dc89b88090f321dc47bc807b1dca294c23981471326016416f47718ee207ec07c8fe516c23a9249bc387061a24da402c6131d86280471c8f7b1ea220147734ac98b3e42b41ad4751914e445a2d2c5a50ea12b1e1e281aa902f435400288168493092425184af206d09463958251123d2afe14691da89271af41de830d0926240a55dc6bd048a1cd44818d652402424255ccf19062d2a8e39a8aa2956b3cfc5c04ab38bfa166a551c74d1e6e099c32090eb15924a321a0c74d06812a4e5be813114c52a3e3978335066e191c2c18a2d028d2a3630d90ab02c52a1622882c49507367c2c14a818c522f147af8bc094fb4a844434a778eda101a53ad28523b929ce395835894e3134c3e14a6d8e561cbc94648c391862772529c337022a294a52bcaa90d1a2a92442cf290b01111e2238bc5110a2d0a529c267229d0d061a0914e94a3253c1de82bf058e02a4785891f02ba161c0d189c708092926130823505051e0e0908782948707bc949493784ce1d34202893725023f6a4fec91f13f9231646282fa9473036406d86ea9467375448340658152090c042845502820192088c033066a09840884a2d94862aca511d0cb17e6095a510c44d2196095c5ba80b2943749049224a19a3ca2c7a50bd2910a19284e08a9214927724ec4874a11877a416470c40818f360202507c18110b9282618683bd225a0a2c14183cb069a0af41ec901a940b0c6c3808f870e0622f41e5449397b635bc24989c693fb160c323930d0b0121f62b1887c84d70cdc13549fb858a349a46cc06b11b110a609d8428829f01640a747ab89361eaa4b9c0f312e51cf6206873c90f3016443c46df896a1b7a3cac1b30f290576221815c93f334a466249f78b0e01944fc467f89ae241a09cc035027219fa4fac6c5195927c639a87611b8e158447589cf021527a60748d3893cf037486949dd8ac20d62211cdaf084623aa4eac1c706ed1a5e34b8cbe938f0f6495249c5a502485c1bb49c38c26407c8088e37094627120f5c1eb252519de1868676934303fc163469788a21a5a3fbc5ad23350f0650a84d713e5087610e87f686a3266c7c3413d838a0f041a8823b02790d0608a81108503017414040d181a20d024cdd07d12ad25e685e8d62910f49b43be442f885e221a2d3c5a716f125c637786ac91832de42dc8bbe8a7b14f44604883910618b24b6c0410d55245e262858285bf184c16f48c3839e358a441c78d0b6d076e0ed888303c2296a450c52f0c59220e4ec81db14811f6635b85848dbb2d0458b84d7165d1a7e13f8bc8887b10f44fa469d945e1b14518438f871e26f22dbcd1703f218d2211d2f51ac5087e211821f2431123671f8be30be5112e835835a88931a34450443380821f62217c44916f210bc2198b54889310c42198b44888f412c4b8441b946240f451541db83b6076458143bb8d1a28c21c7ca1d03be27621c6c8830d3e1a74511437d8b76409a16dc2db06a50cc6309833086d727dc2024359a3b217ca198d2a1203d0b6e16d836b0d1a2e1216dc36b0d1a284a111c22305790b4e16d82d31fc105160d9885c827f123418e40d1895e128c7f6403181a20e3401883bb12da0d62068c38d006205141dd813f237e230c0444031a18216dc1c7814501a20cc41c68031089237641294031877605140688331071a0df485682371442447c031868908ca00c401a841b0dba2ea21bec19b0286111a198c0d1028a491c123c44b08bd03461dd80d1028a42b40a280c50b461a24123837d01060cc2123c247095a245a4b8cb43162e150459845b7828a16dc2ef48c193d2276c2a089e2870723041c1453d8a7a286c29f89ee84ab095470e433b9e3612bc19d488394621a6c51245c39416181450a433b9c0637ea11bc33b110505160a282368663220c370904916762cfa09ec331027914f629e854713e10cee19d85c292db09ec9c38406924f3ec40b78f068da71b4c3368671202d1b4e7d6866b1f6d0e0e8088fc51c6d09562518fac8493391424b8e4e846f0eec1c182370492498c1c691bf06b1092611b8383071a0952123d03b0976390a11bc383077608dc13e9387194d08de1c68927071e168c510838307761ce4590831b0492091c14488df0da6093c1b990ab046d249e86085dc92430aa484a48d791ae387a1c1c3830e9e168c2ee8071071a408248bc4af1cb9240601a8025029123d606480d903f5235e25784a31f75000e01f803d00050d0671584971c590c7618e834091ab33bc73048cf91ea125c4884823973618145d84369a5120da2223c4471045170e46785c30b52282a467ca1d0b622e52460cfc9093e38ca455ccb920921bcc7fe43699c76128c80a4353a4460da209ec13d06a50e0e1c1859f071e168a1c1c38d2182177419783bb06561d341c183dd04ce275244dc6bf0f1d221629e8b5c86d32e4c3028368865f16ec197432988a60ca243bc5610d2e10642fb44e589ca258a1c2ccc5070a32fa42acb6716da243a427c07121b9208e170835290331d042e2480b9f8626840cf47cb859e404a220cc97088227f2197c6e120450b86397832e831f0b840c7429d9c7e0a723c1c3c519751d5607a8d1a8d63038c98f4645892a1ac218cc0f306310a5e079829688db03ac23643c383360f0a11fc19b047d15f62be864485d3) (q (ReplayFast.packedGroup 6 0x173c12b430185f6496c68142fb8a2213d458542df892e234a16dc0f521dd0b4e8a9912b0b2a147c2ac853884c7124424780cb1329088e70284a31e9507ae75084a31bbd03b6228814712c6364a060c0c101da07ac1c3865f166a124a0f5c59d257a0e1c860863f00e2176c1ad8aa3065d03b61c38abb01830e1c02f80ed044608dc060805f01da07ac13183db07ba021c06f830d0a1e0e1c30f90c1092a0e2c427838707ca04ac7688ed9059a03d417d880f108a23947744263861a13340f5c0ed00be03041c381eb0447197c0a541eb84c60e1c30f90c1092a0f940f5808704ea290c1c580df0a1e088c127c84f0255088e76c8ee901ea1bd410fc8e51086203418141eb846e0e1c1b882670c3e43041f281eb00e2087c1fa8ee91c763c5c7618f7d020e03bc582421f871645bc7748eaf1d3611020f5c371078e07ac18d83f51d86106a0f5c38b22de04ac76c83c71dd21bd420d8aa9156a2e92088c5a7173503b61c3805f0c3e030486087370b9e42b454780ed022201941a08647140a051c08a837707b60f7441a838907ea3e1c450852b04223fa47db902902fe405a088c3870182017c2e790ad022202141388a231411044602f80c104ce173c1a840ed921234ac390856508aa04442b9405fa1820e1c02f80ed06b6176c10f92f90296046408a81eb06ee0f7411141eb870e09d40f58223a04201c41ac8330843f0e1c06090c101da176c1ad8ee500be0214111838721820d6c2ed821f1b0a1d3491b89370222258c1ee8a73183d088e076868921820d6c1c385db044601c48104223870e0d6c2ed832e843f184c16f901e81db030402f8085070e03b491b826712c60d040f840ed861a1a241c380c100be430404381f1043e04ec076828306d60f74239898307b6037c04283e514922e245168485138e1b84214852709ce08740388fb5204a3f9c78b8f4705a6236210fc0ed070e030402f90c10e6e07c41b583dd08e6260c1e38085028e4a0c4ee873b0b8a29f2076c3870182017c0f88737010a09841318271123e03b41ee83d906da0dcc39888b314a2088c3fd8a768423213c2dd40ed84e209841c383cb14a20e1c202808504c2247c13190c109e2423c2f988f70dd203b4038902520523f9c379835283e31cdc04281f104c2019454141f1923e245c00e405f870e017c186824e80bf0c3402f4141866e047a076c3870439017e1c3805f051101963908a6c80bf08441ec83dd07b603048608495070e0f94130837100be0d6c2ed8fe51c6e3c4c032814b032203b440b8f7881db03b424a887903e23d3c75280df011e06ec01e850f1eca0b441659023264a3f32032ce371fca03b4789836906ba02ec0e19245203e1e84102852f101a348c180405f84220dcc1b6826101821cdc02f82db028204ec516821f00c90b6e1c3805f04221cdc1b984510516293c5c440658afe132a02fc211070e017c53b90cf06e20dcc1b683c721820e1c76183e5100a26ec31b828b0452106c03886570b49017e39b821106e60db413083dd018243041c3806513ba0a2c344805f123e1cc44598a2d0b3e32ac10ec6e10c264a841be406584221cdc1b9836d04c203041c3821d00ca247c00e87310886192a10ec737211e48641458957099615e4221821c84230e1c1448387080a0304860849504c60b6c108835b0bb6400c7f28e371e2603b416781c106d2052c0f88f4f03d6037c43c808f0a1e4d2c75243699e2638dc1ae8ee50dc6041c6bc4211877a0e1c1e5821085b70e1c20290c125ae071c0b1811d06b2184c16d835b0bb6407c77282df940215d40978a0c85b70e1c20281c702c604741ac8613006a4b5c13190c107ca160c2c3859f089a0a2c1de88f705be06440d682a906d20b6c7e790051ea248347734369a00e3f44774920d1ea50b7e30981d5211e26a427486e91f2e0b7c03882db15010b7e8038fe71c763d4c812902905a201a40de9012826f0e1c44b40c1870e225c0608267046e04dc1c381f707ea499a060c387112e08dc09b838703ee0fd49338237026e07dc860838705be3c2c9c391bf0112015c012848f018216242d185af175103061b883870c5603042d7808285bf04dc11b83dd07b607dc06f8387218207d41fa83ef04c20b7c1b488a10e010da65d485a30516090c1b089fc85bf08dc1b8837306da0fd409b90c1070e18ac9c287bb1226020c145902506d23c5c80a82290b2a2c8c74c8b2884bb3eb428f8fb2846f0e1c5ed4137a1820e1c2ef823705be06441df86ab0bc62ea43348267026e0e1c18683bf080d04de1c38fb107ca0fd47f282cd04ba46dc40487711e164e1c09b47719f623f941668e3701da0bea2f1c3dd07b60efc1c3831b194e257c06f85e31c6e3c2c9c385ae8bc73f943768d8507ca03b44b586b91c1e0c0c22f8d4720e6201c8058ea5203246ec2f146ab870e24dc8af8ba885bf430411b85df070e0f9416f8f0b1d4a1aac1ee92e31ef203943b8866904ce3ec41868fe5059a23123b8c5df046e4b8c5d4831b0eed1aae1c382370bbe24dc5d4831b0ee10b7e86082370bbe0e1c1f282df17520c6c7f28771078e0f6c1ee86ab0eef29dc86746ab8bbe08dc71b908f09e212444a090111d4a270c01e89f90d56052c3d08ee5101a04ac66390da8ee3400c20288f5211e13c480f87770dd6408a16fc38704ce0b7c83f8fcc85bf) (ReplayFast.packedGroup 6 0x14768873124363d04675818a852b081474b84251f5a144c00080cb0192030c70e81031ed225647d2829509e600041028e9703c713dc7d784fb25ea3eaa081ce971c3a1dc40ea8623020617c43eb87e305ea2cac3cc81e307931d5c7a041e3811a144c03780e10c3e424c2f08f41032a06cc0f1818d07922162306c0e10e62027a102c0010ee203dc07c8e1d1ed217c49258001084a3eb407c8f6901f63e94289877101c2032c3d087a3101a211430685510c3e2bf41028fa88c1b03ec30645f19ed21ba470e4425884a0e961d28e96884b032c0008fb51f1a3eac3b880e109f617c47d2810101fe387432584411f6e109478c8faf10e61bb483244418a2e1102212cfab09f600043b880e11a3a347c3dc84251f5e14442a5861f1399192e7b4883f107a46048dd86ab0c9517c60008f8d1f5613ec04d8d1f1a3a032c7da877105ea1bd436884c31c3a040c14a862b20ea1d2428b8faf1f6e3c642f887b88da31edc457838b0cfa1c0214ac77101c23ed458f86f51a1d00060008fb30c4a3da407e8101051102d63b88a1910c900067d980011f5a0e9474b80b51ed203f436882951f5d1b4607e8e1d007a14543b88f0d019613cc27d91c71f5518362378fa4816b02d428a86d11c3a03fc7d2860d107a1b3c8dd86e31f5e103c27b88331e811b8e07086c30e62028a361c4f309f61b0a368c0b50a2a1dc40708623107e152c27984f709f63ebc361cfab08322fea311c07903aa1dc406386c2816b3edc3118fa501fe38740808f6900de1dc406380b50da22bfc41f86c3a3021b0a05acf69011a1dc406380b50f321b8a311c06f0a2a1dc407082d10f761d52237c6f51f690e9607d80f7051101ee70e896d1f2500067d98515000201ec7d7841f074a3a5c07b80fb1c3a3e94168860d1f6e20fc5fd918109fe1fa21d2cfb30a2a1dc41d287a90f5e4604422860d1f4a040407f8f691c3a2cac35581711da10e967d9800100f63ebc20f80c308de387407f80fd1f4a3da416882cb1f6e3e845fd84f321463f7c4378f931da24cd410d83a488df02ec28a877101c220147d281011ed2188c7688171033211bc59548058ee2183441f8777a3022c7a311c5150ee203840658f690d561e7c3d187e5108a152c27d8fab15c23ec439886228d5701e43b880c7100a2caa03dc5150ee2031c3bb883f107a460436791bb00f63e9407d810101fe3a5c7b48e1d09ee21bc3558b2a900b11cc470407b8ee20b3c7d4807b1d2e20147d58b1f00263872402cd030ff717947a0407b8ee203dc07c8e1d1ed22d2c03d88e10f3a3b423f4c22f1f551dde3b880e10a9613dc74b80fb0eee3e92000cfb30a2a1dc40008e9701ee03ec7d287771c3a01a428a80e10f7720ec3d8c7b51e8118363b8877680033ecc28a877101c2032c04680011e0e01ac0e18859187e20ec429854b09e613ec27b8fab1f5e418c2f0860d0b1a2b847d840019f6614543b880e10196032406180011ed203f43d88e1d1f4a00f403f87a3108a1dde4728fb4852b387401e85150ee24dca000c08d1f6614543b88295016a00043bb89e91f5d1dde0348e1d010e2ac214ac77101c2032c3cc883b0a9613ec27b8fab1f5e2b845588fb10982387401e82948ee3032c24a87711f6212ac24f8fab18da3eb23b8c0cb0ee23ed42568ae11f551dc67d684a11f691d06903873b83663d02398c1951e811ba6470817124363b42371ce1d1ed21b0e595865f91c205c432f46ab91c2197e2398ed08c9721bc768457598e231bc3b74573815a4e32274c7590d122d5c370867689c700d49818cbf09d1047e60b889f042e047a22cc4e322fe1fa21b4c3cd06d105160a2885e852337941228459006602b439a83c5052220a222cc0ad0d7a3f0c22c83c5142e06b22acc55922de16ac2b98a9314c62df42ba8ae3206a2f4c2dd83210e1216946cc877a8b5715d45718763076e0d845e98b5922de2f542ba8ae306661b145cf926d1c2a0e8c3bc8bb7078e17ec1d88317051a16aa1abc14306ad04e6008832d07723b2449081388ae715642ba8ae3234615cc586857515c60ee43258bb707d607547c5882d02420a741a28709244d195e26b8704835f0fac1f481d505ea06bc81c80728c972e7c30288868c7f43cc87181ae8aeb15642b98b0d0aea178e1e285c5a536075449d45a7a2260bd495b80728aeb298c2b98855161915ce2ac85730aea243c57145739456169c1df81210b8a2f042b98bb7173e16b42fe862903aa06a22b9c12111be1d842b945c58242169c2d7c3bf03ea06a22d3ca631bca2a942d3857515c637944878aa48b4f04a451545a5a0821aba2bacde50ec615ce4cf80c08ab3379455245219bca241a28fc197008a0424047806f0a420b44245920721ea46ec0c5809f0bc213cc27444f1881a13e4419922f013d13362bf92908927295c550449180464c82247c091196112163f988b8889324a404a88b888831bbc2a644298fc244e4086818b0837178430943ef8072258c93543dd9bca03021edc28d24410f2e3a9874107110e2e7a28d4887133d144278b288007128c001437d9a9629e21b9caef079a2ada001c00300f90dc603780930a32465a1b6c2cd20590dae346843a8503018c14042418caa3754215822904810da636287050efe17945b343518e4a4d5219bc6c308910cc655892690a090cbe53886ac8607))) (q (ReplayFast.packedGroup 6 0x38424a84c31f6a3eb412e80f30c4a003403781031d2e01440b181cd00ca3ea44ae8fa504f63e4c3c985f30ca618c42b840e1a42e3ecc768800101963eac0268f4103263c2c0448e97004a03942788faf242e347468f816301b6019403340cb898a015c625827b24cd027608a92171a3e34740028e1d0002014c0448de5022a4be404e8fad03aa3ecc06584c51f6a3ec431986250b1625bc0388b94819704540028e1d1bca4be409081530f3a2da42c0859f02f1027626184c1001301942c0400583aa01e40b888e11da204542f88fb3001200140b1834101b63d046148f191f563ebc2f2898a800b01e40ea81771f6217c40b88ed111c204540758fad1e82027400280290ada15fc7d5849d081637940a380591d2e0654063c4fb119900a66f2814a800b379408a8079099a3eac24e8f4104ba3ecc0ea8ac7032207347d481b901d601a403c80292202001205ac2cf054a3e92014cfad008603ac014409d80f2075432f40298d163202004c07903aa05dc7d885f11f6605c476888e1022a03ac68e8d1f0e5e1c8c39680091d2e00f41b78333066a0cac7d484cd1f5602d40638fad04ba08547a08fb3037203ac0ca8fa9007a3ecc0348029013a00167d082d50009027604693251f6e027416e9208818f045468e8d1f02c603347a0819509e23ebc20f8f1913321a0c7c993250e7e3e8205ac115099a12bc7d540a39bca0532014cf411f5200a47d580610afe05341a5832d1f261cfc3948fa08053102c208847c801301e40ea81771f6217c40b88ed111c203ac03480b51e82023c0e68fa900b202547d981b9022a0ccc19a832b12c6051c0a68409032212342bf91011f420b541cd8005158617947d7841f1f5a097424e8d82800b18141cd808f031a43d495a40018186001439180c71ed2000474b80f71c3a00a40c8800902e23b44195805901d900260008e9701ee387403480fb1f4a00247d980c71ed206e431285150ee2038492587990f3e1e8c3f2884503d22bfc7a082f70f6900a600080291d2d00060048fb3018e3da431285150ee20384000854b107a46ec05180ff018f00247d98f41037e001406380c90196250474b808d01fa387401e81011f4a00247d985150ee2252416782cb1f520ba47d0410389f648c43d640b591c2046c0b1402980123ecc28a800501c203dc07d80f91c3a3e947b4806900520dbc7d483e7059e0a5c3d887de805300247d980f91ed2189407b80e11e0e238445d87e323020f22004c0050ee2038405a8f690ad600247d580291c3a109443480430f321e6c3cf839923761f947a081030f5a26b40f28e970c3e03ec8498fa50bc20f9c0c58fa9021a147a081c3a5016a03fe3988f68805302d47b480f71d2e1cc40048fab01ee3a5c00280b51ed215ac3d687a5073203fc1b7878d1e0e00a47a040ff800a1c8c4e24009800a02d40818e1d01ee045c7d880ff0012069a07fc0b51ed2040c70e80f71d2e045c7d88731098a03fc002877104b20dbc7838205136509667d28f691f52101451e41178206387407b8e97016a3da4398846f0206387407b8e97000a02d47b4856b18ca1f9c4228259022e105c20c8fad1f5e13dc18c425988de02d47b480050ad6189c0818e1d01ee096474b456b836e06d47d4851f86de3c1a08bc0f71d2e0014391872f0186347468f8047008a3e4c7688117152111be05a8f69000a1cb439180c71a3a347c0b6861b1e0d040e05a8f6900f210942378f07036a040c7d8862707921e7c3f288250e6215ac74b4295916a3d02081c103011e3d02081c00500f202d47b48f8d1f5a040c07d8fa500d211bc78381b50a2603842128295230231747d0851f05d23ea228fc079016a3da47c68fad020603ec7d28513084a01a435a8799079111be002811b242d109605a80050e5a1c8c0638d1d1a3e186c47040b5800a1cb439180cb018e347468f80fd1c3a02d430d8619124d02d605a8fab0196032406389411d2e03f470e842509e613dc97a8fae884b1dc443d40b5818e032406589411d2e03f470e84fb01690f2670e82958ee2492a102c005040a03f414a8f68840b001470e816704090a560b282059da200266f28117099900161d28001001238743b8800510f5078e2888fae8003000427981e2800b002470e80051f62249c0ba8ed1018e11ca0f3c79f00271f941e4400981ee03f474b8f690e6203dc74b80091f5613ec0028fb101fa3da431380ff1f4a1dc407087ad0f5e21142378552801300240098fac801303dc74b808d01fa3da407f8fa5000a3ec400080e1040a3eac00484f309ee3ebc98885e11e8206540d981e70316041408692171e0d079e289806f0c4e1f7487a8399108a122c3ef888f05ee079a004c51301fa3da407b8e97000a3ec43b880c7063220fc41e9195237621bc7688295001211f42c784731e0d0a5607b8e9701fa18347b4420581fa3da407b8e970ee2038427d8049063220fc41e9195103e46ec62384150932027c783856d1da206446bb400581c210947d682051d2e0a5407f80fd1f4a3da40028fab09f601247da86f505be20f48dd860c800b0a5407e8f6901fe3e941028e97084a3eb407080cb00ae131400284f309ee3ebc20c84611e8215fc0d98ed10a3e1b0c7db4005852a081474b84251f5a000407e8f690a261dc407089cd0f1a187c2f0854b107a44e48dd860d10de) (q (ReplayFast.packedGroup 6 0x347468f92fb01ce18ac7d9876f037e0adc07f40e7800a3da40e38163006a006404a80051ed23c2c0d18d1f03e2011c68e84c700cf06943b7934f0a06327a023c019000a3da468e8d1f008e3c2c2618de51f6221e476881691e0e071c03381a501ce4bec0b18065006a18b4295876f0d4e24f42fb40e7803200147b48d1f008e3c2c2618de510f23b447d881691e0e019c260858903ea112a033cde5012a030483c4047803200147b48e1d008e019c76881791562039a0bcc019000a3da40338ed100b2068c3f88e1d008e00040bc81c718ea080c50881fa82f300640028f6900ce3b443f886bf034638740238fab008603bc03480011a3a347c78389270ee63ecc7da851503861e3c0e48f411f52023c0bc8fa5059e493a0bcc2a502a30b544be40e78f861fc2033ce1d008e3eac25780ef000a3da40b38f071fb600d47a08fb500ce2ecc78c88d11f663ebc7db85e509ea340c92d844080cf00147b48e1d02ce3c1c0e380471f563f6c0338019012a0004244826b016f250c14440679e8212bc5588c7707123ebc2958fb30bca180c1804047803200147b480011a3a347c20b80471da205d47d884bf1f1a01945588e171f663d042fc8faf0bca3ed403884bb21762cba023c7f10346140c3c780db038e2b84493401980323eac05b815101b6011c70e892715c23a5c0028f6902a23d040e58fb31f5a011c12a80b71e0e16540bc8faf00323eac70e892702ce3b442bf8061021a07247d480e7019a05cc06d806b01d2019c0c88d5720fe3e82033c149120204640334047800a3da40a881cb1f663d0406d80b71e0e039c00c8fab1d2e0004556805704f602247d88de51f26125426081690b1a3eb4768857d008e052c2268d631de23ebc0bcc4f715a1011e02380db032217cc7ba824d1f5d054605b80e706ee00040028f6907ea07e458d83b91a3a0b8c68f876f054e338205bc0e7039a38740ca80b704aa00147b48e97038e058c017817300023ed403881791f5e0594369868502a22cf20e6c0051ed2071c0b1802f1a3e4b5c0008de5018207e45da81ac832b125405b80051ed23a5c07381c702c600bc0b980011f6a01c40bc8faf02ca1b4c34285590ebe084c53a417989ee05e205bc0051ed24b5c7688e971e82065c0e38163020a00647d580b7097e13040ca8fb0816f0d7c5588fb3016e3eba0cac1751c3905961728529042d057608a84cc81cf3e9400c8fab1d2e03a404680051ed2000468e8d1f02ca0a247da926705061bd42608fad00de144c0ca8f0702ba3d040dd80e721de3e8416782ab1f5207243c7415d800a3da400c8fab155a3ec40b48ed109823eb42c7851300de3ed437a800d1bca3a5c0c88f410376039c7d0821b02ba435c0e68c9f09e62bac0c641cd8cb64d520d3cb7120d633f20cac0191f560a2400092671f4a3ed437a80051ed22ab47d8819508a6069c83584691a29069e229875f08d210f20cac0051ed2071c00c8fab0512000493384c11f5a144c7d28fb50dea059474b80e9032a07ec0fc861f07ca087a0cace97000a3da400c8fab051200049338fb5001a4b5c7688045038e13047d685131f4a1bd40b28191031a13cc0b1803302ba0a4a0c6c0e90c2a027a0bcc03d11c61e6c8dd80e9013e3c340c8861f03f50596000849524cd006600c8055895a3ed200cc0191c3a3a5c3bb84fb0f52219200cce97003201540298f931da23ed432984fb009205e43f6881f16e6059421f41798f521eb40cb8f40813b3f6c78340198002022474b84fb009203a47da809d04f63e4c32980191f6e1bbc220883f232a207c42b8893087e1a947d685bf09863ec200cc0051ed23ed40068001011202740b98e9704f63e4c7a086531bca01e427d80491a3a347c5348fb302f21fb440f8b73087e0064205856d04663eb409784c31da220044e8417989f603a43d4883f0f5a152c0cb862102f505ce28b85151f6e29a47d94165803204bc119409d9f6a3a5c7d28f410dea003427d80e9000a3da4000809d0fde1f1c2a9854d1f5e3edc30f850f0a2a057c7d98fa9082623d417581910fb63e8204ec4fb009203a469940058002001470e809d1e0e05b40b28fb11da202f40658fad1f56102c24b851301e63ed47a0810d02f23a5c0ca84fb02061eb4063879502e618943d783fb1f4a21143f74179813a3c1c0b28ed1000a3874000816d1f62032c7d580bd1f5a102c24b8f41021a023c28981b500d6006c07f8173813a3c1c0b28ed1000a3874000816d1f62032c7d580bd1f5a102c7a0810d011e3ed4035827b1f26013c5b9881b22561e044738221041608343a385930e21006e7da80e104f60a9400d8f931f4210d421b82090461006e13d82a51f263e8402786530412006a07fc08f01c303fc7da409d800a38740008f41013a3b440c9810902e63ec40658fab01c200bc0108089092a130c7da8fad01e6102c07b81779f5a01bc2898001039e01c408b892918423ea46ab8fa0822f3eb47db86d319961bbc35140f780020384010808909863eb4037851301e63ed424a811d01963eac7a08ed1032606cc04781d51f6618940818e9701ee03fe7d282830dea0b6c16582a91f4103de000802101123ed46f280cb1f563b4413d8f930ca6136c1a6858711623aba076cfa501cb0a947d040e18002032c7d58f411da2064c0d9808f03aa347468f92171f66) (ReplayFast.packedGroup 6 0x6441298f070146387414c826b1ed10a661298297a5ae3c1a135c1b908ed094e06982531f61080e0698fb10c4205747d58061017600141018f070b1a280a12cc0050e6226d20fdc0f3000a286a0aec0d31f62038424a80bb000a05747d986210a2a07ec7b482591e0e028c70e886911321e8c0c8884504662c2a12cc0f30a2a18840028f41021a33044c387d103222114119854a83f705747d980d31f6207ec78382538b1a188410dc005140507ee05d8001038e028c0fd415d81a63ec405d800102ba3da40e5821b04634b8c100875b1591086e000815d1ed2072c0fdce1d043607ea0aec42b01a6038405d81171e0e1344051c11500a6028a08bc1b501a63ec405d80051bca052c0c88c6508523d02067c001019e0b3c7db89291f5103fe70e800510b5034e07084950176001400080d31ed205747d580ff1c3a02f47d68fb51bca102c006814b25f2064408a8f0704623ecc2ed874f022e24a4942424d81e6001445d81030fce3a5c422801b0a9508c6079862505a61f7c45d40ff81fe08c2119c00109e613ec3e98e9681ff00140ae8fab10d21e8c422879f0fca1e641cc915300f23da407980e1092a06446858e971e82023c0d981e50c4a3ecc90d8f07131a4c6407f887315e905767b4823104663c1c6f2815c8467038425f8fad098a38740798495000a11b42ca8fb30532184c2f081b5032243d498c8f40846302ec01440d381c2125405d8005000208c47d58061098a12fc70e8fad04661dcc0a482031f660414783859501a614e2119cfb5001a38740778fad000a06440d18e971e8200f459587990f360e648dd809f1a6a13cc7d784191d8e094c266815d020a3c1c0dd82d303164c4c7d9423181c2125405d80010462387405e8fad1f6a37942058513029606440d18e97009213ec3d6818d04161ea4110881f06d508c6002800110d21e648a9821b03f6071c7838adf1e81086e00281910346342c74b40ff81e6001470e8069008621a44d687990f3e1f940f2853b10b20bdc00c8fa481c3038405d85b51f6103862ec80bb800a03847d880bb041a278c07f8fad0436105c0708fb10176188417f8fb28437086c70e80e11f6202ec07f8fad1f5623ac0f8821f800a21a43d1884505f607a210dc0bb00024b42106c4b71f6903fe0708fb1093e02ec10a838881773ed40708fb1000a03fc10684530436130410f80bb091208c431386211ed214c47d9423180e2287205dcfb51f6200144ab899b0176036c7d984730b1a3c1a10fc75d01ce266c55c421b9f6a03847d880051f5a08548358071141508562c5858f1f66084e90d8f06841b3ec40028fab11d6131c8318faf09ea27bc0f8c6270c423da48528fb281ff038448580e681c315b400280011a3a347c2bf857b1f5603fc2e980e109e607c470e80bd1f5a3ed4817820b04421b4c1029235041a0a0c15a86f8841b00042b6857b0afe3eac07f80e109e607c470e80bd1f6a3eb41058221000a174c81782050d6e4872105c40b104e46543f5883f16e63e4c13d8fa501ea1bd416f4205840a4dac51242058d1e0eea0f8c1a5000a347468f80ef008621a43cd87a30fd6211420a8439087e3eb4204840d1f5e3ed404c8f190882194c7db8f93100219f44cc40ff83e213cc07f41f18afe3eac0d2856d000a00049688e1d008621a43cd87eb082a10e47d6840d03d32ac47d741a58002125c2578fad017a3872070c0e10b3e00142e98cab1415038607f80e1000a174c4f9817980e23ed2070c57f1f5605e47d6851300de174c002800109f613d474b80950fe21f4c7b4819102763d0404781b3034a38740708fb5175609ec7c9865300e228920d2c1b301e6001443487990f3e0e643f281e50c4a3ecc90d8f070b2617a498c41798ba615fc7d58fb502f213d40cad1211f5d05e6002807113e503fe2bf8fab0ada001400080ff1f5a02f45588e1d1f5e12bc021886909ea10340bc40ff8afe3eac24b80fe82f33dac3cd40ff800a000468f89db0bbe14f427d8e97128a1f4a073c0050c2628047d940bb940e01ee2438a0a808f052c0a381190b0100661598286800b000407380051ed205e40fc80ff016202ec1f28d1f1a3a00640ca80471f5a1e3c5ff82b71f4a495c03d4179800a3da40e489d481ff347c68e8001000a3da400c80e701fe07bc0ca8e1d01de0f940238fad0a2601bc0bc878e832b226c1a640ff81ce011c7d6806f000a3da400081fb03fa06c40e581c907ca3d047d98fa9011e0c343e58fa481cf011c7d6851300de00640028f690002068c7688f4101ce387412a8167007e3c1c0e380ff040206940ca41cd8a523eba0d2c0051ed2071c0df8fb3242e04741ac8612832b0f9470e80ef011e347468f817912a635347d48fa5059e25220bcc2b7055e3e9497f8fa081ff00640028f6903463b440738e1d02ea3ec40778f41034a011c7d6851300de347468f862b1f661dbc0df82bb056e01ec7d282af230231747d040e7803200147b481a31da206940238fad0a26000468e8d1f1e16125407f80e71e0e05a47d880cb1f563ed40bc861f0c563ecc3b7859511ce465441f88e5056e3e920bcc0471f5a000400c80051ed2068c76880ff01ce3c1c0b48fb101963eac7a08109034a2d7c7d9859511ce20ac841895081ff006418682831a3a347c5ff40e7800a3da400c8f41034a011c7d6851300de))))) (q (q (q (ReplayFast.packedGroup 6 0x13041848c0682f300140e64013801e3ec437680e900123b440228fad093e144c0c684f309ee3ebc04c841900263da48f78fad0a263ec424f86ed000a347c7d986210faa154470e883b05a63c1c316817880270014313888f002621020f4c5130405003e00786ed01d200247688045013607a47d684c315623ebc27b8511013e1e943d78831108a153c1098aad1f1a3da43128fb28427187c2618ab11f5e00147d585071a0617843098fb30bfa27b20f4c6ed00123b44022851303d23eac101c4fb092e06320f4c00f03c70004065400f800a387400781cd9656063e0c78f40832b12fc558400f801e38720c7c79b2376002476881970d6105e61ee92fa822f03c43ba40db95ca47fc61740198002006406d810380ae040a06dc019082e187c0048ed1000a387401f80ef022e422c06d850f1f6a12ec3488148822f387407780091da200fc30f80050002125425f807d1f6a1e643cf87a3001a454c3f28845022e0524287851701be092c7db4149801a00042a888e50dde3e941608fb6822f3ec430f80091da202f47d98633162a071c78340bd80123b4400281cf03963c1c7b48f41032622ea00cc61f00123b440028fab017a045c0d881491c3a21a4077879f0fca006428a8fb30c563da40a7cf410326079200ccfb5000a387443487a3108a187c2578b0b11ca13ec7d280191d2d052606d80011345045e05e8fab0c3e045c3158fb30a2a052470e84c30bba38d41314149800a21a408687a31f5e211427e8b0a822f02f47d5861f000a00047b481171c3a04347d780990a4a3c6406f813d831e0a2208bc00909862ac409e8f07022e14ac07b413d9f563ebc27a8511012603cc30f80091da20014000806b036a197474b8095152e064445d8c410fc21f9c16486cf108a037c26e854f0a5a1b247db41199e163a5a08bc4c318ed0436434924105f502f60308faa8177134410f40619f620024768856f000a41ac0bc89fe801302ec05e80091e0e4b5c31a4009801202f403081190b02045a029c0291f6100260308fab017a3ec4004802989623ed2004c0091e8200a408680531c3904367b480611f5602f47d880090176187c002800100f61e7c3f287571d2e025402c87d30292051c43e82e1027900a60308fab017a00240008d1d1a3e00a47d981cb0466014c70e81e9021a3a5c28b87d31f6e24145ff8c21111222140a7405380a637940a340299e8202f47d880090176187c002858d19821f4442685c90ada00a203dc0431295018603081170ada3eb405e8fb1093e144c05d861f000a08541c485c90ebe114c4238fb5225601ec240406180c200040f181cd1d2e07a427984f7032907a600280bd1f6212e443d41cd817a3ec400281e91c3a03bc25c8a1b039907a603080010205073600480010fa602f47d880bb0c3e03bc25c80e2834b001424a84c11c3a03bc13540bd839a080c0d280bd1f5601842bf84170fea4b2435d8508817b06940e680010176002405e8e1d021a14440f442038176000400487d3039a080c2e7857f1271080e00080090fa6347c482814a839b000405d8009017a387430f8fad034a095428980ef021a3eac2bf81cd09e6152c07f883e839b04347d580ef001202ec30f8005000220549648e9708322cac7d787a309ee1f320d2c0bb0b9e045e0048028821b002405d861f000a08cc4349241161502f696885cf0051002605d861f000a00040c880091d2e068c7b48f41011e06cc0e68fab01e607943f1918110d238741018fb1017a069408b8fad1e0e01bc2058513021a0932101c0bb00123a5c0d18836839b002474b81a31ed23d040d981910176187c00280f303ca1f8c8c081cd0406387412a924a840707347d6851300123a5c0d18f690176187c002819101e600040658fb10c66127c0ac8212839b002474b8059000207340f1c1031c3907360048e9703463da47a081b30176187c002819101e607943f19181001e492a071c4f309fe078c2a5400f89763ed2004c0bb0c3e00247d5800f1c3a038c7b481e70c6a18c47c6825481c7003c0048fab032202ec7a082971c3a187c0718fb482bb00143c540e3837600f407180050976034c59584f309ee1e643d18faf0732211498c85e11de2302c2878fb70dde1542007c0091f56064405d80050002032c7d880e902ba3da48df8f41092a13047da8fad001a144c96b8f070b1e06ec086800f210e25dc1648f750da60734497415d817600247d58001019649ba0acc1b51176163c0ac87de82071304044400981d2064405d861f000200247d8815d017a4b447d684950a26040a0aec191000a342c70e4117a5a2173c05140098856347468f859f022e3c1c0ae8e1d0012028a0aecf410176187c00284b316561e7c3f2875725ae3da208bcf410092064400284fb013e33cc3d440e1931a3d02069cb2b01c6342205dc0d31f62057407081170c4e3da41018fb3039602ec0008231099d086e29780de82bb045c0698fb10c4e3da4101815d1f65045e08b92d71e0e080c7d9811701a63ec410d858f1f5a05762958530822f080c7d980bb1ed2057405181171e0d0566895915308fa005c0ac415d9ed205747d580e1092a3874129829904b23a5a14cc0f3000a00043e9826b89e613fc7d785110f65094e1298f6883cf00140f38b2a84a7064470e80d31f623d040d984768407034c7d880bb0406) (q (ReplayFast.packedGroup 6 0x18c0dc8625029d026e0c98f4080af006c7b480071f56001407980570a1e149429385291f5a3ecc0318fb7092e06e431281e503220d3470e853303f61b2c57f405780363da400780091da2015c04d8fad20c62ac42f084c31e8222d470e409b8036002404d8e1d09b60d3204dc0071f56026c2fd801b1ed2002476884d3000a21a43cc912b0732239c7a081090366064c576818a8137006c7b480f3000a00047d981b90c4a018c0f28191015e00942754063800e3eac00780050fc646044348e1d00c619bc7d640638fbe015c00280071f561f8c8c088691c3a3ecc00d8f69001e0024169806181ee3c1a02bc0071f56125424b8ab11f59006e0038fab01320014000801b1c3a03bc02880571f5a149478c8fb500c23c1c03180df036235fa031c001000a026400d80571f5a149478c80611e0e001c7d58e1d10d2460406c8e1d01de01a400080b71f520704144817309c2248c7d04061827a085a02bc005000e3eac00d8e1d10d24604077806900ae3a5c00780611e0e071c7a0808f00c606fc7d985270c31018e28980990002465c16480df0a523edc24782d101d901862898051000a001c7d5801b1c3a21a43cc9153230203bc03480010a723ecc2098f410592023c0dd919680a300247688105020e027200dc0571d2e001c7d5800f013200040288089092a130c7d68fb50816144c00d820b02f211fc369852902be01847d4915300c63e9437a82cf1e39018e04c8005000205945348f070a723eca030c40b00123b44026881b10762dcc21d8f930d1a09ec16f80f51f49006e007800100ae3a5c028808909863eb428980071f56102c0378fb5092a02640048ed109e602bc0c88f41011e042400d80b1037e06ec7d981771e0d011624d8fb4800f00247688007008a3a5a003c41900123b44002800109fe0174057819100c2387401f8063092a03bc03e879b0f7e001c233856d018e04d2003d2d9000e026c27f8527225213ba04dc4ff238d018e02e800109fe02bc20c8d1f08c20e4423140618002032c007c00900ae3a5c007805100c601847d584ff0982026a030c00908561624030406380ae3a5c007805100c63ecc7d880091da200047d6858b017602bc27984ff1f56239c9bd84988177018c7d98fb11f5a162c12e80091da23d0408480571d2e00140c880db1f5613fc31086c70bc23ed460586d30d0a281a007c0631f66134c007406380c6015c74b84ff0a0202ec0048ed11f263ec47d5856f0b123ed4333906b0ca601c45bc40bb80c6015c74b80ad00123b442808f410002347468f82b30176064c7b481cb0f1d02ee7d280571d2e018c7da86f5015a00247688fb109fe3eac2b785892726292a031c063004a47ba031d2f51f5634fc29380091da23d0408480571d2e3ec400280011a3a347c0578191185e1ef41cc84df084e17840c581bb037a3c1c1ba8fa8801f3874077800e80af002476880459e82065c001401780123b44009c1990005003e7d88faf00123b4470e803f000a12e4310851500fa1f543cc879f22562044009800f1f562b9405d8fac802744ac3108faf000a14942948fad1f6e162c3778d3d0cea1d4c2e5400f9f62188470e84b90a2a00140048ed1007e01f43d188450a9613cc3cf88111de217840078ab11f5a213c2c585ca801f38747d884b900123b44002803f00fa1e648a98b151e0e003c3d188450c42145426781491f69003e0048ed1038e0a547b4400380123b44063801300123b44022800500063ec400b841900ae003c70e80d3165613cc3cd87bf026a15b4074828700c6133c23040e980123b44022800500063ec400b8057001e387427e80d2801f004c00b81cd001d026e20c859720c5003e00980031f62005c02b80091da201140028fad013613cc00781350f8a213497a8fb30b1618842e4400f813613cc7d6801300063ec400b8419001e162c8f78fb2801f003c00180170026106404d84f3031e3ed407486ef17f63eda074cfad0a26000c7d8801700ae03a40028551107e212403885ca831f15b47d8861f0a82069a04dcfad0a26000c7d8801700ae03a40048ed1008a0014000809f031a1ea43d791950f82211409a854b063218842d08f691f6612042098fb50dea1b4c1728fa480af127c1328fac802f000c7d880e900123b4402280051f5e13dc04f87a90f8204d41068013000a002476880451f623ebc27b80171c3a015c2b680e9013e1ebc42285110136152c2d08f751f5a105c2608465190a118200bc4b901a5000e07480091da2011400280171c3a000c7d7882f1a69000e00b8e1d0026002400280e9013606547d6818f0005005e0f180139f5601547d587ad0f521f040028d0b1c3a0024768804500263ec400b856d02f204cc0f48fad098600642ec41e98f5a1ea440f91950f4a13ec046806f03d2102c110843b0f02079e11588b682f3002476880c782123d0200bc7ad0f521f040748045018e005c09a40138f5a1ea43e080e90ade30bc00b80c6801f03a40048ed1008a00140078fb100263eac255856f0f5a031c3d48017041d004e0078fb10dda0024768804500263ebc27b8511041a0632009c013082e003c7d886ed00123b44022800504ca05e47d986210a2a06343ea84f31c3a418c02b84c10b2d05e60098265001e3ec40bc8f690c4e079c70e81cd89822ac20bcc01304ca000420981791c3a) (ReplayFast.packedGroup 6 0x66783800501c1005e0048ed1000a20ac841815a80273c1c27980091da2041c0038faf1f5a103c037800b1ed2024c00284f709ea3a5c7d589a903223d040dd801301de03d470e8fa5155a0a941598fb11f423e4c2c7908704123162009c1bb00123b440838fad00163da40038faf00261f248b4913906e2062c16485e51f66072c4a0852f1f6e0b4416b80ec802706ec0048ed11f5a002c7b48005254e163c7d88aad1c3a095401f807d02ba1e62005c0171d2e004c00580690051002e005862501e6001c7d7851b0372024c0048ed1000a006404d8c40803301147d5801300c200644648fb705a2014c7d240198026005c74b8fad00323c2c12a4019800e3ebc2079181232a03cc0048ed1000a00b400c85c11c390186005862501e606e40048ed1000a1f8c0a74053802e3a5c16b80e4808b005c74b800b0c4a001c7d7851b0372001427a810d1c3a015421580f30a9621043f281e503222a5a009c00b0c4a03cc0038faf0a3600247688005092a014c7d680131f56013420684f5021a152c70e883f0986207c4928fb08027014c7d68495002e3a5c0058625037200247688001097e13047d88e1d002606940224053892a005c74b800b0c4a03cc0dc80071f5e0014000840f00c23eac0298fb10b1600b441591950fca20fc04e8c6480c3001c7d7840f00161894079851b000a13d4086854b1c3a20fc00c91950059014e24a80171d2e002c31280f30372001400084c501fe1f8c41f809d03c901160c8881480533c2c70e4019801617ec004858b0b2a01847d840158da63ed2009c03f1296469c412400b800e3ebc28880131f62002c24a8fb3008a004c7d88029001700547db80191f5206dc0098fb11f66001c7d7809300123b44000800b1c3a00fc075894b00c61e7c16a87e51842189c05e400b80123b447d980151f6e000400c8fa901e6002c05882d518423d040c98109039e3c1c0db80131f620014313884b02b23eac0298fac8017004c7d88fb3000e3ebc0048ed1001601bc7d680531f5615bc03d40b180323ea40098fb100123b4404d81b7000e3ebc04988590fbe00146324015802a005c74b406380d202c200ac0131f66018c00c8fa905ba06dc0098fb1000e3ebc04980091da2005470e8069007e03ac058d0ed1295005600a8fab00323ea416e80131f623ecc0298fad00de06dc0038faf0126001400080f30c4e4c9c6208845013b0644071881480a713041af401580263ec40038faf00123b442b780150016014c03dc4f5000e3ebc20680091da201340028439104202e404d813480a7004c029401580263ec401480131f6200647d480f3000e3ebc04981b705ba01ec70e840d00123b442b7804d000a465c903851d0f82207c8d687df087213cc27c8e97069a064408b8c2f1f4a0054152825b1f4101ee03484b301d643b403d401980263ec47d980071f5e002476880050002005c3138e97012a24a47db80191c3a00fc25c894b0faa1e6437991cd1f4a0a941598fa11f26082412d401980263ec40008fb3002e3a5c04a89291f6e018c079862700323eb40038faf081e3ed43778ccb232a20fc4474019800202544948fb703a2001c7d7852b0032037c4aa82c905c63e847d287550de6210c39e88511f561b6c20b84c118f1018e7d884950956011624f8fab06be3eb200cc00700021fcc0e889551d0d004e00c8fb300263eb403180451f55018e7d980010032004c7d680cb0946387200cc00500123b447d980191c3a00fc075807d0f32454c0318f07020e06d40ab40639f66005c74b80131f5a00140048ed10032387401f80eb00fa1e648c081cf0e7602540038faf0a3201bc049800110b20b2406780df1f4a14bc7db848f01c9006600080cb000e3ebc0098fad0a32103c7d5801900c620f404e847f00de024c07988730e821bb433482c90d9a3edc29786e480333eac00c80071f5e004c7d6851900123b44002861f01e613d4086854b1c3a20f48dd886f023102760038faf00263eb428c8827232a20fc031861f01e613d42a54063800e3ebc02bc6cf0836340a00cc019092a001c7d780131f5a103c28c806f00123b440028001098a38747da80f3007e01f400680ff0f3244ac8a9847f0da624a47d481b712463e8461081cf1e823c1c08481568033004c7d584951f5a3ed400c8f408037003400086f50dde3e944db8fb6803300340038faf09ea03cc0048ed10a3201bc00280010212064c0018e9700321fbc2208fa51f6e24a47d48d5701c900660c981b3021213d4026840f00de024c41f883d232a1f0440f8789227230e4110813308760c9431e88910315004e0038faf0126002476880051f1a3eac026840d01e6144427a8013092a130c70e8fb510d23dfc3cc87a30ca60e644228f930fde3d047d282a1021206cc3fe923b0df60a3c7d0401380123e34295908b0842004c2c3801880271edc71a85de801f17dc309400780123b4400d8f69000e004c74b4007800e3eb400d8f69001e00247688ab1092a130c7a08e1d116a1784851400780363da402b84f300123b440038fab000a3d0404781090366064c0588063013a026400082c901be07447d480b505a902c624b8513081601bc079804d10b2465c61d91230f7a206c8ca81330876079c110406380363da407980091da20014031409d80363da407980091da2001429380639f66))) (q (ReplayFast.packedGroup 6 0x2efa08fc10b024237940058129025e0464038810d02d2054c03d8117174a047c5e28139197e42745de4139978a15645d28747179e18e46f2800b085604e208dc387023504e631486590b220cfa08fc07b010600344848d2b0b9e07d4390872f0ac611544c0813516250436041807b022e2ccc006810d023e2efc4848d2b0b9e07b40fa87210e4e1cac397856308aa260430d8b07026b098460d8380823f2e6c08585ad023e32fc099d09d1761047e0418bcf089a04762a08b50821b020c03d81170ab22ccc085868d174a1d1c08f8387021a2f1477a85ad023a04cc5de844d238e48e418b410d97ae020c03d85591666042c006810d121234ac2e781ed16a21c84393872b0ac6158422a84ef1302186c5de826109ae218c6fe8f0909821e9a099cbc5174a32fc08e8bbc823f020c08b810b001a15645d28747023e242469581ed0e421c9c2b1856508aa2a341f7411f974a2f1408e8bbd197e0e1443b411d8b5a17f457a90b30bce2aca08dcde503ea017c3b0821c8233042c6f2800b02520484038811703aa136a08bd36314b90436041830300f5042e1028a29143e042634c8558820f03f42db410388624dfc32c40ff825e3fba07bc0f720de1bb430187450efa1de41e686c50fee1a743ac89d681ef459430187450ef21b143fb8a2681e70e840c9890e81db066c1ab40e996aa2ec48da8bcc81cf018451640e59e8a038e4e988191395011e023858881c30fa46d382f504520e7c15f40bd9e8a02f44f540db805e04e2069c64904d1033e0dd93188197475455440c99706299a063c8a9118102ee13e869e802b02dc00a8f4506664b4c1db884f1682265c2ac4077808201dc1b640159e8a02ec00a80bd80e20f2a00acbeb156e02f4522838b1b4e08a435e8fd50ab249f481e801515dd02f6487812913d502ee5f5838b109e2d0405cc6c51662470c1c440b79e8a2cda05aca8b10323d1454d40b18ef217ec46386ac813b305c09f409b813601c48cc8ac481373d1456c40818ac2371c39b876101024bb40588b83013602742e783730d2a1a6c2d588a7139e19048c9810b0d2d02762b08647013a0dcc5118422813b1a5434d85ab13e2229a04dc081013a4bb41f5809a813b4bb404080b1013a243c4e940b1921e28ea04ec08103b2026e4878aae8103004c04092ed146e07645374081a5da29ac94d8a6e80fb01c4005807b0ab204bc102407b80e22dea033c0710ab101969618a5880c704a452d40618ba6322450585cf143a018418891612385018664485d30b9e28745188a0b0b7a28ba02ec5d50eb5004e0098071233226fa02dc3b712b5015e5a086dd227501561e08a2e80a7379453c405195de4a6c55b404583d6088c0cb8fca806b1b1491090f9005b0a34269888d212900a635f8572804316b4892401b8e8a180c2ab85a1224a430c3bc877d036e03cc28b82dd1116166a00ccf0b0355005e39a8354802b0f1c17640139e8a2722005ca9d092500264658a32800f176c1ad8dcc800b303c58f400381920b949c1400180163da400b84f300023eac0018015000e3ebc27b8e971352347c20b805d000a004c70e849500123b4401f80ef00fa1e6c3df81911e82042409a856d269e119a00bc0050026387400a849500123b4401f80ef00fa1e8c42280071f5e14447da80171f62002c7b4854b0a9a18847d981cb0035000600a849500123b440098e1d007e001404080091da2005c7d8856f000a004c70e80071f5e103400a803f092a3ed436f8f9300021fac3df843909e613e474b805b0322031c6174017802a12540048ed10026387401f800300163da40038faf0126001400084bf1f6a3eac0778869021a13d4006840d1efe1e643d18653106221147c98d030fde11042f08fa51f6e0a84567852d02be3ecc7d4860102a100560038faf002a3eac0098e1d000a21a408687990f36187c41880571a0617fc7d940158006105c845852b1f66004c70e80071f5e001468e8d1f00ca3d042fc85e51f6a12ec4f040138006000408180131f62000c0038faf00123b440028fab009a103425584f50ade10e478088210bc220447da80710b9a187c0f840138006002c7b48007000a130c5568f0b1f563414283805513b5000e001800b1ed2004c00480011a3e3f6c017811d02360f7408f400380163da400981c7000e3ebc0048ed1000a06440018e1d007e00547ed8051023a3d0400b862b1f6609540df85e501de3c1200acfb10012347468f801500ca41ac339401786b2039a00ac4cf000706440058f690026071c00380090002347468f816300ca26747a0802f004200d404480c125f61d7c48485f7002a131c00180671d2d00560058f69000e3ebc002862b1f663ed42f280711429004e7d6800b1ed2000468f8f07002616542c78fb31f62072c31587730402064400a809507b900560018e968027004c0038faf1f5a00643e486cf167200543fd8fb2802b3eb40038faf081e14647838013002e120c00c87c90d9e2ce42f087cf09b244e43348c3900163da400081cb002a30847d0802d005222f47d48caf1e8100b60058f69039600046108fa100123b4408381911e82328c0168fa903ea30b2016c00b1ed2072c0008c211f4200247688107000a33dc651839505e23ea200acfad000e3ebc20785191e0e005c00a84828053002c7b481cb000207fc315849f1f61) (q (ReplayFast.packedGroup 6 0x193400a408b822e0fe200dc08b0035056604582da82a3022c854414f811631020a4c08b0f55051e0458188827f022c40e413d811625ca09cc08b264d04d604591228267022c7b2411f811628d208ec08b0f2d046e0458c3a822f022c3c24107811630fa073c08b09150396045885881c7022c3c840d7811643ba066c08b22d5031e04590f081870fa457740b1921e04a401140ab8a2a145c8224093a42a052a048c10b1a2a1074063868d0ab1023e038812a80a31bbc37a8fe88067299c3628a648047008c047876100a1008e019802313b2236c01189d9012244d40714091812237944878012812326f4019802313b23794090812b0122024c07283bd0d7e41641b0934108b628540408a0e8127379409587371261015621587c2806708a46f280130066008c89a89d880a3008c4ec8de5114a0302011c02322de28c2011c023015628943768a2f0126015434e90f8804728bc0558a250c761bb40498a151bca004c0118121016203946d38229191e26f4095818101221e1c0288a0b0caa156c21585ef0d520cba058c0230242379451786bf0156289437683b7016204ac04880511ab502c60558a251bca004c51786bf076e0cdc2ac8023024218ec3768241035e323c02883c7048648dc4ef40239bca004c51780c3004502ae6f280ab0162008c6f28013015628bc05880c3868a1c24190870d267636641d140b185220484619812a815728bc04980551d1202ea049cde50026024c071916f1462030c51280cd137a0edc51780b10d7e02ac4ff812b20663fbc3298d5a815702c404980e30ec202aa058c0c3144a28bc31d916f0d3a03344de8de5002627cc8b389ff14161d1405840cd818628948b78a310126038c51783b90069030e04980e3076e28bc199899701774b4c2ac40939bca004c0498de50bc6004a049c855137902460308256811b035c1e183490119023e5058a2f13e628542e18304811b071410c823b01cd022e4278f450176246404588bf011e02340ce81d91145022e7a2808f011a02440668763134e022c7428c231f2e25fc4d78b190d8a3a32045cf45019a024c061819117ee022c05480a5053a183c30880df053645ea049cf45012503462e78a2c8127024c4ba40cd9e8a0332049cf45011e024c06840c39e8a030c47e91a1078e02ec48c8985216a228a061cf45018503a677a84ea81a303442f740c39f32030a068c55b12c902ee8608de511ba44d405d40cd9bca02ec46e40c39bca237205dcf9911f902be62d86f318e502ae1db8360814f045c05a4015802a29e204ed211058d01960328a14811300e419c935681033c2c4d0808880af076c1c74051871a02f2022cc5f18c21dba01bc1cb043500ce6d380e48047004c48780e4803b2e6c3a88bb08013008c3b6876726b20ef40fe80090c56358a004c3bd0eda1d9c9ac81fd0046174400e85cf00120ef40fe8c17270e1db415c845921160edc2cf82290ece1db412f824504864d3418e8cab06f900263b6876726b2097c39b84510ac6181c0048ce504ce3772004c3bd0eda1d9c9ac81fd0046007415c85cf0ba2305c12f8451255611641588229113e1bac37f8083109e156400480e8804700743b6876726b20ef40fe80230b06158c2b285b701862e22011c01d0046048411481d5109e0edc3b3876d04be26245fb83471532431c5354023803a0ae43b6876726b20ef444f8c1703fa07542d98cc5270e4b5c42787670eda097c9ac8cc511d60edc21181210b6614241de82b1004609bc381886101021b9c05e838b0d0a37c445588d502de3cc2011d06b0eda14241db83bd014e014200ec76d0ece4d641de889f182e07f41db825f003a371c6b1861112b218ac4a082bd198a0a7c0198992803b1db43b39359076e0ef460b81fd04be015c04e84590ffe213c05785cf0ba22fdc055802305460074012908b020207e40e481c7063a02ec13a8376803b04040fc80cd03fa173c60b9089006e0074228908b063900de0198037028e422c4fb82730089008e0fe862b0b9e305c44f8f9703aa0af480d829f004600cc01b9089028e3f6c84588d701a2161c19d9347049203d416681d30386227460d90f0815f027402b876d0ece4d641de889f03fa0edc12f85b7008e04040118b6e813b015c1db876d0ece4d641de81fd013a173c2db8101057a406c187409d877a1db43b39359013a015c60b81fd0ffe11640ea8c6d015e174444140af8eda1d9c42783b704be2fdc0558107015e2a649628a14820f2af48b7853f15d102be0c090c7015e0154094867f14fd02be70484a31eb102ae05e8a79258a2ada053c3830ba215fc0228bf6813b07f4556810680af03e43b6876726b20ef444f8c171282072c02b83bd0eda1d9c9ac918f03f9015e3b6876726b20ef40fc81c9038e03340fe80a7109e1f4c40a80af069a34ac2c38025113a099c2ac809d00ad029e1de876d0ece4d640fe88830eda1d9c9ac8c17113e097c542862b1ac611640c380a701560ab44a087c3042e258c0e4857f0af227ec1308445044d04666f280ca822f243c04d410d9e3e39240b58f8280f701c4090810b1bca002c094811709b6020c090810b1bca002c097807b025201c408b855902320034086815302d2047c346811b160e04744848d2b0b9e1c84397856308aa04d44c0411d8ab21a345cd8bbf02660e1408e41338266) (ReplayFast.packedGroup 6 0x355404f8c5b02ea05c40b38d6919aa321c04780f906c6356416c81471ada1dcc31583872395023e0018c5b0ed61ccc39b8739035a023c6b8409f80061cd439b873921ae052c0c880b7186200f43d6809f1aba13cc34940b78e6e1ce40a580032426068c08a8cd502d6321a03ec0030e6a1cdc39c822f1aba01f458f807f186200fc62d90d7029602b4349407d800608bc6ae87350e6e1da424a84a308be3584020c5c70a11002e08483870212035c00180cf04ce1cd43b587330e6e1da439c811302c20d9c05b800b166601c403e810b058e02fc37a80411626314c68083e711da068c66440bf80061cdc62d8c8711da068c0b58cd4808323cc3d18845008212ec37a8f6f017e3fc447240b7800603bc0348d711a2236746508041059e070408f8dd71c4a02dc6e284950a2204ca089c0d700061dac3b482be8213035c001828a81af099c1378d8d0e6601c40c740cf819e09bc5fc40cf982a01c4399873500062fd437a8bcf135603d43b587690516033c1638875181205841b3851117fa2f7c16781c101ad0406346810881f701c45e740eb8ca63322067cbe90ca6300205cc7330e6e176a04bc0030509025630e8880812719c42ac406798d219c462a4053909e33b40b88022804b0b3448e88fa8007000c3998737012a009400a809300ce014c2968c6d019e3002012c0530006019c8d280251889019e04b809300061cd438b87130e661a1c0334097812a025a049c0950125014e04a8053012f09d41398bf880a7025c00187350e66014c033c3110105014e0338053012a01c460a4053812e025400187330ed2156405c833100a5025e38b87130d06025c8b840b9812a000c39a87330e6e02e204bc7690006025439a87330e6e09d41368c19182a2fa403880970a1202e622f842f1801025e038809500062ac460487350e66171c1528c0117e2194c3548bcc812b02540018769156202e404b850881731cd439b800308be02e204ac003002a1ccc39b80eb1b76129c04a40eb8e6e000c00a8733097a12a42ee8db2819f12c42ee8c0c8173000c00a87330e6e168c2ee8da9096a373204bc5c70a0902562ee8dcc81273054033c27f1b190016250801480070014001800d1b1900160018097001a025424a827304fe34dc60a8d4f000a310a001c4950e661cdc39c8003017209cc13c827f0186024c033814b011e314c62a8c4f17ba0104075816b00fe064c3cc8363226e368c6314067817209fc139810117da000c5f280c301261c5c389871b0ed61ccc39b8739266206ac86b80cf01f62f7c0b68c0d0bb618c4033868312520e02033c7331766019c6024101800602e413c8273092a1dac0808cc9199a06ac077811280cf19c403341138082304c1528cd08203000c3b581a9000602e4061816b04f209cc24a80cf18f6010463f80eb0ed606ac60982a51905033e3b587370e72284a049c76b0e6e1da439c8ced182a06540b88ca1012615d2061c733017b213c01140b980061ccc6c680bd01722fe466c876b0e6e1da439c80c302e20114049c115012502f63998d8d0e2e1c4c13a8001017a35f4338868700cd02f639987370986198c6c240b980e2008a001c7170e2604040018d8d017202f40678669091235f4343917104da09d42948cff17f210cc6c040cf8202000c39980b91b1a01c405e850f004612542ac8173000209b413a8cff17f2033c18d82010c3e23cc0779241022d033e39a876b0e2a1ccc39b87690e7201ec599804502264b5c0a58c351966322c0c88b1f02de1e641cc8d97019d05ce338866d1afa14b46c740bd81be47a40c540b98e261c6c0e481c706f5000e13983fd00060404389871b11d241c40b981c90701000e13981990e2e1c4c0f680b900061a1c244892e81731ccc427855904e606640f6861f004609fc13c8495017206940ce8bed0ce219b405e8c19060e41920d2ccf50ce219b468381a51a25067607788f30f321e8c89b884503390696172852d0dd5067608b850f017e145c1839065205a34ea08bc7330ab21cd439c85510dda1a340058b331e7e2e6a05cc4950172305408b80410dda0c1c28780ef0cf506661fe81010e261c6c6978c9b0701001e3998737000d065e57486c515cd030e0618c8a832b05ac13f8c1480071c5c38980dd0005064e39987370e7232840478c48831f1b842dd8d8e83171c4c38d82e306f1045e39986e10b76375a061cbf902d6336205ecc050a5a306205ccd1104f2363205bcc15002a2a7c60184af1b59014e5f68c050cf2306201ac3cd01c100567a2884f00a645bc1c580c3006a005405b8b410dba3a4201ac0bd148a0f1400a80b722de0e2c05c8035168102e605e8a4501722bbc2e28ab681870cf408b80b722de0e2c05e8a4501722bbc0618ab7035e0f1c1998b4107b60ec2061c0bd148a02e42d38aee817b02c48b7838b017a1b145a040bd968245bc05c8aef156e005405b83b706660e2c496921f21f20a341d483c701861dfc3bd83eb05f2146c38481d717de08ac1a140b9817244d455b40b9806229e405c8a45017a04a464940b9968245bc1c58661017106269698903157e156200ac64d067a00520c3c5270a6105e604d8a5b00c6431c5d7406380c602d20bbd121098d05ce77a82168073190c96c86bd047200e4140866682d33d140b2c84f0ab105764278f4515e5056e1a88016822f)))) (q (q (ReplayFast.packedGroup 6 0x125426280b90c3e18ac026804900ce1bc401f804319bd019e00187331ac2014e038866b0ab100fe0248007007e322c64a827702fe31fa026c0010006375c6508d711b7633b403581b505a21d5407a8513108a041a024c001000e000c6ba8ca51b1e33c46df80f50a2606d413b932b1a75010e0038ce319b2144c205866b04fa03ac350403f80d61bc401ec2d1036a145c0ac4037800245c400187690dfa001c39a87330e6e00540418dd7194235c46dd82d10a2e01ac37980f5092e36b422f8aad09e633b40da85d70239004e00387330e6e130c2ee400b8016004c9c280010006001c2618dbb1ac236fc64a8db701561bc4168806b03860562009c00b0002000c3b486ff000e1c646e78d69193a18b46e58db305a2148c03581c30de603d41a985f915621254260811b09e605da005c00108d645c40058dcf1b9a19ac0b4400b800e4e14262800b08d600048b8800704ee02540b4400b8002000c6c78c8b1b1236346bd8d5505a2070c07a81488003001c000827d007a001c01b80030ed21c0c00587350e66000438b84c50e26130c30b807b1ae209dc69b82cd1b7636b4205804d109e344439b8739025612543b582bf1f86389400984f51b8900de01e800700061dac39987370ed200dc1ad80870c5a345c05b40379b9a002c01b800100061cd438b87130e661da4381803f0d0e01ea01fc277000d00de005803d109e001c26080370086000c3b487030e661cdc2b7803f17021bd467d404380061da4381884f1aba1bd49b0403f8e6a1ccc39b856f0ca62de201bc0030ed21c0c39a87331ad2010c686400b807a213c000800700061cd43998769007e09dc0058d691a1a373401b84c10e06010e6d486f50ca62f3a01bcd311b9a1c5c38987331b661a1c049400b807e000402180070e6e00f405182770006130c262800b1b5a35c46888d371942330c6dd804f01ea0b34103840b0a2621b2005c7370e66176c000803f000e00f402187390e6e028c0a58037001618c2021c007000209dc01e884f0e2e1c4c3b587330ed215d463584c3098a185c0338558807f000c3b58769058e1ccc42780230e6a1cdc01f80430092014c62986530221014e003859f007a1ccc39b8739029621e4051800b0c5e0d6a024c0070b3e00f43b587370ed21ce42ba8879014633b40b68ca0807f167c01e876b0e661cdc3b48739007e15d443c86628087001c2cf803d0e6e1ce463388790146337c0b68c90807f001c00082770b3e00f442780030e6a1c5c38987330e6e1da439c84c10e061a1c04885590c6a21e4033403d800200ee00380030ed61da413e8f0b058d00de0038aad000e075403c80030e6a1c5c38987330ed2130c3818617004b01ec0bd810a8017000400387130e36121418940018e661cdc00085db1b0a1ccc39b835a8003001c39a8737000200546c684ad094235ec9b88d7c800336340018d550016187c00387350e661bd401284c3098a35f46bd817f000209c467f865301f5009600680070e261c6c31a862d01fa24a401b82ef06f1001e003800b80064df2003c03b009201f4003800b0e661bd4029400b800e00ec024807d0016023c3b587370ed21ce437a8ced0aea34dc696811510ce3282003c03b0092025c00a807d0016000c38b87130ed61cdc3b487390dea010c33486830d0e122400382851a6e00942ba814b24ea07cc0af803c804b00fc012404380fa00ec37986f501160124077809700161dac39b87690e7234dc6eb80430f322c7c03f8c43007e027c2ba4043859a01a40218dd10a2a051c0728d9d03860d8c6504043a26e14bc56d8e211a9d00f6389871b0e6e1ce4696811523e500ee001800b051201f40058097009200f4021803a80ef213c589404380ee213c399873901964d841a3403b81de333401d807f0f321e848a9880d15fa3484399873901960d8c63f81b502d60bcc0ab810f068900ee39a87370e7200ec01f804318aa34940a6814b1ace0a4a01ec00b014234dc02480ef012e1cdc39c807126c231540a58191034630ac01e8cb7163d028602480ef012e01f416682fd06fe2022045c00300160a22024c0bf17ba022c0508c0100fa002c5f682cd00da03d404b87370e72435c0a58191009230440678c190a2e030c27984f509f630245ec92e52426068c2f08be1020a04546fa8cce819f022c39b8733019e10f460640cf812e002c5f6806d00fa0b340508c01011602fc5ee87370e72052c0248c1103221ccc2ed861f0c562b1c0528be50d6611245fe40c3811601f40058bed059a025c78e40498322145409e8be503462f6427d8049031902fe045884f26c1022e05f807c8027081c03687370e72030c53d8013024a022a061c733017a04bc0918150814301f405080bf8dea3052050c08f017e2f6439a8737046a028427984f705262c3c60440a18ed6000c3b480bf012e01f407a8bd900162fb416682fd100e46ec407884505863c7405087c70a22427c60c8c090cd2389205fcc1510ea3024288808f00fa002c5f682cd01ea025c39a87370dea3c7417e84f3101221fc8ca8417180a19c498540b798420afa04bc00b00060a1424a87350e6e025c05b8c0122f2105c60284a1182902de04b84ad1829027e0d1814a812f1914047c00b012d010639b873508be1da4020407d80062fd40058d1901de030c03e879b23761e6403480030ed6) (q (ReplayFast.packedGroup 6 0x3d4626806280fb1d941df807d04f609c436c827d080e0ffc4af8677063e057a03ec1850ec20efc1f2824500fa20e401590a3061a022c00a808f08c6233a047c30d077e00ac3b087650ec60274161818321ee03745878fc309bd022e2698a6100de1d8447882cf01ea022c26f92030a1e14a418580cd0de62aaa045c7610ec600ec056845721ee0d3c0d6407d8ec21d941f283f3262e0fc41378363028a029405682a911e204b48f091d72372112452f807d0dda4a5c066851b126901f609683e52646018e28780c6803b022c031801d011d018e031807c811700740458b0680c7008c0318093179a2e6c3b180031046156c00e8b0700a248ca00ecb9b0122000c5e688230ab6417400e8b5480c7297409480628127024489a8b068123024452e809303b22892049ca3f15ba024452e8de515424b14512409197361d140488add23461df42fd85f509a63ee41468bcd22de1992048c74501222c1c1e6877d0c1618240488b07079a1d146f28aa1131e0fac1f4877b01e20b4407390f50742379455085e115aa243a048c0911bca1d844c8805e81230f94047c661160d022e4c88048810f050c06280d50b06091c21689c080c7243c56e401d87ca178400e8add076e1d8c0318bcf179a49745cd401d872a007203ecde5154101ee03d807d16ee021c7a280151732458c5e7408781162b4c043408b80762d4c1998bc7010e1d2c8da8003084e26ea043c84f179d02164278b8080ff1d8c495407d8d7a014a03dcbcb0d7a0edc3b18c5100f3213c5eb40518d7e014203ac8ad09920052030c0030ec20182038cf45109e2bea035c783121d00060008ece80d3000499f40678002186a032c00112fd018e0008ca880c3000470740598002464202bc001139d014e000908080a30004848404d80021dba023c00112d100ee427803a808b2a540948a548077113435f850b12de3794022803b009a184c9508047070e362c06040479bca011401d896f009a4a843098023089a015c0fe80470b123b2c2cf862900c5011e6f28045007625bc0268057089a1afc286800700460164023859f254237943148178809b3794022803b150a25bc0118007089a1afc2858761197e230c060849100ae07f4026871f0e9a113c2268cbf0ac225e4485859f00a24cd44ee85fb01b228e414f8de90b764d0479e8f811ee22fdc1cd90c901350146226850b1bca43fc5c4808500b21f6437085bb1f023d9c7c8810d0ca6229a026cde5008a00ec22686bf0a1632fc003902f0b0a00046f287610182230c02c8d6309ca279485e9184809337941c380c10ec2184c9508d8a808b1afc05685848087148c0a740418d8a241a01fc6950029000e7a28002804b24340684003909e000c8b78bbc8007010c0208bb1000600940208bb1007e2d3432889f51775000e6f28a9900060f145c68745008a0c8c56b8feb24e62eea022c043008a37940208bb10ca62a6400a8101004603fc5b58b8d0e8a099c32783450e22012409085550e1e1b047fb85828093011400a8de515320d1407f87110ef204845b5855512124a82022d16f00822ec45de869b007e2d342188024808700fc5a680411762379454c81031bca2a6401f8b4d00822ec400a8043175e0d1c09083430e1a196421584351a562daa021cbbb008a2ef46f28a9900822ec46d38ad71baa010c6cd8100808b00046f28a991b4e2b5c5dd8e9d008701045d8863b0c3e00546f28a99007e2d3458083471c3619640908b6b085616242cf8061254242e2020c0411776016c05d4041977601045f58bbc80834b4c2ac8ad7031249f4580403f800201045de86b7000600fc1df876f015a0c548988236807f001c56b8b01079a000c31f803e8083000c0208291176101060018029177500fe6f28a98807b14fc00a40038006213c7a280228077173c5104003909e3d140018a591602076494d8ad7006f076451f40258caa2eea009c3f70341002e8e28014800f00044984003a182213c6f28a9900062b5c191806480070f645dd8de5153229641d98bbd06660ec414687630d8a487c2d28bb102621af46a98b6a8003004c012800b0b3e1dac39987370e7200040a59275098e000c244803f0cc624bc1ad4003804a002c2cf80130e6e0004263873921ae1ccc112835a8003001c009800100061ccc39b87690dfe002c21e80af26ca167c1ad862d1a2e021c0128735098e14ac06f803f00f6375c3798d70804b001c0098001098245c400187690dfa002c3998737087a100404a827700a23632009c03b002a002c0098d7d094a3632009c015001601046bd84b11b19002e00080030ed21bf40058001000e1cd438b87130e661cdc00980251b9a028c6c28c6b04ee1a0c03d4025800e00dc13e8024806f000400384c322e21cd43b587330e6e1da46c6807b01460112012c0070986131424a8001006e00946eb40378002001c2619171098a000c39a87330e6e01ec13b80a3012a02bc629839d18cd00960038dbb1b5a344413b80751a6d004e39987370bba000400387350e2e1c4c3998dcd01061a0c13b8d848017000400187690dfa004c0008dcf0e66373401b800b002600f467481cb000e03f43998dcd001a01e439a852b01be009401fc0010e2e1c4c967403d8002004c6e780031ad237343788c9d00d600f201bcdb322e2014a009c00b0002001c0099171006e) (ReplayFast.packedGroup 6 0x4330801f0772014c0d5805d03e6014202ec3b9075a0eac14d872f125e047c00140538002198400f83b901520294029811f00ba03c4049405d8002198400f80a900a6047c05283de80a7023c001808d0111014608f83de80230ee41968e4d0022036c1d78089053602340968003024a0744497927912990006023913500a20ee40298001075a0eac157872f035604b40c38002800301441dc876319ba0abc1d381ab03920004905812e8003008c269913b02ca1d3400080e880a30164017801d004618ec023805101ba135c1999189075d0146023802f003a008c3628051112a0362028c0231d1e030c072402f877201fa00cc019046e0f641e38de5000e1a24017890f068a048c384877a808301043bc401980ba0e4c02881f5077e374c00c818507b9014602e93070eb20e4c6f2802f02963ba40a68edf24d20014770402f805e01446f28f45049d014609085ae808b149c099402f8d1201143189307017a3794090815b0b5e0444017803d00cd00be090802f0b0e1c9c028402f83ee01140ad83b503de4c1c05e8121070e16bc6f2802f02be01b2033c0d701cd00be98380bd030a3d240b1802f07b90116090815b070e16bc6f29307017a01140a4813703ee07bc3b985890b06361c1da87210e56019c1ae40d78252035a0b0c6c501b9057e302804482b74c1c09080230b9e42b46f280071212022c01d80bd008a04a406b925f060905663a286050ef21b1401141578242022c2c141458c06051483d407d811601f200ac4710029055624b801482a3152400a414f8a6e00520a6c4ad002905262d88014828f11d400a41458b52005209ec69b002904ce2f084de800717cc001412f8bea000a096c5f7000504962738002823f183c00140f18c22000a046c5670005021e2b4800281031d840014069847e021a02ad0c1023d00b60cd808c800f001c0658059002f001c065868901a2033c1e680170d821ae4016800300d20fa417a83e0805b001c065868901e2034200bc00701961a240688059024a033a003c023005a001c00b80cf00aa02041d14055878e0f3411b80d0800f001c376801d0046010402a80150076033487c84d3033e027405e8e5301e901563768041000e007401190f909a61a6c29f865500aa039a092c3cd0ef602063a280f4805b008c001925d01e9005e07386ed008214fc00a80170ac203d43a291c3016a173c70c86470886433458440178046001c00e83b70c76033407a85570e8a1c4419080c4800f005c06592d3000d005e02c8016800f005c00381650046039c07a8e1500060edc89d802d23b5005e0408761019e2fac00b8125019501e605a80cf00f20342040cbeb000e039c0018081019d0496068927d0255020606580230082195c040839b20b5001e0ad80d10522027405e81d92536001c06740f1879a445c07a40c79d260592062d33b12f60e8a061c5bd0045020e10886e10106411a05fc431002902e608985ec812319540114079a0c203d2025c63b0206037c06880eb01de1d1430191c3121e0c8c6d3877d0dae1b54025871104560f542af855d0a8604d2021d2c50179008e6f28907012226e401180c700f202fc02180b9018317ec302806c8123008c04880c681730edc05f8745233a1df2021cde50046010c06389b9120e024642a80b9006f00dc05e40438086148401180c700f302e41e680908087008c09280031bca241c0c88761018a031c06091a1078e030c30f806500f202fc3a283e907d61df479f877b01e20bdc0dc80428187379448380c501863fc400d80be82574b4c0b24125824a02e419983b723c602fa092c023018e04944dc81132536075449d8520824b008c06383cd03020e84290401d909e0072024c84f0091048e4278196808b213c022411f909e062208ec84f251d00ce42780328237213c81f4117909e111a064c84f019104564278a888227213c5fb4111909e0f5a087c84f2315043642788708217213c49f4109909e259a083c84f12c1041642789b08207213c48a40fd909e246a07dc84f174903e64278acc81ef213c5ca40f5909e2a52077c84f155d03ae4278b0281cf213c53f40e5909e2d2206fc84f15e103764278b5c81b3213c5a740d7909e291a06ac84f14cd03464278a6e819f213c53540cd909e2a1a063c84f162103164278b7e8187213c5e140c1909e269205fc84f174502ee4278bc48173213c57340b7909e2af2058c84f15d102be4278ac08157213c47f40a3909e23e2050c84f1481027e4278a3a813b213c51b4097909e2952018c84f1499008e427913515ce008c00180970062299204bc521109e19845e1868917ae44d4573806b16b500c62f58ba2804744d4427803116fe2b9c0118b870a4100c642787f917ae00c43308bc316b6213c3308bc30ff22f5c01d80958a8e0052018c84f0ff22f5c5738a65012e213c5328ae70b6600c404a4097978603dc5d140958162241a049d2c701bd02464278ae707d607541e2893a80830104065408fa252000a045c5610005020636284d70e16415a03ec5f9000501b66b1800280c701f43b283bf061a0afc90082c7015201cc3308063010213a409b82830fe21d8439383f3005605541b2817680c701f43b283bf061a0afc900807307ca23c40c288ef00da0b340318145080646e48eb817d018d018e3b083e507e600ac42e84df2406))) (q (q (ReplayFast.packedGroup 6 0x641e683d507a6040c03880a101d6008c3a283230c76369c487871102a2053c115822d024e157409a4019801a000400480190e8a01c404b90b101ed005e1f5805300b5002602e8009001a3f740008037002e003401b801b009e056442a80f8804b003401b801b009e014c88b80f8801300446f28007001200347ee8001006e007403e802309a643e409180430065006e0068071014217ac0774017801a0322004c0090c6a005c2fd800d006e0014008859f017a37941b08007022604a448783450b3203e200bc00d006e000400880050102006c00b8aa7058a010419e8450803700344f381d1102500267ee800d006e004401d80050c5621f417f80090e3a1c9400b8d950d02020a004c01100120d8200bc02b0a4e1352000c00100b900566f2800d00f1000600080110076001400e86bf015a142405e806b01f2052400b80150051005e00080ad003a48d4014401580ca24446da8aad004d001600e800d002201bc0238025002e00ec030807101d621ac00a81470c0647dc8e1862907a605540028095027219547624017801a0094023801b078a000400b833d003a008c01885c5009500c6006804700360f1402c8016804b00c40238017001a004402f802502ca221c1e6807100aa051a012c05f009a00c4006801b003a018403880df004a01d40404025801a004407e81910172015c03b8025027a018e05f809080c3011c00d83c50b8a005a02fc04d0062011c00d800d0022064423585550e4e1cac04580b900ce037406f927d22920592026c031008e006c1e28017001a004401d86bf0b4e02f40388745028e05240b280610ab6166c0a9805f0e4e013202fc011003611ac06991151016006c008813b028100c600d80110bf6011c00680170322007402f8605010201f405c84d3006201dc748802280630f34018405f878a003402cc5c500e101568798908808f006c000801101f2030400d8001008e05947af916f0161011e00d800101f211ac00e804700aa026c8a191c280ab02dc0558011004601548a485cf0e0d015605f916f022a1952023c01b000200748b78029816200a401140318e8a03043be40179bca005c00dd16f001a00dc00d80471bca001c0278043016203e43a2803102461dea018c01d00f60c9c00883c7079e0f440188267017a04a43fb8345068e4d240538321045a0b9c9af911900da022c08f921724362424271812c80a703cc1f5404f801a00dc04b80d5013e01263a283cd0071011e0068037014203bc021805c806301bc0b2810108f611e40184041801a379406883cd019d006e008803b003a003401b801b027a45bc0644031919608ac116807b064e04d200dc0110076007401181550ca90066008922700d9003e02180a0801b0064008800d0116006c007807c80370264024400d870e043c20d8d8b07ba003481240038116000a008c0111bca006401880f50e8a006c37680b50c060102018c04f00aa00c4029809b008e02240574055a26a0042029c04f067a093c487404f803600443308001009e026c02992d302ca1b2c8e180f880a702f400e8001009e02bc02980b7086a0044330809b0b7215da029c001009e02bc008830d00e608a491280bc809f4adc008830d129e19840278063067a017a027c0110036015401140398746008a00dc0110d12006c00080d5010a024c07d401b810a02c401880bb1bca032c5c3801b01f500c600c8010805f059410890e0802345bc0188119005e45bc018811b121e00440584031806200e48b7802f006200dc02e802300a61b14098834700b20f341e780a3206a44bc19393490b4a1c3402786ad081a038c4018ce680f70be40ee83ec80b31dec384903480a7008c04f8033079a0da40298704806345bc00880af1bca0574017803110aa033201cc02f0142024c038402f9bca008c03d8001015200bc07385e3016d00be01c802f003a10d405e80ff000d00e603d8001007100be03d8001005e00e606685e3015d00be052807b000202a401780e7016e042c1b486bd00b2000c84d812c805f00e4017405380a61dfa01cc00d0002091401c402f8d8a000437b85410a6a151401e82f700fe033c817842b005d01fe36283cd253649f43bd86570efe06e40b287450bf604fc320808f021a117203dc00102ba03bc6f2807f01a100e635e86c5078a4d4c7ea863700721d0c03d808c80a7134c02940a99bca02a4035800681530a4400e80ad0152008c6a180b281530004077822900e60bd41f681d51acd02968b7811922de0214000807f0161024e72980bc811b17ec04740178002005a044c94701f1021e08980e0808b011401581d107c5016e02d809a80ff2e1c05e407b89ae25c203ac3050045019e82e802280b7077c04f40598d7a1cac043845d17cd000e09691ef000500de02c8011806e016c00e802306663794362863b076e0e5400390f9243e0a3406283b10e121d141e3834300e2041c3bf83e907d6082428d82f9002100de03b8001006e035202ecde5000d016e011805b0255014e2fd812e80a319342b6807b01aa01dc42a80b0808f027c09880ae805f03fc05e401f9c2a008a008c1b917dd00063b183b900021afc0264001805e00043b18065003a0ccc1d78023051a18ec3578dbd02c100060008661003e0ee4023801100a606b4028812f011e01b494892f9224201d426585dc80a3) (ReplayFast.packedGroup 4 0xf1400691d10006043c20d800b000200140a180ed00d200b425f84c51dda472c72781671e45008635c83c5001a00dc001800b000200442f680451f0d000e8b78002803b02f400481e1003a008400b40038052009c00483cd000603dc05d87450071000e008800b011638642218001000500a6013800d006e0044045800b0002026c70c84430005009e0068037004e03e409191c2804f00241e680bd003b42d4004401b801200041e680b6801745bc00540158012215435c80868017003401b8de50002001c0058015003302dc01e80b0802b001c2f180088017002402780090002007442a80b7022a018a004c00d006e03bc6f280d1001e003401b80ef00220024000800b1bca034419185cf01be01c40118e1502ae0d12005c00d0002037c038800b007a01da005c065003e0202004c00d00e2000401b801d1bca012c01140018002003401b80150016005c00483cd013d005e1e680f88013003401b800b002a0044004803b079a051404d400b80220024005810f00760014006807110d613b200ac00d006e00046f280150016002400d83eb002e016c49980968017003401b800a802b002400080110076003405a809d01a2051407a400b8012005400680010012004401d80190136047407780f900b6002a00cc00d00020044004803b003a)) (q (ReplayFast.packedGroup 3 0x16003800d006e0014077800f001a0014038802301be38540044005800a0044000800b0652003401b8beb0032001c0008beb0d7a0f3495b8fd5005d002e006803700022fac07e8109015601240824005801a00dc0088005013203f40848e3d015624cc03e4005800200442ce8005022e2fac00040058002004401d80048013004400080810721001611e8251072d000e008803b000200fc063400180ba003401b8001000600140129117002a03e2002c00d006e00240018017003e006a000c3c5001a00dc0008de5000e000c00485c501f2048c8d84001878a003401b80090d7200840008007006a007404d40018022) (ReplayFast.packedGroup 1 0xf451bca001c006803700022fac32680110046001427982911866014409080030d8a0d1c2d2890f068a1bdc10480ef013e1c241d183e70025)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43819 : (runProg 6 (evenMask 217) (s43819,get4 s43819 0) p43819).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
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
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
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
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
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
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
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
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h46 h54 h58 h61 h63 h64 h76 h77 h84 h86 h91 h104 h107 h110 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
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
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s43819 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3522,(R Z7735 u28 28),(R u1 Z3 1)⟩,⟨(R Z809 u76 76),(R (R Z4868 u76 76) u107 107),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1655 u128 128),Z5998,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2405,Z6761,Z2405,Z2405⟩⟩,⟨⟨(R Z165 u20 20),(R Z4008 u76 76),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1017 84),Z5376,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1790,Z6184,Z1790,Z1790⟩,⟨(R Z2660 u116 116),Z6900,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z368 71),Z4422,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1207 u20 20),Z5630,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z1960,Z6366,Z1960,Z1960⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z7196,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z609,Z4664,Z609,Z609⟩,⟨(R u91 Z1393 91),Z5786,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2183 u110 110),(R Z6546 u28 28),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3317,Z7460,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3637,(R (R Z7764 u28 28) u116 116),(R u65 Z21 65)⟩,⟨(R u65 Z849 65),(R (R Z4890 u76 76) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1700 65),Z6036,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u40 Z2459 40),Z6811,(R u40 Z2459 40),(R u40 Z2459 40)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4042 u76 76),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u86 Z1103 86),Z5406,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u40 Z1824 40),(R Z6226 u116 116),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R Z2689 u20 20),(R Z6994 u28 28),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨Z440,(R Z4480 u107 107),Z440,Z440⟩,⟨Z1235,(R Z5673 u107 107),Z1235,Z1235⟩,⟨(R u7 Z1996 7),Z6414,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2956 121),Z7272,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z4709 u117 117),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R Z5811 u107 107) u117 117),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2243,Z6600,Z2243,Z2243⟩,⟨Z3357,(R Z7568 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3692,(R Z7828 u116 116),(R u1 Z38 1)⟩,⟨(R u86 (R u84 Z901 84) 86),Z4989,(R u86 (R u84 Z901 84) 86),(R u86 (R u84 Z901 84) 86)⟩,⟨Z1739,Z6092,Z1739,Z1739⟩,⟨(R u121 Z2535 121),Z6856,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4116,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u86 Z1125 86),Z5549,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1848,(R Z6284 u77 77),Z1848,Z1848⟩,⟨Z2825,Z7070,Z2825,Z2825⟩⟩,⟨⟨Z484,(R Z4554 u107 107),Z484,Z484⟩,⟨(R (R (R Z1309 u28 28) u30 30) u154 154),(R Z5703 u117 117),(R (R (R Z1309 u28 28) u30 30) u154 154),(R (R (R Z1309 u28 28) u30 30) u154 154)⟩,⟨(R u40 Z2044 40),(R Z6456 u28 28),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u57 Z3021 57),(R (R Z7322 u28 28) u77 77),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4793 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 (R u86 Z1544 86) 126),Z5845,(R u126 (R u86 Z1544 86) 126),(R u126 (R u86 Z1544 86) 126)⟩,⟨Z2259,Z6652,Z2259,Z2259⟩,⟨Z3415,(R Z7616 u116 116),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u91 (R u84 Z945 84) 91),Z5048,(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨Z1760,(R Z6132 u28 28),Z1760,Z1760⟩,⟨(R Z2608 u116 116),(R Z6883 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨Z334,Z4380,Z334,Z334⟩,⟨(R u71 Z1161 71),Z5578,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1897,Z6320,Z1897,Z1897⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z7130 u28 28),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u91 Z531 91),(R Z4613 u107 107),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1372 91),(R Z5754 u107 107),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u121 Z2115 121),Z6506,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7386 u77 77) u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z777,(R Z4841 u76 76),Z777,Z777⟩,⟨(R u91 Z1591 91),(R Z5966 u77 77),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2295,Z6725,Z2295,Z2295⟩,⟨Z3470,(R Z7687 u116 116),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3547,(R Z7742 u28 28),(R u1 Z7 1)⟩,⟨(R u1 Z817 1),(R (R Z4873 u76 76) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1659,Z6006,Z1659,Z1659⟩,⟨(R u63 Z2418 63),(R Z6773 u77 77),(R u63 Z2418 63),(R u63 Z2418 63)⟩⟩,⟨⟨(R Z189 u76 76),(R (R Z4016 u76 76) u107 107),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5382 u107 107),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1797,Z6192,Z1797,Z1797⟩,⟨(R Z2664 u116 116),(R Z6923 u77 77),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u1 Z392 1),Z4448,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1215 84),(R Z5643 u117 117),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R Z1974 u104 104) u110 110),Z6376,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u57 Z2941 57),Z7221,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z620,Z4675,Z620,Z620⟩,⟨(R u91 Z1427 91),(R (R Z5792 u107 107) u117 117),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2188 u110 110),(R Z6558 u28 28),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3321,Z7476,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3645,(R (R Z7768 u28 28) u116 116),(R u65 Z25 65)⟩,⟨Z864,(R Z4895 u76 76),Z864,Z864⟩,⟨Z1706,Z6048,Z1706,Z1706⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6823,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u86 Z290 86),Z4076,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u86 Z1108 86),Z5415,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1828,(R Z6236 u77 77),Z1828,Z1828⟩,⟨Z2735,Z7003,Z2735,Z2735⟩⟩,⟨⟨Z452,Z4494,Z452,Z452⟩,⟨(R Z1256 u27 27),(R Z5678 u107 107),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨(R u71 Z2019 71),Z6422,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2960 121),Z7280,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R Z701 u77 77) u110 110),(R Z4716 u117 117),(R (R Z701 u77 77) u110 110),(R (R Z701 u77 77) u110 110)⟩,⟨Z1495,Z5818,Z1495,Z1495⟩,⟨Z2247,Z6614,Z2247,Z2247⟩,⟨Z3375,(R Z7588 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3727,(R Z7851 u116 116),(R u1 Z42 1)⟩,⟨(R u84 Z905 84),Z5015,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1744,Z6102,Z1744,Z1744⟩,⟨(R u121 Z2548 121),Z6862,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4278 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1129,(R (R Z5555 u107 107) u117 117),Z1129,Z1129⟩,⟨(R Z1866 u104 104),Z6294,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2829,Z7078,Z2829,Z2829⟩⟩,⟨⟨(R Z488 u76 76),(R Z4576 u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1316,(R Z5723 u107 107),Z1316,Z1316⟩,⟨(R u40 Z2048 40),Z6470,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u121 Z3046 121),(R Z7347 u77 77),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4797 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1555,Z5855,Z1555,Z1555⟩,⟨Z2264,Z6672,Z2264,Z2264⟩,⟨Z3424,Z7637,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3866,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u91 Z958 91),(R Z5336 u117 117),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1764,Z6142,Z1764,Z1764⟩,⟨Z2613,Z6887,Z2613,Z2613⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z4400,(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u71 Z1169 71),Z5584,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1919,Z6334,Z1919,Z1919⟩,⟨(R Z2876 u127 127),(R (R Z7135 u28 28) u116 116),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z550,Z4624,Z550,Z550⟩,⟨(R u91 Z1376 91),Z5761,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u121 Z2128 121),Z6518,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3204 126),(R Z7413 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z783,(R Z4846 u76 76),Z783,Z783⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5974,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6741,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3488,(R Z7696 u28 28),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3559,(R Z7750 u28 28),(R u1 Z13 1)⟩,⟨(R u1 Z825 1),(R Z4878 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1674 1),Z6018,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2431,Z6787,Z2431,Z2431⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4026 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1038,(R (R Z5386 u107 107) u117 117),Z1038,Z1038⟩,⟨(R Z1816 u107 107),Z6202,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2669,Z6937,Z2669,Z2669⟩⟩,⟨⟨(R u1 Z404 1),(R Z4456 u117 117),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u86 (R u84 Z1221 84) 86),(R Z5648 u117 117),(R u86 (R u84 Z1221 84) 86),(R u86 (R u84 Z1221 84) 86)⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z6394 u116 116),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7251 u28 28),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z652,Z4688,Z652,Z652⟩,⟨(R u84 Z1435 84),(R Z5797 u107 107),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2202,(R Z6568 u28 28),Z2202,Z2202⟩,⟨Z3325,(R Z7488 u116 116),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3661,Z7784,(R u65 Z30 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z4901 u76 76),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1724,Z6058,Z1724,Z1724⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),(R Z6837 u116 116),(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩⟩,⟨⟨(R u7 Z304 7),Z4092,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u86 Z1113 86),Z5524,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z1832,(R Z6252 u77 77),Z1832,Z1832⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7049,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z459,Z4508,Z459,Z459⟩,⟨(R u121 Z1271 121),Z5691,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2024 u104 104),Z6434,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z2964 121),(R Z7292 u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z705,Z4724,Z705,Z705⟩,⟨(R Z1499 u77 77),Z5826,(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨Z2251,Z6632,Z2251,Z2251⟩,⟨Z3382,(R Z7593 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3754,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u86 Z909 86),(R (R Z5025 u107 107) u117 117),(R u86 Z909 86),(R u86 Z909 86)⟩,⟨Z1751,Z6112,Z1751,Z1751⟩,⟨Z2570,(R Z6867 u116 116),Z2570,Z2570⟩⟩,⟨⟨(R u71 Z326 71),Z4296,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1139 7),Z5561,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z1870 u104 104) u116 116),Z6302,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u63 Z2834 63),(R Z7097 u28 28),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R Z492 u76 76),(R Z4590 u107 107),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1336,Z5738,Z1336,Z1336⟩,⟨(R u40 Z2055 40),(R Z6488 u116 116),(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R Z7359 u28 28) u77 77),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4823 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u63 Z1563 63),(R Z5863 u117 117),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2280,(R Z6702 u116 116),Z2280,Z2280⟩,⟨Z3430,(R (R Z7650 u28 28) u116 116),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3966,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z999 84),Z5353,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1770,(R Z6164 u116 116),Z1770,Z1770⟩,⟨Z2623,(R Z6891 u28 28),Z2623,Z2623⟩⟩,⟨⟨(R u7 Z342 7),(R Z4407 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1175 71),Z5606,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z1923 u117 117),Z6346,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2885,Z7159,Z2885,Z2885⟩⟩,⟨⟨Z557,Z4640,Z557,Z557⟩,⟨(R u91 Z1384 91),Z5771,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6526 u116 116),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨(R u63 Z3228 63),Z7433,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z798,(R Z4856 u76 76),Z798,Z798⟩,⟨Z1637,Z5982,Z1637,Z1637⟩,⟨Z2332,(R Z6746 u116 116),Z2332,Z2332⟩,⟨Z3500,Z7712,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3613,(R Z7755 u28 28),(R u1 Z17 1)⟩,⟨(R u65 Z840 65),(R Z4884 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1692 65),Z6026,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2451 u127 127),Z6800,(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4032 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1049,Z5395,Z1049,Z1049⟩,⟨Z1820,Z6210,Z1820,Z1820⟩,⟨Z2677,Z6965,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z422 65),Z4463,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1225 84),(R Z5663 u107 107),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u7 Z1990 7),Z6406,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2952 121),Z7259,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z663,Z4700,Z663,Z663⟩,⟨Z1459,(R Z5804 u107 107),Z1459,Z1459⟩,⟨(R Z2210 u171 171),Z6580,(R Z2210 u171 171),(R Z2210 u171 171)⟩,⟨Z3351,Z7516,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3670,(R Z7801 u116 116),(R u65 Z34 65)⟩,⟨(R u84 Z894 84),Z4973,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1734,Z6068,Z1734,Z1734⟩,⟨(R u57 Z2509 57),(R Z6845 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z311 7),Z4104,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u86 Z1119 86),Z5537,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u40 Z1836 40),(R Z6264 u77 77),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u126 (R u86 Z2813 86) 126),(R (R Z7058 u28 28) u77 77),(R u126 (R u86 Z2813 86) 126),(R u126 (R u86 Z2813 86) 126)⟩⟩,⟨⟨Z472,Z4532,Z472,Z472⟩,⟨(R u121 Z1279 121),(R Z5698 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u40 Z2036 40),(R Z6444 u116 116),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7298 u77 77),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4747 u76 76) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1536 126),(R Z5832 u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2255,Z6644,Z2255,Z2255⟩,⟨Z3388,Z7599,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3799,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z940 u20 20),Z5034,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1755,Z6124,Z1755,Z1755⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6873,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z330 71),Z4304,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1146 7),Z5570,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1888,(R Z6310 u28 28),Z1888,Z1888⟩,⟨(R u63 Z2842 63),(R Z7118 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z515,(R Z4602 u107 107),Z515,Z515⟩,⟨Z1340,Z5745,Z1340,Z1340⟩,⟨(R u57 Z2089 57),Z6498,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7377 u77 77),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z770,(R Z4836 u76 76),Z770,Z770⟩,⟨(R u91 Z1580 91),Z5954,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z6712 u116 116),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3446,Z7674,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z141,(R Z3998 u76 76),Z141,Z141⟩,⟨(R u84 Z1007 84),Z5361,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1779,Z6176,Z1779,Z1779⟩,⟨Z2632,Z6895,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z362 71),Z4413,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1202,(R Z5622 u107 107),Z1202,Z1202⟩,⟨Z1931,Z6356,Z1931,Z1931⟩,⟨Z2908,(R Z7175 u77 77),Z2908,Z2908⟩⟩,⟨⟨(R (R Z570 u28 28) u140 140),Z4652,(R (R Z570 u28 28) u140 140),(R (R Z570 u28 28) u140 140)⟩,⟨(R u91 Z1389 91),Z5777,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2164,(R Z6536 u28 28),Z2164,Z2164⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R Z7449 u28 28),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R Z805 u76 76),(R Z4862 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1644,(R Z5990 u28 28),Z1644,Z1644⟩,⟨(R Z2347 u77 77),Z6756,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3506,(R Z7721 u116 116),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3524,(R Z7737 u28 28),(R u1 Z4 1)⟩,⟨(R Z810 u76 76),(R (R Z4869 u76 76) u107 107),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1656 u128 128),Z6000,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u63 Z2407 63),(R Z6762 u116 116),(R u63 Z2407 63),(R u63 Z2407 63)⟩⟩,⟨⟨(R Z166 u20 20),(R Z4010 u76 76),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5377,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1791,Z6186,Z1791,Z1791⟩,⟨(R Z2661 u116 116),Z6911,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R Z386 u104 104),Z4432,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R (R Z1208 u20 20) u22 22),Z5636,(R (R Z1208 u20 20) u22 22),(R (R Z1208 u20 20) u22 22)⟩,⟨Z1969,Z6368,Z1969,Z1969⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),Z7198,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z612,Z4666,Z612,Z612⟩,⟨(R u91 Z1421 91),(R Z5789 u107 107),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2185 u110 110),(R Z6548 u28 28),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3318,Z7467,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3641,(R Z7765 u28 28),(R u65 Z22 65)⟩,⟨(R u65 Z854 65),(R Z4891 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1701 65),(R Z6038 u77 77),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2461,Z6812,Z2461,Z2461⟩⟩,⟨⟨(R Z271 u22 22),(R Z4043 u76 76),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R u86 Z1104 86),Z5409,(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u40 Z1825 40),(R Z6228 u116 116),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R Z2691 u20 20),(R Z6995 u28 28),(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨Z443,Z4484,Z443,Z443⟩,⟨(R u57 Z1242 57),(R Z5674 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u7 Z1997 7),Z6416,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2957 121),Z7275,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z689,(R Z4712 u117 117),Z689,Z689⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R Z5812 u107 107) u117 117),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2244,Z6602,Z2244,Z2244⟩,⟨Z3359,Z7572,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3694,(R Z7830 u116 116),(R u1 Z39 1)⟩,⟨(R u86 (R u84 Z902 84) 86),Z4996,(R u86 (R u84 Z902 84) 86),(R u86 (R u84 Z902 84) 86)⟩,⟨Z1740,(R Z6094 u116 116),Z1740,Z1740⟩,⟨(R u121 Z2541 121),Z6859,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4268,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u86 Z1126 86),(R Z5551 u107 107),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1853,(R (R Z6286 u77 77) u116 116),Z1853,Z1853⟩,⟨Z2826,(R Z7072 u28 28),Z2826,Z2826⟩⟩,⟨⟨Z485,(R Z4556 u107 107),Z485,Z485⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5705,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u40 Z2045 40),Z6460,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7326 u77 77),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4794 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1545 126),(R Z5848 u117 117),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2260,Z6664,Z2260,Z2260⟩,⟨Z3417,Z7619,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3824,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u91 (R u84 Z948 84) 91),Z5049,(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨Z1761,Z6134,Z1761,Z1761⟩,⟨(R Z2610 u116 116),Z6884,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u7 Z335 7),Z4384,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1163 71),Z5579,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1898,Z6322,Z1898,Z1898⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z7131 u28 28),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4614 u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u91 Z1373 91),(R Z5756 u107 107),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u121 Z2117 121),Z6508,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7392 u77 77),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z779,(R Z4842 u76 76),Z779,Z779⟩,⟨(R Z1603 u127 127),(R Z5968 u77 77),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2308,(R Z6729 u116 116),Z2308,Z2308⟩,⟨Z3471,(R Z7691 u28 28),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3548,(R Z7744 u28 28),(R u1 Z9 1)⟩,⟨(R u1 Z819 1),(R (R Z4874 u76 76) u107 107),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u1 Z1663 1),Z6008,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u63 Z2420 63),(R Z6776 u77 77),(R u63 Z2420 63),(R u63 Z2420 63)⟩⟩,⟨⟨Z194,(R Z4020 u76 76),Z194,Z194⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5383 u107 107),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R Z1813 u107 107),(R Z6194 u28 28),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2665,(R Z6926 u77 77),Z2665,Z2665⟩⟩,⟨⟨(R u1 Z395 1),Z4451,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1217,Z5644,Z1217,Z1217⟩,⟨(R Z1975 u110 110),Z6380,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2945 57),Z7232,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z621,Z4676,Z621,Z621⟩,⟨(R u91 (R u84 Z1429 84) 91),(R Z5793 u107 107),(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨Z2194,(R Z6560 u28 28),Z2194,Z2194⟩,⟨Z3322,(R Z7477 u116 116),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3647,Z7770,(R u65 Z26 65)⟩,⟨Z873,(R Z4896 u76 76),Z873,Z873⟩,⟨Z1712,Z6050,Z1712,Z1712⟩,⟨Z2487,Z6831,Z2487,Z2487⟩⟩,⟨⟨(R u86 Z292 86),Z4080,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R u86 Z1109 86),(R Z5517 u117 117),(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨(R u40 Z1829 40),(R Z6240 u77 77),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2738,Z7031,Z2738,Z2738⟩⟩,⟨⟨Z453,Z4496,Z453,Z453⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5680,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u71 Z2021 71),Z6424,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2961 121),(R Z7281 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z702 u77 77) u110 110),Z4721,(R (R Z702 u77 77) u110 110),(R (R Z702 u77 77) u110 110)⟩,⟨(R Z1496 u77 77),(R Z5819 u117 117),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨Z2248,Z6620,Z2248,Z2248⟩,⟨Z3376,(R Z7589 u28 28),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3729,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z906 84),Z5018,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1746,Z6104,Z1746,Z1746⟩,⟨(R Z2556 u117 117),Z6863,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u71 Z322 71),Z4284,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1132 7),(R Z5556 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z1867 u104 104) u116 116),Z6296,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u63 Z2830 63),Z7079,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R Z489 u76 76),Z4580,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1322,Z5725,Z1322,Z1322⟩,⟨(R u40 Z2052 40),Z6472,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R (R Z7355 u28 28) u77 77),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4817 u76 76) u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1556,(R Z5857 u117 117),Z1556,Z1556⟩,⟨Z2267,Z6690,Z2267,Z2267⟩,⟨Z3425,(R Z7646 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3868,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u91 Z961 91),Z5338,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1765,Z6154,Z1765,Z1765⟩,⟨Z2619,Z6888,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z339 7),Z4403,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1171 71),(R Z5589 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z1920 u117 117),Z6340,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2877 u117 117) u127 127),Z7139,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z551,Z4628,Z551,Z551⟩,⟨(R u91 Z1377 91),Z5766,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2131 u107 107),Z6520,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u126 Z3206 126),Z7417,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z787,(R Z4847 u76 76),Z787,Z787⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5976,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6742,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3489,Z7699,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3608,(R Z7751 u28 28),(R u1 Z14 1)⟩,⟨(R u1 Z827 1),(R Z4880 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u1 Z1677 1),Z6020,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6789,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4028 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1044 u22 22),(R Z5387 u107 107),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z1817 u107 107),Z6204,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2671,Z6940,Z2671,Z2671⟩⟩,⟨⟨(R u1 Z405 1),Z4460,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u86 Z1222 86),Z5650,(R u86 Z1222 86),(R u86 Z1222 86)⟩,⟨(R u40 (R u7 Z1984 7) 40),Z6398,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u121 Z2949 121),(R Z7253 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z653,(R Z4695 u117 117),Z653,Z653⟩,⟨(R u84 Z1438 84),(R Z5799 u107 107),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2204,Z6572,Z2204,Z2204⟩,⟨Z3326,(R Z7491 u28 28),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3663,(R Z7785 u116 116),(R u65 Z31 65)⟩,⟨(R Z888 u20 20),Z4946,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1726,Z6060,Z1726,Z1726⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z6841 u28 28),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩⟩,⟨⟨(R u7 Z306 7),Z4096,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u86 Z1114 86),Z5526,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1833,(R (R Z6254 u28 28) u77 77),Z1833,Z1833⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7050,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z461,(R Z4518 u107 107),Z461,Z461⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5693,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u40 Z2031 40),Z6436,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7294 u77 77),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4739 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1530 126),(R Z5828 u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2252,Z6638,Z2252,Z2252⟩,⟨Z3384,(R Z7594 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z910,(R Z5026 u107 107),Z910,Z910⟩,⟨Z1752,Z6114,Z1752,Z1752⟩,⟨Z2576,Z6870,Z2576,Z2576⟩⟩,⟨⟨(R u71 Z327 71),(R Z4300 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1141 7),(R Z5562 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1871,Z6304,Z1871,Z1871⟩,⟨(R u63 Z2836 63),Z7101,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z493,(R Z4594 u107 107),Z493,Z493⟩,⟨Z1337,Z5740,Z1337,Z1337⟩,⟨(R u40 Z2056 40),Z6492,(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R Z7360 u28 28) u77 77) u116 116),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z754 u77 77),(R Z4824 u76 76),(R Z754 u77 77),(R Z754 u77 77)⟩,⟨(R u63 Z1568 63),(R Z5864 u117 117),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2282,(R Z6704 u116 116),Z2282,Z2282⟩,⟨Z3441,Z7654,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3976 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1001 84),Z5357,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1771,Z6166,Z1771,Z1771⟩,⟨Z2625,Z6892,Z2625,Z2625⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z4408 u117 117),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1177,Z5615,Z1177,Z1177⟩,⟨Z1924,Z6348,Z1924,Z1924⟩,⟨(R u40 Z2888 40),Z7160,(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨Z559,Z4642,Z559,Z559⟩,⟨(R u91 Z1385 91),Z5772,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6528 u116 116),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨(R u63 Z3229 63),Z7438,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z799,(R Z4857 u76 76),Z799,Z799⟩,⟨Z1638,Z5984,Z1638,Z1638⟩,⟨(R (R Z2344 u77 77) u110 110),(R Z6748 u77 77),(R (R Z2344 u77 77) u110 110),(R (R Z2344 u77 77) u110 110)⟩,⟨Z3501,(R Z7716 u116 116),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3632,(R (R Z7757 u28 28) u116 116),(R u1 Z18 1)⟩,⟨(R u65 Z843 65),(R Z4886 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1694 65),Z6028,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6804 u116 116),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩⟩,⟨⟨Z247,(R (R Z4036 u76 76) u117 117),Z247,Z247⟩,⟨(R u86 Z1051 86),Z5401,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z1821,Z6212,Z1821,Z1821⟩,⟨Z2678,Z6976,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z427 65),Z4464,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1226 84),Z5665,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u7 Z1992 7),Z6408,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2953 121),Z7265,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z4702,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1461,(R Z5805 u107 107),Z1461,Z1461⟩,⟨(R Z2212 u171 171),Z6592,(R Z2212 u171 171),(R Z2212 u171 171)⟩,⟨Z3352,(R Z7525 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z35,Z3689,(R Z7813 u116 116),Z35⟩,⟨(R u86 Z895 86),Z4977,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1735,Z6072,Z1735,Z1735⟩,⟨(R u57 Z2512 57),(R (R Z6846 u28 28) u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4108 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u86 Z1121 86),(R Z5538 u117 117),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u40 Z1837 40),(R Z6268 u77 77),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u126 Z2815 126),(R Z7059 u77 77),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z473,Z4536,Z473,Z473⟩,⟨(R u121 Z1280 121),Z5699,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u40 Z2038 40),Z6446,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z3018,(R Z7301 u77 77),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z716 7),(R Z4748 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1539 126),(R Z5833 u117 117),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2256,(R Z6646 u116 116),Z2256,Z2256⟩,⟨Z3390,Z7605,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3800,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z941 u20 20) u27 27),Z5040,(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1756,Z6126,Z1756,Z1756⟩,⟨Z2596,Z6878,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z331 71),Z4306,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1148 7),(R Z5573 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1893,(R Z6312 u28 28),Z1893,Z1893⟩,⟨Z2848,Z7122,Z2848,Z2848⟩⟩,⟨⟨(R Z517 u27 27),(R Z4603 u107 107),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1368 91),(R Z5748 u117 117),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u57 Z2095 57),Z6500,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3120 u128 128),(R (R Z7381 u77 77) u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z771,(R Z4838 u76 76),Z771,Z771⟩,⟨(R u91 Z1584 91),Z5956,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6713,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3447,Z7675,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4000 u76 76),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1008 84),Z5363,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1782,Z6178,Z1782,Z1782⟩,⟨Z2651,Z6897,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z363 71),Z4414,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1203 u20 20) u22 22),(R Z5623 u107 107),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R u40 Z1937 40),Z6358,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R Z7182 u77 77),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R (R Z572 u28 28) u140 140),Z4655,(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,⟨(R u91 Z1390 91),Z5780,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2166,(R Z6538 u28 28),Z2166,Z2166⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R Z7450 u28 28),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R Z806 u76 76),(R Z4863 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1646,(R Z5992 u28 28),Z1646,Z1646⟩,⟨Z2401,Z6757,Z2401,Z2401⟩,⟨Z3517,Z7722,Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3545,(R Z7738 u28 28),(R u1 Z5 1)⟩,⟨Z811,(R (R Z4870 u76 76) u107 107),Z811,Z811⟩,⟨(R Z1657 u128 128),Z6002,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u63 Z2413 63),(R (R Z6769 u28 28) u77 77),(R u63 Z2413 63),(R u63 Z2413 63)⟩⟩,⟨⟨(R u84 Z183 84),(R Z4012 u76 76),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5379,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1792,Z6188,Z1792,Z1792⟩,⟨(R Z2662 u116 116),(R Z6920 u77 77),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z387,(R Z4434 u107 107),Z387,Z387⟩,⟨(R u86 (R u84 Z1209 84) 86),(R Z5639 u117 117),(R u86 (R u84 Z1209 84) 86),(R u86 (R u84 Z1209 84) 86)⟩,⟨(R (R Z1971 u104 104) u110 110),Z6372,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u57 Z2939 57),Z7199,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z615,Z4667,Z615,Z615⟩,⟨(R u91 (R u84 Z1422 84) 91),(R Z5790 u107 107),(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,⟨Z2186,(R Z6554 u28 28),Z2186,Z2186⟩,⟨Z3319,Z7471,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3642,(R (R Z7766 u28 28) u116 116),(R u65 Z23 65)⟩,⟨(R u65 Z856 65),(R Z4892 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1703 65),(R Z6040 u77 77),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u40 Z2463 40),(R Z6816 u116 116),(R u40 Z2463 40),(R u40 Z2463 40)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4044 u76 76),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u86 Z1105 86),Z5410,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1826,Z6230,Z1826,Z1826⟩,⟨(R Z2692 u20 20),(R Z6997 u28 28),(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨Z444,Z4486,Z444,Z444⟩,⟨(R u57 Z1244 57),(R Z5675 u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u71 Z2016 71),Z6418,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2958 121),(R Z7276 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z692,(R Z4713 u117 117),Z692,Z692⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5814 u107 107),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2245,Z6604,Z2245,Z2245⟩,⟨Z3372,(R Z7578 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3696,Z7831,(R u1 Z40 1)⟩,⟨(R u86 (R u84 Z903 84) 86),Z5000,(R u86 (R u84 Z903 84) 86),(R u86 (R u84 Z903 84) 86)⟩,⟨Z1741,(R Z6096 u116 116),Z1741,Z1741⟩,⟨(R u121 Z2542 121),Z6860,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4272,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u86 Z1127 86),(R Z5552 u107 107),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1859,(R (R Z6288 u77 77) u116 116),Z1859,Z1859⟩,⟨(R u63 Z2827 63),Z7073,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z486,Z4568,Z486,Z486⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5715,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u40 Z2046 40),Z6464,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7337 u77 77),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4795 u76 76) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 (R u86 Z1546 86) 126),Z5850,(R u126 (R u86 Z1546 86) 126),(R u126 (R u86 Z1546 86) 126)⟩,⟨Z2261,(R Z6666 u116 116),Z2261,Z2261⟩,⟨Z3420,Z7620,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z87,Z3825,Z87,Z87⟩,⟨(R u84 Z950 84),(R Z5052 u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1762,Z6136,Z1762,Z1762⟩,⟨Z2611,(R Z6885 u77 77),Z2611,Z2611⟩⟩,⟨⟨(R u7 Z336 7),Z4392,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1165 71),(R Z5581 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1902,Z6324,Z1902,Z1902⟩,⟨(R Z2874 u117 117),(R Z7133 u28 28),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z547,(R Z4615 u107 107),Z547,Z547⟩,⟨(R u91 Z1374 91),(R Z5758 u107 107),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u121 Z2119 121),Z6510,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3197 126),Z7405,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z780,(R Z4843 u76 76),Z780,Z780⟩,⟨Z1606,Z5970,Z1606,Z1606⟩,⟨Z2310,Z6731,Z2310,Z2310⟩,⟨Z3472,(R Z7693 u28 28),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3550,(R (R Z7746 u28 28) u116 116),(R u1 Z10 1)⟩,⟨(R u1 Z821 1),(R Z4876 u76 76),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u1 Z1666 1),Z6014,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2423,(R Z6783 u28 28),Z2423,Z2423⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4022 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,(R Z5384 u107 107),Z1023,Z1023⟩,⟨Z1814,(R Z6196 u28 28),Z1814,Z1814⟩,⟨Z2667,(R Z6931 u77 77),Z2667,Z2667⟩⟩,⟨⟨(R u1 Z398 1),Z4452,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u86 (R u84 Z1219 84) 86),Z5645,(R u86 (R u84 Z1219 84) 86),(R u86 (R u84 Z1219 84) 86)⟩,⟨(R (R Z1976 u104 104) u110 110),Z6386,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u57 Z2946 57),Z7242,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z623,Z4684,Z623,Z623⟩,⟨(R u84 Z1431 84),(R Z5794 u107 107),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2196,(R (R Z6562 u28 28) u116 116),Z2196,Z2196⟩,⟨Z3323,Z7478,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3649,Z7776,(R u65 Z27 65)⟩,⟨Z884,(R (R Z4898 u76 76) u117 117),Z884,Z884⟩,⟨Z1717,Z6052,Z1717,Z1717⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z6832,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩⟩,⟨⟨(R u86 Z293 86),Z4084,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R u86 Z1110 86),Z5518,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u40 Z1830 40),(R Z6244 u77 77),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7043 u28 28),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z454,Z4505,Z454,Z454⟩,⟨(R u121 Z1268 121),Z5681,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u71 Z2022 71),Z6426,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2962 121),Z7282,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z703 u77 77) u110 110),Z4722,(R (R Z703 u77 77) u110 110),(R (R Z703 u77 77) u110 110)⟩,⟨(R Z1497 u77 77),Z5820,(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨Z2249,(R Z6622 u116 116),Z2249,Z2249⟩,⟨Z3378,(R Z7590 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3732,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u86 Z907 86),Z5019,(R u86 Z907 86),(R u86 Z907 86)⟩,⟨Z1749,(R Z6108 u77 77),Z1749,Z1749⟩,⟨Z2560,Z6865,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z324 71),Z4292,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1135 7),(R Z5557 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1868 u116 116),Z6298,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2832,Z7081,Z2832,Z2832⟩⟩,⟨⟨(R Z490 u76 76),Z4582,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1326,Z5730,Z1326,Z1326⟩,⟨(R u40 Z2053 40),Z6484,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u121 (R u91 Z3059 91) 121),(R (R Z7356 u28 28) u77 77),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4820 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u63 Z1557 63),(R Z5858 u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2268,(R Z6694 u116 116),Z2268,Z2268⟩,⟨Z3427,(R Z7648 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3895 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z997 84),Z5346,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1766,Z6160,Z1766,Z1766⟩,⟨Z2620,Z6889,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z340 7),Z4404,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1172 71),Z5591,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z1921 u117 117),(R Z6342 u116 116),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2878,Z7155,Z2878,Z2878⟩⟩,⟨⟨Z553,Z4631,Z553,Z553⟩,⟨(R u91 Z1378 91),Z5768,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2136,Z6522,Z2136,Z2136⟩,⟨(R u126 Z3208 126),Z7420,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z788,(R (R Z4850 u76 76) u107 107),Z788,Z788⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5978,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6744,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3491,Z7705,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3610,(R (R Z7752 u28 28) u116 116),(R u1 Z15 1)⟩,⟨(R u1 Z828 1),(R Z4881 u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u1 Z1678 1),(R Z6022 u116 116),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2449 u107 107),Z6790,(R Z2449 u107 107),(R Z2449 u107 107)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4030 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1046 u22 22),(R Z5388 u107 107),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1818,Z6206,Z1818,Z1818⟩,⟨Z2672,Z6953,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z415 65),Z4461,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u86 Z1223 86),(R Z5654 u107 107),(R u86 Z1223 86),(R u86 Z1223 86)⟩,⟨(R u40 (R u7 Z1986 7) 40),Z6400,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u121 Z2950 121),(R Z7254 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z654,(R Z4696 u117 117),Z654,Z654⟩,⟨Z1447,(R Z5800 u107 107),Z1447,Z1447⟩,⟨Z2207,Z6576,Z2207,Z2207⟩,⟨Z3327,Z7495,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3665,Z7799,(R u65 Z32 65)⟩,⟨(R u86 (R u84 Z891 84) 86),Z4949,(R u86 (R u84 Z891 84) 86),(R u86 (R u84 Z891 84) 86)⟩,⟨Z1729,(R Z6062 u28 28),Z1729,Z1729⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),(R Z6842 u28 28),(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩⟩,⟨⟨(R u7 Z308 7),Z4100,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u86 Z1116 86),Z5529,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z1834,(R (R Z6256 u28 28) u77 77),Z1834,Z1834⟩,⟨(R u126 Z2809 126),(R Z7053 u77 77),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z462,Z4524,Z462,Z462⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5695,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u40 Z2033 40),Z6440,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7295 u77 77),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4744 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1533 126),Z5829,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2253,Z6640,Z2253,Z2253⟩,⟨Z3385,(R (R Z7595 u28 28) u116 116),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3757,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z917,(R Z5027 u107 107),Z917,Z917⟩,⟨Z1753,Z6118,Z1753,Z1753⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6871,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z328 71),Z4301,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1143 7),Z5563,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1876,Z6306,Z1876,Z1876⟩,⟨(R u63 Z2839 63),(R Z7108 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z500,(R Z4598 u107 107),Z500,Z500⟩,⟨Z1338,Z5741,Z1338,Z1338⟩,⟨Z2083,(R Z6494 u28 28),Z2083,Z2083⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7364 u77 77),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z758,(R Z4832 u76 76),Z758,Z758⟩,⟨(R u63 Z1569 63),Z5866,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2285,Z6708,Z2285,Z2285⟩,⟨Z3443,Z7661,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3988 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1002 84),Z5358,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1773,Z6168,Z1773,Z1773⟩,⟨Z2630,Z6893,Z2630,Z2630⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z4409,(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1182,(R Z5618 u107 107),Z1182,Z1182⟩,⟨(R u40 Z1925 40),Z6350,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u40 Z2897 40),Z7162,(R u40 Z2897 40),(R u40 Z2897 40)⟩⟩,⟨⟨Z561,Z4643,Z561,Z561⟩,⟨(R u91 Z1386 91),Z5774,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6530,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨(R u63 Z3230 63),(R Z7446 u28 28),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z800,(R (R Z4859 u76 76) u107 107),Z800,Z800⟩,⟨Z1640,Z5986,Z1640,Z1640⟩,⟨(R (R Z2345 u77 77) u110 110),Z6749,(R (R Z2345 u77 77) u110 110),(R (R Z2345 u77 77) u110 110)⟩,⟨Z3503,Z7719,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,(R Z7758 u28 28),(R u65 Z19 65)⟩,⟨(R u65 Z845 65),(R Z4887 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1695 65),Z6030,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6808 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4038 u76 76),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u86 Z1054 86),Z5403,(R u86 Z1054 86),(R u86 Z1054 86)⟩,⟨Z1822,Z6218,Z1822,Z1822⟩,⟨Z2680,Z6986,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z428 65),Z4476,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1227 84),Z5670,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u7 Z1993 7),(R Z6410 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2954 121),Z7266,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z4703,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1464,(R Z5808 u107 107),Z1464,Z1464⟩,⟨(R Z2215 u171 171),(R Z6594 u116 116),(R Z2215 u171 171),(R Z2215 u171 171)⟩,⟨Z3353,(R Z7527 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3690,Z7820,(R u1 Z36 1)⟩,⟨(R u86 Z897 86),Z4979,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1736,Z6076,Z1736,Z1736⟩,⟨(R u57 Z2516 57),Z6849,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4112,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u86 Z1123 86),Z5540,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1838,(R Z6270 u77 77),Z1838,Z1838⟩,⟨(R u126 (R u86 Z2816 86) 126),(R Z7062 u77 77),(R u126 (R u86 Z2816 86) 126),(R u126 (R u86 Z2816 86) 126)⟩⟩,⟨⟨Z476,Z4544,Z476,Z476⟩,⟨Z1288,Z5700,Z1288,Z1288⟩,⟨(R u40 Z2041 40),Z6448,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7306 u77 77),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4749 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 (R u86 Z1541 86) 126),Z5835,(R u126 (R u86 Z1541 86) 126),(R u126 (R u86 Z1541 86) 126)⟩,⟨Z2257,(R Z6648 u116 116),Z2257,Z2257⟩,⟨Z3412,Z7606,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3818,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z942 u20 20) u27 27),Z5045,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1758,Z6128,Z1758,Z1758⟩,⟨Z2605,(R Z6879 u116 116),Z2605,Z2605⟩⟩,⟨⟨(R u71 Z332 71),Z4307,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1149 7),Z5575,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1894,Z6316,Z1894,Z1894⟩,⟨Z2857,(R Z7128 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R Z518 u27 27),(R Z4610 u107 107),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u91 Z1369 91),Z5750,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u57 Z2097 57),Z6502,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z3121 u116 116),(R Z7384 u77 77),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z772,(R Z4839 u76 76),Z772,Z772⟩,⟨(R u91 Z1585 91),Z5958,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6714,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3449,(R Z7676 u116 116),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z163,(R Z4002 u76 76),Z163,Z163⟩,⟨(R u84 Z1010 84),Z5370,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1787,Z6180,Z1787,Z1787⟩,⟨Z2656,Z6898,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z365 71),Z4415,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1205 u20 20) u22 22),Z5625,(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨Z1956,Z6360,Z1956,Z1956⟩,⟨(R (R Z2926 u116 116) u128 128),Z7189,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z605,(R Z4660 u117 117),Z605,Z605⟩,⟨(R u91 Z1391 91),Z5781,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2171,(R Z6542 u28 28),Z2171,Z2171⟩,⟨(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R Z7451 u28 28) u116 116),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R Z807 u76 76),(R Z4865 u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1649,Z5994,Z1649,Z1649⟩,⟨Z2402,Z6758,Z2402,Z2402⟩,⟨Z3519,(R Z7728 u116 116),Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3546,(R (R Z7739 u28 28) u116 116),(R u1 Z6 1)⟩,⟨(R u1 Z814 1),(R (R Z4871 u76 76) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1658 u128 128),Z6004,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u63 Z2415 63),(R Z6772 u77 77),(R u63 Z2415 63),(R u63 Z2415 63)⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z4014 u76 76) u107 107),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5380,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1794,Z6190,Z1794,Z1794⟩,⟨(R Z2663 u116 116),(R (R Z6922 u28 28) u77 77),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u1 Z389 1),Z4440,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u86 Z1212 86),Z5641,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R (R Z1972 u104 104) u110 110),Z6374,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u57 Z2940 57),(R Z7217 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z618,Z4668,Z618,Z618⟩,⟨(R u91 (R u84 Z1425 84) 91),(R Z5791 u107 107),(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨(R Z2187 u110 110),(R Z6556 u28 28),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3320,(R Z7472 u116 116),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3644,(R Z7767 u28 28),(R u65 Z24 65)⟩,⟨Z859,(R (R Z4894 u76 76) u117 117),Z859,Z859⟩,⟨(R u65 Z1704 65),Z6044,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u40 Z2472 40),Z6822,(R u40 Z2472 40),(R u40 Z2472 40)⟩⟩,⟨⟨(R u86 Z289 86),Z4060,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u86 Z1106 86),(R Z5413 u117 117),(R u86 Z1106 86),(R u86 Z1106 86)⟩,⟨Z1827,Z6232,Z1827,Z1827⟩,⟨Z2732,(R (R Z6999 u28 28) u116 116),Z2732,Z2732⟩⟩,⟨⟨Z446,Z4492,Z446,Z446⟩,⟨(R u57 Z1245 57),(R Z5677 u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u71 Z2018 71),Z6420,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2959 121),Z7279,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R Z700 u77 77) u110 110),(R Z4715 u117 117),(R (R Z700 u77 77) u110 110),(R (R Z700 u77 77) u110 110)⟩,⟨Z1484,Z5817,Z1484,Z1484⟩,⟨Z2246,Z6608,Z2246,Z2246⟩,⟨Z3373,Z7582,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3725,(R Z7832 u116 116),(R u1 Z41 1)⟩,⟨(R u84 Z904 84),Z5010,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1743,Z6100,Z1743,Z1743⟩,⟨(R u121 Z2547 121),(R Z6861 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4276,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u86 Z1128 86),(R Z5553 u107 107),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z6292 u77 77),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2828,Z7076,Z2828,Z2828⟩⟩,⟨⟨(R Z487 u76 76),Z4571,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5722 u107 107),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u40 Z2047 40),Z6468,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u57 Z3032 57),(R (R Z7341 u77 77) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4796 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1553,Z5854,Z1553,Z1553⟩,⟨Z2262,(R Z6668 u116 116),Z2262,Z2262⟩,⟨Z3422,(R Z7621 u116 116),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z88,Z3854,Z88,Z88⟩,⟨(R u91 (R u84 Z952 84) 91),Z5054,(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨Z1763,Z6138,Z1763,Z1763⟩,⟨(R Z2612 u116 116),Z6886,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u7 Z337 7),Z4396,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1167 71),(R Z5582 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1908,Z6328,Z1908,Z1908⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z7134 u28 28),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z548,(R Z4616 u107 107),Z548,Z548⟩,⟨(R u91 Z1375 91),(R Z5759 u107 107),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u121 Z2126 121),Z6512,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3199 126),Z7410,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z782,(R Z4844 u76 76),Z782,Z782⟩,⟨Z1614,Z5972,Z1614,Z1614⟩,⟨Z2313,(R Z6738 u28 28),Z2313,Z2313⟩,⟨Z3475,(R (R Z7695 u28 28) u116 116),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3551,(R Z7748 u28 28),(R u1 Z12 1)⟩,⟨(R u1 Z823 1),(R Z4877 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1672 1),Z6016,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2429,Z6786,Z2429,Z2429⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4024 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1034,(R Z5385 u107 107),Z1034,Z1034⟩,⟨(R Z1815 u107 107),Z6200,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2668,Z6934,Z2668,Z2668⟩⟩,⟨⟨(R u1 Z401 1),(R Z4455 u117 117),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u86 (R u84 Z1220 84) 86),(R Z5647 u117 117),(R u86 (R u84 Z1220 84) 86),(R u86 (R u84 Z1220 84) 86)⟩,⟨Z1977,Z6392,Z1977,Z1977⟩,⟨(R u57 Z2947 57),(R Z7250 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z625,Z4685,Z625,Z625⟩,⟨Z1433,(R Z5796 u107 107),Z1433,Z1433⟩,⟨Z2198,(R Z6566 u28 28),Z2198,Z2198⟩,⟨Z3324,Z7483,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3651,(R Z7780 u116 116),(R u65 Z28 65)⟩,⟨(R (R Z885 u20 20) u22 22),(R (R Z4899 u76 76) u117 117),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1723,Z6056,Z1723,Z1723⟩,⟨(R (R Z2503 u110 110) u128 128),Z6833,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩⟩,⟨⟨Z295,(R Z4088 u107 107),Z295,Z295⟩,⟨(R u86 Z1112 86),Z5519,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u40 Z1831 40),(R Z6248 u77 77),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7047,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z456,Z4506,Z456,Z456⟩,⟨(R u121 Z1270 121),Z5685,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u71 Z2023 71),Z6428,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2963 121),Z7287,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z704 u110 110),Z4723,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R Z1498 u77 77),Z5821,(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨Z2250,Z6628,Z2250,Z2250⟩,⟨Z3380,(R Z7591 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3752,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u86 Z908 86),(R Z5023 u107 107),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1750,Z6110,Z1750,Z1750⟩,⟨Z2564,Z6866,Z2564,Z2564⟩⟩,⟨⟨(R u71 Z325 71),Z4295,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1137 7),Z5559,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z1869 u104 104) u116 116),Z6300,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u63 Z2833 63),Z7089,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨Z491,Z4584,Z491,Z491⟩,⟨Z1328,Z5736,Z1328,Z1328⟩,⟨(R u40 Z2054 40),(R Z6486 u116 116),(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨Z3071,(R (R Z7358 u28 28) u77 77),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4822 u76 76) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u63 Z1562 63),Z5860,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2279,Z6698,Z2279,Z2279⟩,⟨Z3428,(R Z7649 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3939 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z998 84),Z5350,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1768,(R Z6162 u116 116),Z1768,Z1768⟩,⟨Z2622,Z6890,Z2622,Z2622⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R Z4405 u117 117),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u71 Z1174 71),Z5596,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z1922 u117 117),(R Z6344 u116 116),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u40 Z2884 40),(R Z7156 u116 116),(R u40 Z2884 40),(R u40 Z2884 40)⟩⟩,⟨⟨Z555,Z4632,Z555,Z555⟩,⟨(R u91 Z1379 91),Z5769,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2151,Z6524,Z2151,Z2151⟩,⟨(R (R u126 (R Z3210 u110 110) 126) u128 128),Z7428,(R (R u126 (R Z3210 u110 110) 126) u128 128),(R (R u126 (R Z3210 u110 110) 126) u128 128)⟩⟩,⟨⟨Z794,(R Z4852 u76 76),Z794,Z794⟩,⟨Z1635,Z5980,Z1635,Z1635⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6745,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3498,Z7706,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3611,(R Z7753 u28 28),(R u1 Z16 1)⟩,⟨(R u1 Z830 1),(R Z4883 u76 76),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u65 Z1689 65),(R Z6024 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6791 u116 116),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4031 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1047 u22 22),Z5390,(R Z1047 u22 22),(R Z1047 u22 22)⟩,⟨(R u40 Z1819 40),Z6208,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2674,(R Z6961 u28 28),Z2674,Z2674⟩⟩,⟨⟨(R u65 Z421 65),Z4462,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u86 Z1224 86),Z5661,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R u40 (R u7 Z1987 7) 40),Z6404,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u121 Z2951 121),(R (R Z7255 u28 28) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z657,Z4699,Z657,Z657⟩,⟨Z1458,(R Z5802 u107 107),Z1458,Z1458⟩,⟨Z2208,Z6578,Z2208,Z2208⟩,⟨Z3328,Z7506,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3666,Z7800,(R u65 Z33 65)⟩,⟨(R u84 Z892 84),Z4950,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1730,(R Z6064 u28 28),Z1730,Z1730⟩,⟨Z2507,(R Z6844 u28 28),Z2507,Z2507⟩⟩,⟨⟨(R u7 Z310 7),Z4103,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u86 Z1118 86),Z5530,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u40 Z1835 40),(R Z6260 u77 77),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u126 Z2812 126),(R Z7056 u77 77),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z465,Z4528,Z465,Z465⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5696,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u40 Z2035 40),(R Z6442 u116 116),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7297 u28 28) u77 77),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4745 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 (R u86 Z1535 86) 126),Z5830,(R u126 (R u86 Z1535 86) 126),(R u126 (R u86 Z1535 86) 126)⟩,⟨Z2254,Z6642,Z2254,Z2254⟩,⟨Z3386,(R Z7596 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3795,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z938 u20 20) u27 27),Z5030,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1754,Z6120,Z1754,Z1754⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z6872 u116 116),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z329 71),Z4303,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1145 7),Z5564,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1879,Z6308,Z1879,Z1879⟩,⟨(R u63 Z2840 63),Z7112,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4600 u107 107),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1339,Z5744,Z1339,Z1339⟩,⟨(R u57 Z2086 57),(R Z6496 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7371 u77 77),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z761,(R (R Z4834 u76 76) u117 117),Z761,Z761⟩,⟨(R Z1574 u27 27),(R Z5869 u117 117),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R Z2289 u107 107),(R Z6710 u116 116),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3445,Z7667,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3996 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1004 84),Z5360,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1777,(R Z6172 u77 77),Z1777,Z1777⟩,⟨Z2631,Z6894,Z2631,Z2631⟩⟩,⟨⟨(R u71 Z361 71),Z4412,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1191,(R Z5619 u107 107),Z1191,Z1191⟩,⟨(R u40 Z1928 40),Z6352,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z7167,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z564,Z4644,Z564,Z564⟩,⟨(R u91 Z1388 91),Z5776,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6532,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨(R u63 Z3231 63),(R Z7447 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z804,(R Z4861 u76 76),Z804,Z804⟩,⟨Z1643,Z5988,Z1643,Z1643⟩,⟨(R (R Z2346 u77 77) u110 110),(R Z6754 u28 28),(R (R Z2346 u77 77) u110 110),(R (R Z2346 u77 77) u110 110)⟩,⟨Z3505,Z7720,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,(R Z7763 u28 28),(R u65 Z20 65)⟩,⟨(R u65 Z847 65),(R Z4889 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1698 65),Z6032,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2454,Z6810,Z2454,Z2454⟩⟩,⟨⟨Z269,(R Z4040 u76 76),Z269,Z269⟩,⟨(R Z1075 u117 117),Z5405,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u40 Z1823 40),Z6224,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2683,(R Z6993 u28 28),Z2683,Z2683⟩⟩,⟨⟨(R Z436 u77 77),(R Z4478 u107 107),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨Z1228,(R Z5672 u107 107),Z1228,Z1228⟩,⟨(R u7 Z1995 7),(R Z6412 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2955 121),Z7271,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z4704,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5809 u107 107),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2242,(R Z6596 u116 116),Z2242,Z2242⟩,⟨Z3355,Z7533,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3691,(R Z7821 u116 116),(R u1 Z37 1)⟩,⟨Z899,Z4985,Z899,Z899⟩,⟨Z1738,Z6080,Z1738,Z1738⟩,⟨(R u57 Z2518 57),Z6850,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4115,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u86 Z1124 86),Z5545,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1846,(R Z6272 u77 77),Z1846,Z1846⟩,⟨(R u126 (R u86 Z2818 86) 126),(R Z7067 u77 77),(R u126 (R u86 Z2818 86) 126),(R u126 (R u86 Z2818 86) 126)⟩⟩,⟨⟨Z483,Z4548,Z483,Z483⟩,⟨Z1296,(R Z5702 u117 117),Z1296,Z1296⟩,⟨(R u40 Z2042 40),Z6452,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u57 Z3020 57),(R Z7314 u77 77),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4790 u76 76) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1542 126),Z5841,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2258,Z6650,Z2258,Z2258⟩,⟨Z3413,Z7612,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3821,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z943 u27 27),(R Z5047 u117 117),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1759,(R Z6130 u28 28),Z1759,Z1759⟩,⟨(R Z2607 u116 116),(R Z6881 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u71 Z333 71),Z4308,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1158 71),(R Z5577 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1895,Z6318,Z1895,Z1895⟩,⟨Z2858,(R Z7129 u28 28),Z2858,Z2858⟩⟩,⟨⟨(R Z519 u27 27),(R Z4612 u107 107),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u91 Z1370 91),(R Z5753 u107 107),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u57 Z2099 57),Z6504,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7385 u77 77),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z774,(R (R Z4840 u76 76) u107 107),Z774,Z774⟩,⟨(R u91 Z1590 91),Z5962,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6721 u28 28),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3469,Z7677,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4004 u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1013 84),Z5371,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1788,Z6182,Z1788,Z1788⟩,⟨Z2658,(R Z6899 u116 116),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z366 71),Z4416,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1206 u22 22),(R Z5628 u117 117),(R Z1206 u22 22),(R Z1206 u22 22)⟩,⟨Z1957,(R Z6362 u28 28),Z1957,Z1957⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z7192 u28 28),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨Z606,Z4662,Z606,Z606⟩,⟨(R u91 Z1392 91),(R Z5784 u117 117),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2177,(R Z6544 u28 28),Z2177,Z2177⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),Z7455,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z808,(R Z4866 u76 76),Z808,Z808⟩,⟨(R Z1654 u128 128),Z5996,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u63 Z2404 63),Z6760,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3521,Z7729,Z3521,Z3521⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43819 ok43819)
