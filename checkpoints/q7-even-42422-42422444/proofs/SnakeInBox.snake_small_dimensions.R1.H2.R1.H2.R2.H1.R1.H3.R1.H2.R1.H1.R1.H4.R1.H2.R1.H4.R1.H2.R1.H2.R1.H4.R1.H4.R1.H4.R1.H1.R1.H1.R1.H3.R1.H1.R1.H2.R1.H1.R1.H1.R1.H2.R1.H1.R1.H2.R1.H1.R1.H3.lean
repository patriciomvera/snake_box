import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s38278 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 94565113888779) (lf 972885277557784644) (lf 57349)) (node (lf 4228112411) (lf 954857684640268332) (lf 4228112411) (lf 4228112411)) (node (lf 12953575583) (lf 136354072445018) (lf 12953575583) (lf 12953575583)) (node (lf 6778806339) (lf 7969903243938975268876) (lf 6778806339) (lf 6778806339))) (node (node (lf 9731907717) (lf 136354475335776) (lf 9731907717) (lf 9731907717)) (node (lf 8412526040113556504708) (lf 8412670159695316156468) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217785703672605851654) (lf 1103490771497566246) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449960551) (lf 7231862349700968775702) (lf 7449960551) (lf 7449960551))) (node (node (lf 96766755176584) (lf 8265006119719660945432) (lf 96766755176584) (lf 96766755176584)) (node (lf 3288719399) (lf 918839882200711232) (lf 3288719399) (lf 3288719399)) (node (lf 14966972615) (lf 7010456377123196321800) (lf 14966972615) (lf 14966972615)) (node (lf 3293443) (lf 972874282441244704) (lf 3293443) (lf 3293443))) (node (node (lf 1253401) (lf 7822239228152575868956) (lf 1253401) (lf 1253401)) (node (lf 1098979476296204436) (lf 136354743484488) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 53332287332425) (lf 8191264170624869285896) (lf 53332287332425) (lf 53332287332425)) (node (lf 3350935) (lf 972868784883367974) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335429) (lf 100064618741814) (lf 1071978764487606352) (lf 1335429)) (node (lf 35736342700049) (lf 8265123224305089069100) (lf 35736342700049) (lf 35736342700049)) (node (lf 140750441922736) (lf 136354743533668) (lf 140750441922736) (lf 140750441922736)) (node (lf 15906676933) (lf 738671705165398036) (lf 15906676933) (lf 15906676933))) (node (node (lf 81000834017446539126980612) (lf 16643915783) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879637129) (lf 8486529193584326639668) (lf 11879637129) (lf 11879637129)) (node (lf 396360752573235268) (lf 1103500669115629636) (lf 396360752573235268) (lf 396360752573235268)) (node (lf 7583957040) (lf 891813891356016662) (lf 7583957040) (lf 7583957040))) (node (node (lf 14161240211) (lf 8265060162915189489688) (lf 14161240211) (lf 14161240211)) (node (lf 12819226791) (lf 1117009268706017344) (lf 12819226791) (lf 12819226791)) (node (lf 1728595) (lf 6272631650169745866760) (lf 1728595) (lf 1728595)) (node (lf 3162383) (lf 111056043720736) (lf 3162383) (lf 3162383))) (node (node (lf 101715094462601) (lf 85769423749148) (lf 101715094462601) (lf 101715094462601)) (node (lf 135802505322647) (lf 1117012568046256204) (lf 135802505322647) (lf 135802505322647)) (node (lf 50033349713947) (lf 7305577262904345001996) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178833) (lf 1071957878195994672) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4630585349) (lf 119855827861576) (lf 4630585349) (lf 4630585349)) (node (lf 12013838499) (lf 136350985437228) (lf 12013838499) (lf 12013838499)) (node (lf 15235375299) (lf 1103492968507588616) (lf 15235375299) (lf 15235375299)) (node (lf 16577781927) (lf 792714903646765076) (lf 16577781927) (lf 16577781927))) (node (node (lf 385055) (lf 774702703623634968) (lf 385055) (lf 385055)) (node (lf 1400875) (lf 1035927976699035702) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 8190984947447971807240) (lf 1679437) (lf 1679437)) (node (lf 2040053) (lf 999881586957221910) (lf 2040053) (lf 2040053))) (node (node (lf 117110136283283) (lf 981868289167409176) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953460911) (lf 1035933474525855808) (lf 12953460911) (lf 12953460911)) (node (lf 48384216547396) (lf 828755799051681800) (lf 48384216547396) (lf 48384216547396)) (node (lf 3326231) (lf 1071957877390688292) (lf 3326231) (lf 3326231))) (node (node (lf 87421711769747) (lf 8486511165991677591580) (lf 87421711769747) (lf 87421711769747)) (node (lf 16711622839) (lf 8486484175180238897236) (lf 16711622839) (lf 16711622839)) (node (lf 6510338139) (lf 7969687071156861091852) (lf 6510338139) (lf 6510338139)) (node (lf 16644104203) (lf 999903583229689918) (lf 16644104203) (lf 16644104203)))) (node (node (node (lf 13221798021) (lf 112157702848523) (lf 13221798021) (lf 13221798021)) (node (lf 11611185315) (lf 954862082686779444) (lf 11611185315) (lf 11611185315)) (node (lf 117111747289221) (lf 134702523662358) (lf 117111747289221) (lf 117111747289221)) (node (lf 60480320979018) (lf 972858889278717972) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 1695919) (lf 8486313005409049673752) (lf 1695919) (lf 1695919)) (node (lf 26391299260428) (lf 8412697182392592056374) (lf 26391299260428) (lf 26391299260428)) (node (lf 1062962225558880396) (lf 6051207670890045292552) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9445854497302812229816) (lf 855768596964950042) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 7822230220957885309060) (lf 7822194192156302082076) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12282388627) (lf 1035944469373550664) (lf 12282388627) (lf 12282388627)) (node (lf 5973270551) (lf 999900281473581064) (lf 5973270551) (lf 5973270551)) (node (lf 3211559) (lf 882806693175001126) (lf 3211559) (lf 3211559))) (node (node (lf 17594132414484) (lf 8412526040109193527340) (lf 17594132414484) (lf 17594132414484)) (node (lf 12013887643) (lf 116555749605460) (lf 12013887643) (lf 12013887643)) (node (lf 53332690018385) (lf 828759097855049740) (lf 53332690018385) (lf 53332690018385)) (node (lf 864776894657298443) (lf 122058139484240) (lf 864776894657298443) (lf 864776894657298443))))) (node (node (node (node (lf 548869) (lf 98965106786356) (lf 8191264204709729747014) (lf 548869)) (node (lf 6375858207) (lf 94565114118188) (lf 6375858207) (lf 6375858207)) (node (lf 864796144030826654) (lf 1026943867859796064) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15504023779) (lf 999876089399083020) (lf 15504023779) (lf 15504023779))) (node (node (lf 106507) (lf 125351439925259) (lf 106507) (lf 106507)) (node (lf 10847144907794593103878) (lf 1117009267900710964) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 126457663250566) (lf 1103489672657010736) (lf 126457663250566) (lf 126457663250566)) (node (lf 7449927759) (lf 828753600967917590) (lf 7449927759) (lf 7449927759))) (node (node (lf 5570207763) (lf 864774698855563288) (lf 5570207763) (lf 5570207763)) (node (lf 4228243499) (lf 105560230395968) (lf 4228243499) (lf 4228243499)) (node (lf 53331750412361) (lf 738665108095631368) (lf 53331750412361) (lf 53331750412361)) (node (lf 3178761) (lf 111063023042592) (lf 3178761) (lf 3178761))) (node (node (lf 18143619768329) (lf 1116992773615435804) (lf 18143619768329) (lf 18143619768329)) (node (lf 34088551858214) (lf 7517061192) (lf 34088551858214) (lf 34088551858214)) (node (lf 136904298930389) (lf 8191327221019652587528) (lf 136904298930389) (lf 136904298930389)) (node (lf 3260741) (lf 7969786166841337839658) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1335431) (lf 105557948629003) (lf 1335431) (lf 1335431)) (node (lf 87046200935750735069642768) (lf 981879284283686956) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5033730115) (lf 136354877800550) (lf 5033730115) (lf 5033730115)) (node (lf 1892455) (lf 891794094777696276) (lf 1892455) (lf 1892455))) (node (node (lf 95118293049477) (lf 6346382606463792283672) (lf 95118293049477) (lf 95118293049477)) (node (lf 1368201) (lf 1035926877858742324) (lf 1368201) (lf 1368201)) (node (lf 58829174300739) (lf 5460866824533992112136) (lf 58829174300739) (lf 58829174300739)) (node (lf 6577340466) (lf 1071957876451164182) (lf 6577340466) (lf 6577340466))) (node (node (lf 46731190542357) (lf 918817894384107544) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737416622125) (lf 981890278997311552) (lf 35737416622125) (lf 35737416622125)) (node (lf 680003) (lf 7305649318299359805448) (lf 680003) (lf 680003)) (node (lf 3293455) (lf 7305658340891777351716) (lf 3293455) (lf 3293455))) (node (node (lf 119309428007061) (lf 8043735265026314502172) (lf 119309428007061) (lf 119309428007061)) (node (lf 9076653869361651925142) (lf 1117015866581188684) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 50033282596890) (lf 8191020978444014092300) (lf 50033282596890) (lf 50033282596890)) (node (lf 3342673) (lf 882802289357127728) (lf 3342673) (lf 3342673)))) (node (node (node (lf 2483200005) (lf 125353386082376) (lf 2483200005) (lf 2483200005)) (node (lf 15235080355) (lf 8043600170231632674868) (lf 15235080355) (lf 15235080355)) (node (lf 46734412161093) (lf 1103512759717183496) (lf 46734412161093) (lf 46734412161093)) (node (lf 127008828350631) (lf 101165002522644) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1187975) (lf 8264916047727113371672) (lf 1187975) (lf 1187975)) (node (lf 11745468587) (lf 7822338321638029361206) (lf 11745468587) (lf 11745468587)) (node (lf 44535388872717) (lf 6051198663690790535176) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712130791) (lf 101165404782618) (lf 16712130791) (lf 16712130791))) (node (node (lf 99516071190661) (lf 1008889886931681304) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953460881) (lf 136352327614528) (lf 12953460881) (lf 12953460881)) (node (lf 48384216432660) (lf 828759097586614280) (lf 48384216432660) (lf 48384216432660)) (node (lf 3277083) (lf 7969876235535350530084) (lf 3277083) (lf 3277083))) (node (node (lf 120407060603027) (lf 8486529180390187106332) (lf 120407060603027) (lf 120407060603027)) (node (lf 136902151184565) (lf 8412724220483030745172) (lf 136902151184565) (lf 136902151184565)) (node (lf 778331) (lf 909804095509102604) (lf 778331) (lf 778331)) (node (lf 810731504870522904) (lf 107764488208452) (lf 810731504870522904) (lf 810731504870522904)))) (node (node (node (lf 188423) (lf 1008922873824018516) (lf 188423) (lf 188423)) (node (lf 125905692565667) (lf 1035926877187407924) (lf 125905692565667) (lf 125905692565667)) (node (lf 954875284410613892) (lf 1103473179177041956) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15906676941) (lf 7305604289999667413014) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214731789) (lf 819738699897421848) (lf 2214731789) (lf 2214731789)) (node (lf 95119232770189) (lf 1117012566569861174) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465223) (lf 7010438362724686807048) (lf 5436465223) (lf 5436465223)) (node (lf 7449862207) (lf 891797393983979546) (lf 7449862207) (lf 7449862207))) (node (node (lf 30238650343447) (lf 774704905331245084) (lf 30238650343447) (lf 30238650343447)) (node (lf 29140413874196) (lf 1008926169741606984) (lf 29140413874196) (lf 29140413874196)) (node (lf 51682952757318) (lf 855758701360300040) (lf 51682952757318) (lf 51682952757318)) (node (lf 3326247) (lf 972878685722574886) (lf 3326247) (lf 3326247))) (node (node (lf 86322065875085) (lf 8043600165833586163756) (lf 86322065875085) (lf 86322065875085)) (node (lf 11946770586) (lf 8486511200076538052698) (lf 11946770586) (lf 11946770586)) (node (lf 53332622901280) (lf 882806691430170636) (lf 53332622901280) (lf 53332622901280)) (node (lf 85769020735499) (lf 1071978769453793374) (lf 85769020735499) (lf 85769020735499))))) (node (node (node (node (lf 548875) (lf 1026919677798285323) (lf 1071965570347958342) (lf 548875)) (node (lf 12819095703) (lf 8265060173910305767468) (lf 12819095703) (lf 12819095703)) (node (lf 4362584096) (lf 1117019166458298464) (lf 4362584096) (lf 4362584096)) (node (lf 15504007331) (lf 7305586274501646270484) (lf 15504007331) (lf 15504007331))) (node (node (lf 1155211) (lf 126450951569419) (lf 1155211) (lf 1155211)) (node (lf 15503515811) (lf 981883681927544884) (lf 15503515811) (lf 15503515811)) (node (lf 40136939708425) (lf 134703329247300) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407076245678) (lf 765694405394120726) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10134659219) (lf 1008889885857742872) (lf 10134659219) (lf 10134659219)) (node (lf 7449600047) (lf 918839884616663104) (lf 7449600047) (lf 7449600047)) (node (lf 62127843418185) (lf 855758700152094728) (lf 62127843418185) (lf 62127843418185)) (node (lf 3293449) (lf 130854232637472) (lf 3293449) (lf 3293449))) (node (node (lf 48930482233365) (lf 8265006121918684200988) (lf 48930482233365) (lf 48930482233365)) (node (lf 105015777091735) (lf 8265096220299510841420) (lf 105015777091735) (lf 105015777091735)) (node (lf 136354476007636) (lf 666609712812425228) (lf 136354476007636) (lf 136354476007636)) (node (lf 3227975) (lf 972878685991010346) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597579) (lf 105560230330379) (lf 1597579) (lf 1597579)) (node (lf 87046201075363972785569808) (lf 1008900881645305900) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 13356277955) (lf 134699301470216) (lf 13356277955) (lf 13356277955)) (node (lf 60480052543558) (lf 828752501322055700) (lf 60480052543558) (lf 60480052543558))) (node (node (lf 6346382602072256233604) (lf 7822122132363240767512) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12416491657) (lf 136351522357300) (lf 12416491657) (lf 12416491657)) (node (lf 120410416455883) (lf 6124949611188743929864) (lf 120410416455883) (lf 120410416455883)) (node (lf 2007219) (lf 8781532967083465801750) (lf 2007219) (lf 2007219))) (node (node (lf 46732801187861) (lf 8412670144302153367576) (lf 46732801187861) (lf 46732801187861)) (node (lf 62125695672337) (lf 8486511185782886891584) (lf 62125695672337) (lf 62125695672337)) (node (lf 14295916739) (lf 6272640657369000624136) (lf 14295916739) (lf 14295916739)) (node (lf 3227925) (lf 792723699739787300) (lf 3227925) (lf 3227925))) (node (node (lf 7969822186296669536392) (lf 954848890426392604) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115288719541) (lf 1035940071595622476) (lf 106115288719541) (lf 106115288719541)) (node (lf 120410684874907) (lf 7305586270103599759372) (lf 120410684874907) (lf 120410684874907)) (node (lf 3187075) (lf 909823887121399856) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000343173) (lf 9060614216) (lf 10000343173) (lf 10000343173)) (node (lf 1351717) (lf 1116992775226048564) (lf 1351717) (lf 1351717)) (node (lf 55530505150469) (lf 1103478675124649996) (lf 55530505150469) (lf 55530505150469)) (node (lf 9076870067985174806694) (lf 855765298430066708) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1302667) (lf 1116987275788779544) (lf 1302667) (lf 1302667)) (node (lf 1417261) (lf 8043735279319965663286) (lf 1417261) (lf 1417261)) (node (lf 43985633050636) (lf 7231790284410349322248) (lf 43985633050636) (lf 43985633050636)) (node (lf 141303956299993) (lf 828753601236353050) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 117108525670533) (lf 1026904285441196056) (lf 117108525670533) (lf 117108525670533)) (node (lf 3557187619) (lf 1008918473160097864) (lf 3557187619) (lf 3557187619)) (node (lf 119311307415701) (lf 792708306576998408) (lf 119311307415701) (lf 119311307415701)) (node (lf 3211553) (lf 8191246171619522560036) (lf 3211553) (lf 3211553))) (node (node (lf 14698111123) (lf 1035913683316555804) (lf 14698111123) (lf 14698111123)) (node (lf 12953526425) (lf 1117015867118059604) (lf 12953526425) (lf 12953526425)) (node (lf 123710025195679) (lf 7969732107153134878732) (lf 123710025195679) (lf 123710025195679)) (node (lf 1008889888475185176) (lf 909835988728627270) (lf 1008889888475185176) (lf 1008889888475185176)))) (node (node (node (lf 1237127) (lf 1008926169741606923) (lf 1237127) (lf 1237127)) (node (lf 15369347237) (lf 7822338320538517733428) (lf 15369347237) (lf 15369347237)) (node (lf 1026937276964839556) (lf 1103490771363348516) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1957999) (lf 101165136347158) (lf 1957999) (lf 1957999))) (node (node (lf 3288473609) (lf 8412535036313332006936) (lf 3288473609) (lf 3288473609)) (node (lf 130303739076749) (lf 1117015865104793654) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989323) (lf 675614716265152520) (lf 6375989323) (lf 6375989323)) (node (lf 17249018081) (lf 90165322481696) (lf 17249018081) (lf 17249018081))) (node (node (lf 84022336846697872777953286) (lf 810733699665920028) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3557064724) (lf 1026943867054456904) (lf 3557064724) (lf 3557064724)) (node (lf 51682550005782) (lf 882780299124572168) (lf 51682550005782) (lf 51682550005782)) (node (lf 3309867) (lf 7969849215037097885734) (lf 3309867) (lf 3309867))) (node (node (lf 86321998758028) (lf 819749697698054188) (lf 86321998758028) (lf 86321998758028)) (node (lf 4362592311) (lf 8486529214475047567450) (lf 4362592311) (lf 4362592311)) (node (lf 140752589668568) (lf 972878683977744396) (lf 140752589668568) (lf 140752589668568)) (node (lf 136349911965724) (lf 891817185193279550) (lf 136349911965724) (lf 136349911965724))))) (node (node (node (node (lf 77978150488493595035746308) (lf 136351522578484) (lf 972888576092667978) (lf 77978150488493595035746308)) (node (lf 53330676293663) (lf 8486457131592242069548) (lf 53330676293663) (lf 53330676293663)) (node (lf 141300197744817) (lf 1035953265735155812) (lf 141300197744817) (lf 141300197744817)) (node (lf 6778798116) (lf 828747003763834900) (lf 6778798116) (lf 6778798116))) (node (node (lf 1155085) (lf 16643866631) (lf 1155085) (lf 1155085)) (node (lf 8486322024707295297670) (lf 8486511179185817124916) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852101) (lf 134705074077790) (lf 48933703852101) (lf 48933703852101)) (node (lf 62129856716849) (lf 7969786155846221561878) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10403111059) (lf 83570400493592) (lf 10403111059) (lf 10403111059)) (node (lf 16040468655) (lf 8412670166292385923136) (lf 16040468655) (lf 16040468655)) (node (lf 101553310987325458780586000) (lf 74772159660040) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3244301) (lf 108857020432416) (lf 3244301) (lf 3244301))) (node (node (lf 396334361072549896) (lf 918820090991411228) (lf 396334361072549896) (lf 396334361072549896)) (node (lf 105015642841239) (lf 1117009269511323724) (lf 105015642841239) (lf 105015642841239)) (node (lf 1117015867454554264) (lf 6493920523659648335884) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3162443) (lf 891813893100847152) (lf 3162443) (lf 3162443)))) (node (node (node (lf 7158066364012550996100) (lf 136352327852096) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2886000675) (lf 1035922479409578028) (lf 2886000675) (lf 2886000675)) (node (lf 13624729795) (lf 134702523547656) (lf 13624729795) (lf 13624729795)) (node (lf 16577847527) (lf 7305658332095684329492) (lf 16577847527) (lf 16577847527))) (node (node (lf 7527046286980775231620) (lf 8486204919017992585240) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1515697) (lf 954863182198407222) (lf 1515697) (lf 1515697)) (node (lf 927853687049044106) (lf 7305541231908302716936) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1859795) (lf 8191246163922941165590) (lf 1859795) (lf 1859795))) (node (node (lf 99516071190675) (lf 1117009266021662744) (lf 99516071190675) (lf 99516071190675)) (node (lf 91882494649641645491191824) (lf 8486529200181396406336) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 981901281160872082) (lf 7305658325498614562824) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3162391) (lf 891813892295540772) (lf 3162391) (lf 3162391))) (node (node (lf 10404098780955983101962) (lf 8486484144393913319452) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12953526455) (lf 136353132920908) (lf 12953526455) (lf 12953526455)) (node (lf 120410617757850) (lf 828747003226963980) (lf 120410617757850) (lf 120410617757850)) (node (lf 9060286475) (lf 882809992917844030) (lf 9060286475) (lf 9060286475)))) (node (node (node (lf 11074117765) (lf 981896878281670732) (lf 11074117765) (lf 11074117765)) (node (lf 55528894275589) (lf 864790091615698996) (lf 55528894275589) (lf 55528894275589)) (node (lf 117111747289283) (lf 1103478675661520916) (lf 117111747289283) (lf 117111747289283)) (node (lf 2040037) (lf 891794095449096212) (lf 2040037) (lf 2040037))) (node (node (lf 1433735) (lf 7822230218754297856024) (lf 1433735) (lf 1433735)) (node (lf 26941055082509) (lf 954863183674900534) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886822541) (lf 7969660047360073564168) (lf 130305886822541) (lf 130305886822541)) (node (lf 17249018073) (lf 891813891624452122) (lf 17249018073) (lf 17249018073))) (node (node (lf 7822122132367603810436) (lf 83570400772120) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12148170915) (lf 112157702848584) (lf 12148170915) (lf 12148170915)) (node (lf 1098997070629994644) (lf 891813890416492552) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3178789) (lf 828759099599880230) (lf 3178789) (lf 3178789))) (node (node (lf 18143888236557) (lf 136349911744540) (lf 18143888236557) (lf 18143888236557)) (node (lf 9150449853405433594008) (lf 1117018066141347924) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1008928926708908190) (lf 7305676342096147333132) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 136349643497496) (lf 1071965575314260038) (lf 136349643497496) (lf 136349643497496)))) (node (node (node (lf 9739988966106397196292) (lf 123152416636939) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 99517413499013) (lf 918833287546896436) (lf 99517413499013) (lf 99517413499013)) (node (lf 5302198343) (lf 1103512761596231716) (lf 5302198343) (lf 5302198343)) (node (lf 7584211047) (lf 82468741054486) (lf 7584211047) (lf 7584211047))) (node (node (lf 5436219409) (lf 1116992773347000344) (lf 5436219409) (lf 5436219409)) (node (lf 1062944631225090188) (lf 1117019163639726134) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449862223) (lf 693629111553441800) (lf 7449862223) (lf 7449862223)) (node (lf 3162371) (lf 891806189405683744) (lf 3162371) (lf 3162371))) (node (node (lf 711652314142883974) (lf 8486313007608072929308) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1098979476296319140) (lf 136354475016264) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 5973385241) (lf 7969885227341442498568) (lf 5973385241) (lf 5973385241)) (node (lf 3260721) (lf 7453376409769309945894) (lf 3260721) (lf 3260721))) (node (node (lf 2214846487) (lf 864785693569187884) (lf 2214846487) (lf 2214846487)) (node (lf 4228309023) (lf 1035947768177016922) (lf 4228309023) (lf 4228309023)) (node (lf 17181712600) (lf 7969849200743446724620) (lf 17181712600) (lf 17181712600)) (node (lf 94567060275244) (lf 891820483728162884) (lf 94567060275244) (lf 94567060275244)))))) (node (node (node (node (node (lf 90117) (lf 94565516541963) (lf 999906875724660804) (lf 90117)) (node (lf 6375596059) (lf 981879282807144492) (lf 6375596059) (lf 6375596059)) (node (lf 106115691372703) (lf 136354072494170) (lf 106115691372703) (lf 106115691372703)) (node (lf 7181492323) (lf 8191264172823892541452) (lf 7181492323) (lf 7181492323))) (node (node (lf 10268778629) (lf 136354475368544) (lf 10268778629) (lf 10268778629)) (node (lf 1368103) (lf 8486457135990288580660) (lf 1368103) (lf 1368103)) (node (lf 113263053914246) (lf 134701315129382) (lf 113263053914246) (lf 113263053914246)) (node (lf 61030076833871) (lf 7305649325995941199894) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1204243) (lf 8412580072309605793816) (lf 1204243) (lf 1204243)) (node (lf 4228259887) (lf 954868679756546112) (lf 4228259887) (lf 4228259887)) (node (lf 16040714439) (lf 7231817306008113594376) (lf 16040714439) (lf 16040714439)) (node (lf 3318163) (lf 104465953177632) (lf 3318163) (lf 3318163))) (node (node (lf 18143619768341) (lf 8043600157037493141532) (lf 18143619768341) (lf 18143619768341)) (node (lf 1499191) (lf 126450951569480) (lf 1499191) (lf 1499191)) (node (lf 53332287332377) (lf 972852292208951304) (lf 53332287332377) (lf 53332287332377)) (node (lf 3178821) (lf 999890383050244134) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597573) (lf 100063074762763) (lf 8781650096957661364312) (lf 1597573)) (node (lf 53328528744465) (lf 8412697176895033917484) (lf 53328528744465) (lf 53328528744465)) (node (lf 140750441873584) (lf 136354743582820) (lf 140750441873584) (lf 140750441873584)) (node (lf 15906676901) (lf 792714901499150356) (lf 15906676901) (lf 15906676901))) (node (node (lf 81000834017453136398098442) (lf 16644104304) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1450151) (lf 1026919678603984948) (lf 1450151) (lf 1450151)) (node (lf 396360752573218824) (lf 134703462613062) (lf 396360752573218824) (lf 396360752573218824)) (node (lf 811091) (lf 101165136740374) (lf 811091) (lf 811091))) (node (node (lf 1220629) (lf 8412634115505134338072) (lf 1220629) (lf 1220629)) (node (lf 16040452263) (lf 8265123235300205346880) (lf 16040452263) (lf 16040452263)) (node (lf 696403) (lf 828752500516749320) (lf 696403) (lf 696403)) (node (lf 3211535) (lf 118753162035232) (lf 3211535) (lf 3211535))) (node (node (lf 119307280507017) (lf 136349911416860) (lf 119307280507017) (lf 119307280507017)) (node (lf 135801968320663) (lf 8412724216084984234060) (lf 135801968320663) (lf 135801968320663)) (node (lf 51683154083914) (lf 7453151215494289850380) (lf 51683154083914) (lf 51683154083914)) (node (lf 3211601) (lf 7305766433879904206896) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1409392645) (lf 123154362794056) (lf 1409392645) (lf 1409392645)) (node (lf 15235063971) (lf 136350985486380) (lf 15235063971) (lf 15235063971)) (node (lf 8338874188302428700867) (lf 134699301863432) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15503777959) (lf 855785094202769428) (lf 15503777959) (lf 15503777959))) (node (node (lf 647199) (lf 7527046284777389129752) (lf 647199) (lf 647199)) (node (lf 10994466657705893576714) (lf 100062672257078) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 44535388921925) (lf 5534689829625983565832) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007269) (lf 1071939182068891670) (lf 2007269) (lf 2007269))) (node (node (lf 86321931657349) (lf 1117012564556595224) (lf 86321931657349) (lf 86321931657349)) (node (lf 12953460909) (lf 1035933474928508992) (lf 12953460909) (lf 12953460909)) (node (lf 48384216547348) (lf 7231889363602151653384) (lf 48384216547348) (lf 48384216547348)) (node (lf 3162395) (lf 7969849213937586257956) (lf 3162395) (lf 3162395))) (node (node (lf 10671595675) (lf 1008892085552283676) (lf 10671595675) (lf 10671595675)) (node (lf 136901614297241) (lf 981901274113589332) (lf 136901614297241) (lf 136901614297241)) (node (lf 794719) (lf 738667307118886924) (lf 794719) (lf 794719)) (node (lf 702645113813434392) (lf 1071961177267748926) (lf 702645113813434392) (lf 702645113813434392)))) (node (node (node (lf 7231862348606289805445) (lf 136353133158476) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12148056227) (lf 981883680853655604) (lf 12148056227) (lf 12148056227)) (node (lf 125907840311429) (lf 134700241387542) (lf 125907840311429) (lf 125907840311429)) (node (lf 60480320978986) (lf 999880487445594132) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 7600842271574581133446) (lf 810731502924365848) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 97318390292645) (lf 8486484158687564480566) (lf 97318390292645) (lf 97318390292645)) (node (lf 129756131000460) (lf 6124994647185017716744) (lf 129756131000460) (lf 129756131000460)) (node (lf 2105581) (lf 8191210137324945391642) (lf 2105581) (lf 2105581))) (node (node (lf 1237015) (lf 8412490002516081475612) (lf 1237015) (lf 1237015)) (node (lf 1466531) (lf 116555346772040) (lf 1466531) (lf 1466531)) (node (lf 6376022039) (lf 1071957875511640072) (lf 6376022039) (lf 6376022039)) (node (lf 3227943) (lf 891813892429758502) (lf 3227943) (lf 3227943))) (node (node (lf 17594132414476) (lf 810742498443296812) (lf 17594132414476) (lf 17594132414476)) (node (lf 12752142506) (lf 136353669791828) (lf 12752142506) (lf 12752142506)) (node (lf 53332689952801) (lf 7305703363693911605260) (lf 53332689952801) (lf 53332689952801)) (node (lf 85770967253020) (lf 130854232637520) (lf 85770967253020) (lf 85770967253020))))) (node (node (node (node (lf 155655) (lf 98960878764043) (lf 8781560015069509140550) (lf 155655)) (node (lf 10671579287) (lf 94565516771372) (lf 10671579287) (lf 10671579287)) (node (lf 1581121) (lf 1117018066946654304) (lf 1581121) (lf 1581121)) (node (lf 15369789635) (lf 675621310113693716) (lf 15369789635) (lf 15369789635))) (node (node (lf 221195) (lf 125351842578443) (lf 221195) (lf 221195)) (node (lf 10847144912193109417990) (lf 8265123228703135580212) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1035941177349128326) (lf 1103490772168654896) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449927727) (lf 7305658333195195957270) (lf 7449927727) (lf 7449927727))) (node (node (lf 1812127763) (lf 1116998270905221144) (lf 1812127763) (lf 1812127763)) (node (lf 7449468971) (lf 105560633049152) (lf 7449468971) (lf 7449468971)) (node (lf 62127843434569) (lf 747672307484590088) (lf 62127843434569) (lf 62127843434569)) (node (lf 3211529) (lf 12348686368) (lf 3211529) (lf 3211529))) (node (node (lf 48930482233367) (lf 864776895194464284) (lf 48930482233367) (lf 48930482233367)) (node (lf 34088551858198) (lf 16643866696) (lf 34088551858198) (lf 34088551858198)) (node (lf 123709622493337) (lf 8781623031379431981064) (lf 123709622493337) (lf 123709622493337)) (node (lf 3342661) (lf 882806693443436586) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597575) (lf 918839886160166976) (lf 1597575) (lf 1597575)) (node (lf 87046201075363972919820312) (lf 1117012565898772524) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 5570601027) (lf 16643915882) (lf 5570601027) (lf 5570601027)) (node (lf 61029808365607) (lf 81369229426708) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 112710479093893) (lf 6715317487938654404632) (lf 112710479093893) (lf 112710479093893)) (node (lf 12416589989) (lf 1117019163505508404) (lf 12416589989) (lf 12416589989)) (node (lf 99739700883462732043010058) (lf 5534653800828964536328) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023669) (lf 7305793441184017317910) (lf 2023669) (lf 2023669))) (node (node (lf 46732801155093) (lf 1117004867975086104) (lf 46732801155093) (lf 46732801155093)) (node (lf 62125695688749) (lf 981890279399964736) (lf 62125695688749) (lf 62125695688749)) (node (lf 679955) (lf 738665111048454152) (lf 679955) (lf 679955)) (node (lf 3326223) (lf 828755800930730020) (lf 3326223) (lf 3326223))) (node (node (lf 119309428007049) (lf 8412670146501176623132) (lf 119309428007049) (lf 119309428007049)) (node (lf 9076626847213796245654) (lf 8486529206778466173004) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245066955) (lf 8781316788803793485836) (lf 122610245066955) (lf 122610245066955)) (node (lf 3318163) (lf 7969876242132420296752) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 126452897726536) (lf 4630683653) (lf 4630683653)) (node (lf 12013887651) (lf 8412535051706494795828) (lf 12013887651) (lf 12013887651)) (node (lf 55530505183301) (lf 1103463281961631756) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805726941383) (lf 972878684514615316) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1302673) (lf 8486276976612030644248) (lf 1302673) (lf 1302673)) (node (lf 11611234467) (lf 8043699250522946633782) (lf 11611234467) (lf 11611234467)) (node (lf 43985633099844) (lf 6124985639985762959368) (lf 43985633099844) (lf 43985633099844)) (node (lf 16712130743) (lf 891797393312579610) (lf 16712130743) (lf 16712130743))) (node (node (lf 117108257235077) (lf 1117015863091527704) (lf 117108257235077) (lf 117108257235077)) (node (lf 864788446912544912) (lf 136352327663680) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 119311307530437) (lf 7231916385199915925512) (lf 119311307530437) (lf 119311307530437)) (node (lf 3293467) (lf 8191237164420267802660) (lf 3293467) (lf 3293467))) (node (node (lf 14698127515) (lf 1026906484061798428) (lf 14698127515) (lf 14698127515)) (node (lf 12416622745) (lf 8486511196778003169364) (lf 12416622745) (lf 12416622745)) (node (lf 6376087583) (lf 76971182915596) (lf 6376087583) (lf 6376087583)) (node (lf 83571943997464) (lf 972885284000301124) (lf 83571943997464) (lf 83571943997464)))) (node (node (node (lf 319495) (lf 1008922871206674443) (lf 319495) (lf 319495)) (node (lf 125906229436579) (lf 98963160629300) (lf 125906229436579) (lf 125906229436579)) (node (lf 1026932878448541828) (lf 1103478676735262756) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906676909) (lf 7453178242589612261398) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288473613) (lf 7822239225953552613400) (lf 3288473613) (lf 3288473613)) (node (lf 130303739125901) (lf 8412724203990356328502) (lf 130303739125901) (lf 130303739125901)) (node (lf 6376005711) (lf 7231799291609604079624) (lf 6376005711) (lf 6376005711)) (node (lf 901214) (lf 909811792493494298) (lf 901214) (lf 901214))) (node (node (lf 2080579607) (lf 1116987276057215004) (lf 2080579607) (lf 2080579607)) (node (lf 3557179428) (lf 119853881704520) (lf 3557179428) (lf 3557179428)) (node (lf 51682952757270) (lf 7969849198544423469064) (lf 51682952757270) (lf 51682952757270)) (node (lf 3162411) (lf 999900283486847014) (lf 3162411) (lf 3162411))) (node (node (lf 86321998758028) (lf 8264961094718503436332) (lf 86321998758028) (lf 86321998758028)) (node (lf 104465551409306) (lf 1008926170412744794) (lf 104465551409306) (lf 104465551409306)) (node (lf 53332622835744) (lf 891813890684928012) (lf 53332622835744) (lf 53332622835744)) (node (lf 85769423388683) (lf 7305793463174249873470) (lf 85769423388683) (lf 85769423388683))))) (node (node (node (node (lf 286739) (lf 98963160465419) (lf 8191327255104513048646) (lf 286739)) (node (lf 14966579351) (lf 1117004869317263404) (lf 14966579351) (lf 14966579351)) (node (lf 4362469408) (lf 123152819372128) (lf 4362469408) (lf 4362469408)) (node (lf 1035953273856082082) (lf 675621313334919188) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 1269899) (lf 126451354222603) (lf 1269899) (lf 1269899)) (node (lf 12282355879) (lf 981883682330198068) (lf 12282355879) (lf 12282355879)) (node (lf 48933703852103) (lf 134703463465030) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040706222) (lf 828759098526138390) (lf 16040706222) (lf 16040706222))) (node (node (lf 10403094675) (lf 1026904284635660312) (lf 10403094675) (lf 10403094675)) (node (lf 11879702699) (lf 1117004870659440704) (lf 11879702699) (lf 11879702699)) (node (lf 62128917192781) (lf 882780298318970888) (lf 62128917192781) (lf 62128917192781)) (node (lf 3326217) (lf 891817184522125344) (lf 3326217) (lf 3326217))) (node (node (lf 48929945329673) (lf 8486367050803601473564) (lf 48929945329673) (lf 48929945329673)) (node (lf 135802505339063) (lf 8412670172889455689804) (lf 135802505339063) (lf 135802505339063)) (node (lf 123159866671256) (lf 6051198665889813790732) (lf 123159866671256) (lf 123159866671256)) (node (lf 3260743) (lf 7453376411968333201450) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1335443) (lf 105562445267008) (lf 1335443) (lf 1335443)) (node (lf 1335331) (lf 1008900882047959084) (lf 1335331) (lf 1335331)) (node (lf 13624713411) (lf 1103472077786349576) (lf 13624713411) (lf 13624713411)) (node (lf 60480052543526) (lf 7305649324896429572116) (lf 60480052543526) (lf 60480052543526))) (node (node (lf 7526974222789667537028) (lf 8043483061248158040088) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1515685) (lf 8043645207327418089526) (lf 1515685) (lf 1515685)) (node (lf 120410282221763) (lf 6493884492663606050824) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023651) (lf 7453376400973216923670) (lf 2023651) (lf 2023651))) (node (node (lf 83417800140907063963435012) (lf 8486457120597125791768) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 62126769446929) (lf 1008911876761583680) (lf 62126769446929) (lf 62126769446929)) (node (lf 14295916691) (lf 828753600028393480) (lf 14295916691) (lf 14295916691)) (node (lf 3277077) (lf 7969786163542802956324) (lf 3277077) (lf 3277077))) (node (node (lf 972878684850667656) (lf 1117009266290098204) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12416639157) (lf 1035940071998275660) (lf 12416639157) (lf 12416639157)) (node (lf 122060489244874) (lf 7453160222693544607756) (lf 122060489244874) (lf 122060489244874)) (node (lf 3219847) (lf 972874282441506864) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074084997) (lf 16644104264) (lf 11074084997) (lf 11074084997)) (node (lf 29140078338083) (lf 864790089333997620) (lf 29140078338083) (lf 29140078338083)) (node (lf 97926090784102505085681668) (lf 134702523580428) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16711999717) (lf 7305793440084505690132) (lf 16711999717) (lf 16711999717))) (node (node (lf 1433739) (lf 6715425574329711493144) (lf 1433739) (lf 1433739)) (node (lf 26941055131685) (lf 8265096208204882935862) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886871749) (lf 7305577260705321746440) (lf 130305886871749) (lf 130305886871749)) (node (lf 16712130777) (lf 7305658335394219212826) (lf 16712130777) (lf 16712130777))) (node (node (lf 117110136348821) (lf 1117018062114816024) (lf 117110136348821) (lf 117110136348821)) (node (lf 3557187603) (lf 1026932871938015304) (lf 3557187603) (lf 3557187603)) (node (lf 1098997070630109380) (lf 7969786148149640167432) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3244321) (lf 972867685371740196) (lf 3244321) (lf 3244321))) (node (node (lf 8043492070650799079562) (lf 1117019161894895644) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16711688377) (lf 8486529211176512684116) (lf 16711688377) (lf 16711688377)) (node (lf 123160269373646) (lf 828753600296828940) (lf 123160269373646) (lf 123160269373646)) (node (lf 1026904287253135384) (lf 108863999836230) (lf 1026904287253135384) (lf 1026904287253135384)))) (node (node (node (lf 1368199) (lf 119854284357643) (lf 1368199) (lf 1368199)) (node (lf 12148056197) (lf 8043699249423435006004) (lf 12148056197) (lf 12148056197)) (node (lf 1630279) (lf 134701180911652) (lf 1630279) (lf 1630279)) (node (lf 62129856929895) (lf 882787994900365334) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 5435957257) (lf 8486322012608304431128) (lf 5435957257) (lf 5435957257)) (node (lf 792728653582860428) (lf 8486529194683838267446) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449731147) (lf 7969669054559328321544) (lf 7449731147) (lf 7449731147)) (node (lf 17249018049) (lf 101166210138144) (lf 17249018049) (lf 17249018049))) (node (node (lf 100615582834835) (lf 7822230220953321111580) (lf 100615582834835) (lf 100615582834835)) (node (lf 101716973740181) (lf 1035951066443415624) (lf 101716973740181) (lf 101716973740181)) (node (lf 1777753) (lf 7969876220142187741192) (lf 1777753) (lf 1777753)) (node (lf 3178801) (lf 7305793449980110340134) (lf 3178801) (lf 3178801))) (node (node (lf 10537304204) (lf 1116992774689177644) (lf 10537304204) (lf 10537304204)) (node (lf 4362592303) (lf 1026940568922259546) (lf 4362592303) (lf 4362592303)) (node (lf 15101313240) (lf 1071957875780075532) (lf 15101313240) (lf 15101313240)) (node (lf 810742494416699403) (lf 7969885257028256448574) (lf 810742494416699403) (lf 810742494416699403))))) (node (node (node (node (lf 1106053) (lf 100064618414134) (lf 999910174259544138) (lf 1106053)) (node (lf 35736342732825) (lf 954857686116761644) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115624272048) (lf 1035953266137808996) (lf 106115624272048) (lf 106115624272048)) (node (lf 55531914428452) (lf 7305604288900155785236) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 42334217805837) (lf 16644104298) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416508069) (lf 1008905279691817012) (lf 12416508069) (lf 12416508069)) (node (lf 44535120437257) (lf 134706147819630) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584202832) (lf 8781442895090918227990) (lf 7584202832) (lf 7584202832))) (node (node (lf 12013723795) (lf 136349642981400) (lf 12013723795) (lf 12013723795)) (node (lf 11745452199) (lf 8486457142587358347328) (lf 11745452199) (lf 11745452199)) (node (lf 101553901283135817486237712) (lf 972852292208558088) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3260685) (lf 972886377069330464) (lf 3260685) (lf 3260685))) (node (node (lf 84122774184073) (lf 954848888547246108) (lf 84122774184073) (lf 84122774184073)) (node (lf 100617327796375) (lf 8265123241897275113548) (lf 100617327796375) (lf 100617327796375)) (node (lf 1794139) (lf 828743704692031500) (lf 1794139) (lf 1794139)) (node (lf 3195211) (lf 101166881570864) (lf 3195211) (lf 3195211)))) (node (node (node (lf 872488965) (lf 112159246352456) (lf 872488965) (lf 872488965)) (node (lf 3422871587) (lf 1035922479812231212) (lf 3422871587) (lf 3422871587)) (node (lf 14161600707) (lf 1103486371437723656) (lf 14161600707) (lf 14161600707)) (node (lf 16040911047) (lf 747678907372978196) (lf 16040911047) (lf 16040911047))) (node (node (lf 253969) (lf 702645112269930520) (lf 253969) (lf 253969)) (node (lf 1450121) (lf 981884780365283382) (lf 1450121) (lf 1450121)) (node (lf 981897982156300426) (lf 7453115184498247565320) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1859763) (lf 909809593470238742) (lf 1859763) (lf 1859763))) (node (node (lf 117108257235091) (lf 8265123213309972791320) (lf 117108257235091) (lf 117108257235091)) (node (lf 11216124835161333678096) (lf 1026926275271098432) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1744981) (lf 747672310303211528) (lf 1744981) (lf 1744981)) (node (lf 3227927) (lf 101166076264484) (lf 3227927) (lf 3227927))) (node (node (lf 85232590831888008332066826) (lf 981870487788011548) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115288719513) (lf 136353132970060) (lf 106115288719513) (lf 106115288719513)) (node (lf 999919527894007962) (lf 7305604284502109274124) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 123154362793995) (lf 891817192172601406) (lf 123154362793995) (lf 123154362793995)))) (node (node (node (lf 13221601413) (lf 1008918475777507404) (lf 13221601413) (lf 13221601413)) (node (lf 10773132750418740527108) (lf 864790092018352180) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125907840311491) (lf 1103489670777962516) (lf 125907840311491) (lf 125907840311491)) (node (lf 16644882660) (lf 7969885233938512265236) (lf 16644882660) (lf 16644882660))) (node (node (lf 1695879) (lf 8043591147639215128600) (lf 1695879) (lf 1695879)) (node (lf 26391299309604) (lf 954863184077553718) (lf 26391299309604) (lf 26391299309604)) (node (lf 129756131049668) (lf 8191020976244990836744) (lf 129756131049668) (lf 129756131049668)) (node (lf 17249018041) (lf 101165405175834) (lf 17249018041) (lf 17249018041))) (node (node (lf 7822230220957885309074) (lf 136349643259928) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12148170899) (lf 136353132675144) (lf 12148170899) (lf 12148170899)) (node (lf 5973368903) (lf 909828288926007304) (lf 5973368903) (lf 5973368903)) (node (lf 3195173) (lf 7305703377987562766374) (lf 3195173) (lf 3195173))) (node (node (lf 15944730714125) (lf 6715425585324827770924) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819259563) (lf 1035944469642133588) (lf 12819259563) (lf 12819259563)) (node (lf 123160269275294) (lf 7453250294686092181516) (lf 123160269275294) (lf 123160269275294)) (node (lf 774704900767711243) (lf 111063023091786) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 79791760533807327459983364) (lf 123152819290119) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 125906229502117) (lf 1117004869854134324) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630151028807) (lf 1103478676869480486) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129856897071) (lf 972859988789952534) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 9731940489) (lf 864774696171208728) (lf 9731940489) (lf 9731940489)) (node (lf 1062946280693858444) (lf 100063075188790) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 13893198023) (lf 6051225685288554807304) (lf 13893198023) (lf 13893198023)) (node (lf 3187075) (lf 101166881308704) (lf 3187075) (lf 3187075))) (node (node (lf 819738705199775878) (lf 810733702350274588) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1098979476296319124) (lf 1035953265466703944) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6510288969) (lf 8191246156226359771144) (lf 6510288969) (lf 6510288969)) (node (lf 3309873) (lf 891803991053746214) (lf 3309873) (lf 3309873))) (node (node (lf 4228128799) (lf 864785693971841068) (lf 4228128799) (lf 4228128799)) (node (lf 11732417495893667069982) (lf 1035947768579670106) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1859683) (lf 7969876222341210996748) (lf 1859683) (lf 1859683)) (node (lf 918828891043889196) (lf 7969885260326791331908) (lf 918828891043889196) (lf 918828891043889196)))))) (node (node (node (node (node (lf 155653) (lf 136350985674796) (lf 8781623064364780814404) (lf 155653)) (node (lf 4228112407) (lf 1008900880974020652) (lf 4228112407) (lf 4228112407)) (node (lf 12819292335) (lf 8486529217773582450784) (lf 12819292335) (lf 12819292335)) (node (lf 7181459523) (lf 8781559983183671934988) (lf 7181459523) (lf 7181459523))) (node (node (lf 10268844169) (lf 1035953267681312868) (lf 10268844169) (lf 10268844169)) (node (lf 30239724199971) (lf 954862084163272756) (lf 30239724199971) (lf 30239724199971)) (node (lf 1035941177349128326) (lf 1103512761730449446) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449960527) (lf 738672807629848598) (lf 7449960527) (lf 7449960527))) (node (node (lf 1543675923) (lf 8486367048604578218008) (lf 1543675923) (lf 1543675923)) (node (lf 7449485359) (lf 981890277923422272) (lf 7449485359) (lf 7449485359)) (node (lf 16040845519) (lf 7305604282303086018568) (lf 16040845519) (lf 16040845519)) (node (lf 3326211) (lf 107764488110112) (lf 3326211) (lf 3326211))) (node (node (lf 13745439023113) (lf 819740901202378780) (lf 13745439023113) (lf 13745439023113)) (node (lf 30239992635415) (lf 126451354222664) (lf 30239992635415) (lf 30239992635415)) (node (lf 48933972287513) (lf 999873890375827464) (lf 48933972287513) (lf 48933972287513)) (node (lf 3195205) (lf 828759099868315690) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1138823) (lf 136351656763446) (lf 1138823) (lf 1138823)) (node (lf 53330676293657) (lf 8486484153190006341676) (lf 53330676293657) (lf 53330676293657)) (node (lf 1597507) (lf 126451354255462) (lf 1597507) (lf 1597507)) (node (lf 15369543845) (lf 101165002129428) (lf 15369543845) (lf 15369543845))) (node (node (lf 95118293082253) (lf 16643915787) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416508041) (lf 1117018063993864244) (lf 12416508041) (lf 12416508041)) (node (lf 1663051) (lf 1103500669249847366) (lf 1663051) (lf 1663051)) (node (lf 811059) (lf 972878684648833046) (lf 811059) (lf 811059))) (node (node (lf 29139004465171) (lf 8486421091800106762264) (lf 29139004465171) (lf 29139004465171)) (node (lf 16040583343) (lf 8412697187890150195264) (lf 16040583343) (lf 16040583343)) (node (lf 6107603027) (lf 7010501413119470108680) (lf 6107603027) (lf 6107603027)) (node (lf 3244303) (lf 122052099571744) (lf 3244303) (lf 3244303))) (node (node (lf 119309428007063) (lf 918820093004709916) (lf 119309428007063) (lf 119309428007063)) (node (lf 7010591510958326464662) (lf 1008918473831350348) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51683154083866) (lf 666609716033650700) (lf 51683154083866) (lf 51683154083866)) (node (lf 3244369) (lf 7969849220534656024624) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2483134469) (lf 123151745351691) (lf 2483134469) (lf 2483134469)) (node (lf 11476983971) (lf 819754093060210740) (lf 11476983971) (lf 11476983971)) (node (lf 1613893) (lf 1103500665089097736) (lf 1613893) (lf 1613893)) (node (lf 131407143526599) (lf 882806691967041556) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 81605370723245044590002182) (lf 7822194189957278826520) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 90068884478223274941366282) (lf 100063074910262) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388921869) (lf 5682263782215928414216) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007253) (lf 738675003700281370) (lf 2007253) (lf 2007253))) (node (node (lf 99516339658901) (lf 8412724187497681911832) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879686289) (lf 1117019164310814784) (lf 11879686289) (lf 11879686289)) (node (lf 396363501956268052) (lf 7305676339897124077576) (lf 396363501956268052) (lf 396363501956268052)) (node (lf 3195163) (lf 7305793448880598712356) (lf 3195163) (lf 3195163))) (node (node (lf 120407194837147) (lf 1008892085954936860) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953526453) (lf 981901274516242516) (lf 12953526453) (lf 12953526453)) (node (lf 6510338127) (lf 101164465258508) (lf 6510338127) (lf 6510338127)) (node (lf 774702707851493400) (lf 891820490707484740) (lf 774702707851493400) (lf 774702707851493400)))) (node (node (node (lf 1105927) (lf 136353133191244) (lf 1105927) (lf 1105927)) (node (lf 15369281699) (lf 1008905279020531764) (lf 15369281699) (lf 15369281699)) (node (lf 125908377182341) (lf 16443179040) (lf 125908377182341) (lf 125908377182341)) (node (lf 60480320782378) (lf 1071938082557263892) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 1187857) (lf 810731503327019032) (lf 1187857) (lf 1187857)) (node (lf 97318390292621) (lf 981884781439172662) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695823) (lf 6493929528659879837704) (lf 1695823) (lf 1695823)) (node (lf 2007277) (lf 7305793443383040573466) (lf 2007277) (lf 2007277))) (node (node (lf 30238247673875) (lf 8486276978811053899804) (lf 30238247673875) (lf 30238247673875)) (node (lf 1466515) (lf 116555749425224) (lf 1466515) (lf 1466515)) (node (lf 5570617367) (lf 7231979435594699227144) (lf 5570617367) (lf 5570617367)) (node (lf 3260711) (lf 909828290939273254) (lf 3260711) (lf 3260711))) (node (node (lf 15944663597068) (lf 1116991675177533484) (lf 15944663597068) (lf 15944663597068)) (node (lf 12752142490) (lf 136353669840980) (lf 12752142490) (lf 12752142490)) (node (lf 53332287299617) (lf 792710505600253964) (lf 53332287299617) (lf 53332287299617)) (node (lf 918820090991050763) (lf 999917876880851032) (lf 918820090991050763) (lf 918820090991050763))))) (node (node (node (node (lf 155659) (lf 918833285130780683) (lf 972886377069412422) (lf 155659)) (node (lf 12819095707) (lf 136350985158700) (lf 12819095707) (lf 12819095707)) (node (lf 35738356162593) (lf 1035951066711900256) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789603) (lf 6493929535256949604372) (lf 15369789603) (lf 15369789603))) (node (node (lf 352267) (lf 136354743484423) (lf 352267) (lf 352267)) (node (lf 11745419427) (lf 8412697181293080428596) (lf 11745419427) (lf 11745419427)) (node (lf 44535120453701) (lf 134701986218032) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040902862) (lf 747680006884605974) (lf 16040902862) (lf 16040902862))) (node (node (lf 3422740499) (lf 918817891968155672) (lf 3422740499) (lf 3422740499)) (node (lf 4228243495) (lf 136352327336000) (lf 4228243495) (lf 4228243495)) (node (lf 62128917192783) (lf 792708304429383688) (lf 62128917192783) (lf 62128917192783)) (node (lf 3227913) (lf 118759604551712) (lf 3227913) (lf 3227913))) (node (node (lf 48929945346057) (lf 7822284264148849655836) (lf 48929945346057) (lf 48929945346057)) (node (lf 30239925518358) (lf 16643915848) (lf 30239925518358) (lf 30239925518358)) (node (lf 136903762026649) (lf 5534689831825006821388) (lf 136903762026649) (lf 136903762026649)) (node (lf 3162439) (lf 891813892698193962) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1204363) (lf 981890277923356679) (lf 1204363) (lf 1204363)) (node (lf 87046201075363972919820304) (lf 8412724198492798189612) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5033746499) (lf 1103458883646619656) (lf 5033746499) (lf 5033746499)) (node (lf 56631493189671) (lf 972858889278324756) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 112711552835717) (lf 7084252369413516525592) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879620745) (lf 98963563561012) (lf 11879620745) (lf 11879620745)) (node (lf 99740291179273090748661770) (lf 5682227753418909384712) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2007267) (lf 882787995705966614) (lf 2007267) (lf 2007267))) (node (node (lf 29139004465157) (lf 8043735262827291246616) (lf 29139004465157) (lf 29139004465157)) (node (lf 62126769446959) (lf 1117012567240949824) (lf 62126769446959) (lf 62126769446959)) (node (lf 6107586579) (lf 7969732104954111623176) (lf 6107586579) (lf 6107586579)) (node (lf 3178773) (lf 7969759141945038684196) (lf 3178773) (lf 3178773))) (node (node (lf 828746454143238280) (lf 8486457122796149047324) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076653869361651826838) (lf 1026932872743518284) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245066907) (lf 6272568601973985820684) (lf 122610245066907) (lf 122610245066907)) (node (lf 3285391) (lf 891809488611885104) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630814725) (lf 9060565064) (lf 4630814725) (lf 4630814725)) (node (lf 15235113123) (lf 819754095341912116) (lf 15235113123) (lf 15235113123)) (node (lf 55531042054213) (lf 1103472078054785036) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805726941351) (lf 999900282278887444) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1433745) (lf 774702705905336344) (lf 1433745) (lf 1433745)) (node (lf 11745452195) (lf 918834387058524214) (lf 11745452195) (lf 11745452195)) (node (lf 43985633099788) (lf 6493920521460625080328) (lf 43985633099788) (lf 43985633099788)) (node (lf 16577781943) (lf 84667764310042) (lf 16577781943) (lf 16577781943))) (node (node (lf 117110136316053) (lf 8486529178191163850776) (lf 117110136316053) (lf 117110136316053)) (node (lf 1466419) (lf 954875276826345544) (lf 1466419) (lf 1466419)) (node (lf 119311307530389) (lf 7305703361494888349704) (lf 119311307530389) (lf 119311307530389)) (node (lf 3326235) (lf 891802891542118436) (lf 3326235) (lf 3326235))) (node (node (lf 10671579283) (lf 1026906484464451612) (lf 10671579283) (lf 10671579283)) (node (lf 16711622837) (lf 1008922871877861460) (lf 16711622837) (lf 16711622837)) (node (lf 778319) (lf 972854491231813644) (lf 778319) (lf 778319)) (node (lf 918817895927611416) (lf 999906881764573252) (lf 918817895927611416) (lf 918817895927611416)))) (node (node (node (lf 581639) (lf 1026937272333533268) (lf 581639) (lf 581639)) (node (lf 12148121765) (lf 98963563282484) (lf 12148121765) (lf 12148121765)) (node (lf 1026937276495052932) (lf 134702523777060) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906480301) (lf 747680004065984534) (lf 15906480301) (lf 15906480301))) (node (node (lf 5435957261) (lf 8043600154838469885976) (lf 5435957261) (lf 5435957261)) (node (lf 97318390243469) (lf 1008906379203444790) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449747535) (lf 7305586267904576503816) (lf 7449747535) (lf 7449747535)) (node (lf 901182) (lf 101166075904032) (lf 901182) (lf 901182))) (node (node (lf 3691192343) (lf 6715425576528734748700) (lf 3691192343) (lf 3691192343)) (node (lf 3557179412) (lf 119854284357704) (lf 3557179412) (lf 3557179412)) (node (lf 48384015122454) (lf 7305793433487435923464) (lf 48384015122454) (lf 48384015122454)) (node (lf 3195179) (lf 1071957877524906022) (lf 3195179) (lf 3195179))) (node (node (lf 10537353364) (lf 8412535047308448284716) (lf 10537353364) (lf 10537353364)) (node (lf 1564735) (lf 1008926170815397978) (lf 1564735) (lf 1564735)) (node (lf 53332220182560) (lf 909828289194442764) (lf 53332220182560) (lf 53332220182560)) (node (lf 136349911056391) (lf 882809985938522174) (lf 136349911056391) (lf 136349911056391))))) (node (node (node (node (lf 548883) (lf 98963563118603) (lf 8781623065464292442182) (lf 548883)) (node (lf 14966841503) (lf 8043735273822407524396) (lf 14966841503) (lf 14966841503)) (node (lf 106115691389105) (lf 136354475098208) (lf 106115691389105) (lf 106115691389105)) (node (lf 1876069) (lf 7969669061156398088212) (lf 1876069) (lf 1876069))) (node (node (lf 1400971) (lf 136354878021734) (lf 1400971) (lf 1400971)) (node (lf 15503646887) (lf 1117012566435643444) (lf 15503646887) (lf 15503646887)) (node (lf 44535120453641) (lf 16443179088) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407076245678) (lf 7305703369191469744150) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 12013707411) (lf 1035911484024619032) (lf 12013707411) (lf 12013707411)) (node (lf 11879702695) (lf 8043735284817523802176) (lf 11879702695) (lf 11879702695)) (node (lf 62128917192777) (lf 891787497707929608) (lf 62128917192777) (lf 62128917192777)) (node (lf 3178765) (lf 891820483057057824) (lf 3178765) (lf 3178765))) (node (node (lf 48930482233353) (lf 864776897476165660) (lf 48930482233353) (lf 48930482233353)) (node (lf 101717107859607) (lf 8486457149184428113996) (lf 101717107859607) (lf 101717107859607)) (node (lf 136354006204568) (lf 6124985642184786214924) (lf 136354006204568) (lf 136354006204568)) (node (lf 3293511) (lf 891806190077001770) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597587) (lf 105562176880704) (lf 1597587) (lf 1597587)) (node (lf 2617548835) (lf 1117015864433705004) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 1103473177297993736) (lf 14161584323) (lf 14161584323)) (node (lf 16040911075) (lf 738671708118220820) (lf 16040911075) (lf 16040911075))) (node (node (lf 7527046280383705464964) (lf 8264843990133075312664) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1351817) (lf 864791191127326774) (lf 1351817) (lf 1351817)) (node (lf 120410416439491) (lf 828739306377019400) (lf 120410416439491) (lf 120410416439491)) (node (lf 2023635) (lf 891795194960723990) (lf 2023635) (lf 2023635))) (node (node (lf 83418980732527781374738436) (lf 954846691000483864) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11215908654132681342992) (lf 1008911877164236864) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698569923) (lf 7010510420318724866056) (lf 14698569923) (lf 14698569923)) (node (lf 3293461) (lf 8191147092427720228900) (lf 3293461) (lf 3293461))) (node (node (lf 972878684850651272) (lf 8265123215508996046876) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 101717107974297) (lf 1117019165116121164) (lf 101717107974297) (lf 101717107974297)) (node (lf 122060489244826) (lf 675616915288408076) (lf 122060489244826) (lf 122060489244826)) (node (lf 83571943604235) (lf 8781623053369664536624) (lf 83571943604235) (lf 83571943604235)))) (node (node (node (lf 13221568645) (lf 981896878013235276) (lf 13221568645) (lf 13221568645)) (node (lf 55528894275619) (lf 8043645206227906461748) (lf 55528894275619) (lf 55528894275619)) (node (lf 97926681079912863791333380) (lf 134699570298892) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892581) (lf 882786896194338836) (lf 1892581) (lf 1892581))) (node (node (lf 1695883) (lf 7084360455804573614104) (lf 1695883) (lf 1695883)) (node (lf 26941055131661) (lf 8412670160794827784246) (lf 26941055131661) (lf 26941055131661)) (node (lf 112713566560397) (lf 7453151213295266594824) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712130745) (lf 765696604417376282) (lf 16712130745) (lf 16712130745))) (node (node (lf 117110136283269) (lf 1035911484695953432) (lf 117110136283269) (lf 117110136283269)) (node (lf 12282405043) (lf 1035940071326974024) (lf 12282405043) (lf 12282405043)) (node (lf 1098997070630109332) (lf 855785093397463048) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3277089) (lf 999889283538616356) (lf 3277089) (lf 3277089))) (node (node (lf 1286173) (lf 85769424027676) (lf 1286173) (lf 1286173)) (node (lf 136902151184537) (lf 1026937270387376212) (lf 136902151184537) (lf 136902151184537)) (node (lf 1008928926708908190) (lf 7305658327697637818380) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 1035911486239457304) (lf 972886383511928902) (lf 1035911486239457304) (lf 1035911486239457304)))) (node (node (node (lf 1630343) (lf 136354072313863) (lf 1630343) (lf 1630343)) (node (lf 15369412773) (lf 8265060178308352278580) (lf 15369412773) (lf 15369412773)) (node (lf 4899528771) (lf 1103500666968145956) (lf 4899528771) (lf 4899528771)) (node (lf 7584211051) (lf 891795194289324054) (lf 7584211051) (lf 7584211051))) (node (node (lf 3288604689) (lf 819738702179123224) (lf 3288604689) (lf 3288604689)) (node (lf 1062946280693907620) (lf 1026920778115612726) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6375989319) (lf 8191029983444245594120) (lf 6375989319) (lf 6375989319)) (node (lf 17248821441) (lf 891803990382395424) (lf 17248821441) (lf 17248821441))) (node (node (lf 100615985504407) (lf 8043591149838238384156) (lf 100615985504407) (lf 100615985504407)) (node (lf 99517816152213) (lf 123152416637000) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510288981) (lf 8191237149027105013768) (lf 6510288981) (lf 6510288981)) (node (lf 3211569) (lf 882796791798988838) (lf 3211569) (lf 3211569))) (node (node (lf 1302559) (lf 864785691287486508) (lf 1302559) (lf 1302559)) (node (lf 4362592287) (lf 1026940569324912730) (lf 4362592287) (lf 4362592287)) (node (lf 140752589668568) (lf 7305766414088694906892) (lf 140752589668568) (lf 140752589668568)) (node (lf 819749693805658123) (lf 972881979022901310) (lf 819749693805658123) (lf 819749693805658123))))) (node (node (node (node (lf 1138821) (lf 1008906381149601846) (lf 1071967769371213898) (lf 1138821)) (node (lf 53328528777241) (lf 954857686519414828) (lf 53328528777241) (lf 53328528777241)) (node (lf 1153027620231119024) (lf 1117019166726733924) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6778552356) (lf 693635711844433940) (lf 6778552356) (lf 6778552356))) (node (node (lf 80999653353768227677749252) (lf 16643866635) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1368229) (lf 1008905280094470196) (lf 1368229) (lf 1368229)) (node (lf 48933166948361) (lf 1103490773510832196) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584202800) (lf 855785094336987158) (lf 7584202800) (lf 7584202800))) (node (node (lf 14161207443) (lf 7822338305145354944536) (lf 14161207443) (lf 14161207443)) (node (lf 12819226795) (lf 954868681233039424) (lf 12819226795) (lf 12819226795)) (node (lf 101553901350691461298487312) (lf 999873890375434248) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3293453) (lf 999907975236206624) (lf 3293453) (lf 3293453))) (node (node (lf 101715094462613) (lf 1026906483658915868) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015642742935) (lf 981896876067078220) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909905995) (lf 7010429357724455305228) (lf 52232909905995) (lf 52232909905995)) (node (lf 3244363) (lf 972878686393663536) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1409359877) (lf 116553870278663) (lf 1409359877) (lf 1409359877)) (node (lf 6644097059) (lf 1117019162968637484) (lf 6644097059) (lf 6644097059)) (node (lf 15235342531) (lf 1103489669972656136) (lf 15235342531) (lf 15235342531)) (node (lf 16040911015) (lf 828759098391920660) (lf 16040911015) (lf 16040911015))) (node (node (lf 385035) (lf 1116978479695626264) (lf 385035) (lf 385035)) (node (lf 1515657) (lf 1008906378532159542) (lf 1515657) (lf 1515657)) (node (lf 981896882577490058) (lf 630578719991365640) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1728691) (lf 8781559988681230073878) (lf 1728691) (lf 1728691))) (node (node (lf 99516339626131) (lf 8412697165899917639704) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702701) (lf 1026926275673751616) (lf 11879702701) (lf 11879702701)) (node (lf 46734814781461) (lf 7969741112153366380552) (lf 46734814781461) (lf 46734814781461)) (node (lf 3277079) (lf 972878685588357156) (lf 3277079) (lf 3277079))) (node (node (lf 10404368998033204142090) (lf 981870488190664732) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 136902151184567) (lf 8265123246295321624660) (lf 136902151184567) (lf 136902151184567)) (node (lf 1826911) (lf 7453178237092054122508) (lf 1826911) (lf 1826911)) (node (lf 126452897726475) (lf 104465953325118) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 11074183301) (lf 112157300195339) (lf 11074183301) (lf 11074183301)) (node (lf 10773348923200854310916) (lf 1116998272784269364) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125908377182403) (lf 1103490770289606676) (lf 125908377182403) (lf 125908377182403)) (node (lf 61030076801099) (lf 8191246162823429537812) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1433759) (lf 8264952076524132401176) (lf 1433759) (lf 1433759)) (node (lf 26391299309580) (lf 1117009268034928694) (lf 26391299309580) (lf 26391299309580)) (node (lf 112713499443340) (lf 5682272789415183171592) (lf 112713499443340) (lf 112713499443340)) (node (lf 141303956054201) (lf 972878684917268506) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 7822230218758660702340) (lf 136349643309080) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1499315) (lf 1008922871206674504) (lf 1499315) (lf 1499315)) (node (lf 6376071239) (lf 101164197216264) (lf 6376071239) (lf 6376071239)) (node (lf 3309861) (lf 792724799251415078) (lf 3309861) (lf 3309861))) (node (node (lf 18143888187405) (lf 810742495758942252) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819259547) (lf 1035944470044786772) (lf 12819259547) (lf 12819259547)) (node (lf 122610177917086) (lf 7969759128750899150860) (lf 122610177917086) (lf 122610177917086)) (node (lf 810733703893778460) (lf 972888582535184458) (lf 810733703893778460) (lf 810733703893778460)))) (node (node (node (lf 9740205138888510980100) (lf 123154362925152) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 125905692565637) (lf 8043735278220454035508) (lf 125905692565637) (lf 125905692565637)) (node (lf 6912811079) (lf 134702523793446) (lf 6912811079) (lf 6912811079)) (node (lf 7584211023) (lf 1071939182068498454) (lf 7584211023) (lf 7584211023))) (node (node (lf 11879456909) (lf 7822284261949826400280) (lf 11879456909) (lf 11879456909)) (node (lf 1433647) (lf 136351656525878) (lf 1433647) (lf 1433647)) (node (lf 14966972619) (lf 6125012661583527231496) (lf 14966972619) (lf 14966972619)) (node (lf 3195139) (lf 891809487940616224) (lf 3195139) (lf 3195139))) (node (node (lf 819742003801809030) (lf 1116991674103791644) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 9002839869819446395028) (lf 125351439925320) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510288921) (lf 8781541966586139164680) (lf 6510288921) (lf 6510288921)) (node (lf 3244351) (lf 7969885243834116915238) (lf 3244351) (lf 3244351))) (node (node (lf 6375612447) (lf 1116998272247398444) (lf 6375612447) (lf 6375612447)) (node (lf 12953575607) (lf 1117019166055645274) (lf 12953575607) (lf 12953575607)) (node (lf 6913040483) (lf 891789697402585100) (lf 6913040483) (lf 6913040483)) (node (lf 1008900883591462956) (lf 8191246189211708604484) (lf 1008900883591462956) (lf 1008900883591462956)))))) (node (node (node (node (node (lf 286725) (lf 136350985707564) (lf 7969903275824812474438) (lf 286725)) (node (lf 6375596055) (lf 1035922479140896812) (lf 6375596055) (lf 6375596055)) (node (lf 12819292319) (lf 1026943867457142880) (lf 12819292319) (lf 12819292319)) (node (lf 7181459491) (lf 972854491232206860) (lf 7181459491) (lf 7181459491))) (node (node (lf 684626317392527492) (lf 1035953267949748324) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 10846928735012479320070) (lf 954862084565925940) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 126457193447558) (lf 134702523875376) (lf 126457193447558) (lf 126457193447558)) (node (lf 7449960495) (lf 8191093041535610290198) (lf 7449960495) (lf 7449960495))) (node (node (lf 1812111379) (lf 864774698452910104) (lf 1812111379) (lf 1812111379)) (node (lf 3154468903) (lf 1026926274868215872) (lf 3154468903) (lf 3154468903)) (node (lf 1071978770998051014) (lf 693629114774667272) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 3350935) (lf 108863999754272) (lf 3350935) (lf 3350935))) (node (node (lf 48929945346069) (lf 819740901605031964) (lf 48929945346069) (lf 48929945346069)) (node (lf 34638307581975) (lf 136354877718600) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287234073) (lf 1071931485487497224) (lf 53332287234073) (lf 53332287234073)) (node (lf 3227973) (lf 7305703380186586021930) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1204359) (lf 105562176553024) (lf 1204359) (lf 1204359)) (node (lf 87045020344130017658339344) (lf 981879283881033772) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 4765294659) (lf 136354877751398) (lf 4765294659) (lf 4765294659)) (node (lf 9003074083391570215076) (lf 882786895388737556) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 112710479126669) (lf 16644137072) (lf 112710479126669) (lf 112710479126669)) (node (lf 1515687) (lf 1035926877456089140) (lf 1515687) (lf 1515687)) (node (lf 58829979623499) (lf 134704670638160) (lf 58829979623499) (lf 58829979623499)) (node (lf 679987) (lf 999900282413105174) (lf 679987) (lf 679987))) (node (node (lf 29139004497941) (lf 918817893981454360) (lf 29139004497941) (lf 29139004497941)) (node (lf 1450033) (lf 8486484164185122619456) (lf 1450033) (lf 1450033)) (node (lf 745555) (lf 7231862342004387381256) (lf 745555) (lf 745555)) (node (lf 3260687) (lf 828753601907441700) (lf 3260687) (lf 3260687))) (node (node (lf 119307280490633) (lf 1117004868243521564) (lf 119307280490633) (lf 119307280490633)) (node (lf 9076653869361651925158) (lf 1008918474234003532) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51683154018330) (lf 7969660049559096819724) (lf 51683154018330) (lf 51683154018330)) (node (lf 3260753) (lf 7305793455477668479024) (lf 3260753) (lf 3260753)))) (node (node (node (lf 4630618117) (lf 123154631229512) (lf 4630618117) (lf 4630618117)) (node (lf 12013854883) (lf 7822239241346715402292) (lf 12013854883) (lf 12013854883)) (node (lf 55530505150531) (lf 1103503963624030216) (lf 55530505150531) (lf 55530505150531)) (node (lf 131407143526567) (lf 891813891221798932) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1187979) (lf 8043555118842196099096) (lf 1187979) (lf 1187979)) (node (lf 10994736874783047434250) (lf 136351656247350) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 42336231399437) (lf 666607513789169672) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007221) (lf 747682203089240090) (lf 2007221) (lf 2007221))) (node (node (lf 117108525703317) (lf 8486511163792654336024) (lf 117108525703317) (lf 117108525703317)) (node (lf 106114751766673) (lf 105560633327680) (lf 106114751766673) (lf 106114751766673)) (node (lf 46734747664404) (lf 765686708812726280) (lf 46734747664404) (lf 46734747664404)) (node (lf 3244315) (lf 882795692287361060) (lf 3244315) (lf 3244315))) (node (node (lf 10537361555) (lf 1117015863359963164) (lf 10537361555) (lf 10537361555)) (node (lf 106115288703129) (lf 1117012568583127124) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510338079) (lf 891789696731185164) (lf 6510338079) (lf 6510338079)) (node (lf 774702701744422923) (lf 909834889216999492) (lf 774702701744422923) (lf 774702701744422923)))) (node (node (node (lf 73735) (lf 1008922871206674439) (lf 73735) (lf 73735)) (node (lf 99517413499043) (lf 1026919677798449204) (lf 99517413499043) (lf 99517413499043)) (node (lf 1026937276964839618) (lf 16442327072) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 58830449360938) (lf 6125012669280108625942) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 1140957193) (lf 1116991673835356184) (lf 1140957193) (lf 1140957193)) (node (lf 130304007577771) (lf 981884781841825846) (lf 130304007577771) (lf 130304007577771)) (node (lf 5436465227) (lf 828744803935240200) (lf 5436465227) (lf 5436465227)) (node (lf 17181868268) (lf 7453376403172240179226) (lf 17181868268) (lf 17181868268))) (node (node (lf 1677910035) (lf 774704904928591900) (lf 1677910035) (lf 1677910035)) (node (lf 1482805) (lf 136353669611592) (lf 1482805) (lf 1482805)) (node (lf 6375923735) (lf 7305766411889671651336) (lf 6375923735) (lf 6375923735)) (node (lf 3309863) (lf 101166210482214) (lf 3309863) (lf 3309863))) (node (node (lf 17594132365324) (lf 819749695013699628) (lf 17594132365324) (lf 17594132365324)) (node (lf 12752076954) (lf 8412724223781565628506) (lf 12752076954) (lf 12752076954)) (node (lf 53332622901328) (lf 7969786150348663422988) (lf 53332622901328) (lf 53332622901328)) (node (lf 954848891969896476) (lf 1071975470918910040) (lf 954848891969896476) (lf 954848891969896476))))) (node (node (node (node (lf 286731) (lf 954862086109429812) (lf 999907975236288582) (lf 286731)) (node (lf 14966579355) (lf 8043699245025388494892) (lf 14966579355) (lf 14966579355)) (node (lf 4362584112) (lf 1035951067114553440) (lf 4362584112) (lf 4362584112)) (node (lf 15504007363) (lf 828744804740546580) (lf 15504007363) (lf 15504007363))) (node (node (lf 614411) (lf 136354743804004) (lf 614411) (lf 614411)) (node (lf 12282290339) (lf 8486484157588052852788) (lf 12282290339) (lf 12282290339)) (node (lf 48933166964805) (lf 1103512762401538096) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040902830) (lf 828755799991205910) (lf 16040902830) (lf 16040902830))) (node (node (lf 5570224147) (lf 954846689523990552) (lf 5570224147) (lf 5570224147)) (node (lf 7449468967) (lf 8412634137495366893632) (lf 7449468967) (lf 7449468967)) (node (lf 53331750395977) (lf 101164196823048) (lf 53331750395977) (lf 53331750395977)) (node (lf 3260681) (lf 122058139484192) (lf 3260681) (lf 3260681))) (node (node (lf 18143619751945) (lf 8043645193033766928412) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015777091751) (lf 8043735291414593568844) (lf 105015777091751) (lf 105015777091751)) (node (lf 136904298930329) (lf 5682263784414951669772) (lf 136904298930329) (lf 136904298930329)) (node (lf 3211591) (lf 101166478917674) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1335435) (lf 1008911876090232843) (lf 1335435) (lf 1335435)) (node (lf 87046201075363972919787536) (lf 8486511174787770613804) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 3615931174303144902723) (lf 1103464381204840456) (lf 3615931174303144902723) (lf 3615931174303144902723)) (node (lf 61029808136231) (lf 1071938082556870676) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112711552966797) (lf 702645109585575960) (lf 112711552966797) (lf 112711552966797)) (node (lf 1450149) (lf 136351522308148) (lf 1450149) (lf 1450149)) (node (lf 99740291233317385788735498) (lf 630578716770140168) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007251) (lf 7969876227838769135638) (lf 2007251) (lf 2007251))) (node (node (lf 46731190509573) (lf 8265096191712208519192) (lf 46731190509573) (lf 46731190509573)) (node (lf 62126769446957) (lf 8412724209487914467392) (lf 62126769446957) (lf 62126769446957)) (node (lf 14698586323) (lf 8191093033839028895752) (lf 14698586323) (lf 14698586323)) (node (lf 3195157) (lf 828759099465662500) (lf 3195157) (lf 3195157))) (node (node (lf 972861642219094152) (lf 954848890023739420) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 9076653868811560468630) (lf 1117018065604477004) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245001371) (lf 828744804203675660) (lf 122610245001371) (lf 122610245001371)) (node (lf 3252619) (lf 7969885249331675054128) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9463472261) (lf 7114129419) (lf 9463472261) (lf 9463472261)) (node (lf 8338730055520019054755) (lf 819754095744565300) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042086981) (lf 1103473177566429196) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805189808295) (lf 1071957876316946452) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1695889) (lf 774702706307989528) (lf 1695889) (lf 1695889)) (node (lf 783720904639398026) (lf 1117004869988352054) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 42336164282380) (lf 828743704423596040) (lf 42336164282380) (lf 42336164282380)) (node (lf 136356019617974) (lf 972862187813208090) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 99516339626117) (lf 1026904285038542872) (lf 99516339626117) (lf 99516339626117)) (node (lf 3691421747) (lf 981896874993221704) (lf 3691421747) (lf 3691421747)) (node (lf 117112149942421) (lf 7453277314084833198088) (lf 117112149942421) (lf 117112149942421)) (node (lf 3178785) (lf 7969885242734605287460) (lf 3178785) (lf 3178785))) (node (node (lf 14698143899) (lf 1117018062383251484) (lf 14698143899) (lf 14698143899)) (node (lf 136901614280857) (lf 1008922872280514644) (lf 136901614280857) (lf 136901614280857)) (node (lf 123710025195727) (lf 828752500785184780) (lf 123710025195727) (lf 123710025195727)) (node (lf 954846692946640920) (lf 1071964475802632260) (lf 954846692946640920) (lf 954846692946640920)))) (node (node (node (lf 1122439) (lf 116557293158484) (lf 1122439) (lf 1122439)) (node (lf 11611185285) (lf 136351522029620) (lf 11611185285) (lf 11611185285)) (node (lf 8412670172895966150788) (lf 1103489671851704356) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130307430383788) (lf 792716001010778134) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 2214731785) (lf 8264961083723387158552) (lf 2214731785) (lf 2214731785)) (node (lf 130304007577741) (lf 1008906379606097974) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302214727) (lf 7453160220494521352200) (lf 5302214727) (lf 5302214727)) (node (lf 770110) (lf 891802890870751264) (lf 770110) (lf 770110))) (node (node (lf 3691241495) (lf 7084360458003596869660) (lf 3691241495) (lf 3691241495)) (node (lf 29140413874196) (lf 136354072313928) (lf 29140413874196) (lf 29140413874196)) (node (lf 51682952658966) (lf 7453367386077380771848) (lf 51682952658966) (lf 51682952658966)) (node (lf 3244331) (lf 7305766428382346068006) (lf 3244331) (lf 3244331))) (node (node (lf 10537353356) (lf 819749697295401004) (lf 10537353356) (lf 10537353356)) (node (lf 35738356211743) (lf 1117015867520712794) (lf 35738356211743) (lf 35738356211743)) (node (lf 141302345490649) (lf 101164465651724) (lf 141302345490649) (lf 141302345490649)) (node (lf 136349911932956) (lf 7453376422963449479230) (lf 136349911932956) (lf 136349911932956))))) (node (node (node (node (lf 548899) (lf 136351522545716) (lf 8781650087062056714310) (lf 548899)) (node (lf 35736342749213) (lf 8412670155297269645356) (lf 35736342749213) (lf 35736342749213)) (node (lf 141300197744825) (lf 136354475147360) (lf 141300197744825) (lf 141300197744825)) (node (lf 6778798148) (lf 6051225691885624573972) (lf 6778798148) (lf 6778798148))) (node (node (lf 1663115) (lf 7517061131) (lf 1663115) (lf 1663115)) (node (lf 127005875298467) (lf 8412724202890844700724) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933166964745) (lf 134704671424600) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407076245678) (lf 792716003158392854) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14161191059) (lf 83569997840408) (lf 14161191059) (lf 14161191059)) (node (lf 12819243183) (lf 8265096213702441074752) (lf 12819243183) (lf 12819243183)) (node (lf 62127843385361) (lf 909801896485847048) (lf 62127843385361) (lf 62127843385361)) (node (lf 3195149) (lf 107757508788256) (lf 3195149) (lf 3195149))) (node (node (lf 396334361072549908) (lf 1116998271173656604) (lf 396334361072549908) (lf 396334361072549908)) (node (lf 105015642841255) (lf 954875278705459276) (lf 105015642841255) (lf 105015642841255)) (node (lf 136354476007576) (lf 6272559594774731063308) (lf 136354476007576) (lf 136354476007576)) (node (lf 3342663) (lf 882806693846089776) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597603) (lf 105560632983563) (lf 1597603) (lf 1597603)) (node (lf 2885984291) (lf 1117018063456993324) (lf 2885984291) (lf 2885984291)) (node (lf 15235326147) (lf 1103478674856214536) (lf 15235326147) (lf 15235326147)) (node (lf 15504007367) (lf 828753600833699860) (lf 15504007367) (lf 15504007367))) (node (node (lf 7527046286980976582794) (lf 8412417942723020161048) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12416589961) (lf 918834384642572342) (lf 12416589961) (lf 12416589961)) (node (lf 8043708269824413548682) (lf 7231754255613330292744) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023603) (lf 7969885235038023893014) (lf 2023603) (lf 2023603))) (node (node (lf 83418980840614172431630340) (lf 954846691403137048) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11216124826914795126800) (lf 1117015865775882304) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14698569875) (lf 7231871349203642138632) (lf 14698569875) (lf 14698569875)) (node (lf 3326229) (lf 882806693040783396) (lf 3326229) (lf 3326229))) (node (node (lf 1269787) (lf 8412697168098940895260) (lf 1269787) (lf 1269787)) (node (lf 136901614297269) (lf 112157703094348) (lf 136901614297269) (lf 136901614297269)) (node (lf 122060489179290) (lf 6051225687487578062860) (lf 122060489179290) (lf 122060489179290)) (node (lf 105562176487435) (lf 8781650074967428808752) (lf 105562176487435) (lf 105562176487435)))) (node (node (node (lf 10000375941) (lf 981896874993221643) (lf 10000375941) (lf 10000375941)) (node (lf 55528894341157) (lf 8486367063997741006900) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681115943860034904068) (lf 1103472078591655956) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 2040039) (lf 7453376399873705295892) (lf 2040039) (lf 2040039))) (node (node (lf 1302663) (lf 810731500642664472) (lf 1302663) (lf 1302663)) (node (lf 24741897609229) (lf 8486457137089800208438) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886871693) (lf 666607517010395144) (lf 130305886871693) (lf 130305886871693)) (node (lf 136905775325369) (lf 7305703371390492999706) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 6641530511650192507012) (lf 1117019161626460184) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1482931) (lf 112157300195400) (lf 1482931) (lf 1482931)) (node (lf 1098995421161226388) (lf 882806691161735176) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3326241) (lf 828755801064947750) (lf 3326241) (lf 3326241))) (node (node (lf 18143888236565) (lf 136349911695388) (lf 18143888236565) (lf 18143888236565)) (node (lf 16711622809) (lf 1026937270790029396) (lf 16711622809) (lf 16711622809)) (node (lf 123160269373598) (lf 828755799320117260) (lf 123160269373598) (lf 123160269373598)) (node (lf 83571944325144) (lf 999907981276201030) (lf 83571944325144) (lf 83571944325144)))) (node (node (node (lf 1122313) (lf 1026943869403299936) (lf 1122313) (lf 1122313)) (node (lf 15369281669) (lf 8412634130898297126964) (lf 15369281669) (lf 15369281669)) (node (lf 56629748359235) (lf 1103503965503078436) (lf 56629748359235) (lf 56629748359235)) (node (lf 62129856929839) (lf 909809593067241494) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 5436088337) (lf 819738702581776408) (lf 5436088337) (lf 5436088337)) (node (lf 1062946280693907596) (lf 1117018064128081974) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449731143) (lf 8781325793804024987656) (lf 7449731143) (lf 7449731143)) (node (lf 141303889002688) (lf 91264834125856) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 6715326495144419672198) (lf 8412526031313100505116) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101716973625493) (lf 123152819290184) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973385289) (lf 891787498379329544) (lf 5973385289) (lf 5973385289)) (node (lf 3244337) (lf 7969876236634862157862) (lf 3244337) (lf 3244337))) (node (node (lf 2214846491) (lf 8043645201829859950636) (lf 2214846491) (lf 2214846491)) (node (lf 4228309039) (lf 1117018066544001114) (lf 4228309039) (lf 4228309039)) (node (lf 17181712606) (lf 7453340366678639755276) (lf 17181712606) (lf 17181712606)) (node (lf 94562832187399) (lf 999903577189777470) (lf 94562832187399) (lf 94562832187399))))) (node (node (node (node (lf 1204357) (lf 1008906378532012043) (lf 999917870841004112) (lf 1204357)) (node (lf 53330676293661) (lf 1117009267363840044) (lf 53330676293661) (lf 53330676293661)) (node (lf 140750441922744) (lf 125351842627684) (lf 140750441922744) (lf 140750441922744)) (node (lf 15369789637) (lf 7969687075554907602964) (lf 15369789637) (lf 15369789637))) (node (node (lf 81000833945388945089052676) (lf 16644137066) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416589991) (lf 1117015864970575924) (lf 12416589991) (lf 12416589991)) (node (lf 48933703852041) (lf 134703328395332) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129789599792) (lf 882806692101259286) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 12013756563) (lf 8043699234030272217112) (lf 12013756563) (lf 12013756563)) (node (lf 16040452267) (lf 954868681635692608) (lf 16040452267) (lf 16040452267)) (node (lf 101553901350691461298454544) (lf 6125057697579801018376) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3326221) (lf 1071965570347876384) (lf 3326221) (lf 3326221))) (node (node (lf 119307280507029) (lf 85769021095964) (lf 119307280507029) (lf 119307280507029)) (node (lf 135802505322663) (lf 981896876469731404) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232909840411) (lf 7231790286609372577804) (lf 52232909840411) (lf 52232909840411)) (node (lf 3342667) (lf 999900284157935664) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2483101701) (lf 116557292929096) (lf 2483101701) (lf 2483101701)) (node (lf 11476967587) (lf 94565517049900) (lf 11476967587) (lf 11476967587)) (node (lf 14161633475) (lf 1103490769484300296) (lf 14161633475) (lf 14161633475)) (node (lf 16577781959) (lf 7305703368091958116372) (lf 16577781959) (lf 16577781959))) (node (node (lf 385031) (lf 6641602569237720039448) (lf 385031) (lf 385031)) (node (lf 828759099600830600) (lf 1026920777310076982) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 981897982089117834) (lf 7969624018563054534664) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1108019663920054450) (lf 972859988790345750) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 117108525670547) (lf 981868288764755992) (lf 117108525670547) (lf 117108525670547)) (node (lf 106114751783085) (lf 1117018064799170624) (lf 106114751783085) (lf 106114751783085)) (node (lf 48933972254741) (lf 8191102041038283653128) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293463) (lf 999900283352629284) (lf 3293463) (lf 3293463))) (node (node (lf 10404368998033136959498) (lf 1117012564825030684) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12416639129) (lf 8412697198885266473044) (lf 12416639129) (lf 12416639129)) (node (lf 6510338139) (lf 693631313797922828) (lf 6510338139) (lf 6510338139)) (node (lf 9060614155) (lf 972881985465417790) (lf 9060614155) (lf 9060614155)))) (node (node (node (lf 13221666949) (lf 112159246647372) (lf 13221666949) (lf 13221666949)) (node (lf 10773348927598900822020) (lf 918833285130944564) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 125908377247941) (lf 1103472078725873686) (lf 125908377247941) (lf 125908377247941)) (node (lf 61030076604459) (lf 909808493958610964) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695903) (lf 8412526029114077249560) (lf 1695903) (lf 1695903)) (node (lf 24741830492172) (lf 8265123229802647207990) (lf 24741830492172) (lf 24741830492172)) (node (lf 129756131049612) (lf 675614713043927048) (lf 129756131049612) (lf 129756131049612)) (node (lf 16711884985) (lf 999900282681540634) (lf 16711884985) (lf 16711884985))) (node (node (lf 7822230220957683957892) (lf 6641602571436743295004) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12282388643) (lf 1026937269984591944) (lf 12282388643) (lf 12282388643)) (node (lf 6376071191) (lf 972878683709308936) (lf 6376071191) (lf 6376071191)) (node (lf 3162407) (lf 855785095410728998) (lf 3162407) (lf 3162407))) (node (node (lf 144131132739452940) (lf 7822230229749414133804) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 12819194011) (lf 1117019165652992084) (lf 12819194011) (lf 12819194011)) (node (lf 1843297) (lf 8191120057635816423436) (lf 1843297) (lf 1843297)) (node (lf 810733704162213916) (lf 118759604551760) (lf 810733704162213916) (lf 810733704162213916)))) (node (node (node (lf 9740205143287027277830) (lf 123152819290123) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 125906229436549) (lf 8265096207105371308084) (lf 125906229436549) (lf 125906229436549)) (node (lf 6912860231) (lf 1103489671985922086) (lf 6912860231) (lf 6912860231)) (node (lf 7584210991) (lf 828752501456273430) (lf 7584210991) (lf 7584210991))) (node (node (lf 11879456905) (lf 8043645190834743672856) (lf 11879456905) (lf 11879456905)) (node (lf 3288719403) (lf 136351656575030) (lf 3288719403) (lf 3288719403)) (node (lf 16040714443) (lf 828747002958528520) (lf 16040714443) (lf 16040714443)) (node (lf 3227907) (lf 96762392346656) (lf 3227907) (lf 3227907))) (node (node (lf 819742003734659206) (lf 819740898920677404) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1098977826827436180) (lf 125351842578504) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 5973286937) (lf 909801896888844296) (lf 5973286937) (lf 5973286937)) (node (lf 3309887) (lf 909818389563260966) (lf 3309887) (lf 3309887))) (node (node (lf 2080595991) (lf 918828887084433452) (lf 2080595991) (lf 2080595991)) (node (lf 12953575599) (lf 119854284488794) (lf 12953575599) (lf 12953575599)) (node (lf 7181475939) (lf 7969885229540465754124) (lf 7181475939) (lf 7181475939)) (node (lf 1008900880973791243) (lf 7969903274725300846660) (lf 1008900880973791243) (lf 1008900880973791243)))))))
set_option maxRecDepth 524288 in
private def p38278 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b142a945578d8a155a1bdc6c706f50e06363838086f31b1c1bc46e18d821b82819c0932065074e04981d2890f01d4243448980ea122282dc6c720b5463621c9056a05b01cc816518b8cd21b9a0cec19d230946263058442a243448403c51878116041c0eb81b8a30b04440bdc07102f5460e2e286ea968703c45a1417d80e205f28c0c66d05e91dd618180f5081a0cd23b6c7750ed944561008721222a089a88dc66d09b51c86100806b070e446a062c0c509d6178c39087b10e9e1e84117832f0a39122e03a848aa2ff0b6412d477f8dbe165a3bec0cf0bb51d9e3d5877e8e971d2c3b347638ec61ebc3be479f8f021e7a3a1c7b10e8545f604480eb05b2011404e470180321c043b3517b820a060c0b85179806a007c2365177863e1a5a2d0c5a10d510a260358288810f01bc04340c581f213ac06247278e4e03128bac06b070e43aa8b9c527207945c629186a8a2df43f4050516d8682038a8b5c2b9083d1cce3d68732a2d31a6428d5167881a089a8b2c78d0e111c1e033808f0e0e45228b1c3bf074d45863018662895f10b4257515f8cea4322875d0eb018942fe18390bea2bb1e3c3cdc7b30f35456e04a831301c512ee04b84baa2b3019c06287210f621c2403e8007227112fe04b84bea2af16f43775155893614628a9c5050d25262e206898aa1a70e1c86951518cba1aa28a7c03b01414536386876ea293139c033842d2291452e0339149892a12028a3c7a10a35451627f8692a2870c943495141863e1a4a395c72b018944fe06287210f621c2403e44af8cbe12ba824c5e3209144f638687a4a2771c840625139a1820a2289bc0df01ba1a4a899c067226544d6077807f80ce01fa899c03f00f144c60c480ef0602434a897c6290d2d44b603390e2a257103419d50f18bc6147a869c06721e21eac3b382870026001c86950f180ce1c4439f90f0a1d743ac14550d5818a435411750d98032031486c86fc8ee31eac3b851298222449e038821302f1448e100808b22451e1e3d78786a24b08fc17b47978f021e5a891c3fb03721dfc3a5c7ab0e9543f687e80c48e471c8c06250db818a436c0dc5049818a147c8248720a2434424113511f80ce039c04e807b223b1c3438c511b821605c288cc527222f16fc2d242c3811a0b0a88ac73b0ea5444e3d487810e3d441e04880fd05da441a381c7030f511c063d587008e531ca406251118b861bba397c72f0f661c2a873c0fb21cd42d606580d12169443e0388211072205da3b5c7b10ed544363d78762a2131d4c386c7af0e192d0e035910896832d0433c8b42a2170acc17a5109807a01e238bc7b30e2d42ee85d8336a20f016405850f7811a01ac11c90f7058a1d84882c7b30ed943ae8758762a20701ac87b510183ee076487fc0c5013e43f639087b10e2943ee07582d9066d439e048804f016127264b2897904ae27223afc04f00a207c2383c7970e070314383872a8df71d7c3b386fb0e061c243ca90e68e4b1c9406250e7a1ce01f23c8c7af0f2143e63b387ab0f2943de11c8288a1eb038c0168178a1e7042c87450f180f200140b850ef813a0cd4876c7170eeb1ecc3ba50e9a1d2031239dc7af0e752d0e5a38681168543ae3d78724a1d31c9c82f81708ef71c0c3bd50e78012120239cc7b10e714396034803f01de0624871c0792173031485c87088e931eb43a450cfa19e1d7a870c1ff02e1437e3d8875e8e8b1ecc3a250dd89fa17723c6c7b10f19436e3a290d98f661c8a86bc74f0451435685c874e8e7b1cf43d68764a1a705c403c90d18e72433e3d88708a19b1d44865c7b30e5d43261f686eca0ab025c82a50c78e061d9a862c5ff0cc1430e07b8226a1831d9c06287030e5142fe11c8286a17b0cd485dc0c50ee642e63d88720a16f0abc21150b580ae02c2859c27520cd42c628085dc8493091c12486bea15f14542f350ad8692108a1b4c12304a20da2855c21d0bd142a605384e2a1431b1c85050a7864e103a852c5230a85428e23e8568a1430d541bd509f81c2176a84ec6cb0d821bcc1de86e0a13708942f45099848600e284bc145212b1b041ab83cf06f5424e0a381eca123149c2d2508f843e1042846c6c506ae05341bd508b8cf211f480850898af611f480a508782da0e2a842c6f30d820f4c370508387ca0f9c1b182cea1031afc83fc033006a184a83ec0a703dd41ee2be907982da15aa110c3330442104a83bc31b059d41d6334845f09b541ce1f88388a0e315dc837c5230a8141b600f803508d10906120823f07d141ae1f283e9012a08fc18e82ce86eb0dd408a8156a08710e48215069812e13ec21c84bea0cf1b1c1e28378a0cb04440ab50638196033c2ea50618a02084c2ea448380ea120a82fc7ad0e791216242905d8c6e18fc35f505b86ae0de282cc0d501b600e2121c24104861afa82bc07509f6120a82ac4fd097d414e28280e2a0a3045c29c504f89ce1472826c11102b1412e3c690498f621e82823c13904ce00e2822c3190d29410e04b84fb096d410637a86e68baf01d421884848ba7175c06f85d2a07f09fc1358038a07b129c2d1503b894e199281cc66d0dcd40de02f81f2a06b129c2d44121822e04840f650338242074a818c5310a6600e2817c32f0d4140b6122831b053140ae2df90298a4e168a59bcb370af62c32813c32f05b5409628885151751) (ReplayFast.packedGroup 6 0x48c0f85307812e024c97e53058a4615e42a1530382620db2980c12306d94bfe2538666a5fb14bc2dc52fb8c6a1afa97cc5ff0c3140f629285c120794bde1568422a5eb1b1c37352f381224bc604981ee9b7f07740eb8dbea5df14942a14dcd83b63732976d0d102e14bae02d80b4849b092c12686bea5d31afc12683e8a5cf023417f8728a5cb01ac11a86f8a5c7023c2788798a5c308d412d52df82920e0296ec05725b703f417280b4a5b3134c37352d79f96126c7ef52d58a061222969c053010d4b46226861ca59f14942d252cd8bfe186a965c4c50986367a964c32f081d4b1e3cf8018a58b00ec262809ea587167c2554eaf893e126c75752c180ba057295fc1ff021606e2954c04525514af68cc8718a577447404e51b5809646d295cc095063a038a95bc0f100f14ad6082810b1b1d4ace37e870aa29b453416152b185aa4abe11c82c2a55b183c955c6cd0d7d1db617f83350eda0b0a954c4c505b202848768336a54f1a6419d52a5841604640bf527389f649ca951c6cb076e1b82950c09b09a14a7e331929d87da4a6e16083e2a5330f748f3529785de4a5607e80b4a5270ff41ae83e2a5231414822528f8a4615d42a1528d8bfa1862945c58f0be94a261a18422a50f0f341bd5285828a0dea941c26d06f14a060a683c706f5058637986e682b7058400f815aa4ff19d4376527d863a102293dc5cf0971224e29785529123023c0468891249a224a93cc5050d2949de379927587aa1b82939c439091549c62269070a4df0224046847184ae0b7a233c467004611c2936c32f24d71454350526989aa11c2933c05b09aa10cc23452658b8217a2931c52f0aa9498622284cea4bf1a9430b525d86ae0fa292dc52f0aad48e6044808d247149661ab837ea4af02bc0f95255839607c2929c45f0aad49461a783f10715493e22f8626a49b19d4332524b888a154a924c1cb0b69491e1a6836c8b4f17042d35245844a17b2921c1510aad4906306860b007148fe29785b2a47b054c1bf523b828e155291cc32f05b948de1e88422a46b1b0c37352338d8a1b9a918c23f059d48ae0478089245548be047808d244948b61a1841ca457144c266522981160224913c21f03c548962ff8666a44701ac3ca8791218e4886392800f0511487e04784f30f31487683e80e3012207ba90dc05b01654596240916500f948660ee809ca42f0c0c20683faa42b0c0c20687290ece0fea909c041092212048b2807aa423013c059520f8cda1382819c5ad2065483606780cd0d25475e04e91d70451482e102838702e14826183823916861c243b582c6a32703c4183823923251c063808288a40f08440bc5205807e01f2325c59b0ba91916322864b0d7d480e2cd85dca1b7184c35f443d887a10ec35f50cf811a0c2486d473da19e0a22390c3870e421cf41435201870e041485f873d02e147fe088819b02f147f615d8d5aa3f716fc11451f9846a44cc8678286a3ef0d541bc51f589d61e628f9c0710422038a8f8c03b0936132403d91efa23a027a8f6c5fd0c3547ae073803b00f147a61858724a3cf10248f2c35d07d1478e20080e2a3c3085482951df8bca14628eec11102fd476e01a8482a3b308a404f91d78e2e1d428ead19108d9474e28291b0a3a314042455053864a414a8e7c501091147363988718a39701fc89e8518a393442411451c7886247162808482a387132404f51c18bca08a28dfc2f10dcd46f62188482a37700dc23551b98dbe165286bc79921ad451e3cc9146a36f00cc14051b58a7e04d28d9c1d502bd46c61928694a35f0b4405a519385aa00ec8c951ad881610228d5c21102f946a61218280a34f1c3403e51a5884e12028d1c211234304440bb519f8f4214628cec62508d9466e386807ea3331c3403c51978c4a4656218846ca3270b148a68078a32310dc21a86bea31f0b44058517b84061e628b7c325081145561a7836aa1df03ac02282d921dd132e28884caa29f04440bc43ada21a0a1a1d2c3a50d6e0eb28a5c2d1098202d289dc28b21f343e424040c581f20312877c08921dd44e6044916ea26301ac89c50eb80d643aa880c0e92201121603a84848e0f13bc38346fb80da1bea872c1f921c9411e0a49046a25703cc8aa50f189d643c288fc303225512be04784aea1ef022488f47b383f245ea3d8c1f922611ebe274914a8f5b02248a747ab860e43da03ec06700f901e6033807880f7019c03d41b9811606e2143c06b050d028604480a0858b023416241bb811606ea0dfc08b037d12060368480813b022404e44ad811e12b20dec08b03790a2e035828a82e301a40b844ab811e12aa04fc089013d028e04480a28f53144c26542c7811a0b1a37fc7af0dfd1cc63d787308f331ec489d46f98f621be23c5c7b10f311e063c087a88f0b1e043c5475d8f561d723aac7ad0ea91bf63d986fc8eb71ecc3c247058f661d6a00cc70500311bfe37f80188dfb1bf400c46f98df20062890c0ef00ce448285fc06b217d4386085806921c1461e0fb9186a0ef025483b437580ba0dd225bc097096d02e604880b8816b024405a437d8d8e0df21bfc6c706fd12e604b84b8897b025c25e429980e60a62167c095059d1556362855482ef01c40bb417f80e205fa059c091016502c604880b0816f024405b417980e205e2313c6c30c4d156636285588aa7)) (q (ReplayFast.packedGroup 6 0x38ec7204c5b8476124462d8497092a01c47318e491caa398436f85ef1c561f743ec93df8b164f7266dd2630bb9332e32a846c847701bc66d806f00e6332c0388cc3199e036c6638cd719a213a407b847d0aca08ec9f093df0112023c0458ca919aa33142d79370a7c301bc0398ccb06020ae4666423b80de01cc11d8ccaa7bf07e4898423b847a08ec35453dda77e1b9a9edce6527b315144404e658bbe3992316c02700364bd40ae410f85723542086c30100ca1c8c9c486fd0c5a043408786a8a203022c88053d78f361d829eac30d21a54f4e15c8fb29ccb4eac728c57b0bcd38d61598e349c7701cc71d830101e208d40388e1301ae38ac3ee81f90f6244cc86983830e12394486f916f051218bc7324c5b8056006c36286c308da316a763c1f91d8d4f4601d90e2a79f3a7c0c48f04a79b3f4c9e5c4911f914676015801b23393b2e09a853b0b211f560ee87d49b7736ec76581db1b8d36ee0ee81d71b754f263538568a78f062478a53c380ea01c473a81851c514ef62d785d8a75b19b405784e2a75714542a288a2a727196c15c82b30c52352c693938f846a4e229c6c42d095547362928540a2cb32b46638ca903b23312656ccad195e076c67c4cad83ba075c656488584ae18723eac09f239a04d22a2c06f0faa4eac36f8545110a16348b28495091a355c2a893a5275945962c686df27224f0a442c07500de00ac00d88851ab24e3c9e0488580de00ac00d8495091a4ef240ed3c11ab115169d586df0a8a1f2c421858d103a20fa2a2d3ab0da61b7c03980710a8a21de1ae83aa8a8b15140c093ab0dbe01c49c9881b10df05b4738486d802e001c8b2481d80e201bc9478123035915161e9881d27561f542a2858d2785151632c854490d30fb488845458cae4eac2b98545109222149c6886c8a8b21a442893c7024621a443793ab0ae61512434c7d527564f1c09185732792210c43488770a8b11342918544a793048c28a928f107d4f1e9e3806f00e206b29e3c81d0faa4f0e9d687caa77b4e3c6ab4cd180ea334424a849b1ca5334603a806f19a6123466853a580e201bc9d2481d80e24eac36f8073103a0e949cbc3ed0ddd20769d586df0faa4ef440e9397092a126c03a80711d423f140c285511c8d4e5e9d593bd0dbe1bcc3ea86c11086206c0b6865910921b9c9e193971076144c4285397901201c49cb866d1cfe095c3fc53c3a7864f160a98820a787210c03887e3043a39c2410c35706f5207640e93c3103520769d586df0faa207428a8821278705b49d586df00e201bc673481d903a01c4037816d19cd05960b4816521b14f0624a849b1f894efe015801b0c4211b29ded3ab0302164a9dbc4951fad4ece33586e6a7574ecc3ea93ab275e01d40378d89092a404a9d6c7d10a2a1f5a9d5d3ad276601c43e593ab07a60f049c9881b02da39ea9d6d3b307ae4eb29d9d3bb00e201bc1eb81b2a427109c909539f80ea01cc0378493093e34e23ead3b307ae4e7c9db93b300ea01cc038806f05720acc32b93bb1b063afc7c0900d1ea63c8c7d9818927260c043da87d508f643929ddd3bb0afa15fc42153bb8fa215ec3e553b98eb6114a9dbc3d327654ed603a807100de362467a85611af54ece9d78fe0a76319e437553af81b6035c2ed53ab81b6035c03893ab275a06342ed8ea6a75b036c06b85db1fc94eae06d80d700de176c6b053a99abe062c673539f81b6035c2ed939ea74b4e8c9d28ccf00e201bc9d3c18319cd4e9603893a300de343a9d1d3a30312063c70753a39c4a061473853a199e2060c66b539f8dbe3f829cec1891e1d4e6e7eb862f1fd14e661f886eea72f006c01486690cda0a029cac1cb03d94e4e42187cb044a209a3eec189031e384a397c1350e5e01e23e1c7dd0f854e4603a807100de3a846ac81891e0d4e3e32c846ca71b148c851538b82564a3a90bc1fb242d4e2618091308df71bec14453878d721af4127538586ba0f929c1c20b2703068c0bc537f846a4df61878288a6f714648d3d1a70f494de602780fb010d4dde27384c30956114c3c3879ca6eb416424553738a06122a34bc0cf019a1a5a9b8c4d526df10cc25b536d820e076c0dd536b8b3e06fa9b4c08d0116351c9b3c3df1a0d4d9622086bea6c716bc8215361823a05fa4d5c46500ba189a4bbc4ff088212e23f3c3b9083d1f3e0bc83ae8f931f243e788b7025626aa3e7c127026224c23e4c8df12ee04a454047c38f861f3c09887c88fbb4d843ee812b0fcd4d860948127101d43d603890f4a6bf1564298846aa6bb1b2c9adc3c10dc14d6622693578bfe185a9aac3b521414d4e2258616a6a34d143518660a69f07bc0f6805701694d362fe8616a4bf497c1b6534b8dc6138a9a4c67521894d1e1ad814106fd4d162e085a285ef19b405782f6a6870fc420853418b16498a99fc05b01714cf620e933b864e1a7299ccfcf1ac612447ec53379eae3d9432f8f6ca66b024404a866b04f60be2999c6f30b1a1b8239ec73d00f94cc60949304a65f180c354532d85b2375a995c5110d354ca604b80930b6d4c9e21690d8a64b05b475353238a2a1a6a990c5130bcd4c7e04b80910cd2137a98ec57d0bd14c6e2278616a633389470c81d91b354c5e1a79310a62b0d3c1b653138122024c0f85311824e0db2987ce2103b2364a986c4a70cc14c2e2c192eea613) (q (ReplayFast.packedGroup 6 0x38d42b38ea29c6b043412f806f00e21254695c56719cd097e08680751c8e3f4c78385e300de01d46ac939104be3c1a62ec10d00e201bc6958c5d1c6a4f7c2ae8e3580ea01bc03893db1af13176698807500e24f8c62e849f0abe3ad262ec0751c6a16f4038900d1f5e3adc2758301056631742f98f1b0bc61eec87253e380e2125c24a85671d7d4f8606c80d70dea10229efc56719e54f6e2af8ceca7a7159c66153cd856601146644d2b821a01d4038806f057234ac03a8071279a3f542af8ea0a79b01c424b92358ace3a92698c0751a6248d424b939f892a3f7a64ecca3093632726b7c239226120d612b83708f8b0b643e2847a821b4f6c08688351ade17e2881c307220535be03a8d6f272648d403a82b91f5a127c7d75393892a125c9e98fde9adf01cc6b78495092e3e04791c6f501b2035c0388f231d7e1ec41c1838708123fd26b7c075246a35bc71a52359faa430624f8fd29adf35bc18090c101e201d491a82b31e9d48d60c6849f246a081486952358de21bd406c80d700ea3fc420483bf0fb135be18090c101e21bc437a80d901ae01d46b792351e36063424f91f907060e1c2048ff0a46b0c043e090e4a18301d40388eb7093e3ad26b7c30101e21bc437a80c31ade48d48608838a46b1bd406c80d700ea48d478d818d21a647e4963cff10706102291ac07500e239d2860c30101e21bd406c80d700ea01c42068ff108120e0c3d891f9032a3ada6b7c6f10a16228a41ac10d27b601d4038806f1a6235bc6bc8e351aee33b41598d29046a17e437a86f1057234546a6818b01ee1f64860840d1c76142c41a50c180de01d406c80d71ace0efc2044e558f8a44e26b7cd3100de35bc6c184e9056634b472a85f88f8b05ac3e24e5580e601bc69e823500e233cc06c80d700ca1bd437882b91a36354c0fc80f7060238ec6b5840907060a1c88687c10e4938ee18081f900ca0e1c20682870f6e43026b7c06f00e2124c2b08cf09a6301d40378d591abe124c6ae4d2b9ab2339c2b08d5e9a430b6485d425384a644c223dc301046a0b6489c80a108f61c64886828890c701cc037830105fe34c2412c2d505b23482316c02b00361b14361846c84771544316410d9c7608ec0378825021a36146b0848d03521b7c6ba85510b29043611d93db1c76209403785ef021a123443181a90b1630e49ee8d5690c701bc015801b1a56218c9cf8d569a5701cc037802b00364e7c69b462d9a5618b2431cd6f10c6000c27480c900e201bc00d8d2b19d6344c36f81f901ee4e4c334866b0c4602d46938045196d35be038806f10c634ac6758d1303f203dc36f84e900de019472a8d43011a0c1c3cc87152726036c064806f0056006c334866b0c4602d425c8d27196e35bc16b84c50141395606c806f00520b3c33582eb2726022465b4d2b8aa24efa431d2f5004e006c919815c821b4f6c2f78e3b00de310c37388251c7601bc11d8d5d1cca15446b8842700e233c468c81f900e634ec06c802910c619b416782b90566351c6a88d2b011a08e407a804d08f20432431c8251c7601bc11d8d5d1cca15446b8854d0dbe06a40388cf100e634ec06d80c90056006c72a859b10c6054c1bb80b31a5632f40268235246a12e46bf52358112109c03284ef098e1f342558167258d218e03780270036055c43192350b5e07a46bf84c7197948d606d802b097216e28d9c3ed1ea3072c9c24e658dbe06a42ca4825904a38ec03780751af6395606d80d70bb920960378e3b00ea01c467680731a7208ec6ac81a91a2a07e436f87d90b36059c0b688251caa20e410d87ef05720acc6a68d29060208d4143876103961d140df8d049cab01bc03a83b91ab138ee9ed823b1cca01d40388e3b0936124472a858b0b123ad478c8e5d83121f6272ac4910936111403a8071004e006c9e68eb5035205740ac8f1906ee0754077818903f239547a64e3ba7b608ec73280750056006c72e85ef1c7606a42c58f5108da4efc91a425f8056006c236861501de01d40398071004e12547508f6303f2467479c803f046a44cc385870f0e0a1d5412f822906ce46ca71dd3db1cca08ec72e85ef00ea00ac00d8e3b273e3d469e08fc89c7708ec9ed8e651cba17bc7a88e3b1e4a03bc03a8071004e006c0ae81590d8e0ddc0ea86e7277e4f8424a8eab27be3d129f0c0ef00e23ab47a393df83f239527a8c0750056006c78b93c70aa211b423481a91ea14f1e78584951e0d3c5e78a84951e2d397603a8e5d1c814e7e2a8846d08d23d46334862c9cbb38ec03a8071004e006c0778e5d1ffa3f5c75c8551035207e40ae815906ee075472a8f509cbb38ec24a8e5c9e4b16243ec4e638d86462a72ec0ef00e2009c00d90031fc23b042a881a903f246740ac8f5503aa39568e491329c7701d4038802b003638ec2a8846d08d21b0c33486e70bde39040c48eb9092a3b02720cf25092a3c7271dc07500e238ec24a93c71d5538ee75681891e2d38d603a80731efa4e7c7bd4c5d9e9e127c7a6423b9cca08ec03a806f19a63964723849f1cb61b7c440823b00ea01bc6698e59093e396c6688c5d1cba17bc9ef806f00ea334c0388e111cb638a40c48e4718b71b7c3ec47d780ea01bc669849f1cb63344015801b08d2162c3e685110fad08ee11d8e6518b612540388e131c9238d43e881891c5538d671a83d10572) (ReplayFast.packedGroup 6 0xf403a807300e214a47e98f7b1d6a3eb40828b430e16399486585df026a32dc29d9391201914a611d810d031e03bc01e84a91cb9142629d8134885f085c11d80ef021a00f403a8071085e12a415c93bb1d4112a62ef8d4c885f01d415c8fd2842f08ec086818f01de032403a807300e2006c0ea81dd03ae085c7bd8eb51bfa3ba40fc80b105a210bc88382e51e9a3e548998235060e4532217c07100ea3ad40398f7b1f5a3b5c5a190d30e123fc43b583df255e3e5210bc10d03ba075411d818f01de01d4064807300e2019400d849b1cd210bc7508e8b1b623aac05980b109aa0b4415c8eb31d2a3b5c04784e716861c2438887990ef6085c19a442f83aa043411d849b1cd2077403a80c900e6006c2178f631baa3dcc05980b10572135426c8f5b1ef2023c27384a91a8a0f7c7948f6f06064392254c2b9221510be0fc810d020a075411d849b1cd207740c780ef007a01d403285091bd60ae46f18ed71686434c384870b1bea0f7c6ec808d241234e43cc852909521814217450981ae009c0e9823b00ea01bc0868123019201c400d80b3016219b4284910705720e046988c93035a1f449e086e70f8617bc26a854b0b6514262848ed70192006c05980b10cda035c01381d303f2126c0c780ef00ea13542d78c9d1f4e3ff437387b10bc613ac86983831da63fac9f087ba8a133b5c064801b016602c433681f9093e063c077807509b618b43738ee51da613ac28484e70a16402480385ef10f93b96046808f1f260f7c8698fee9daf01d4180830d060e3e8c1ef8f869da707e40c780ef007a01948714e6983ae07540c780ef00ea0324039807100ca006c6dd8ed31db239a477280b303f2135477382b9011e139c76b8b43060242e29ddc1f91cc91f4611d810d031e048c03a807100de3f4c0d68d4d0fa14b1e0fc80ef1cc9480688e8b429e4b46643a94d4d8bc64eaa41cc1dd10713516064801b05d202c269cc08d04721bf265cc043107303a404f423b821a01bc03a807119da35640918d77047635e40c3855f093235ec6b688391971336e02181db026932e603a806f187e048c06d80d70dce336c9df483980e201bc36d87bf835e1f6211dc06f00ea04340388ced0476060c68a423b8f7e01bc03a823b1ab23c948dc47bf8ae608ec2c592c7021a01bc03a823b1aee345407b807119da07e42c785df020a01cc69c80650bde35ec27587bf04521d4c39d87b324160e0c41c47bf84761bd4037807500e233b40fc8d770bbe01cc69c8d59021a032400d81d503ba32e405980b109821efc6a682e51a8a0efc9008839a7c2359a3dfc0f706021efc34c8839081a1bb23dfc0650f7e38ca963c10d00de01d411d8d15187e032400d85f70dce16f49df8d6d258e07540ee8cb9016619b405852c7821a012c03780751aee03dc0388ced03f208ec2ef810504521d4c39881351c7f148c2b44e3b83ba47623eac04301d21f52668c6b90aad08ee0378075021a356411d83d700de01d46bb8d1519a2178c4404cd18a8a4eac4404cb78abe15ec9ec423b80de01d40388ced277635e42cb85451aee34540c185e30fa1043671f823b00ea01bc0868d591aae12346ae410d847638fc0864c5d80ea01bc0d4cd131a32123468a410d99a231740d4810d0efd217e65e848d196d20ae6a5848d1aa1043671f810d00ea01bc415885f1a2934ae15c8d0c90bf01bc038856719bd20ae71f810d1056217a682c3df19fd217e03780751ab201c4695482ba7a638fc11d8c5d021a01d403793eb19a634142de806f00ea32e46b685f71aee1b8c37a84c90566138c15c885f10560bec6a6832f0ff53416037807500e233b42de85f71aee1bd427580f705660ae46948d4d046a0c0471d8d6727c20e0c1d98287258e1d840ea874503d24afc68253ed8dc617da9f5c10d047638fc2b393e780e201bc67593e5891a33c2668c06f19a2335a9e9ce3f047601d4039806f1e2b34e4729cd37091a34ea71fc07500e638fc729849b1e2a3dea963c0270036057c2c581569e2b394c24d8e3f18ba04342de807500e23f4c72c8eb50352081c36f82b91f5a165c18080f100e201d475a80d901ae3c642fb81890f621bd486992c69ccb062472ed1c900f1395e16c80a09ca738fc11d8c5d00ea3c5403a8fc50dbe394c0d480711cba3aaa71fc4950922043411d80710ace3ab271cc2b91f51097e180862f0f7a44c211dc25f18ba08ec2a88e648faf01c403781fd040e337a11dc10d04761f5c2b380711c2538ce381851c8faf08ec24a806f021a01c49e9423b84be31740868075047639643eb85e31c511f5e03a806f19a64f9c36f80711c22081c27580f300e638e403287d727ca1c948868e3f0cb618a41598289046a38ca71fc6251c66439471447d780ea01bc66993e709d601c4708802b003638a40c48e3f08d61f5c31287bb21ca38ca71fc07500e238440378cd303124f9c10380f30b7a01942608e3f1b42135472b85b325c614bc384919d226638ca71fc07500e238440378cd303124f9c10384eb01e60194044803b2272031471f53e9846a0a1a9f3c07300ea38e41808e3f857238fa9f2c0db00ea02240478da126e2395a11dc25f18ba15440d4823b0dba16529f1c6790c614f7e33c93db87e21bb29c8c59107ae164a12fcc5d00ea01bc12f85511c6b333c72384951c91097e086807104be)))) (q (q (ReplayFast.packedGroup 6 0x13bc04780731a7618b40c0810500ca03d418090e90ace0e0c1c38d851ad24ebc2c593e127b911e639c85090f6a060408682170246036c064806f0056006c23c8469096e14ec2c587bd0f7632f405981ed0b5e159c6c247bd842e1ef442d87bf8ace4eaa3dec50f0a2221f23ddc0430b36041468c81f903ba04d439687430ace06ec6c285af1a0d11e66d8873909aa1ed4284821700de00ac00d8479011232f465784a90f76162c236847d0caa1ef223cc73909aa1304284875d042e043409180d700de009c23c8d191a1a32bc27480f90f7e081c0ff8d1d19f216bc0f981d28f7f010c03780731a160c04032913905b21d9a23cc73909aa13042848181021a085c06b807300de019401381f908f232f46588cb301ee12a418087b10ace08a466081d5195a1ede2d781d288f307e42848181021a085c039806f00ca010c0ee80e9197238ec38b84a908f234ec1808d508ecf0acc684447988f21c8a39cc2170a121ce40378db110560c043ae8c5d01ea07e40c0810d00ca217c3b384a9045e1ec41e887b68ecf1ce41808c5d01ea060408287bf24160e1c39f8767242d1efe0378d710096109c62e8739030235a41e881f9020a01bc03287b70f6208bc11385df1b821efc6a38d390e45217e0378509042e036c06c885f09ee13a43498d8690bf01bc2848db1042e20ac3da875d18ba103464e885f0e720c0407a81f90302043406480650036351424684a91aca353411481d503ae02c468182d107be350c11c877185861dc49734d4d83f201bc03287b1011a022c6a183df1a05351662e840d0e720c0407a86df03f20604082806f00ca35c46b48427009635343d887231a72351c6e082290bbe35126e0c06f03ae4d9a6a6c06f26d1351608287990e5a3b2a64ec2170a121ce40378db110560c0462e80f503f20604086810500ca022402181dd0f6208a42ef84a91ae2109c3df8799193a1cb422481348f7f01bc06d80d709ea176c6c247b18e9e11e43cc473980e601bc7294509842e043401e87b50eba060439c873501de1ec43df8079092a12440398f75007a041406d80d70e121c2c3c590cb0ace14247c1847508f2130426a85d51efe166c25547bf81de124424a803d00ca1efc15980791c7201943df8495007a0414384870b2196142423a84d505723ec4798808f25c91efe0fc80ef16860c04384870d21be11f423c92208f631ec424a80db01ae159c2ed8e088f631b7c077803d020a077403c870b21963b2a39ac491092a00f4082807500e6019478b8ef70e6a372c04480e705663bc411a913308ea4aca39ac73505663bc239ac0731dee00f403282350e6a135415c8f211dfe023c21692b316851ce62c585df092212540c08739057200f406480730056006c77f8fa91eba03bc0fc846d233a18547989133046a399438581d503ba1c146f2918f04b91ce60c0858b056603c401e80790e12437c03987b10c5a1ce23d8c49509223dd47a383010f7d1ce608280f1007a01e438487390ace125403993bf0f6234c47c147b18ace125490587b11a6317bc37347bf846a11f414447b180ea17dc7208ff70f620e0c9f047b58f7e085c3da8495092e01cc7c085f9042e125424b8f23272534160ee81d71b811efe10b85670f6a04340c2812300e201bc2a287be8f6b1ed42b082168f6b085c23c8d0500de04340918071035e1ed468d80731a7a1d7410b8d4507060e1c6b581f900e601bc69e80db01ae019415c8d53060203d439387550ace4ed42ed80d901ae177c6984d458f6a07e4037810500ca353487480f51a8936c615c875c9a9b01cc0378d3d0602351615c8d529a0b01bc08681831a3532de35a86bd075d1d760868123274a1d740378d5d042e13a4086807119ce04140398d330246036406b8065035a343c3da81f901ee12a465b873b24161ecc6aa838308ea341439387551a6346b41174d058f6a01bc0388ce7020a01cc699806506020a146a486ff00920abc6914cb780de01c467381f900e634cc03287530e4a08a4186830703ae35546828d40993b010c044810503f220e407487190e2a1cec37f8799050a05c23aec075193a03bc9e34735819200ac00d846b016a142430a82d10e6a1d7412e4c9d821a00f403c806f021a048c03881ad0f6a1c2439c870b042e125401e807300ca3c2c7518f670f6607e4082847508f21bf414287988a130324015801b016611a40ea85088fa30b6404e47c3840e05c2294c2b306fd08ee1978412842f01d410b8f0704760ae477e442f8a7611a211dc10d00ea01c410b8e75020a01cc77a812304764f0c5a183010e121dac39c920b1e2610bc2948dc71b760f7c9588ef88a53043411d821700ea10bc0ea80711cea041409193c300e63bd45a187090e72482c388877b060203c4064801b01620b442088334885f01d40388e75020a048c9e180731dea2d0c384873924163c4c385870521961c5c01e81350a763c6403980751dea03c4064802b0036126c78b919d08d211b477784c10c2a08d404f825d1b8e0b4416980b11df20f7c0f64217821a08ec01e807500e601c4077818f042e10bc29480c303f23a847458eb51d2a126c24f84a916863aac75b870b0e1e1c4c36f87050eaa1e0411887c31102162c3ec47c380e201d40398e8b0056006c8ce846908da3a0c2608615046a1474197825c8a5308ec086818f01de) (q (ReplayFast.packedGroup 6 0x5a607481689a8b10a49bb4d4388964d3269fc0f9254d1c8618687208e0f03cc383475d81221d7266dc10719b534e60228e569a6319d49a8420384064daa695c03f25c1347607691c29a2f010c90c4d0581da47c2681c0f721e133d607a911e895f13bc2574cc1807643da316c4e70c5911ee107847a997b083c3db428581fa0a1241cc043107132e61ea9332996704649c14cb1842a45ba3d9c0690f651eb607387ac995f0d5c1f14cad828a4d5262ec20f2065202e4058c5d01693276219855698bb008401182cf01c212e262dc62f0df52d0e35185a89113072c2db4825839616d435e83e89017033406782cf006e12e2400c825112e202c41288009057141418f80e29003200444484c10cde023c04686670c0620aa444c66b245e222a412c8251015213e12b8618904b20344008825109d21f6091837090db072c3804801811e0234400866910c721749268860900320044458889101b023c046924c900349bc400866d1019217e1ae83a690b704ac9824801a45e2002408c6e310212036917885c9017202c40648138b121b82405c08f0112202c4098814905719544484825811e0224409c511099920462a986b50dc120364068669102648bc40841378a7e04da407c18927a91ff607886fa8ff7434403d47ef86ae0f923ecc17d23ba06d23ebc4ff22ed1bee43686fa8fa301740af47cd889e4b323e2c44f25411f066828dcd1d9d1efe9d18d5e8f7b4e8c67393a30316343a3ddc6cd090d1ed694686190bfe2ec23d8c5c922e51dfe33c867517050b8e1f482e320d51d9e5ef844f1769128e01d84a28ebb01bc07d90528e8308d418682868e7303ec908473580a204440cd81588e0314bc2da468f8d7e4644346c611007118b621484c30955142631d93728953091483b44a381ce4aec03c447b89fa4ef223cc119221d11d601e92b6875b084420443858d1a0384347428585ca085e02d80b0825f15e42be8bd0821f0154043410d869e1aa2032c62f26f900660328019042e01c40868497092a3afa086c07100de33cc2498cf081af1bc4373406580e201bc00c821700ca337c24a80711cf10196097807100321d7410b810d00e60a1401e8495031e0e1426080651d1a36d415c883924023a5a032c3850982063c077849500e2036c06b807300ca043c74684d505723aec74b808f09de10b41808b430e121e2c3cc84ab03fa166c2ec8ec0870b063c0778495007a01c406480730056006c0878e8d08d6185431282b91d0a3a5c11a91330e161c5c382825f04ba46bc6da428580de0064038812f0eba33c425487bc84bf07743e8412f80e201bc00c875d042e00ac00d810f025e1b7c15c8ce504be188423584d90cda0acc6558ce105b2201212fc071003201bc0978cf10eba085c087862d0dbe0ae4672807319c60acc67082350dce03e4274806f00e201cc67185ef19ea1f5c12f86290f824e2212fc06f00e201cc67180db01b21a5412f8cf6825f085c00c810f00e21d74086812301b201cc015801b005200f424a8e8d0dbe39e43ee80ef0fb2162c236919d0c2a3a1411a91330e161c1412e82d105723a5c16982cf1d21043e03893e7092212547564019842e01d40878019092204bc78b4019821e043400c818318b908f62468d84821f043c097c12f0219043e3da810f088a15cc251810d042e1d74087873500de061468c4169808638ea087c10d021e04be0c1801980321ed462d875c821f00643da875d0efe04bc10b80190f6a1d7408684950c5a01bc015801b02d211ac310810f0dcd05a624a806f02d201243b3416980de125465784d51a2e10b436f810502d241d42ca4169811e01bc0398d0b05723434180806f00e6342c032865b0c520acc3dd8d08825f085c2748495003204343ae80d900de00a404c804301da04bc68b84c502d2137c33682cf05723434159823c82d301bc0398d0b00ca00ac00d846b0f9a189468481691a5508f6037806510c6209472a412f821a085c3ae8019008608f409784c101da125415c82b300de34340398d0b0132019468482fb0f8904be11e812f042e1d7424a801b005611ac04c806f0c4a0ae468482fb1a1a0b643fe850f0ff508f606d802b09a612e2097c7b5042e1d7400c91b90b1200ac06d849500de04bc25b810f042e1254037810d0132048c2fb85af195a07ac3f7412f892a18b4269812f0dcd05a611a83011cae11ec38c8169075904be037810f8bde159c68e4019842e1ed42848739003201bc039862d01b6035c2b38d3f0bb6162c2f793dc8033043410b875d0f6a142439c8479020a01bc03287bf0b16006468b808f085a467415c847d1a123434024823506021c0200cc7390f6a1efc2c5810d042e1d742848479021e4efc2ef862d030201bc23e85670aca0064097823d011e34c46c0423d81ee07e4274810500ca43a41c29389047a1aa2097c10d042e1d743da85090e7211e408780f703f213a40c0810500ca04bc04787b121d208bc1c3840e825f01bc15c8d4e8033085c08681050f6a06043ae85090e7211e408787bf0056006c2c5846908ea03dc0fc85df00ca02f4180830f10561d043ab87b304520a1400c812f025a0f2c407482b842e03dc26085df09d21e0434e851c8f7f085c086875d0f6a142439c8479021e1efc3da875d0f7b1b7c44047bb846a1c02087c06f1a32043c0fc806f1afe) (ReplayFast.packedGroup 6 0x51c24d5ce870a5e21b42da89ab28d542ae2e190aa935714bc2a986690aae048c0db946d1356079404c84e2a8e3170c2f3546f85b20dc24d5c6690aae275c88b8653133e26ac4e885fb08fa4f8aa36cc2b13aa16340f0821d12b151ae32c8c14a8c72edc51f84cf13a9513e5db8a3f13aa513c5c44e87894a518c74384bd006e008c14091ad20562ffc5138bf3173a095c2898f358b863d52743ce87088a518c2528f352056289c4428bf29e6b11145188885180d3a1ea3194691e6a155c2a9857328d62ffc6008a2717e6163412b8b6b127e170c28a86eb0cf22fe43648e87215626ea743c93f0d8a447c09f946d006e4884140817b1d0e2b92a36d077012e00e41218f54a8d712948154f35894a148435a8531097e0384067946b17fe30045138bf304ae170ca36834b16520cbc8aa86ef1e6a2b941f683c1053a217aa36d3f319722b9483d893ea8d714849a25469894a46b68d68beaa8cf0f4c7535463894a51648159462a8cb17049d8546397fe5186600865328bf2fe4a2ec67927e1516e0db85a8a8b3516460a51ad8a4e46b2a2ccbeb0ca6303460985c92761515e22f85570cd241dc35d860d088250e425f811301be50ec0e95455873a0faaa29c0570161400e801900f09223612a28d15515d9504e0a38558a49708740f052198b1a23324fcc9f91bca504c90c49f98a5e2ceca2889f904ae492aa28c123024e498c2c68906a49707841b7821d0d4a241c30d858d2495513e28792a0a89b4df457e544b984222145204e8782da3a1aa24c3af10be0f0c0bc544784ae5072a22c557028e165a789c9fd1e2627caa21cae928834df4515543f8d9a184435f543d89520f8aa18c6b90d6a50c2a1dc097223e00e421984e303d2155aa1cc3e907ca50de18e82cea86b1a9c9a254338d4e5072a18c2970ca150be0db942d87da0f9aa15c21f082550761b7941d0c3550a6297855324c6509e219942580be11aaa11c1232629508622292cca83f0efc9a844cf8136133c0f2941d888a048c2ab541b86ba10141f1541984a24be2a09c5732825505e9bb8c10a82b03d49c752478246491aa09c12324c55046366868ea81f14bca06c06100ba155aa05c3f1081d5026360835d0d961afa767cecf059d501e20483e2a01340244e14ecf8c1a3b3aa02c6810dd5500e224858123994d4614a9350a8030d341f153ff81c24ff601b82cea7f7289c77e8a30a7f32fcc77e8c06a7ef113c2a353f5889e4ac29f9c35d25260ff436583bd09520e9a9f8c5c30dd54fbe9b58824a7d71b2c1de83a6a7cf4c5457b53e18c061a0476953dd88260b840ee8370a7b3455456c53d587e244427adc5230b863d6a9e9c1cb0b6a1ae435e906b0c4e13540f753c38d9a0eaa9dfcaf126fa28d29dec12b115d4eee35e93b58b864ebe9cb83e4a757095c7295023a51e305252cd02314b14e9618f83e2a7274a743765163852a458a9c8c25706d547b612b91eca707095c97c537d84ae45529bdc44f244a133c16b87cca6cb10fc9b253778c061a04330536b90163b5a9b4c257219d4d9e1ae83fd07c94d46366885ea673026c16f53338136133a992c01910354c16128832705e94b9e22792e582624ac2970c5ff26354b5e1f6840ea57709441b552b78a6e07442da52b3894a4892958cdb10a8d4abe2ba8c0aa54f15d490b526f8a46490e2278540a4430d749565219843e485e2e185e8a42310e427d84b8a41309c417a5201869e47c629386a8a3af256c2bf8b8aa387194432d51b98d9219428d7c0cf097d43c66008c2b171643c461351ad8b92168a8cec5c90ddd463e36c86e6a2df08742f6514d81be102271cc3d11c71447e2309242a22f154c2ab858d221f044c0ab510b8032214a413c019104d441e00c884ca1ef00d4011815ca1e319e47ca50e58d022fc2869c1230a85433e1a7836ea0ef00ac83b40d78d82035a7fbcab11fee2a7a844c44526ad41de06d84be96872d0c3335053869a3ec2819c20b0232074a811c3f11499402677e89baa00f3bf46004ff79a622a527f7d02b17853ec60db83e49f5b3bf45ff4fa78dbe343a704c3431c113e562e48f949f4717f40864f879f0e2f827cac47d202d3e4e33c93389f0f19e45ed4f8393aa04c45f04f7f94a60fc45224b858cea1a045c24f7987aa107a607c6750d02303a7b7c6750d022f727aec6750d022aa27adc5410ad212342f34f4795da3cc62e493989b832d9c6e08bde9e532de45f78c110aee17243409022915b04c409588ac9e4701842364f21982a17046004f138b824e6277fc21f0bd13bf629293449df317043774ef581f2451a778d2d71abd3bbe2e493249dd3149488b4ee78fb206ca772c6c102c13b5e0e581ee9da711f43184ecf847e189a765c34305f53b0624186509d771dfc5c44eb382624a3a74bd24d18453a5609893149d2304c42a14e8d88c63a2e13e86269d071a941b64e6993b204c45f24e658cf21bb272ec0191085395e12883709cab1ef42bb89109ca704c41b8480980322022720c581171538ee22692cc9c730d0c20d4e0984e20bea3f1c0190fc537d60988de5843e07826f1c57b16c53766089815e9bab04c42a44dcd955a29ac55385152115371e3de89389b831a048444db58a8636c6353836c9b03087c2f64d7f81e64dea6a7c0e923ad3536109817e9a8f08048674137809604da12fc0f504bd))) (q (ReplayFast.packedGroup 6 0x7b435c924f056a3d5495282b30359505e20b83e29eab0eec7aa541387ca0f9c04a93d8a81f024c04a83e6a7ff15f44a153fba7b200e49fcc1c72871132e2658beea7df446451540c9a62607cc0f692eb038e032401c53dd8a2213429ecc36306ca00e29d7c1f301f606ba9b5cc2b065e29029b4c313059d4c2609a90cd04514b5e2cb855282c30584953c52f260e21b40e585b909fa37d42ed529f98564c845dc50f388be3d3621984b882c3174c0b04c9d894e169a5c4c6c306c6183435f44cb982e2ea45bc84a7099521562538d30866301a4879416182c20cc45c48c9d10aa170c2bd86eb0cea2db242ac85528e22166289850f16d92156232845d08be1b0c5d08b9f10aa21645a786750a2a170c2bd9021203e0e142a586090d923d343d44c9d8b4e129c2e09405235a117c64e529b8af617a2922c58724892e260b0845f06622e245ff8b9d16d6144c6d8c5c31ca12e2622285c125362e24268809903de07cc0db81231b6216925c4c5130a1e2e2294dc45f176e2d5c90cc5151ca125663018681253e1bb20b0c161066225644d7946097f7144c34d495997fe300c2e194050ca62fea0b0c33102c2170483a89590b4e50142538c9d235b19d43754c9d9776194c5d9495992b217049d88c9d0a2646b264ec5c1193a16940db85e70ae6154c35e93aea35b2ee43298bb092b317046158527223244440db83ed12ce0f9457d86bd20f6154c2c68958a2c7143c80d5117828e07ca7d8cfb10b49327629086a71939422e2539376a04719cc34d4ba78d9a458a198d459174e2fb433a833117de422c8118b2286632fb433a8a2110e2058483a8b9b17de422c59193f315be0d3ca1185590aae16342908b6912761aa4997851102da181c1c5838d0dd61a7c1fc85cd06624e22845d08b27b62b7a845d0c912cd40ee1fe835d075e217c1dd8178a04718847724ba7a8b2058483a8ba7201319d44e150078cea129c81d927f0cc20b041f686a307ce06dc81a4ba78f622e9a7f7c6750d353eb6253924d1f070b048af83e29eab4a4c1fe8ecf0626106a7a6c3650d7d3d2e33c869a9d0b0d7494d4161812e058427e847b0bb237d606e8215210505861b38160930b4f6c5684161930a21b40b084a51bea194c2d39377135e2fea6fac161130a21b425285a71a5f26bc60149d585a61a722d3c5c10b4e4d140db86a30cce1bbc4e5c2c1285926be33a93f0930b21b40b08985139626ba4e1c5c90dd526be25289c3069e27544d74c9da602155a4eac34f0cd2117c4ea92bb0c4d270e57789c315bd2f56288908a93974a4c4e584bb27fe12f24eac6b928ad272e22f866920ee4d9c94981c71d9e038416684bf087e50ea4e1c675249a49fc33082c107da1a8ca2d83e6930b21b432c86c30dee2614373834f0cd226be1b684bd024610fc64e49858d86129437b86e70cd212f421f941724422bc24b3c6cb06ba0f8c1f284a90386071ca24492781320b72267c58d282505864fc892702c226bc4e184cf1d66259a267c161124e27e44d789c3130a272c12b89d51d66133a4ead3f313ae04c469749cb9d66272a4c2c161124e27e44d789c31e96095c4ea8bd5130a3acc4ca498584ae0cbc8aa9027058237d47428e5313093a161ae92d707d537d68aa81b70b623a146fa8985281217ec30c4bd5894a394c80449d593aa2f545a34f4b93962cec5eac21f254d270e51889c32756301a4d7cbe1143626bc5ea82571e964f649f98be29e972c7479ac32f27b93a061b782df01324c224fcce8102c227e479a81cb03da3d16091928e9e6b12940b089271d0227e479a93f9089a3bf45b54f35924e12949fd84a5110a4fe24fcc9f903964eec2da4e81924e28c46038257182a3cd4740843f08825024a284f359462095c25291ad1d824a346064ec18d92072c41284b3096216d425491410d723b02740d3ef09792e96197942a93a30fb49c249ab8a26026c2664927935605844938ba51d023a1432989d1251d3a1e197869e93a304c4a2e89d09d0b275c09890229d033e0c9474ba597c22f8c329945d17b526ae49384a5182628c44e189ab174a026c266851116e926ae3348c150ca6303433c89ab146234a6197869c93f312947f74927924e2696412936b0cd24f4a493c16128d2129449389a5200e194c4fc49a597c6194c4d249f9934a3bf4a2f49a5978651945ed49279f5a2f8247ac25725191ea601c83630d1d133e8aa898482c33a1c436852f0b6a06dc36284a5099e249c47a844513f219bc4d294630f5205845dc49a5934a1ea44ea49f9888a1b142698d29289605860b089f89a53259c44289ca91eb3a1c29785530ae6155c0918927099e16d40db8d291a5e27e42c693f311ea42ac46648f583c208744a7936911e934be5208835184134a6743852f124e133c2da886d12ce275c4ea89cb222e095c4cf940f0a2a3cd2493c4cf1d0e28c460a8c0704ae249c2228884924f14bc5ba886d0b6a073c95b85570aa6445c2c6940f00a246340bc89271eaa3d2c24d8d2e924f249c740849b091a34a2740ce850ace3d324d5cee51665249e7a285671d01133e743886d094a51ac267844508be10cc90884b9289e13fc3d48bb916ae194c28a908b1761133e743886d0a5e16d4a3581b7094a155c2a98123135651b4a3981e1043a249c26792191481249e5dc858d124d51ce2b989a50a26) (q (ReplayFast.packedGroup 6 0x50c05581f0a907072ca415485839616e492484b114f2176aa41ca4d24fa37d42db948189ae07baa3fc3d3083d51f688f845927b151ee32b8a06a8f316fc2f3547784ae51d61b586a50c3151ce0a99286a8db17fc331545b86ae072ca2d546b89fa1752a34c4ff26ca12fa97ec1cb25f9518e5618a0926fa29aaa30c44d2399517e09593148a7319bc373424da8720fa401980370a720932a2dd06b28b30f3482d544986ae0f24a24545183da07bc20bc05702b904862bd857d121d032609080c903960d5c835905b28a2398c36d87ef082e1bdaa2bc5770af22442a28c0c906ae072c4d2c3e9134a16dc40581eea0ef50ec2dc45298a520dea81ec11d02f532761e59284899713f425d40c98cb2132c1ab90b3019129d60f4837e8193196453a80c90cb22fbc60a80c90cb2132c1ab8ba91f5a305a064c0c90cb240f464e8bc6a07b196481e8c011716500c5dc503d8cb241dc32c903d099551268358378a07b170481e858128062c4c2f48225273224ac6568acea07b40f45ad53d38a26143c5b252458a1e49124c2cb150cea261294fc67527b549f61f4927d07c94876a1c80211bc543ce33c869c95db4e6457641218cb20482794c6e30845269653c877d269d048609080c9099626942de90f303963ca48b1921d235a4a7a955c4a509994a7e377940507da30a437583e707ca19c425486bd0d6e194490885b8a43b15d494f516397c646b45f250f3982a46b460b50f18812420a803c4fd097126960e589a50b6d3fde288902e9c8308dc37f876f05851a7e262869e8997048426547638256246a265c0c91fee132c87887630a4a07b409185431c8216045ad9007171943c60db8ee920ef2e845b79051889241c2265cba916f2305422484ca9fef2f1c5e88c9d97c632745cc4f558a4a40d2697c6c30c124aaa231c6690156118c27147639a5e30021fdc76307f53ca635d860d2871378e0ae81ec97130e3c5c446d78c5e4e22090c6690242032436b81cb14f2176c42184b10b721af41f486b50a02141435c84a90ca21484222883b0a8216447aa8bd094f303446fa48438962136a36bc66927a62222135c091012e137a0b0c0190f95048606486d70b22118c22d8a7514f20484828826b02c2414430f86c30d7e0d941e8815c804b024c0129412907720ec421426b88c6116c1358de3149a50e49fd81c7254a01bc0d9815c9bc70d940ae90591bc6106c15d81b300e24a94a094de387fe10041ee91dd243a370603781b282431b5c53c8120971301cc2548641a7b20f8a090c0c90c4a187c98985d308c6116c0f6812103e6070c0e380a724ce378c5c486b70c7218fc32085071b823956014824f059a038a5c4c6c317121ea482c807300ea036434986509bc71b3c5c48dc1a2164fea097c8430aea04bc49c484390862f4253cca7501921b5c2c8845b088a4d9c94981c3038e12a481d86cd0f76370453c81231e5129e69b381c707fa0ee453c841b057606d26e0c3850b2239542ba8dc11bc53ca69b381c3038e4a4c254903b0d9a3ca42a483850b223d566e08be29e534d9c0e181c7252612a481d86cd1cab0e142e9859117a23ca48784dc7812603440698409282529d637b8e62949b024c0179438908715dc5bc46d78192293436b883b8aea15ec5b346d78dae20ec01a8e630dee19a4305862700460acc14e82b5019205745268591006a29e40bd81ed0f7e06dc53a483b949a1b5c73186f70cd20324271809101564de441d884325264fec9ec803307c605740bd84171caa15d46e34e558cd2138c04880ab10864fec41d93d907d206dc73186f707c6105c06486d7252600cc0bd815d26f229342c887bf14eb44644a14a4d8dae398c37b80c90cd21b0c52680350046182c0ae86270caa0acc14e82af056a29d453c86cf0d7e39540f64f298ba63ca272ac3dd083529e69b383fd038605e41d24a75806a00dc2c886bd2872070c0bc8a751caa2f4253ac7bf1295293633484e3012202ac421884127f5210e83b84da90831834132862690773b3c06c82cd27f51b5e73186f70192164433486d70c16189c15982af056a106c0da81b307fa10048ee46d79cc61bdc06486690242136c33484e31eaa02ac048907727f609ae5c481618caa1b3a090c1210a7103267fb845f08ba11940b0835702a60dfc13580c882c33fdc22f883b14f2119422e81610ba629d48b185c3289215144209417203e152c2a8931327f62e2436b8fe09083051c2c6909303e64bac07d93af036a0f0c952483b9fee29e4232845d08be29341ab815326260dfc13593fb003220ec4268843193a2102526cff7149a29e6297886d039616e427e90f2949b05847fb845d08be12f42e98a750b86293453c85e72893144c28a8a5e949b15ec53748e391c62934a24944f8a4e41eaa25c6030ce6198aa24c5bf15215116a2285529fef4a9c7fb543b89fa176aa0bc57b0afa235a8b1c653282d29e653c8a93155a29b425391629fef19647fb541794f22a4c556908b15514b5e33a85c3204129d65458a750f622a6a7fbd41702a64b5c0b08ff6a82f15642cb92d70aae1ae435e9093282e0584311837f1fef2abc54a8a7b094e3fdaa0bc6c30dce189c37b81f300b23d5405a92a5019a03ec0d68ecf282d4b5e73186f72876512496b86690d721af4927906b03d2138aa24c5970ab150ee33481470aae) (ReplayFast.packedGroup 6 0xd5c7a283c506f50b7e57682df0b8a0d5c11187ef0b063ba40db86868b0732b44a18583044a485a3f7c223165a1fbc0db8ee88fdf0d5c343d06b0b8f0ecc82d45c5839621a43f742df844637d416f8f1314550b7e1118aed1bea0b7c57e949715d10b7e1ab82df16920fc481542df9bea075482987ef195e06dc160916307e248943778e9b1dd2023c2e385c504a221d49ed82df05b64b343e6868721fd458e7748b2ca1ff03ac02390fea0a737d41f694191d370d5c1bf8123028a3a6c20886ef044a17044a14e9b92164c2c5964df586ae29340e587ef07d249f41f682c11bea16dc252922520552bb61118bd1143e3a6c8298a8926fa2b745769366a0a7088c5e89053178e17048b1505386ae3a6c0e5906b20cd3a6e1118bd11d362a2450f938317c53a6e5f185ff1d36414c5e34e9b86ae072c3f783ed1d354cbe8898518a43b51345575123a8862a5284bc2c128d941ee97c869d05a651b2815cb490822089464e895a9e8f09cc1bf477185fe1dc2760c0f90d320c1485d4e9b964210441128c9d12712bb60db81cb15d93a069378ba095db44645e343d5869603f40f74253889e11345ac424d889e11345a84223849a088c064825315da2f2465c83d517ce4fcc57589450ba652840b685c928cd0f561ea825295db094c57683d59d360f52576c24d0446032412993f315d6301c5f385251d02093411180c917ce094c37983c915d93a6e11180c9049a302460386750396521435e90c907c93a0654b834f265e195c6024253844603241268c09180e094c8af896684a7093411180c915d62cbc604929f180d09361118253049a2a6c5188257251a195c606424d84a6088c12686f3079251240e58beb15db107c510c3ed233927ae0db89db8a4e210e2e485a4849b088c1298b3306ae516c5f5824d02a60dec2e483b715d90936129822328b62ccc1118beb049a3d1a342c35d287a217a1fbc9db21890f5637986c1019214e2129c22304a60fdc9f986851086075420585ff0a4e17248ce86a907aa1bac2d28353069e1a1c89148438bfe2a2c5108adf04ae0d3c35489ef0a462ef2342c25307ee1bcc11183c90d0a107a1fbc2231086094c1fb89670d0b0fb434248cd80664fe2342d19d1d010fde34288cd07ee40244f54e81a4fe2fb24f5ca8b26fa2b7a421c35728e6094c1118685049a210c466c9eb253e28ca126c357212e1b043658967076e101c1268379038e5252421c22304a61a144668caf0582210a72ac3f115bd210ea368675108523361f688cc934b172476048e382da19d474d48cda592210e5778f3117d91a16591900916690fde577937d15390f568d68a9c871b072c259948727b1094e0e582230d82032412986f30dce523433786b90d7a41f452683e507d250e420083ff058212a401480e309622224282850123720e32129c1cb044652344d286b90d7a29341f283e9287241ac16084a9063a41f412990f11caa12c444485050a0250c41c6cc0f28d9094e0e5948d0d7a0fa41608a4d1bea5242111c8430192233490e822329522fca111c0c910864fcc466949d243a0f5437986c111c632e437385c30dde3a044008a2315c224f4a0286eb069e0fdc1fc857d02da1a142f4836b071a088c12948e38b86238c740c5a70dd6168632e85a091c71bcc5df885b0dde24f41f68f7887ab170c3798a8d289e0f549cb841e919b210c47193bb119927be1a7810d0a425072466d3f3294a32e4a5594a70b82149c88c902b285e06dc2d082c10d4a3a04466907b13dd52ae2ff905327e6170c8d68a2926fa2b9aa52d4a527e6529ca54d11107da1bcc88c942f036e025484183130841529e572937d144d52962ff90530bfe4fcc2e191ad178a4d1457353bb83964eeca465345869e45c2471c843293a48742e193f30de61bbc1f686eb268a2a447bc88e2a68b17fc33a8a930a4e16849a254a3836e07b2a27ca4b289e237a90ec843293a1bcc36081cb291a1b9c35e852f0a6e0f941f4943907da008490e83d5084607bc96d84d7294548760e5921ca947455c44454a1a54a05ec019949f86ca50e26f1c05d236d32e665c86b51bc5527642186f30792526e434841ea93315d493754978bfe414e2d385a1a22244642d083ed20a54dee253937aa92b05e4a47c29d075550be88c942f22214ba62e086eaa5af04ac6da524782560dc24edc4a5065e0b8404c92cd088a1372421c9db036e210c96b92e92232170c9cc924715cd522e222861aa5d344642e1939922221bac1f6867512ce2b9296bd2d70b8644648d68b28a5af44645955247a72e259a7dbc67528d93a0612b8e809bc7051c2c6855494b317fc35449db93b64ed492381ec93b74ed41ab92f306ba210c2e985c322220fb41f3908306260c7c52c8de307e2276c5278ec18cea0cbc7db4de394b6294c28a92d69087210c4d2c1cb291a1af44d24dcd816a07ba4fcd2e92871210e0e580c9290a1ad435e852f0a6a50e41f48021095211b46f189f914f2176c93e88430786522c1d5819f03d927e60e594850d7a14bc6f1909707d20b0429080c90b6e129476087d703da048c4fc9493291e15d46e654938396524695985b6a91f150c6e6d37717a527e68c689f91b99378e0e594850d7a50e4010906b0a6e14bca2c8de2a91b072c92485b914f250eaa45c6bd0d6a1b8ca4183c30dc1522625993d8a90f))))) (q (q (q (ReplayFast.packedGroup 6 0x50fc04383930f763e4c2a884d903e13e4e1c291711856309c7c98b8aa2e351b433a8681185143c611180c90d8a1b9c337903b223e1624294858b07b243c40e18409019a0c5c190808722e2487690e8a40a2e34be412882bea1e3032493e8a790bed40ee06482230d8a1b9c33788cd0b121ad435c85310a5e15340f681c3207607cc2fb80ab0bba42c482c90798a0a50c432d503b8812038419283210906470a769c3d91d4a3f9c7ee8f910cbe2bf40b6895a9d03016c975846b019a4ff271dc4c31afd37d621884868d0f1af498986868a53088c1ab85288b3b17242ce4a858dea1f9e1fe87e694c705b47524927862e1022427c5a706f116762939078871b113c54242238446213c1ae83570d620d341c6866f0dce16842ce8927288614948e6844f14b22ee2493ca7b155e27949bd8a948b43032437a835d0d7a249a2cecbe317ca2f1c2ff86a90cea43142ce91ac871b0d5c358834d0d7a03241c686f50dce298c6fa92a71c76290412b85230b4211345c54e3b8bfe47c481d4df5869a4e4450f4a6395122abc2ff9170871b0d741ab834d14c60e346fa85ff18022bf47988b489beb47c4a21438d86ba0d5c1b286bd0192072c92485b90ba2025c87880d9071a5142531ca5d14372abc558929f14a1249e0e592490b72174404b90f1019a4d3a427c927109e0d741ab8a1b06ba0d5c2918e80909f03241ae8357069a213c9858df50bfe298c71d934513d138ee12b8e3b04ae455455d4a63a6b2298a427c357069a4dac2ff884f143a195c5008a190ce63b4a427c5ff23e217fc4278a7ca6d70324985c0d70d7a4a9e0e594810b714a1e889851ca2c7290c12b8ab09d03150422694628b8b16f42f842238446249c8b185c520a63a022e2d163250e148c2e2528783960fa4160916328da19d49708bbaa2c7458c8298bc6a2c72f8c0e583e905824546a3691238cea2f92493c0c90cde035a111c223124d2a460e18a78924f249c4b38a9121ff414c600503b9456160c601492795222d248298c0126d629040e583e90582249c0f74a9195222f0e8298b6b98060b7e33a86ed07da0b7a548c0c903960f941f482c1063a2b642e8949293ef1e6c3d143f7880a101c56c4223a0a60fdc4b389f70d92088c5b58bff17f2289e23e8a038bfa4f8a111c22314064d645b64a038b06280a111c223142927de9f980c9144e27dc49f8bc32076216c548503b8de20f2485b8378962b033c2ee4a278de2163c93a49f793ee2854501d359140527de2ff82230b062b9c29189f7021a2a4a4fbc3c906f6048c513854684472f1411189858cae2f024b3c1cb07ca0ffc2008ad887ef26141fb896707da10142038ad913ee2c542918541089a2daa58acb1524fe28a258ad2c90a461504513c44d16d90fde06480d7290627dc1fb8a2715ca2ffc1f892c887ef032406b948313ee261458a83f726fa4f6c33a8a2887ef27a457382570cea0fda58acb1513d22b9c1118ee98cae2b8a58ac9f70a46150c0919287253e2a4a4fbcb2b1652160c4fb49858192035c4c2896707da10142038ad9178a28549648b1495b3293406481cb287241f401480e30962173c4444985a9062f144c28bc2950b11345ad45c597c6490c5dc45a18a824b345f142dfa12e0f8a111c67320f503262e280c905be088c60542df8b8a088c0648c210192171411182df0d7a52342d042df8b8a088c06482df254e2fdc2e0903a8d0f51f42ab45c58b8a0d341ab8687150a2a6c9c88a30950b088c34385c506ae2a7c35e82df146a0d3487f46879dd21a1c1118a4105be171435e8e9a94372a1456c937d143543fe2ff9446a13706dc849468784463ba42ff85c506ba426c4f98687240228aa84dcee905be17fc2e2834d0d7a511a774c5c506ae1af41118ee9291a2a52829c5c920751a36307868c93df50842ac45c5844627bc16f92a717de17149df85c5044627bc16f8a3504ae1724829909b077e4e5c342509b8b924e5c3e7c8cd07c60f9425481c30f9d414e35a8aeca077149c7d8d19d07da3ec2815d43f00713d160e583e4910311642ab45c593de088c54f89ef04460b7c0a9837f06f6220452685c49e274ab4a1f93fa9d37095c576c37106d6048c352948b0aad27be4f7859b05be088c5768e9b0b8228840db93ef0b4a095c29086a32865288651083e49dd3088c74dd497155d27be74d82df04462bb446692a71456300454a82570b864ed40e189ef15d24a4c254903b0d9a50145fe49ef8bfe27ba74dc223276a072c2e18aed152a28ac12b85d31d360b7c0648ee91e260efc79f911107da0f8c342823f0d6a0a0403085569e27088c2e18b2d12864ffc84d4ee9839621f454a4e9b95da3a6c16f8223254e510a74dc2df04464a9c54a4aed85be14a60a985288b8b0f2c13982632062165c2aa45a784c609cc01c42df8446032416f8c0b17b230842e286bd069a2bb45fb85250b4e45449744aed984249242de87efa35a308a2e2c2df044603246058c210b8a16865fb85a70b424ba216fc2230fde28d416f8a9f04ae4be460a47ef84464eec3f78a41292e28aa3f7d3bb04462bb416f87ef069a0d7490e91231beb149452c47ef84462bb49dd87ef18023ba40db93b48fdf088c57682df27764ed40db8ee927062a52343c6bd291917160e593b485bf088c16f8c170446305451a85838cea41ea16fcaed05be) (q (ReplayFast.packedGroup 6 0x4c0610581789a3b011c68e4e7b841604640bb4e15886600e266cce7b1c5a33640c48e149cf74a9c679818f1cf54a9e0c181851a350b1632f82c49f1b0eac90383a69f1717242e18bee9a833e2c6a084911f192c560658b14838307040f6521d8966136a8f1d3c71a1d45c67df8fe50dd23f9a87fc537039243fc88fd0070b7143fe2d985b50972072482c41c5838a16d286ec1c703d940fe81f8fad21b943c63668eef0d7d437609e837aa14700f403d5079875640ee08e86be9f5b0d641ad80389ddf0d7c7774f93941a28d42c08a1e9e27084c0d94eef86c200e25dec5c317793b4e2e985db038a07b2756c5270b92428a755d031007204fc2aa4dcd815e137a6e3cfbf1f3a10347864bbd8b922ef25e1c5c30b9224ea090c57502412e2608a81170d7d2dae08981ee969f144435049ef8a1e27ba56cc0a503dd2ad629b85b494f3145442c8b4e93df11242c09000926b0ffc8f14529844615cc4f782230ae614a453c835d156a24d487f4ab5844614a42b98a7906ba2f0c2b992a694f30d740e583e9287229e41668ad8926b088c2b992a70a51226e44d89348b072f942bc895c8a5314a455a921d0b0627f4521929f13e5160e90e903b26fa160c57f4a79819229e42f94ab5844615cc0648a759d02035a526c6bd0aa5226e2bc8577122d14a611185730a511f9e44d85790fcd24d649a857f16c5259e94f8ab8913724e42bf8b668fcf15dc48d452986ae03242fc85f30dc62a4493e81cb0bba038427e852914ea137a294c409246232ba1eaca1f0af22342111c0c904461b141ea86f50dce14a43f3866e90fb05b44f948179d5a33ac24a8eaa8fcf032437a87e7019227bc2c585892216205c43e90f11135205e06489ef0b1616244b388171137300457e859d12b5205e2c488170b12437240bd383145514a606482230d8a0f5437a86e70a5219bc06489ef0b12205c5578ab106ba226a4f7c0c9119b1bd42fc4817819216242c5881711ce2944466887d0b3a2a52466cab1155e226e4b39009152921f635e911f03964c2a402cab502da241a3e7d2a503d916860e585b887b30b6425143d587b20d7477782230f9e201487f822307b20d743e788051dde14a41ea85a122e227bc2948eef0f9e0f641ae8223100a16848b8887c900b032429781cb287200dc44d47cf9dde14a41ea82230f9e2904557825706e20dac09186a5291615623e7c22307b20d745b58a4d1dde0f5406487cf028e15542ac81ed100a14c423081c327f617cc2ee90b120f11f3e1ec835d1dde23341ea87cf1b8e07b40f981c326f205e43df895d0b0623423e7c22307b20d745268eef07aa371c2aa855903da1ad435c853108c21f3c5c4880507be37349fd4dc78192088c2948eef07b20d7481d83d50d8a05446e381e91d023b4c4028f130cb53b4e2a784e29d031b8c2fc4dc787d207bc16080991b8d3736159824e9b8f11c4a36867514852dae06481cb10da0f94a1c83e920fa2a442e78029257116865588a951f5a29ea1ecc2230d8a14a41ea8eef16d619bc373921d07b21af41a685a10aaa4c0474043d98192088c29483d51dde2dac90e8dcd1d0245c46e383d929423cf483581c30be61774070850509fa48c47694dc7828e424c2ac81f3254a4ebc9754b6b8192371c6e688cd0982177c5b58f93152217740bf80e1019e139428284fd08120d2c7df8f9d1d4a3c347ee8fdf1fce0c4410280f500d2023c9b5c6991c653e4e2f980c89b9b072c4368a9124f92dae0648dc7243a0f640a3926316d63e4c2f985bd1b9a46b45214dc78d7a154c88f84592216371c9ec52a7819249ee378935c9ddf032437883d50bf13a0654a85c9152a45cc53d489b90da49ec2dc468787ba4d3a1eac2230192162c29486c507aa226c343866f0dce17bc0f98eef06ba1f3c1f186b51d02155a777c0c903da071c2c581c302f221b42c483d9243a3bbca218dcd27751a1e44d822301921624953910b0d0d4a9e06483d50446162c2c492a70f9e1b3432d52a78192088c2c48529243a088c064858907aa0f940e585291f2643c6a2190dd9b9a40245214dcda7220d3c8048afe9137088c06485890a521b14091889b069a0d746e6866f0dce16841b68f9394ba29447988a949b9b14a4064822311360f546e681c303963e4c86e4eef94a2239c7778a949b9b03242c4858b06ba0f640a8836305020f9c83e84a9059e021c18982be9137088c2a683d50192162429483e503964a9c87f43d5844603242c4889b0d7a0d741ee910b134a0f5434390f103e10f5644d835d134a0f74111815107aa37324d2c0cd019610221eac52911360d8c11181510502154409180c90b120d7490e858b22160f741ed834d20fa021c985936b0bee1b8c26d93b501ba0f548a2836d13494eee4f98eef11a1269652e8ab113ca269454a53b587b24a6418b8321057d4dee51e825715554dae1ed8a910bba038494c530b8d7a4c1ca4485b89137088c06485890a52226c2f7886d21fe03244368589207645c497c52a7a07645c45764f13949a3c4a8b8c25720a628aa878d2eb0aad40ee558858313c93e4e2a881e92695228e26d80b49137088c06486c50dce19bc81d90f1080e101456c8f9307d243742ab84d903e52016451889b0b06201286ec55103d217dc86e84dc9f27101488f80c90b12162c36282c107be0b3c83e89f9006e) (ReplayFast.packedGroup 6 0xdc017802900421902792c58b0ab13b8e08281f926113a6602793ee9c5b017c2a94e1b8cea198a674c5052285339670d8ce519d1180616c801700121d8438b87051a72097430084470c2d38a608981170b69387e0fb81fd03f63b8a70dc1dd19d1384e4ab857917bd316e27b8c5a9c23039c03e46a783f603dc395456d87161a9c2b64cf799ee36826dccda71c3e07647164cf79c52076470d4ce99b8a075c6dc4ce583b63b2266ec88f100e095c40c4cdb807e01ea3bcc7550ef1335e9d4819503123a92669ccd3032a062474c4cd399ca062c6a94ccd8d8a4102664c03302ad33165c4815690fb042c0dd41af835e1bd42a885f8865706040bc41af8656333407494b510fa14ec2ef840b265a33140d786c5288e471c66480e901321bd420585df19e233b49c884e919a607ec0fb8ce919ba10540498101278e335c67784c510721c7c3c085190a3a006434c91e119ed335e96c8cd589fa16bc9b74cd3808603a411687510e8a1c5c04f84c1098a33bc27e936f0b3616bc9b68cdc999b03a4a5a887d013207cc19580430a76177c205932d198a06bc37a82310ea61d443988717026a336c04f81030bee449c6788cdd098a32f46774cc58bbe102c074832b008621f40c78f2504610caea5a81af10fa1bd42fc858929920cac37a85f7238e33340fb81f9198a4c047088e12999b00ec37a85f7238e333466494c0999b102c890432ba96a06bc37a85f719920cac6614cc9a6024d9ca5e432b81d252d443e81af0dea17e42c494c90bee471c6698cd709d201b4044840b0bbe07e411687510e9e1d5c38b87990f0233549e6851d013e028c022832b19920abc66653cd813207cc66b85111175335620580e903f208b43a8874502c6335c8e3816727224f3426084c519aa13f49b7859b0b5e06ec66253cd8ea21c5c9e6809ea99302640f989a2a98f13f49b754c58b36074aa61c625294952fe37a8420a1ab0c0c86a5361885a13bc2404e19807601ea0d7c6f50b1606d42fa81af0aaa0eec109936090fb1bd42fb85f90b7a162443e8b8b235a2e3243ec6c5296a1bd42fc8551208217dc8e381dd03b2075404c8cc5297e52d437a85f90bee471c2a885890b16111443e94c308be254c9ab895a90fb07640ee8cc526023864a608cc305660ee415c8cc910fa0b6466654c39256026c46854c183121f74708c4951c2152ee00f94ba998b386c70e8495198938669c893011c3152fe10780930dea19ac33694c108d600ac01a94bea983083c04986f50036007ca5fc1d30b9e0d1c0808935084152f6109817c9c1b38349e38ccca96b0af4a5a476d846e0b4c3b6487d90fa2342996c105265952ee01a846aa96b1bd4a5a80ff08454cb60fc818303ba010c996822ea973023417f82d3217952de3148235051152d637a810f0b1617e2a59c1d9008a027a4e0c7850e3d264e4e088b9044a264a8e0c0f723814c0608c9300a0cb014483254b180a20572a57c17d02f6032c911c01f010d004691184810022005c89851df8926477aa56c6e305e952ae9bc82bea30719f48c154a98b9e17c2657c935195e456c20e54a789ce146aa52c061050152865c4815ca93b3eb401c813906f5525e0948548a92b13f425b53a38d8e4e8aa49c6590cdd5136a26927e938b40c42a94991938a2642a48c679267a3992a26c3ed289927164e289c70cae270433c933b29214cf61f6933ca923271c32b83d30de6270420e83ed1cca27121d8c3b1214152361d891f6a91703e427590bca8b717fca2d8618a91301846f34ed3828e3b4a80ec4f109d613e480e50838b3e3b423fec3010ff91ac61f286b107ce0254373866d210545a607c9168a90f07a40e9513f80ce44fa9ddc03d020e075c07781bb277601eaa42c10703ee06eaa41c119197952060598023097151f6213848f0a7e114a706c18f03123832a39c5130bd54e76078807c9b8301c46e043bf877e0e92295c1050a5615aa884cea7273a35827e1cfc30c5e3eea87cc4f7046a43e272ec0ef044e442403d45459cba442c2e18544a8df0f440d954678d761acc1d554639a6618bc6ac545ba8da094416082f4a89f1b1435f854d06fd5136193841c9ef31bcc7bc425f8086097a69fc3051a7d5126057920ea88f1bd42fb4e8d8cda3a32927c669249d1d7610a875c9a7303ac69c528b8de24a2a68bc0e91a2d510e36586f1078650620b2c06902c903160fe80c4a1d301a4874521583f6485287cc62f21f20192a1ec49b008201ea3b2c7650e1e01e4003828880a7014c84c542fa8de104a1a3c347067e038a836c05f20da0562a10c6c50b2a325aa0ec051010d50662c786e0a7ff017c234435b86b60dea9fec2c907cd4fee2c585548a8704a42a153f980b6017c0f544e18122025c27053f3a4e6136a8f3c17307550096049809501a2034c8f38024a7df03ec05a53c7831e060c67253bf8c1a0994147835f049d4eee3a2870aa76b03442ed464d8c9a1afa9d7c11703e14e9e02f815ca07f00e40e3941284ff09fc81f53a386aa4ab29c8d3a31a1e4e9c667532da19a04d27c4c14726813e1622e85310aad3cce049809507d13cb60a180629e573e149968f2a9c2b3ee47e686e91f9d379e04b8e149ba308541f24ab5956a3e246f382d71e652ad655a82d305b2377255acdd105aa3cb20e4c1c915694e0e2ed85b6a6173cf46f882d91f39))) (q (ReplayFast.packedGroup 6 0xfb408d83e4817f0e5405f42a585520b8c65440bf823a046c0198c4b053202fc6d086490c9e1afa05fcc4b023a046c0198299017e36ac1528ca91b4a0b8e151950a853f07dc6c840bd85fa0b8c6d58033017a0a7c31e8298860f05c4aa08d90853f02f414f8d9906060e3a171d53501790ade24a9544817f191c32640bd85fa009c016800d1b2a0c3c6d580bd241a038a05ecd95061e36ac27f8da30a06368421685051b52009c1838d97060236641868d9d017e02f40818035003e00b49ec83df1b1e080c3a382e31b2608d437f803f056d45d60fe8d90a09307f4824515986be50c4a1f4da789da0c4439247fb81de065403d42c586160b12006d545001a369495a8da101be126ca9e400d9b4a00342738da3256a46346d0400d8ff6367410882151b1a36a4006855f1b4d00360068ca92a26003465492b51b42037c065954a8ff73694aaa9553001a32a43fd8d91256a3684a838d9500d607d406f80cb061a1c9c3aa91591b1a084c6d485e322ea08bc0c0954b890654760118086a2eb1034a8e5159aa0e36546d295550ff607d418691748ff74ad46d080df011e368c21c8482801b36446d295552a0e36548ac808b000600346c7820b041a36346ce81890ff6482a8accd911b4a5554aa995071b2a07d4aa591591b520c3418085e31b3a553403f870f0eaa103c11755578f021462aaac0f32a89554e31492b51b42037c24452b5aa0e365495a8d8d042236741868da51b2203dcaa98ca9092a13a437d862f1b56037c06e912eaaa7541c6ca806b1b4a4ad46c68d9101ee13a41058d8f011607d41088d9d061a1c9488695550346554c1c194aeaaab4ad46c682131b5215746d352b59b4a13a4a838d9500d607d46c880f70ace36a410a820f1b3a363c95a830d070e022c39290e9221a06040c48ca92aa7541c6ca80cb25a6554a15bc2b71951554e3a08d92aaa306246c8554f855e364aaa6c2111b2206246c6554baa0e36540fa8213042a36346ce880f901e3642aa4c0f12a89551e8de8da0871f0e3c6ce55459ce232a2aa1c43b0aad54ae27b84f32a5555060c4953f854a32a2a9ac3052a690a7e14f8d9aaa7b46f46cf553b842205faa9cc4e72a6f10a4256553585463662152c2a51b3554ce6cc82b91b353bd634c8ef4a077046c81d5531882a32c2a91c5672a45412627590488537366c14d8d9285630ac46c9552f80de03fc071552d83f60c0c3cc5529aa523692a95cda1231a368aa94c4e909ce13b46d08da31b56549e31d9272a5970c04274806d01f2033c28284ff1b52368c0478d9103fa178c3cc87a1259612342498d9f1b4e544c08752cb89d2146496585670aba043c6c695258346369aa91c17f1b1954860098286aa3f03cc03e551d9b320ade15b8d9a872b0e546cd45ab89fa16aa1c7c38f1b3535be0468d6eaa37365ca8cc3df1b1d545ea88873caa2b18bc27b8791221a120400bc01700c9544e0d58d9aaa2303e4187849518b51eae16987aaaa1f13a46d2550d860201ac89890bb046608e416894371b2d1cf665482b18562366a007c003001e1cf2a85cd99060a03e424a8c5b2a133654a83c2a71b355416108931982fa366c0d0c1a1034a32a424b8da6a5f736440fb92a51b1d452e0328da09ce30af46cd4e0b81f213b434c851d22960cda6c1c63925f5277e4ef8d73092a40024efc48d0922360a4b0cce52631257e7868d0f031a39c20c9c18d0326065470548bf9642265c0988a5c915322a445f89610256257a45fc1270252277a454c8c5115204c445f53cfa79e355a72fd5051cbe131c6d255058992130c6d151a781e6469ca5347678ece3072a81c4e90bca124c28f5501820a43a2a7fc05702bd49a602d86c30d8a49a2a7ec05f02bd529e26194a6a3f707fc3a4875523f606ea390c2350e4153ee079849f0a3e44f403d54cd80b65332a7cc43308d953de1f4820d07c525e645c89ad025625e2762c5d91d8a038a1bec5a706f906e608587150e8606e2a7ac58f0ba54e0e010803708d94c9e301930ca61f054c98944e18cd213826dcc21b03c11f063e08db889c3117c2704e098cd63822762c0d501a2025c04993829d3b09441794e219e06062474e4e17a61e385a6e1cdc31d8a076c71051e589de4c9a6ddc0950126479267bcdbb19ed53ce3a481bea9e3076411454ef8aa211b29dac0d52769497604a809324b953b693984de99a3117c668924ea9d7051c92b54e9a9d20b2c320521d88b24872a74c03903a2504aa73c4b10b9e16ca745c66b08ca3a2aa72c2f901fa02caa71c60d04d2493a1a9c353024a0db2a70c1fd2241537e36186ad0d561b0432d82a30ca1447617290e68f5b44743d64c71892a31c2455c8d311d604c445554dd81e603c464654db8d4a0daaa6cc0f90669535e151841ca9ab0aec2114c9f893a127c64f4c8f861e0c0464754d3846a53461808288a99f0acc61c543d81e650f2957d2af17b1533636186c52329532e473825712a553264d9812b12f953064ab812b155551f6025947c87f70c341c383fb051552d61e9922ca8b74c041d75411864e516a2d5c43f0b5612fa83cc3a70756084483c8178a7df0b2c1f451bb804246ea9e6c0f122654f1e24d8faaa753117c2a94dd1841e37429b7ceef28214cb6033932ca6db03c407a80f91a314cb6034806d19d94c262f1822ca1df103418190ee8053) (q (ReplayFast.packedGroup 6 0xa1c0c0838705350c6e7388ca9092a54cca838d9506025524008800d040a363418d828721be1c24195807e863708146c6838325f50c5e1688336862b1254a8f43138936397c8d384292a3e19cc384878b095905de0c0817685c70c1439242b787be106a158c4e9091a4692155cda11b2a0ac46c982ab1b565444aa242b1860201b4aaa84e500220034a8b8dab09fe14146d18da9011e0adc8ba87290f32431c384952307060b8c39e42ab860213fc6d185051b520adc047955509ca4b2c654803f22ea44fa152c24707360a6214dc1791b1902f60fd80bc837f10c428441a183fa4b8a05ec40d045d00461898da12a1e0e3c0088d8d05360a946ca83131b420cec6ce80bd062e0c741928d991b2e36ac04682390dad02f618a80111b1a06fc0b6833b1b3a0c4c6d08069017a1c9438682ab054a36540d08d8f017a35bc1ef8d96855711f403f9544837f0aac6d482b1063636ac0df8505225e0c8a19dc3131b4200446c682a51b2a01a405e8387063636ac0df87250e1a4434191847d0e820b8c39e8d92864702f415290eb1b290c6e15882a51b2a0c4c6d080bd0c5e43ac18ac2ab1b5206846c78027005a00340478da309fa16bc58a80e285630aac6d481a11b1e003407082b1011e368c183c5af0bb90ac61528d950022363403480bd0e4a44341588dab063e42fc6cb42b18626368405e862f05150a961558da9054a0c6c6cb83231b56023405e83151b3255240088d8d00d20c846ce82050e561e7c15880e1001a1772158c1a11b1e0c4c6d0859b0b5e12bc6d142a59b4a0c4c6d082b1054a36aa158c0111b1a0ac40b5816d071e01a405e8103037e1c9c82f8306856354fc1898da1002236346d2838f017a040c019833b05360ac219dc3131b4212541558da90342363c01a800d011e000c6d1807b09fa16bc25b87130baa13043c085df0a310ac603490e90e5644b41c1879700120a6431487ae837f06846c78035011e06fc6d142ab8022363418985671b4106fe27f81d1097d06861898da10022363431e83131b42543c01682ab1b320684013800d2a920cec07180111b1a07fc0458069017a040c3918745056206fa155c2ab1b56541c6ca80111b1a07fc04583131b4202f4081802d001a0c641c7833b2a5e32a46c88da5031213a46cd856721d236a41c183872a62367219dc2ab1b5600446c683131b42141431e42b18b362c520d0d549055636aca838d95002236340ff83131b4202f4081800d01c20c9418f8d9d1b2e0e1c0d0833b037e13d42cd85dd1b510aae1c783131b4213dca838d95002236340ff808b00d202f439490c70c8a0aac6cc82b100ca32a4003816d21c50aae0088d8d2a0e36546cd83131b4213dc0ff80bd011601a439490c70c5e0aac9bf8d928c8b0c4c6d084f7002236340ff80bd0116541c6ca862f21d518f62b38da88917102c658433b802236340458069242a3642189c33b0626190c6ca43138022363414d80111b1a0c4c1c38d9d017a0cec314848b0c7a0e0c0068d9b0c8a366420a84088c8b00d428480bd2a92122c19d86291ade365c0088d8d06260e1c6ce86452a1a022ca8c46459b561a646d2463d862e0c746cc8d972a9235ba245c03509ca120a19dc035090d0c4e01a848723b614046d480111b1a13941038da52aaa02f427d8da3011e01a439490c70c52190c1458d9485c701f40038286853f363414dc1f91b2106863a3910d047204761c38286802300d414d8dab023a18f4008829b1b560c646cc83231b2a01ac08c8d8f064a367418f8d970472552414f808b017a040c6cd82bd19520b8c0c081a100fe3644384870f0e2210343b587430f321d543bd833b045e0b1c0df84ef1a610b8e008829b1b560c8c6ca82e3063e365c85f8383001a05f2171c011053636ac1918d9500d604646c783191b32552414f80e1011602f408180350ec244343a2864d0e490476008829b1b560c8c6ca831f1b2e08e418c8d992a920c946ce80e10232363c08e811b017a312c31486451b42193c3a582888537004414d8d9906260c546cb8d9505c61d8424586292205122e171876100220a6c6cc83151b2a0c4c6cb823922960044070803509150b8e08c8d8f00220a6c6cc83131b2e0c546ca8239053e038405e8103006a44143a282c7037e197c324429b85c6365400883211b3a0c6c6cb829b081a364214dd5490eda0a6a158d5490c5e4e3c15842e3aa56552414f806b0232363c04580bd0e4a00440708035001a120c6d0862f2a2a43ac1c19318853f046400bc29f1b1d004608e811b006a312c00b8011090a368205fcda30c5249ca008d2b51b5600b4013800d002e038c07282e31b3a02fc6ca81191b1e02f431784f700214ad600b82e31b3a047408d8c4b1b0646c2008c29f011643ac00883832a09080e1c88d9a802f0e3c1718d9d002e366c1c892fa802f139405f8d9500d604646c7808b017a007c39387290e4a1d248638791256a36ac10184fb1b423694317801709ca033c24087af092632a4a928086840704646c7808b017a139405f8d9500d61c9c3a492b51b561c943c880cf05c63674081801f1b46080c6d485011b423694317842d22921204654950502e6021a95ac1030a0a13fc6d482031b45193e10080bd020600d46b7864d837e13bc324c59b097e368a323c5b5097d18f69b98da0871f55546d242e38232) (ReplayFast.packedGroup 6 0xac47e5910d0eee0c3c128828304323f7426a80091f3a0afc07c8699062e3a6210cc23500ca1da43cb862f05623f2c02d9055221a1ddc3c0830f09ee10b48a48ffb1abe3e7407d80f91a7e382c89882191e19415611a80650ed21e5c3178089011e22446f88fdd0caa3f7c1588fcb1ff3016c21984d508d50026317937f21be1c247fd8009062a3fe27fdc62f26fe1da43cb87af1ff30aec6af4d2181d634826bbc20d257135c620c86e69adb16bc82a49df861e44ea324c64913be125c249848f1ae119263248d6d093a12646bb4d6d9ff2127c6b646498c923fea40ec81d1fa5515e35986bb14f147ce37991f2a7a30cb433d869c954f40e40644a9b8a2a4342535caa71536170c5354aaf82da3afa556c6df1e1529ae5358aad154e2a6c28a8aa71ca22a6a14bc297049d2a9e557865727a216f455693b1154d50ee2c48554a477162c91d5431875240cc1f253eb8c12493a9e8c5f70de22aba93ac6c924e9059e0b5816721b14ece36193b28a87148c2a153bb8cda48ca9d1c5fd0c611926324900ca41319ac1a19208a72b4dcc614868118554dce33a8679184d38867108d548dfb3c4475481891ac51806044806701ce4f4212dc23500d60b6402280890ec2180438b87050dfa45f41a9825aa27713dc317913aa6b70ed4a4e814921414c7630186810c650b8604d82e0925f1bd497a41218242515c5ae857f125d4c662a890cca5e3017ca7752dda5ba279ca2c942313b9065e0b68196a5bb516496e89f5213a0ef437992f10b12526c50252f193ba048c500909d0ae636d296ed45925ba4bc450089dd10b6230297dc1cb28714bc696e88c10d964b8c50286f10b124d6a971c2250b864c7296eca0b2886281432b945d140d4b2e7798e89031234ca961c2bf06420a6295ac20d08110ede1db91f6a3f30f3475251f58792416a8f9c3c923cb0de435b86e0a34f17f498d51a5888a4d324e0c04708a6270404f51758d024582129c25316ca112c5cb50e9a2ea48348745175a216195c8e9514b8396177289fc1f9045143a697891e0a1cb063c9dd498d824e04ac4c650e38f7a184c83f802102ad43462bd9478a19b017c87b846ca17f026416a8f2a9a4f00ec02280471a4d417e21e8482a057008401981589ce3299c72fca5f089e29826e6c14f027a1a326d5c05f23a936a61bb92c092f325e46d48129026223826d4c933024e2a0a6d2c191238243348da4da389e24b0a6d0c1ef00ae07b26cfc05d00b207c26cec08f23c90df61e5814d0aaa1af4298853306f9366e8bb91b107c536661e692829b2f0d549d1902a9b2b490413d84ae9b27044c0e94d9180ae02ca0cbc127032d2e7e1db90a094f310f4243485994f221645cf4d8f83964e5496e81ee838b17440e24d8d888212f26b7d0e517e509e60a78278995311842ab4c4ba91a01741d8495f84361042407c26d0b8d1f3e33682fa84f309e492c47bf8d36431426193568f7b00d401181568f731ee4094812b12f51ee64d88127150d1db63b689a9024e29f23b6c129025625d23a5c9d9024e2ac239ec6e308391bee2e18be88daf170c5f6464f8f7a1efa326c6f5083d19264ef849b1af1191637994d727d518f666b895e86d31a942fd845f249e0da42ab433b86ba0cea257c66b0c4d0e5622284a528910e3e3e781ac867749242d08dd128750cae10a85da864709e40aa837e863f19b406443138dc6136a171c66d1b990aae7c586ea853f06040ad93908407044ca43417781ea0b8a080c1dd21dd02fe18c834a815703dc8fa401780b6379a008c091015640fa007c4d525d50036a848d9b001a0c0415c8d98801b54a40088017001a0234045951a801b00346c6800f1b2207e46d280e5019e39c465480670f32438c384804100fe367c24a9546802f005ca84407582e243448994017801a36346ce8205001e0394738880f195100460068d8d1ce25544654400d801a003c7388100801b0044006817f002e080c6ce4017801e0044006817f02f206041c180e51ce232a400b8d95061a47e4aa74017802200341ca817e801f005c6d0800f00ea14048ba8da880eb003c14f8da50556005c6d080752a66541c6ca83011ce232a4008800d02fe0e0c05f870921be42fc143828b1b2e001c314809524e6175c0718da31b3e0c7c1898daa817f369400b8da11ce232a418d953c801f369415580171b4254cca838d95060239c4654954902ee367c020849b227e003c04780be82ef005c6d08431002e36842418da50556005c6d095332a0e3654aa4850309f636ac6d18699011e121c31481772a1a367218dc0410936547a0bbc2ab2a66541c6ca83011ce232a4aa480670022003489890eb000e0e0c1c390e302ee3632155d52b1b56005c6d0829b8c764b5200bcda508e654cca838d95060239c46549549001a5444155849509d236ac37d8629002e365c04a831f01c601c46c6829b0f72019c3cc8725227e1c24886800700fe05b4143429b840a0c8c6ce4017aa0e36547388ca92a660c042749549092a1bec31495111b5611cc155831b1b3a0c9414d83231b1a47cc04980168647081c8e98da88537541c6ca8239011a13a47388ca9092a54cc180954900ce004400687990e4a1c24886807f050e06040b6829a8637541c6ca8239011a13a47388ca9092a54cc180954900ce0044006831b0f321c94384910d00fe)))) (q (q (ReplayFast.packedGroup 6 0x3bbc1d5544588b25112a95d429247d54a61489386aa3703fc043550da60207b2a82c6b90d7a5432a74d37903e54ef69ce93bca05740ac1bf516d869245b200cc0192a5520ae00c882aa9130064a94500b8032402a82ac01920a948f600c923c8ef300643bc536f80324dba0b9c01902e5504e00c951a9aef00646bb535b80324d6a1bec01906f9365600c8d948d1b00643464dcd803237326cbc0191b2d004600c8010802f006400b5411803252229ecc01929d143c600c90f0a48300649204ec580323b128b6c01922d9271600c89c48c830064320434780320d1a657c019195d379e00c8de684ff006413f4935803224d2755c0191d553eb600c8fac9ddf006477745a78032169a9e9c01927b14ebe00c94128f5300643d4468f80321a3a8adc01922b54ae600c92b8a3c300648f050478032411a071c01901c500e600c8038a0630064818539d826204a446b5249889e2432907d3010751442e1ab83cb250540fe5c68b5b0f9640fc5bc5107a07214a287cc131214942de47a8a52a07f144c800503b86865512761c66d015e0be275ed4110d393ac625390c49cd74f4c5ae4dc18d82196a429c6bd0b41213e1e5905a907f14142ed47cb96ce0e345c0454586ca0d5c0ab41398272058600c884e80eb113c5814071859602bc0388435087e483a038c019207e00e41ef93ae80df006441292490596402a015c4590aa5009e0788074803740ec0bc4019803200ac885801b079201c41c0854523e616242b98123214a20fa00dd10b00560f4c00d85452216009c0378160803700642a2910b0b12009c00d87ca90a312447ba40718056442c1e98070909b0fb48ab40718056442c37990b680df01bc038863c90974a5c0f94849884e114a413c42721f1206e1e3864c84631bd4211422b9a1e35842f18d5c817708c405d822a9013124478c40278b1e370200dc181004e006c0ae884c8ff3054c2ab47e3a1be1c249ce40d98216036206dc59b096d03662cd81ba80e7023c0458e6a805700ac88586df00e500ae00c802b1096195c429402baa0a18a4aa380730032036c06c80710056006c885816110920f341e082b9056617f4428880910364a3412b82590ff255240b687e32a8a441c34884b908d619cc75e8eb11d8648046a247e39012551c0b0882700e201bc013801b0fc55526404954728be0582a82c65922151f8e3f18157024e541466c554780e600641eb8852aa8b02bc3e7554382464292aa0c1fd0451429e0a985570d7a0dea039c07322152136038806f035a4e440b04073904e2134038807300320e941f6806f0cb2195c424884b251a094485382bea64b17f42268616909b4c94413801910a24f6c33a884caa7f1b24370553d87c21afaa9cc3d121594a060a692810d7a155270bc3c7211936de6db8e169b97372c0ed81d91c55372e00681d71b9554d62e489b4a1cf1ce4738d11b21cd370e7388a8114ef112453b4db79b8607740eb8db69517170c2e48a8aaa6754cc6f780f91bc154ce07580ed1f35406e27684f909e6406a6e7c2d31b9d54c621880cf090554be2bb8b209b7b02240478dbc8663022c19841a18bc60682889c4e7098a146488980a0aa5740c42ab55298d7e402e29b853500713b1e27484ed09ce402a736c4ed0d32147a3e8c7d129fa189a388c7110ef61dd2733ce6703ee07fc7364e679d8e399aa92c2072915304e6078c128c030614300552389fe12e2415c095105545ee045917a8343139c07b81a1233d2f565aa8b95089a2eaa3fec4950ff9230e46788cb17aa230aa90c7b9117604c44724ef589da3bd2a8dd3d924f9546615a8d5caa2f00f4077818f00f1545604682ff0e49544e5bc857d123500267f38f3d1fbe3f540048f68aa230ecc850523d8d7a14c429985a72479543e13884aeaa1b417c328550ba7521ae492750fb8782260a74ec0991d3943b669c90ed21f5542630484ae9987062c6615507805a055aa82c21b0326331aa81c0350046057a8cbc061232d1de6130826f00710cd607a83350ef208ba3b6c76d125a04c446d54c9aa06532409481271511540e49c88bd0262239a3a5c74b12b953c618683091ead047611a825b023953be4a48909043e22eaa6bc11b2a7552ce29394b2a04319546054569a042162c2c6918d0906140491f857308e6149c7c58568a96717242b4502189064634280923f0b1a2dbc241918d0a0248fc2c6858b17de1634a59918d0906140491f85091802300c28a8675204152ce241918d0a0248fc2c6858b1f154dbe09d814b007105ce0b9936e9ff707dc7fd4f5b8aee3d6a872c1f721c90476186811ca93b03dca81548781d252ca8b4c4ed22d143fe01990fe8a53185429442238c2a088a9c6c4ef271952162619538a8af1ab4a2b52758de649d2a3cc1a7283941960cd90649c33039c70c4e1180763842a2cc1d729090096018802480a701bc0294ec189da3b02954c0eb25514a9e2c588cca42b03d490a50ff803e43fa0c3c187254d009600e8024a87f0d7ca1f520b8862550a89dc5c316d142668c684dea0ab017484c4ffb81d253c2705c15702b6017c44949f789e2130c2f1862d13ee44aa1d1c03502f60e6c1d1843c9a7f0c4c2fc43178e764434a90920a843301a41028728801308640048df0843308d403290df0e12011418a8d5f04b60aec7ce4009846a01943b487970c5e) (q (ReplayFast.packedGroup 6 0x4a820a4c14917c60f1caa18820829305242c692808293150c0a4459d9abe12447ea4149878e49dc35b837b029247cc37981812a723664157829d056a098c0588f9d08423da46af8df1232650dc7c845438a862d8c85281232129150e32c83c70de6195c2c78423064e150c6128c1f264a2f822a1d26b179a49c460343b186fa0ec48eb85731066226a1d8c37d100a0f1444f83b10b3a150c49786232ace058433785550aa611648238a628c47188c3108a4d06f1150e4eb895b0a862f8a531c95b15fa0d6c531459d93ae256c60a821d1e190ec644f85950b3a2c74a4683b1189615340a08d97125e188c32d459d95fa1654ab3895b163a2ccc2ce8c009667227c0b08cae963b30545c58c2b0a2a275c8b7895a932b1134483c5410d46185a419c3c90de61b8435b837b0d6a47cc2a9814125ea189492e956704c655ac22c866e900b0f2437983cf88460abc82d437d96920f3c584880506fa15ec599437d906615dc1be8b1c900b15fc48343cf968e1bc440283cf0b1e1b843648b41277920164ca8b470cb2241c5848b3b100a2c742269496900b1bc42c492a3100a56b48fc4b4796122d1c599851528e13e9e7d38d1a99a3493c66852ada5d62c542f9524f89c2117c3348f8509c6016400c94e30162033c25f9074a477051c91d50f1a55a1a34878522f89c23344927813b02964902420c58b108139062c88f68935b334422f94e304fa006203ac44b00e914b629689ac909f09d442749ada45e4314912830b1c810fbe4d6847d133505be1f7816f07155706222925aaaf31384a7195792751210633484e108be4ea44209578a6bf117c92d523b83e602a492b923b0b164d7a587cb19160e414458755bf86b20dea88fc52f223e1c02adec87f2b7748a43f550ff928e144c492498da1fe072ca2848ad915a263447e55b982f64e42ad0ccd1249e54b60a8813f248154869d68de705c552ae32a82710cd652aa3dcd5210f7224da9dec3851fcd2e8e28a8ba2a73b40b415f523da73a4ef44b847f9a47a1fe2341c6030d0611fc31854ab85ea0bec81694aa838305ec0e0817ca9af473c2fb4d95a68e365425786bb06454ca6243843b0aa50d6635e835882730d5c09c41cd805a07327a2d40f1e8901be994806e9cdb03e473651df81ee477a984c0f7261152d637994b4a1ff00d487f4dbd811636f28fdc39929ad2206298888082cf01a40b34645877a19126cec06d1b39365e3638d969deb042c8fd4201860a3bd20dcc201037142fe19390bea66b03d4a9640ab83fa02aa90ec6e32439316e1878c5aa3bf13a48ef530983fa4c221fdc20507f5365699a8d94a7b3503c9ec4641a81e190213fc27f2b4142ce157823086b746141ad817a995f0d5c85986c7195d56de35a9504ab6b463426d55b385725512a03d4f7280d40168008fab0d324012ad8d19108df017c237491d889a112c48e4f478d7e46442a793fe9b571b1c6d58f4723a934860448d20995f410465794e70cdd553e131827306ee553a2b7c6e90add56be139805f070155aeab885a707010d661ac957119523eb2a26c675289a1a72299d56b20b505861e286bd0a6614c40b055ab852256aa1c7c3d1071d4a561769294ab5b05ec8c285330aa946ae8d5841e920706cc481953a82730f2c09c8820a8df0f2c40d8ee7042251baad5c2cb049d54a6a94903085c30cbc17055a9894a4932ad3c3432ad1240e0da8111036523c647883f1120554a61659528ab4735b4ad14be78b862f9aad2c1c70071073601a801f0c824ebc16481cd01c5568e6e8927c8df7172437d549f83a2527a7a2d3d31e8956861bc8381029e3eb295ac35720b6568495a906aab430d5c82d923107c5567e02e8038a0570d64815559d836e0792acdc5a724b15666067834aab2f2e240ac55958a660992ac9c3fd0835564680585b2ab1f09d42e3558d868608c2ac5c35d12b109de335904084cb09dc1328038ab1340c4ac3d36f27f5561628285f6ab07264c10d821f128d56062329240aaff357c725818f1e1941fe83f8b8897cf17245f34cc5a1c633121c8c39107551df6065877caafb1b1429786beaa6b01442ab4407824e54d2202c405080e038a1c8c355072205e4088837aaae30554ab8557baaf215542a9845926dd55e6298903126de11842ac55778c221ae4307936f0aa955d675181891ab9483e1ae920f07c9050e0a181ac9c5b38b42aa5573842a038a5b6d19d16d9411e0a09046aae3050401c51e786c2479aab7c5cf288d4d561fe83b926a1419e08883aaa08f169ca4643b586aa4d541da904706f132be37a925d06ae419c1e2906b039e42b4657556d86ae419c1e2956b84e641ac4108e6b822605625a6ce6b169955a61e88230aacf0d5c1e29282aacb086c9a14ee383063b8aab1d4bd1d4944ee2e4913aa47b4c3c91e555d82a64c3caae5561a2ae17d2aafc0af03dd557691e8554aab70d0ca5f55598cea2e2aaaad27f17153af633a8ebcaaa700fc96343afa0660eba1bec58b06f955460938370832f08742be81969c17498c44994bb1c15553e818855490df38a47054345843621ba19ec33d068a038aaa6cd9105e551a636286bf28d2152c26d554b80b64a5a747cdaf1cfe0b5c7474fc7aa963f1c26284c31bd13f1e7e384c91bd9552e6f78fdb098e3f22aa4c46b00b607ca780d42925f9334e6698f00aa8f) (ReplayFast.packedGroup 6 0x2016233881d16cd1f161a290210f8a409230ec8050c391f160a2910b20b6213c92e813906ae1b1c15a87c5087a1b4c24480df1dcd1f1684684671042048c82d82511b02192481f8ebf0d46151c3e28805161e4f545b84805a51a113c5ea47c593ce25fc55f88050f8a2ada75fcebf0c322dec5bf93df157d40fe5b08b6516064f7c55c4d81a11a20840918573214a119c40e8b4d1606266c6c08b5ca04b05141a2884f221614e637b86c70a71408632b925d068a04e44278fb5006a00dc82d908d06ae1b1c233859110763fcc7fac2b51d1e19227f9c467207d37c615a8df0957b539417a495f92be2af45ec4ff18e724e727f6d3950dd93fae37885f49f6b09cc96f4fb3a72a2d149ed8af89f5f4a349668c26957b11242268bae92bf112c2268b98878f40941e345338b8630421a2cabd06890d6e0b68afe868b14cc1a28a7506ae208482d82730a660d142c4815902264a0c83543458a660d141ad85f30b7a256c8d6895c86b70d141ad46d193463ea44af8b0c868b16541a286d112350d161ab88211c2e05143688b0d13460d145634fa9961a0fc456346d190421544368881c9f03037495a46d19042497482d82632ae20d5c36386d108793df637886e09ad73fd46b584951fe51b4631f86ce8a6749742998357250514ce36883570a651b460a286c706ae416c41092b504c609d413981412ae2037407090311d5e1b4401585db2a551b467be9365096619bc91986d10ded3df62ed923e9ea70384acc4f4f856a192275fcb07160201d430d4a6394c6343a75dc6e90df93ad606e80cb06953abe0e9927c9c2f39ec8d183e49c0f560c4824dff8b8630525edd3951fd11ed697c861d0f6a4a342278bda9be3240c1ab83e5254a06ca6b2c5d31f01354e83b85b49aa3113c5f24381a5a6021c02883809a97069c043424d849a2d725c8c44b089a2e4269ecea31f7a0e1c7b34805958a201455b4d379a6e34f2494c9291c0d312e6258d4b093a127c7d44d4b9aa212646a54c4b9be2354a603c951089a24da425c55120d90f261e48c070922126c7f843c99fda359424a8fea878b22f42c289b28293130c5a84145878a2af40a48dff1c2e212c37981450792312c757859298974c3c62590a69097385c42583c91d5f42cc8fa484b8292385c37981451bfe164c37983c902a64bd485395af10963d3a70bcdff02921b1c1e28e1725e61bd411881450b2a054c85381f32b5e410462592969c2f164470b859699e73afc7578cf29bff05241e288cd1aeb416c13680c886b70d6c31e4d679d6a290266bcd531f6612547d74aaf92362b1c55783c7971a2d6c2898b78828b05141e34149878a0522657d37f05120c047da490d92322434289891086ff1af4298957106fd301e6b3848d1ad105260a48abd856a416a1d2d301074924a624f84951bfd24866038f52902f24a44a48511124120162898abc8293052482d43cf9aea34ca1c8c817195e0e420a4d0b30292416a1c8d3e519d905260a488051ef905261e78e171d760584612829d07220d6c0a4891b16f2335c90b4149879e385c75d81610292309661295129fbb154c27090309d770f3c70b88050b2d2e165c28eba90673eb441949298a1e145449441618de654fa0a4c40b02c205227c0cf8b1fc93df613a865a9eeb463440e4d379a6e34ec24e8f749a6f127c24c8d3693df40945dd8be513de305a7a9cfd5273e357a6bacf63092a3d9a11ecd75047a35ea7a7c3c9163934b66968f53092a3d3a7bdc05f08d937c69e38fb2878f0f1c6f8841e9a7b34f47bb849b1f01298e5318f0a9e2b3c9c6e982d71ead226e69e8f7d092a3e02428c8511e290f3e2058367079e226a7b9c54917c53d6e01a802302b1100e31f905e87230d5436683a708060d5436683909d6b287c9ac8a369d1f18fc21e905920bd37c61bd91fb03592146428849b092a3dca428c8511ef5366601e803b001932be24d84911d692d1e961841c963b1bcc2114161879e20141e28160907f17245fb4161968e1bd4a6a81608c4705b47474161968e1bd497a81610c46357c7ef865b092a20fc7ea4161968e1bd497a9567163a20748c6816109ba19bc13a905a82c31bd404881610aae055485680b0963b1544410481d903a2c749e58d5c9897154422c95be968f385c5a38c258af615fc4a5465f9fc63f6c32f8f8e980f301c6ae84931ab1301e24b90c0968f0f1470b859706fa18a470b883f1faa4e7c6af9379056a0aa415d8df11e7a3da47ce8b41846a096ca68483fa31a18ec31f8fdd1fce197c7c880950d8e20fc0b083570d7d2cce3349232907f1aec3078611106755c41bd43cf879e20ca2cec59d1f9520ceab3956c90374cc45b243cf879e206c1f68833107e49fc5c6483f9036457c1e3883317ca2084291857721a520ce1e382310dea510c2c791e5055a51ba1e7c3c7079e20ec2c88b33168220cc5bc86750b863f9c7f29137107d20ce4198bd126b24082419cb410b2220ec4194b41971a305c7ad8be49677143c5dd4b33878e164441d837c8daf172436b43cf8de60f1c1e74b1da78212346ab4a6389363c12526d3b71fc1226e0a48a6a87630de41bd805d20990df69ca93bc82930df41d88e170292226c497cb8b0aee2f8a44dc5731c2e0f1c379909d23e64bdca37889b16c615d45ba489b8aee15ec5e648338a2a3f7a2a1c5110892))) (q (ReplayFast.packedGroup 6 0x253a0a9c0e1053104be09c82bd025d053e33a8bb8825f053c1369259029e09b4097820d0272054cad98466829f04bc106813907960f340a282b9056649640a984670b2a1f9c8c2852906b6254a097c12f04da496409c820d025e09b415c9545079a04f40a783730ff20f2c363925d1b9a56ac2ca8e8f0c922e045c58b6725c22d6a097c12f02720acc92c412f841a04e40a283cd0ff204bc1e5823886b7088c6698c23167e0cbc51b423986e61b1c1ad82390c9217cc163cb8d171616f48d642398ae6088c51b82c704710d6e31f843d0b2a0dfa163cb3f07e22bda148cb4907e22bf211ccc2325922cfa106c1390566496409c83cb025e0a440a283cd05720acc1538595230a15342a8814102aa0dcc31486c724ba1a34a27863f078a166410695ab090a110c252823907da0f8c160885107220e1c57e924d15fd08e68c2839107920fec4d282c12a9908368c2854d0aa219bc3738851072217bc106838713122bfc4f98af7159e026c22593dc841b46141c8885107920e3438085b3041a129420483fb05fa440c11c8761220a0b1c1c085f526920d6a1c6c3c9230a0e44757820d07d20b048ce838d02da2ba21e2c1450c5204e415c82b3054e0a441e683cb025e16542a8854d06e61b1c6c1815502824974346944f0c7e46141e291810cda0b0426d84a50a722e349268b8a8a730e441fdc38d06b649340b68afc878b46142a88141078a0fec48d8b8d161a2b1c5c58a0d065e238a1fdd18510a20e4429c838707f6262457f89f311f217c610d823a8a7305541e489a501624d2c26e84b32b4617da1e2c5511d5e42d49a58dd10bed0e364ad85b128da254a148c13905660a4492c437f890614042f94291828a04e41e683cb025e0ae415982a7078a0dcc29c837f23760a421bfc155268e497431486c706ce0dfc4028e8f1b0616641c685f1113634b466b933f243608d465782d1134a1d848868d6b0e0a1ddc69587751a3517c61c689288a73051409c83cd079604bc15c82b3054e0dcc1e28155268e497434686290d8e0d9c29c8037046656ac12782c10522153c3d48d830c7e17c45c68b811f6e2e2a2f8c4c10bbe0e3444d89291a5a335c85a8ff9195e4db475787610ed2166c3cd87810be240349c690188be33b1c28e86991b161ff480a438d871a15fc2d8c95b0cea257229cc37f005655c21e2d02b06e61b1c2cc853912be253c0918d371896192418086370c7618fc90895970d7e015c29085f1078a16c44a9893927ee24aa2f8d0011e9237ec80292a91ffd14e62cc894f0a7116c62c28add2aca2c822ccc6d1123514e632486370c7e14e4acb8b890dc619b402b85f1287232f426e4539ab6a1922097c139079a196c09c82bd025d121692e95712b350a4609c925d2a9e49641ab9347028a1b1c402829113dd04be09c83cd028a1bdc1e586c705720acc153853920721bdc36386290d1e2a9c92c902b06ae1bdc553894f1eb604bc2cc94391cd6044c02b84850b620f7c55a8d67141916c61f18df91ee23e947a182cf04b608d44278cae890b50e437b8aa707da3ea41f182cf01ba0384757864909ba16c4242468f8dee1b1c55386290dee1b1c1b3925d06ae4964919934702aa165c61289ef088a153c26c868f1b0618fc4948b8b26ae2e024f7c55311261ad475780df226e541229cc139079a0f2c29c812f0b32119c7f989ef12be400229cc139079a0f2c65f853902720acc9a382a7057218a41e681450dee0f2c363836724ba0d5c92c8e17064654a43468d830b2e309435f8aaf0c7e24a46c886e7019a0baca034539827205141e68538997f165caae49299a5a335c44d8235195e1d843828929008a45fa494c929197d35bea7c84de961f48fc5e149c5921e4924489494f9eb63dea402c15513891f167898ee68beb254c4ae934912b50e065d78c23146e3fdc59f4139900a0d5c82d8263104204e49428e17028a1f14091827525064f14363906b256a4bec0e180cd01c20e0432d86f101ae12242ee866f0bea441c2b98b0f070a244c49e894f12a2253433a8f94961f0e1437e84bb25de35ba4bfcebb2211201609c865706ae4f1482d882125064a1432a8263230a4bec402484f81c2450c9d24805856a1f9c2ca863d12a624e44a1946112351f166ba81388c3b03848a644bb9ede3e1a1a2c023006e025ca4484ba85c337442ed4139a4ba0d1409c80350f8a05fc170905b056a06ca1c6c38d0926127c6be438d9b0e125c80842e185c218741c6925d068a04e40a2803506ae1f1475785350b6616f44108123211a442c7da85730b1e4ad406680b109ba11147b986eb0a92448a3e2c145068a442c7c0461d871a49741a2813920b6442c0a287c50c3a37c23e2c03506ae3abc29a85b30bb6038495a461d868a423430e86d30b21187692e83450272442c170838d06ae208485a86c7232213721c6c2e124ba0d1409c803522160d5c0a284b3256a037475742e18f8a0b841ab86c724ba0d1409c843d006a051431f861d0d9e1bc4244838d29523aba30ec58f0d9d0e366e885f285c30d14427908d08ce1f1482d8251028a0ad4170858f0cae192481f861d16f62dfc55f93df160d0b8682d82b5068a213c846846722163ed4128925d027200d401b882106ae0514363865b071a3fd450689a316b62c341708b8c871b048c2b98467100a20745c0838d0a91) (q (ReplayFast.packedGroup 6 0x196a6fcc7b90cf225e26f8cf4b12f137462e98385170a44ec7f44dcd810e043ca9a4dcb8a0217da14bc2cb052d36fe6e58ecd1b9636fc70e423d847a400a6dbc55308ba4dba11ec23d092a126c7fe4dab8d723a2c8184b538b8650121b9c3730a262d4a6cbcb7108fa30126cac58b2b1240c422e85529187051c22f8f249183230c4604d8ba39e49cc243843b0b65361e9398df509b5204e36588129b03193432c8d669afb11f478f4d75970e2f7c8288bb49ad71bd437585bd0bed359e9ca90c89aa715ec28794709aa301048904d378056542caca93a89a5b56041d94d1b8c3e0eca132c43104c9343625d86ec96c31b345b04cdd93ae04c45f14cd797be04c44e94cd3943e04c44b54cd185c6129477e48138de2204a65fc67526550e569ab83950cc132be2c695770a5e502247ec99511f932b63de920a805f024400e802f012633741408db6993b25ac09388d08ec71d8c537464586ba0ff43224c4b8f7a22025d8c44517612f9e0a893f90aad2f5636586c117231ae435e9078871b4c041c68be694e311345384a3f9222517448c4a3180563aac23081510ab1007e00f8e2d0d7a3e324ffc4670b2228c23dac58120dd093609787b504a61f9c2fe8a3f049a18648798b3b140252644ff4b3b84ae0cbc5294a3fa8ba2e423dac12f0f6928c63d4883b078e400205fc697017d1ed63da935714611f9e30a8bd5089e1f9a1e3c3c7182e2cec5c64a3194d6095c5188a3e97632ec49a68a3c97cf14bc6a94bb1910a4d345554ba38a2a3d2a5cfc05d050128c651c945d14612d869e181111f192ad67ae8a6a955f02b400c4a77859600a24f7c66d04c250443bc809109bd2716019835f051e3e324a7c2bb1aa924a689e807e9247011448ec0e923b124367ba84da91c7071c1f4489ba2ba4d82437c4830a02511a428d0a9010d213e07c80f11ab920ce07b911490431654466480f8c9a202615c94be900b0ae432641c58a5e07123fec78b233d1fe602e91b702ad1f9e2258b608fbb248c498844912251f2e48e89c48f5b29dc533476d8aaa38b42a994bb02ad184622f8fdc866318441984317870e0c5a14bc611052d09ee13d8d94805714c40154769aafa51a23b3c0692a491b4609791a88d1f03dc824433186c656aa04ac40b2b0501c604a807083ff07fc19845f583aa1db218bc30d062d171e4379262838b4bccab781c48b4f0f7c0f745839a46124479c454d860a4daa242c67517610fee6f3959087ab02a479643cd86ba516c1f243cb8196070c97581ee876f03b488943b38d7254b42ab43af8aaa38b488743a586ba0ff494984a907490a5e1af8296871b084c380437f88123f7a15bd209068652ac15b909286f33aac01c855121b90cd63d691ea86470c0c206833486272f7423e8b6484eb08d412d806484e70ebc1f242678afa42aa121d1910485098e4a184a71255090e12190da8473016494a414d86460de4133883282834d7c668413d8aee429209ccc0b139e087c59f412f827249741ab812f101e0ecc3668295278642842e3811104c609cc7c68d97195a0f2c11c413984ea0f3409c812f06aa1b2c6569511076e04f41fd4139825e0e340a0814d0a9a09d43658355079a196409c86c723ee0eac131819f24ba4d6c6d592a326ca0c4a0a6c12f071a05041bf8274828309d43658355079a05040a68f8d053a0eda1bfc6cb079a15341bf438d84ea2e7c0974275825e563c32d4155804202c209cc38d02aa0d5c82d8821193a04f413a85a7027109d61c683572506416c13a81551042048c1318251193a4f140a292fb090a17d41ea85831c260cbc16d82c107c64a341f6919d17ed1a3606380868beb42945ef928d17b1169e36583fa8a9b0a742e343738a222e8a0aac1550bea0e3482d8357250641ac13988211cd649741b981d10b4e04e4091827504a21b1c2a686cb2b621a1421e83ed0d1e3d3c5c286ec8a9b4e549c9854c82ab17d40a2838d20b649741ab9283027209d413188210cde48cc37b86cb0db205522fac38d20b60d5c94182750cde035c32d454d8a9a1d9c94685f48a9b15345d789cf267228da1e5d25d20150ec65ef847d16cd0dfe09c835507620eaa1b9c37f071a04e41b986590d960d5434694430796094414e87b5074e2f9c9cb468f833e523a346c6d1076d0dfe1c6813906e61b2c3468355028205347c6829d07950dce1e5827504a21da41bf837308962ed49f08bb886e70dcc34747a992be1f2a3b4cfaf06fd1b4636583550762523a347c9c316dd1a361c688208beb2f649478c0a8b3335445dd454d8c361a8c2fe854717bd14e63ee93a0890b2cfc5a28b13234e2c82221ce0d1c4634340c28e6e8813205c4864315807e0c521d2c3a507c905560a081550d8e00e48c8880487f70a747c643cb8b8e04ba1e4c283078b17f431943918cf234a21c6c3b3025d0e0672a8b2286ff30845d78c1d21162fda1b9cb8b0d022e1a11cd4390472364a0d4c1a91e2e126c404423981ba0b3ca7b412f825e04e41e6814504722d2c57f939527b50a465c58b5b094e2dba136c2c10cc508e60a28139079a04bc9ca823906ae09b41f6829107e20f8c57c835b85824582136c139028a0f340978e651f6508e60a28139079a2d240978b450c0619d41ab86ed07da0f8c1608e1a825f195409741c5838a038a097c139079a04bc32d420d8aa2) (ReplayFast.packedGroup 6 0x7541e8809709fa45b40fa8215041e084c32682a3030220cc5b68ce70e4233e46808cfd21860c5c3a9472196d6430c68887211a152db669d8d6919e21c84683483387a2025c27e916d0426102c10a820f054606046ae81d5055e349468f8ce119f620cc6844b6b8ea21d140858b6583762d862cd85d296b32ed49d88bba9677334c4f24b0b8772564a562cf411f420b646f942b78caa4824704834304e20adc7f84a6d85823eda505c58f1199268610a92b892331bc4a0c481b971a15e6505857922222dda2bcc579134229b42c7858910362462536c6f1141655822bcc6c10cb22dfc37891070cb2282c2bc85891e022db22bcc65916fe2d645058b650a461bbc92185bd0af24a2c48c4a0b8cb22dfc5b08ac507e22c2c0a28a6d16764df45054b3b96c22b141f88b3a96c30fb41e086cb241e510c5bb93f10cae2e1259dc3ed296a2c2a557c3c110252a2e1e09350949b2e9c1e642dba53a0b6a4bfc49512fd28fe522825713cd1a3600e868c932709f413480388f8704143e1497f9b3201ea1f5d3d307d524560c4943c91fb18bc27b9388918301b404784ef0e49209e18093e88f9f09340f940958302264c04a821d16611d8e59e89cd043e3022388cd5b1ac2167c67f463d847e04bc1404637926a0f922cec2570b39184e37a8e628b3b04bc5284475828e3c9221ec4951f75101e27384c322550ec607c90bb228e0b442608e9887473c2c0798235007e04bc63281bf1e220c3c6fa86290c6e18fc14490df0e12547c899849f03023c341d1801b01be46f21d1c0f300ee319418d91331e0a06049c893190aa2017c30f94a08327010403d943d01de3bda0c3ccd903260e8c0c3819119bd0e8e0c98cc3198d0e6e6e5905e871b473c2f9437f9c5634640c28e7886eb122424380cf2a390d863658f7c867737ac65a84911bd102e66568486804f37ac65a84951bdd007e033806d1ab100661808e0c8023004405c8019003e0d745b0401f8cae30946b28c971722498c725833b2991006605c80110032196c05c801117aa007c0ad802726f209365b594b0804f009c00f81211faa43347e584271ed20e0c2ce89df2779007e365801f049a03c63de81571dde419a00cc0f1184a359400c8d8b1fa903c65ea85550242392c5de833b0242392c6fc93bc8173165c32b80110b2e1b2c2c980b901e20934a7440f18172165c365801101e2419402887bd2a8d03c62cb859317aa1b2c4e286c10aae0d74a0491910c2502e600885970d96164c05c80f1049b04fc1ae8f8c81e32f54a8680f08173018c008859717aa009c3658593049a02e498c87bd06c20dfc3bc837520cd0dfe2c985d30b2e0afc36c93bb1c2e207489d88272212411406f914e86c31b2c4e28b9f057e3ad48a78876849b0e34078d467281102e6008859717aa009c36589c50d82164c0788c4b1952101a013d457281100669318e4b07621d8c23e94c08023004400c82950cb61b2c15482a3053a02e4013824d0b2604843708fdf0dc6102417d8417022218f2126c29500320aa4151829d0172009c147815120620cec14782950cb6006415482a3053a02e4013813f02a200e436586c10ba6385c12683851ba2207421e83a3072e25fc710424d8d961b0498c9191073618f2013d50d049a362c01340b9853a0a8c15482950cb60a3c05c815b0f7a121ca1288c10a5e184ca0440b98172164c090957f06fd02e632d86c1017249cc8e78487074648fc126d3911c2d02e6078838d004f009c05c40f18ba6385c126913b1ac239340c78f0e80330a5432d86cb0d820a3c151829d2a8a00640ad87cf00ae40c41b0815680330a8c14e954505520b4414a80190b2604847868e4b2afe3cf46af8f9d12f21ee402480f100f21c447324019853a0aa41478475155e006223ac29505460a74aa28c4b0cb61b2c360828f08c240c4203c361007109362e98e35049a2a2c5e185c3080d09365268d6081734e4451f8914802300440318295055202e42c98121049a119c7ef8fcb1de210245a6885b1b85004614a865b0d960a3c03182a905460a7405c859302421b8479e8d5f1f3a1b8c078803f11fa07546c3847521ee43342ce92dd00fa4c2c384801103d21d0c1ce8edd257e3a9223ad50d1d4a11d40fc8f0c91fb056cabf8e4b1e1a53bc3e488a916760cbc47e40279c6a0e0c8f19391081235747cd8f3b1d4604140fc80268b07160c79b40b9817214bc36282950cb61b2c35e8a790a620a7415182a91c3a0a3c818852f0d8a118414a865b0d961af453c82a9118320746e840b98192360436282950cb61b2c1ae8a7928120a7415182a9051e12a41c2861321c6384c01193910172230270ec5d31c2e387440e913b1ac23e7c79f8f0f22123f8403380f1007e01f4980839d0e1a1bac76f8e1f1f82022c6d34e1d9c2e0d74a12939126020e741f24e178ba610245e18fe09c270d7498094549b03032414a865b28120a3c6258612918310244608f9b217e37ba1b0c3612101018e6fd8d810cb2018c4104d818cb20ee42cb8c250caa0df2031cdfb00c60ee432a8d8080c719641dc8597184a34dc1e38fde8033018c00c4e0d84b64fa25dec5d3177a3f92413cf6b1e7e3fa47eb88271f992f6ea6588d097231ad45c8464f870a174c7c58bda88eb3a946af83830c9e392c23a810525d92ef65e18a8b02562ef26fdc64526aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d646e98ef31ec2022431a871701423db41828bb58e462ec60fb81f9171b3b446598e88814303fc7ac806d1ece13a477980fb1ba6022431a8715266a3d7c0508ce91ed5274e0d18e8881433bcc0fe80a090970f6c2d58d830d2d1da67b380cf098213147a68f648c6b015424584c1098a3d94219863508d2154471b448b9a720ad479340a180aa03ec6e980891de603fc7ac8f6709d201b40728b8d1eca10cc0508181034e068c71b8e8903ba18d438c87150e361cec99a87550f66159c7af82270706122c7b5463593a6097c3128f268143015407d8dd301123bcc07f8f5901ca0ad4793804505b218d438a80a11a2e45f42608e3703aa212a31ac43301ca31f499a87991ebe0bfc7ab95230fae134c1ed86390c6a19543b491d4971b03ec6e980ff1eb23d9c274806d01ca033c26282b51e4e011416c913905fe45047ab4b878c7a3d5a5bfcf61238e3d8a3dbc1d503b23b4408987b696ef549c7b64b6b833e453a5a2cd331de6032c51e4af983024b2c0c791291c6d2aae6998ef31537386451ec1812596063c51e4a6183024b2c51ed14f1c6d274e23592f1098220e471b49579de634cc965818f234238da1cac5ff0729243e9eb938c912b195c5e54833a47a243c4cd812714c1025604a8e06901339a455846cf8c0618ca22dc49f1afd09c6404827124ae557c08980930d861b3c4c9845b28920f849b246cfa4ae557c089809308c6490436742719012557c049925702261acc74682710d9f12bc22d8533859600e213dc6cf04f620cc66b89d317be4c0c6139395069a4e4c3b2427b955628f454d93bb0a661bdc54d8a3d112a538c6d593a908be09ec9dd883313a614cc5a2934b0b162e1c9bc89570172086c0d44aab8a662d146148aab15f20fc493f8c26955730746139395212e4e541ae90c907c52a6e6138bb5185214cc5a2929f15f20d7433a87b124fe1bac5fe83ed0b7a0f8c91f82c12b5128f651e8533168a30a4531d3951a5127aea1781e693bf0b04a0049db87da19024a7c2cb0a5120ce41983ed0a662d141f88af906ba0f940db894f13b62ff24a7c3ed0a662d147a883f115f120ce2998b45233a2ff40e58c29259228f46d0915700dd20261388ec28e434e5434d45338e424e5429947219ace556c4198c110e422ed46a98b868e4320cc4a78c110e422be44048c1d025e2aac1a7937b18522ec41b7812324b62ff454d8b8690131c8457c894f10120504091812f262a2aaa4a7c6cf17be20244198c1119ae4a3a419d3951ad5202636780c9147a202430988331839248600f85f6901303244908bdf254e1c8457c8957069e4c5409181f303da4de473d908727220fb440449218a7635d2419c72126fa2be23cac3b925111e4e4f581ec8a6714cc375472187721c823b2ce830cc51c861fe8c27185219344d78c108d9f04bc55544f781de435a21ec62508cd10660978a6a874716bca4a438f83b6010c083808b00da13dc18287270e461d2438b81bb013e166c26084b6851b069c123c551274d06761c1818102da1b7c1458247057a06746bc8f1b031e396a145c3751bea121c01a817b19e5091e36f8eb682870a3412394068177152c236407380423322013c08d23d1007e1e88073003e0abc15182bb14c6478c7768d0f07463bca00fc2bb028610f41fe807307a20d2415183cf1242007c40e843d083208540c081d508164bcc1c7916d23c206b4272828b29be051c1878721231635c497884d9004e07bc04480e907ba464436986cf0b2218a42ef80bb21ae1d540fc876519cd1c8623386590c4241042c8443d87a201cc0c081d508161e4c27285010a0a1c8403380ef087a07ec11391210e9e000c3cc8311051510f639087930a020f44039843d1f791c861e88d550f26140420583d10e42141441980f7030207540fd90c30e9e007c6b18d5b0f2a487a419c3d11ab91e561878311054634d23c9c34106920f4420f864d1d8a084c0d98ed30de61642145cfe31ac612547ec4073851601cc1e882bb1a1d0a2e03983d105160aec6ac8143a5e6050a1cec75d21d10a2e419807307a206040ea83410816454c451936105161e4c3ca8755218e0e7486181fb129d228e15d8d630c5e0a8c699428b842a0d041e8883322a610b4039818103aa102c9b087930f2a1d54863828b073a430c0fc82bb071e339a1cecd5d1fc60a841568f6726fe3cea145c18107060a2c8618d5d1fc60a844ef8f6685170e0c06081f905160aec673839d1a65050e39083d106860d24280916d042a083c109841f02861b8c0f791c7114520ce039872107a247f2039c18107a220cc03f870f0eaa102c0ea807301760d0c5b54b6d8a26206a5b5c5df019101ce1e887211e1206041e88073106601fc385871703aa2dac9628b6d16ee14148b680911b892dde1e88f1096db07540c083d100e620cc03f870b0e2e2dac9628b6d1e0e3714280809122d92db61e88c5b05463bca1c7d1dd071d2dae1e88f0a80e701dc39083d1030207541a183490816037c0fa8215041e084c20f81430dc607bc05a84db238e20cc03f870f0eaa089c781840b00fe1c3c3aa82270e121e34386806706822dac73b80731cf239d46d39361225e39f25b5c40b00fe1c3c3aa82270e121d0c95f8ec8906703bc0798f0a8e430f4404b84fd22da0854109864d1ef23b4c39080770b2206ca390c2bb0816) (ReplayFast.packedGroup 6 0x39406580fb1ba63bcc2f286911ec2132428f81d503ba076471b8ed10f6e364c7b2859b09ce1ff4316451f81f6374c7b386911ec2132428f8f6301fe3d640508d1d0e3e1e048b4870785363db2348c51f2a623d8a28fc0fb1ba6022477980ff1eb20e3c7b482ff1ece039428f8f610d2213042628f650866531c1d1859b1da207640fb870728b206ec71b810302163a240cd91268e0f13a403685e50e9a1d243a187810e4e1d3ca4e832d04591a467b38ef301f6374c1c78f690196477c3d18717107238dc347c56123fe3a2233fcd931da1147e77980fb1ba602847b380e50992011c8ef87a50f461e1c38b8561109251f404f8e890a7638dc0ea8734871f0bfc18a8f630a3e374c33f838f1ec23d9c2648690871f19fc77980ff1eb2147c6e98f67062a3d8c17f80e5019e015438384c1098a3d9421983a308d23b442a881f71c6e0e3c3478f6c8e0f19fc28f8dd3062a3d8c17f86919de63d9c27480a101ca032c3be8b150bbe166c28c87a30e8a1e6c38b8691271a20e40028f651c6e16bc3db81a722523b4473381ba8cff0bfc28f83151ec63bcc31ecdd31a6600ec7b384e90ae60284072867f068a1c643a387530f3a1e9431e8f610e0e14647fd84c1098a1f5e76887af99aa3d92383cf670bbe418c2cd8691098a3d942d78ed103b207dc0de469181ca032c41c809f271a2ef231ece190e161d6c01d84c910724294424451f85fe028407d8d331de60d1489a8f6705fe0c547b184e90142039438487130f0218f428f85df0ef918f63c682ff062a03ec1a284031ec23bcc07e8f591a663d9c7b184e900da028463e86991eda18d47af91d30c52360c8a4854b24ce3d9231ac3ed081a4cd420d8828880703f47ac80fb1a663d9c7b184e90142039406780cd0082484c03d86290e121c4c386878108061a643488f6c88073d9c77980fd1eb213a403680a101ca31f4a53851f1eca177c23d8ed1011607dc99a81772a2a3d7c7b6884b1ead0d167798af91a650c5617f80cf18fa100c8e742ff85fe3d9c7b585e31de50bfe7b586351ec60c546e98ef3011201b47b384eb0142039406782ff01561e8428c84c1098a13246088f6485ff18f47b384eb0e0e34cc07f8f5906060bfc7af8f57068a1e8c3cd87170f5e3d9421684c51b4630a23d7cf6701ca03343478d391e4e48c416883df18b6028a347c4c109921a3a1a2c0a11ece03940678c7d0a32130426283451ec91c1e31e8f6709d60284072867f0f4a146426084c509923d94347cf610866548a33fc0770142032c383463d9eda18f47ac80ff1a663bcc03680a11ece032c347867f1a061e94383c70d15351a3e77980891ece028406580ab0e122aaa31ec08900da3d9c05083050d321a3c779463983024c0218ac6351ec601b47b580a11ece03f47ac8ef30c723d9404783151eda0c1434c868e862b3d9407d8d331ece3dac050863d062a3d8231ec4eb008238ea18acf651de607f407e8f5901f634cc7b383151eae0bfc5bb8706862b016c7b280fb1a663d9c3d7831505d2189431e43159a660c5479347af9ece1c243c68b77229118e607e8f591ece13ac05080e50c721c24389878d0f021ebc28c8e6d084a1304a918f6c8c733bcc0fe80fd1eb201b47b384eb014203940678c7d14c2146473684c11eda0d147ab9515183a1e443d7434592ee548c3eb863906893076067842718233d347b047af81423d9c07e8f591cda3db407d8d330f5e2dde314869694c33bcc07d8d3300da3d9c27580a101ca1e943d08791184a03f47ac80fb1a663d9c06783051eda298425c84250f5e18a46cd4a6181f634cc60e8f668c6b3d9c7b58c1114c23d9421c86351ba603ec07e8d331eb20c145bb8f6d0f4a548c3868c1d89aa309a31acf6b182229847b280a10c6a1c6438f870d0f022ddc7ac80ff1de634cc70c8c1d031e38da31acf6b182229847b28439018e18d469980ff1eb23bcc18282ff1eda3d5ca9184c120d234e441c8f271c6e38a411f959e8c6b030405080e51de618d471b818f03ba472470c46359ece13ac05080e5019e307438987810a32132431a4c5b83b23b4260ec0770142032c6548e1894c33d9c27580a1019630743d287a30e1a1e6c38b8c5b1eb203f407f8dd31de634cc262883914c23862654c181229e4b2a62dcf6706060bfc7af8f5718b654c47b04c5b8c5a167c614c3df1da1309e18d8f60983b02847b380e50a3213142618dd31ec203f47ac8305183930467b38f6b014230446e980fb01fa34cc7ac8c271cda2ddc7b68f65037e101c7b04c279a66019c7798f6709d6028407287a1184b30948bd818125964c047684c2580ce1e943d0870d0156000c03d4b7781423d9c7368b76982330447794c1d837e3db2608c0891ece3dac27580a1019a30440558067000234cc07f8f59231a3d941db82d105b20b5479392311ead30460508f6701ca1e8428c84c517fb46347b240a19ece033c0508f690932124c7b08bdfa37a3d8a5eac0691d112ef671b848b8f6e3d92050c0a1053602840678f6d091618d68de8f60891718d47b58f6709da039424d8d3301fe03ec7ac8dd31de61a64264848b0bc64a1a31acf6709da028407280cf0196471c8c68f611eca120c24d808f098600d469980ff01f64e047798f591ba63a24245830500d207e487e40a19ece03941e78f6301fe03ec03684e9091a)) (q (ReplayFast.packedGroup 6 0x34cc0c0800100360112029c001008b488c71b80011da2075c96993791e4e374c15d8f5921de481c7af401b8302000c69980510002021a001c00300ee4b2c00d8053008902862648f6680a708441f2404580ee28f200dc0770c724b2a003c12f02b9000e03b818f1c6e4b2c0c0835d2309000606380cb00061adc77980011ba603ec699801b03aa001c0c0818f12ae38dc1aa805701e1001e0008dd301f634cc07e8f59000e3dac7798f670142039402980451ead014e03381fd09d654543869134808b00046e980fb1a66019c07e8f59000e3dac77981fd1ece178c27580030d761adc35e80e518fa54f41ed8ed11ebe022c20690d48003001c7b58ef31ece178c27580a101ca022405e85190f461e843d387170eaa014c984809f0002011401d80ab1e4e34cc1568f590652028a029c0a71c6e3bcc02980cb03aa076433f40bd9ece13243b48f60814f3d9c0038f6b1de6178c27580a101ca010c0ee80a71ec21da4997809e80a7001c00186bd0b6a000c1ee80531ebd006e779801b1ba63d9c0038f6b09d6000c05080e50bc6014c7af91fb1d12029c7b080071ed6033c2b38bde814f13249978d1c80a7001c7b586e9241a3db200dcf67000e3dac2758003014203ec07e8d331eb23bcc033801b23f63d7c20693090c6a1d3a00dcf67000e3dac77985e301f6039474492cb227e1d4c3868314800f000c0508f6701ca3bcc31e80071ec2014c6998b4503260104384870b0e1e1d0c38b8755017a3b4400d8d1d1cba08a46e985df01fa418c7ac859b081a06ec7af810b0b59006e58a80a71ba63bcc05e8ed103ae38dc02b8003022a001c7b08053168a100c0508d3303261c243c5801b1ece031c2cd862d1eca10e47d694ff02ae15a444940bd800e3d840508053168a34cc0c987090f16006c0018f670196047c0e98cbd071d029e0038f610142014c5a28d3303261c243c5801b1de6000c7b380cb03b20bfc7688f65023e074c04ec59b0c59014e00d80071de6000c06580fb1ba6014c0ec81dd1da238dc08f835703a601440af8545034e224a029c0071ec23d9c07d8dd300063bcc31e8d1d0e2a1d0c02991fb07ba2c5474480d91da1014e07f801b0142092a00dc01b00a6021607d81ee80a7006c76881d5000e3d840018ef30c7a02847b380e51a662d140c980411a0a1c243878e5d1ba61d0c3aa80fd04523d642ef840d20c63d7c2cd91fb0376042c744401b83aa001c7b080031de618f435d86b70d7a02847b380e518fa006c6998b4500ce064c682870d1ba603f420180a71eb254f49b18f571eca139ca8a401b83aa001c7b080031de618f435d86b701423d9c07280cb18fa03fc07d8f591ba6011c2648d1d068a1c6c38e871f0eaa1dec3c091691eda0e747af840d060608b411383390302143400d8bd52271001e0018ef30c7a02847b380e5023634cc07f80fb00aa3d646e98089000e3da48e38f6300da13a40298085017a38dc0f58043068a027438a86350f323d7c18290e91ed90216779811b1a66015407d8dd3000e3da402980ff0006028412591fb1d12080c04288ae84973d647798f5f0836262a029c00303aa07640ee8ed11c6e0d5c2a88dd8800f046c69980fb1ba603fc7ac80031de618f40508f6701ca032c2f2805303b20bfc7688f65068a139c1db83e10002001c3b88f5680a7092c08d8d3301f6374c0018ef30c7a3d9c8e087570f02122c029843108663d8c7b284c523bd122e7b3824b1de6000c31e91c10ea21c5c2f2811b1a6603ec6e980ff1eb203946a7809f091613142198f648c7b07ec0fc8f5f0b5b47ec744405381f6374c00186b70d7a031c63e804500863c9c71b811500a5092e77980030d761adc0658c7d0302062c00d8e888237033c08d8e8904963da42b08bde85ff0774348424b9de6046c74481f900ee2d1403380031ece03948e38f6309d218f407e8f5905fe1c34a8a8f57049616b4047808b1eca3b4408f80168b5b000c03b8ef3238e3d8c31e80fd1eb2019c08d8e8903f23d9c27480e5168a0bfc38695151eae16b41ed8f5e8b5b01dc77991c71ec618f407e8f591ece13a45a28067266a1c2418a451f9eca023c99a411b8006032c08d835d02fd122e00180c705b23c9c03093d2871f166c1c7434580061aec35b86bd18fa0b541a2438f8c5a3d921a2d53d1ead0c5669982ff814244d2101c003068a080c779428d825e057a101c1831c6e02f609781150519000e3a48f61071e3da428f8d330916374c77981951ece179407e8f5900ce0bfc05080e50196031c63e83151ec613a405e8f6d060a1a64736856129f61e847448003007a00fc99a87990fb238dc7938f5f03ee04441d08ed1232241542d68202817b0e3c7b4851f1a663bcc0ca80a1226a3d9c2458dd3071e3da428f8d331de606542f280fd1eb20bfc072870f0eaa33a405e8f5e8e930e3c7b4851f1a66122c6e98ef3032a3d9c2f280fd1eb20bfc050840303261c4c3c08e6d080e3db47b284390c7647423a3c4e71ec9122e779851f1a6600ec1c78f6905fe02847b385e50ff60654385870f0e261c5c3aa87811ff63b443a38f610916130426287ae891702847b380e5019620e404f85191c6e139c24547478a3e34cc1c78f69007602843fd87130f021c2c38b8f670bca0bfc06584c91a3a101c41c8bbc8d231edc71b451f871e3da417f80a11ece) (q (ReplayFast.packedGroup 6 0x7a476881f7018a177c00181d51ece03dc11487530e1a042c89a4149898213543a38518821702846e98ef303d23b440fb80c50bbe000c0ea8f6701ee08a43aa849f1ed215440a440a1818a07542ef809901423d840858d331de63d9c01d8315079e127c37184311ed2154484c93fe8077039c0018e1900761c3c7b587552a810c562fb91c7079d042e06280a11ec200041088f69013217cc0f7820f02161a3c7b1410b80be042c0a3808681d315847b440a1814203a477940a181423da40ea8003000251e46998d051ecd02862228c7d0ae60c5474480a1065234cc003819b2b5a2e442a943299da203142ef8003093a3864387875501873fec77940a1862a3a240ea80c31ec6123c21380a1008e000c17f89c11a6614ec00340c39de6024c18a8e89008e075406285df0006000406184c1013e1c6c3aa822903fa07ec7b58f5f0a02101495240c39de6024c02381d5018a177c00180010142027c38a871b0f161d5411480c303fa07ec7b58f5f0a024d8c6bb91e11eca4cdca9b43158ac23d8c062804703aa177c0018329013e0c5438d4329898e2ff218ac755227e3bca17fce1901ce47ba13fc111025e53fa132c0f7000600046c884c109aa3d9427391ca807703dc001803b1c321c2c38787170eaa027c9628ffb09821f5a0bbc0f7000624a2003c11100a2066c003409d8a0211ec1078f65013a1752090c00102ee0c0c7b691e11ebd03fe6998003233503ee00084c1099203c66c88dd2818b3bcc07880c504ca03ea062c0c51ec200042608d910142374a07dc0c51ec203ec21380fe81f70484001800128f234cc0628f61008203bc03d870b0eb615cc09190a508a503c6000812128f234cc07880c51ec2000c0ea8f6701f634146e940fb81f60754000805703d23b4404581f71036352c07b8003000231f46998067008250f472e87090e1e102c3aa82290a1a1e6417e832d1eb20d2c177918e81e30484078859084cb04840628f6101f63d9a090c0f1024220ec7b441219ed203147b080f104ca04847b3827f03b23d8c156c657239d09fe2e9859b000634cca1e87090f1618b47b284fd1e26176a132cf6b1ed23bcc0628f610aba3d8c8c68f6504ca34cc24e913b0b3627dc7b3426581e204840cd855f1d1104562ae8f6a818b04540788f69018a3d8c22281231ece124c2ad8ef30bca151c5ae411584ca130407885931de6067c74481f90002084469980ef0b2203147b18f67079e13a42b38f6b022a3dec21a8437086653d47b2859b0b724e34107878b0bb61e84282851b1eda46e43bf41159ec603bc2c880030af218943298f2719b61c24385870d0f1a1c5c08a8f6524ce11ec6e994871da1045646093610cf60452132c001042203c42b980c5088a048c7b383cf0a922d32108c1a7021d080e30f8b8882bb2e1408ac3851ed9031602f80f118fa4654062811b1bea18245c486c91076390200dc117022a10c463e801a823704bca7e40c581e2017c2188469232a4c7c06280f100be465430f843118fa2e2431f8486818b03c402f9195086209fc234827102363b4404584c1000605741018f69037e3db4108819b05763bcc32c91c51d123d647c98f6b00d20c140628f66842309940df8f271ed210c42608d33007e19548e292731ed63d9c80e85e108b5080e07881d502363b440018001238e51e40cf8f6b1a663a2477980ef1dea05268cb870f01de000c8998f26823703c4085c05f232a024c0899241086211a4334810b03d21954a76410b80be465421884690cd204bc3e840f180063d9c0788f6902363d8c1018e890422052408581b3122108b62af822c8217046c7b1810b08623d9c0788f690bc208b68e28f6a821705246998f6701e23da408d8f631ec2042c0018227a87a1c4c3c0840717f905267b380f11ed2046c7b182031d1208440348ef301ee17940fc8845045a3d841138439005605247b2422d9ece03c47b4811b1ec6080c74482111de6179442281f901ee01a42188227857614247ac8f6d1cda13b41828702842301a40008499093e3d84699854f056a0aec0df8dcd1e4e3d647b681471de603e427683050d3217940fc8d211ba6486c26084d51c66023c7b2420381e23da47b380010406126424f8f611a66153c0cd8dcc840703c47b48f6702363d8c1088f6b0bc2000c4888147231a080a108d1c711264182101cf651ed648fc5b490332105046e0788f691ece124c63e855d0ac2046c7b58e89029604ec10991dd1de6179442385d30a5e0d748788b730bb614147b68679103507662b0811b03363a220e9c0031c321c3c38987550f0215747b58ef30bca3fec8ef8ed1098a0e8c7b2411f9ce2137208dc55d0ac23dac8948e888217179477940f182161304078410b9ece15447b080fb0a76000c08d81a70215046e7b385511ec203ec29d800300025074085cd33008250f4385875b1092114c07fcf6308522ff207dc001093651e469940f18aa23d847b3853b000600040788f6328f246346998f6509360104a1e84c3085203ea078c5511ec23d9c29d8001091a109c0788147033e069c6c88e891de634cc6e98041122a132407dd3b90e1503c6001840881b31584744400380063bca05ec06302f9029e0ad8157022e154a051c111048d006e82e84868007060400080031a66006c7448183283a38da022c4c91381006e0c093010006) (ReplayFast.packedGroup 6 0x26642df81eb013a3daa0d9cd1d0e321e1c3c887150992022403684270562115437c815f84aa4a32022c0071c6e04140838b8c802b347438c873101da010c02280150269057668e87190e6203b429f91b5002a01120acd4c71da2166ca2c8ef2829f46341e7414d9a663c9c00183d91eb1047e0038e3703ba178c01d411b80060c641928f591ebe045e07a916681ff159c06293011d1103ee0038e3700060004080840d0646374c11782d1001e147c3a740f19ece0aec7ac80f900020ad402a808700363d8c27485df018a3dac07d80f101fe18a432a846708da130421285192096120207fc5df23a63d7c8bb8f5901f23c9c2748f57046e0b4c07f85190982119c32c862105ea283207fc3030f46441416140f19eb203c47b340fb9eb23d9c28280f19eda03a634c881a818b15742b389d31ed1006e00d8431018a015423680d98caa37d2062cf67003610c48c68f65018a34cc07980071c6e00f42ef800301b2413c8cc87a481b3006c7b38431231a3d9406285091eda37d4241850101b203a42338653029d03a69f6909881b310c402d8cca818b1304262846900b6374a061c0071c6e000c109820f1d123bcc76881d7227d006e2ef8f6700063d8400d80c5018607d406f8f610bbe3d9c0038e37000600048c684831eca008c04784e70986021c77981a301ee05a47448dd300d2439c0ea913f21ae1d443ab879b0f02521428e8677226e3db2062c01b1ec2177c7b380031de6030c003918d018a3a2465981a300a503167b08f671eca130c273808f01ee177c0038e370006000403481f902d2374c04890e703aa44fc86b87510eae0bf43cd878101c6521428e85030cee3db2061c2271a650286a1e913d080d006e0038e371ec2012c7b38f690a7e126400d8e89020a3bcc2f981f90a0236940eb8ed1041e028200dcf611ece3da424c80071c6e14fc02585f30a02084c00d81ed014317742cd85af1a8a3d9200dc5f31de63d847b38f690932001c71b853f003606d44cd80071c6e00040ee81d71ba63b4402780b32906047a00dc0071c6e000c98088b103ae3b42003c001018a001c08d801b1ec203647b180e91d1204447b380fb01e21cd469980c30142374c27584e70122015ca2994ff1ed63d940ac8439076a1f12078c8930be6084c85840e981d203647b180c5023617cc28091da81d3006c7b0811b1ed203a424c8f6681d3058c06c8f630036046c00380c518fa03a476880f11a660144097815f0aa61ad435e85f30a02417a078cef300363d8408d8f69000e03142ef8003000201dc07381b30e1e1d547fd8dd30122015ca298d9102b2055c0158359029903a60748f6b0236157c7b440e982c6006c08d800718ba154c07481b300a20a32074c15b02b2017482d40e780821fea06cc11b1ed2036406280e70036046c2a98117112614ec7b08f69091e001c2ef8003000240cc7798ed10aba3dac893819b1a660104077807b0e161c3c3ad875510923fec26080f081cf001c0738dd301d209fc74440e782363da406c801b02363da47b0848f000e000c39a80ff1a663d9407384ef242618a40ae40ff82363da400d8f61000e1cd4699855d1ed6520c19440e9823603a200dcf6700363d8c07f81bd0f4903fe00d8f6301fe074c08d8f691de6477c26093fe83a7001c0979502837b046c7b48493000e03142ef80030e1a07646998e191de609946e940ff8236001c00080ff006a10cc0158f652436374c26280c3042234ca07fcf6302363da424982111a6603cc07f80f302363da424984e9018a177c0de85191ba613040e942119ec6046c0ec8f688037017c08d8f69000210c400d8d33010e066c1168e8880373d9c1088dd3003610c406184c520ae3d92061c00302363da424f8e190e261e04387875501ce001c06285df0a3213ac2738f6b1eca32f40618ed08423001c218805f0036024401c80011b22514c08d80c513de17cc19891d0837b001c7b380011b22046c7b480c50bbe03cc24f81488237046c7b2918d0379046e7b38001000e51e469981bd09ce02847b085510036046a0dec001018a51e469985df1ec63d9c1e784e901e602847b08551037a130428c80ff81fe1e920dec0a11ec203cc00380c50bbe000c000921b27fe374c2198e191eca1c4c26295568217159c74440a1800e03142ef800301f650f489e912a800f03142ef8003000207540508dd303d23bcc76881f702163d847b380f704521d4c386943d1a66001ca3c8f68800f03140508dd3037a000c0858f611ece3bcc0f48ed103ee177c0ea80f704521d4c386943d1a661d5c3c085730932001c10881d91ec5084610890430a32130c7b240078006042c7b08f670142374c77981e91da207dc06285df03aa03dc11487530e1a50f469987510e8a166c449887d000e3a22108c4e724223d920dec00302163d9c0508dd31de607a476881f7018a177c0ea80f704521d5c3c087510e8a13041088f691a7e477c7b181bd0b3641a2108c00302163d847b380a11ba63bcc0f48ed103ee03142ef81d501ee08a43a9870d287a34cc0009478821702846e98ef303d23b440fb81d5018a177c0018f6701ee08a43a9870d0216084469983cf226908460858f63018a00041088f690be61584744819b2251042e0508dd300ae03140008431021634cc10885f3010e47440a386552329042e0508dd31de6)))) (q (q (ReplayFast.packedGroup 6 0x314076809d0eba3d7c1258d47223a3d5a076d3610f1e1d145b240c5836e001c0f6409d80763d94036808f1eda228c1008f58808b00ec7b2801b1ec613bc2168f61018a01143d1870b013a1204036808f00063d9c0c980f7294e34cc5da862905fa19ec93c8f6c818b3d8401d8f6500363d8c27780071c6e000c2ef8f6701ee130c05085191a661e8c3d387170eaa20e46e990e726f207540d1913f1d11027601d8f6500363d8c277878f0f221e9402285df1ece03dc2618518808b00ec7b28f670f362d84316401b800e471c28084830876006c8e786570a02120c21d8007238e155c2c8403b807602746e94015800e005471b403b82ba3bcc0768f670982001c71b80451ec2000c01d8ed10116041c0fb81d701fe04540628103012e000417e80e3042a3d7ca7883031eb20b940aa82ce822b001c01d81ec81ff1234274842700da03dc02587990e4a436439687830f2204cc22a815f056100ee06280ed09ae00ec63e86e70bde11ea062c0ed1ece01147b0848d09d23bcc07b84c1000e38dc0018f6b018a07f42f182290a32075c0bb8ed101fe34ca081c0ed1ece3bcc07b80071c6e000c27e84b11ed603140fe85e3045207540eb8ed10ace40cc74440ed9de601147b080031ece03dc07684e509f613f427f8f631ed603147b6848d03fa178c11481d50e7234cc90981770cf2340a076c15d0206001c08a8d330e7203b40f641159ece01147b081030b7a3bcc0038e37094a000ca1e87090e8604542ef847b1da2041c0fb81d7205206ea08ac0031ece01147b0943d0e1e1d54274806d02063bcc07b8097000e38dc00080c301c60bf408a83071da1045604581f703ae13da081cef31ece03dc00180011ed607f42f180c504520754a4040c582ba000c0228f610ea61c34a1e8d331ed63bcc029c00701fe03142b380531d1103ce2cd84be8183130496d405985763d62022c0071c6e01640228dd280b33d9c00084d525d6016c059843308d23fe430a853b000e38dc02c8d33007a07548c68f6305a2025c001849501e601ec38590cb0e0a04d4081801313260974793405980b6000426a803b0866043c234858b0b1a0f1c7b3403b8182045404e8dd300b202bc0038e371ed213547b0853f1ece12642ac803b1da2266c0038e3703ae3bca02cc007013a374c08a84d50ab23d840008e3700763b4408384c11ece016405881d500063da48da87370f0a51f40ae4059800e38dc7b4853f00961264001804f00b234cc793943d0e161d6c8658457026e095c5004115800e38dc08a8f6109fa00ec768809d1ba63da408f8023009e12dc699859b093a4394779411f822a3d8404e8dd3000202cc0ea8ef3000e38dc7b4803b1da2041c0fb8da51ecd045601d809d1ba6001c000810183da486a01dc09d1ba600ec7b58ef30b5e13f49b88f611ece3da408084c11ada12640038e370a7e012c212843908a63d8c3c387a523bd040601d8f6b01db16bc26540c180763daa04ec0071c6e0116779801583ba005200dc557003500ee7b4855d02b900560608f59013a34cc00a804500c2001c71b803b020e3b440828e89000618940768cc105a20b545c340ed9a6601840498f6718fa0f3c24f8431232e3da42439301254a152c0b940c1855e011204ec2b5008b011479380071c6e00ec0838ed10126041474480151ece03b4021800300020aec0878f5903460b648be8f691de61c742f28d4f02021dec06081fd1ebe0cdc7b591e1036501160228d330006128a022c14d1a66001c71b803b020a3a240838ed1041600547b380ed0086026400180011e2a456c03c870b0e2e4b147b2814f09fa3dac08f8ef2807700547b380071c6e010c001803b1ed201140dc809d1a660bfc70c84c10e16432c09a853b08ce19640da891a813b01148c6801500763da402280071c6e010c0018f63013a13040de81350e5a1d0c08a8433000e38dc1d18158837b0274260801500aa0114219842e813b3d9c7b184e900763da402281b901da001c71b80430006027c38c871f0e621e0404e81348373124c0aed18d1ec5011601d8f69002a3d9c07680071c6e010c0018f65098a027c38c871f0e621e0409a80451a66057424985811ec6413c15d81bf1eb206ce34c8f6c82bb001c71b80431ece3da47b284c501da027c38f878109ce02762ba8518808b127c17f403b9ece03b40038e370086000c0228d3300763d9495e92c48077011469985731ece03b40038e3700860264001918d1ec60f3c4bf87090e161d0c86581351de63d9c0038e37002a111408f803b1ed6177c23d91cd28b23b42022c573002a11147b380ed000e38dc001800100aa043c77981a31d1201147b184e9013a3d94219815d03f2010c0b48ee3098210ba0aec0971ece03b42ef85e31ed613f423d8ed102ba143c5b6415d80d2001c71b80430002027c88081b905fa55cc7af409d898a1f542b28540808b00547798001021e068c74481f91ece001c71b8003238e3dac8c685e31eca13140b440159ece001c71b80430132000c7b08d051a3a34cc38c87150e621cec3c58015091a12647b18f69008a0a6c8c6813502663db47b284dd0a7614f4a42801b0cba205c0d18ef31d1204343d940159ece3d8468e87150f161c6439880031a0a34cc26480071c6e010c04c815d1ed2005429d8045026606cc7b1801b231a3d9426e862d16a2) (q (ReplayFast.packedGroup 6 0x2dba07dc26312b503c64a18bc70b0a2dba076c35d04e503a6305862681cf15fc4d140d9859a506a062c033293d030e4ac8c208147067c05140c1926a0f8a058c59d15ed02ae17d94ad015a14ca050c85307d1027633a839480f746140e04069825e293a02cc5c30a4615d490b90a528e21bac37781fb01ee13b418895010ad5015e0948127148d014e10a914a809f4de43e7404b8d8609da01dc2c907fe0f9a013c35d07ee3d4200dc4e3016246bc26d4015836e2742009c057022607a40ab400b806e008c1404007a8c6358a001cbd10006002c58b40038816004c5e88007179604bc0018a7e8027195c5e8400b979e1bcc44a83d32921001e32c8bc880072f3c58b800715a60d740014007a8ea096412a8257269a17f4433886b021a4c5421581090dfe1dbc9e882c328962f32001c9591799000677980030002002c0fe8f67002a03dc2f18dd3004e3d8400384c124360754114875300363d8c009810a803700546e980271ec2001c260805b086203642354007802a374c0138f6100163d9c2f185bd000e01a4033806d1d1234cc7b19379034617cc15d81bf1eb23db434c887a800f002c7b385e301ee00ec7b284f103fa023c0038e370006012c0d080ab0e46435c719874f220a07540eb822f1da2013c7b1801b079d013e00a8dd3004e3d8402d8f670862014c744804f1eda1a647ac840f050a276a029c001002a374c0138f6100b602c41688091023240cc01c93d907be08cc1618f568097009c7b0804b1d12016400981bf1eda0c140298f58802700546e98f671ec601ec1e7849300264de203dc70d1ece03dc0038e370006006c8518d3280b300546e980271ec2016c048800b1ece178c07b81fd0b7a00ec7b280071c6e000c00087530f4a08a4117904f03aa075c19680b11da23d6417282ed023240cc1fd93870b65012e0258f5900a6013c7b6405385fa00546e980271ec2016c0008c7d06220c2c7af8f5725b60b9426c8d710695012e0138f6100163d9c2f180f700763d9427881fd011e15340258f6c809f009c7b0800b009706fc2b38f62804f00546e9800b1ece178c07b803b1eca13c40fe808f0006130c0508d3326f2009c24c848d1ed23d8c0d182bb1d123d64034854d0e0d009e22280f70a321e9c3aa822903aa439a00dc0530015004e0d18f68801700ec7b2800b09de3d8c27987068017006c7b5802700263db403d8f5f03f6006c7b48f6b00763d9404780071c6e00040058d33007a03bc3fd809d0e1e53c43aa882b018617947b3400b80f63d7c060800b009e0c0c02c400b80363da47b5803b1eca001c71b8069001601b47448f631ece471c7b0853f0986012a027cf6b00263db4282807b1ebe07ec01d8f65011e001c71b80010e521dec00a8dd30122013c06281d503ae02c476882d1041e038c18c87751eb103160fd803b1eca023c3cc874f0006045c02c409d80ce0272009c013002a374a009c01b1ed6004c013c0271ecd027685c87fa8027004c7b0807b1ebe0c4400d8f691ed6471c7b1806d1ece07ec01d8f65011e000c00080f70bca1a9c86b878103aa052490d401380f63d7c18881fb00363da401d8f65011e001c71b84450a7e0274699801300da3d8c06285591079012e01d8f650852001c71b804b0006114c3c187890f161ccc25581350b3607540eb90331da1031622280c4802700ec7b2808f00363da403d8f5f03f60c4404e8d33088a004c2478f63018b3d7c00d8f691ed6001c15d85591eb2106c8e7840d0cae54ba009c03b1eca023c00d8f6900f63d7c0fd8311013a34cc00980c181ea0162009c03b1eca023c0fd8311013a34cc21480071c6e14fc02580030e4a1c8c90f87310f0e44143a784530982131c6e9804f0e723a640ea82d1022e46d47ac801325b60b147ab409d80ce127407790b901cd01ee00d8f691ed600ec7b280071c6e000c0008f67002a03dc2f28dd3012247847b6807b1a6600f4050849f0ff653ec7b087090e261a6402d876b0f023d640a480b525b608e41688f571e4e08dc162407b8576006c00a8dd31ed63d9c0138001012247847b680e91eb1009e7b4849909262dfa00dcf6b00763d9400d8f6300da13bc0138f67079e12345d88f6105760ad47ac8f270dde03dc01d8f65011e03ec28a804599ea4cd43b940278006001c71b8f6b013a34cc01e80ef00f61c4c3c087090e861c34022801b1ec63d9c00a8dd300b6030474481f9004e083c8c38ed081833dac02280151ba6016c0488f6700363d8c01d8f65085a000c0038e37013a34cc01e80ef00f61c2438987810e1a01b42b9808f18fa084c01381f70c7a07ec7688f5f02324a941d09191007208cc29586f8804f024401d8f6509de10b43c6848100da023c000879905fa04840718f590a0a3db4013867b1eae030428d409d808a006c7b180071c6e000403b8bb11ece00546e980ed018a07540eb921b1da21304107803b1eca174c2ed859b0a0a4e3404e889a81db0004087858b01e1031600a8dd31ece03dc0228bb100763d9400d8f6309de01b404780c51da2083c07685051eda01641828699076103b604880f700ee00ec7b2842d09de01b4047800300021754071859b05fa1c8c395872721ae1e6c3cb87550956120408d851311460ec47ac40c58002043c0d18007036e04047b380071c6e3a24082807700763d94277806d0982) (ReplayFast.packedGroup 6 0xc1c0f98319060e023c044808d0646376c6de83df038637dc0bc8089011e02346ed91410bb238143748e0282f30c1c6de8319038e070c067808f011237240bc85d31b66380c5e1855f03123804a3c8cba86470c646c684bd087e502418c832906620c8a18cced7060f0c641834337811e48ac42b8d3110b90c6619b80af06520c6441b88611036143c19c83ed07e24e144114339814a02a4045808f011a3bac76a8ee1063a01bc27e82151d890c66057808f011a48ac18c433783960c1e18380af0646022c047808d2456225c5a18872866348ac41b88731e62208a194c08f011a21e4926887e8647023c04688628633493442e430b825e0c2a18ac65911150c2e40080d6825304a408a430790e2149c045808f0b510bf617e8303913a0bfe40688a485fb04bc4008ee485db0ee41d242d5803a541a042c085010d0b4e29c837e859f449417d411f823e250a166c03927a64fba158cf991f761034783428b993a2792142cc5d075d05861e9816080af22ac02b8981025625b2140c5a705e505861668160836306040b6828a82c304bc1588285050206c40b0909d149e04540b6881b051711f42bf828b1d6e461472d42b1825e0a1432c8aa314d60a0440d935916a605549538a86850b0a1416682810cb223346048b53183d0a1616681b1213a0ac4142883513e10b3616682810cf24cea166c2810cf24324379841c845b08b4a5d42c5a67a1bb2158c1b12629054e2438489006e054a140c6590de605840d88281119a0ac416282cd059e28ec2e1939724590b3e379816105022334158909d03620b141668237262a2b02166cc05145e2dcc91683ed233a2fa4938889300050b16162883518090b1641a82cc85630a1422288cd0502058432c82b1058a0b3660d85c3235a3062162c88526ae28e2158cc05110a28ba142c6f325110a06466812f0de6526c0aa41b18de61b8435b812306f606c40b0828114d206c437986e10d6e048c1bd816105620a0454185770cb226545504281850a0a02146c57b1fc90a0615881b10de61b8435b812306f605843608979119a2a9c15881b102c20a045ca812b12490a0615881b102c22334140893312aa251c87f85751fbd0a060958bdd0006144c2be8fde83631bcc0d881230dc21ad44668555000651745a98be08363233414681b102560a1429d820b0cb2252460387b483630a0437986e10d6e048c1bd909d02aa15d42e181b1022a05b4ab18fe48363170c2ba85230502048c2b5816303621bbc1c382a91ed10a3637986e10d6e048c1bd828d28ba0552146c12b050a1964105927128ba2512140c2c505624274466828115b651740014281919a0a14162828d213a04ac14088ee858b0ac41468161213a2b5c095828511e50ac637986e10d6a048c2aa428d8de61b8409186b50aaa427437986e10d6e048c1bd8a47213a1bcc37086b706f62914938865914950a16379909d1ef25354481428182564274a2e88f7029721a47bc401baaf2230c015814108be19a40a58893003509fe0978ab084e7185491d852884cb39cc68981851c4d098e03086d0849704ac95842398b86177c5ad83c71ca108de2e192188143072c0504233825e2a0a117cc0f181908b6019802d2af645e2053c3c10cb2004202ec45f0282542c02e80a6845319cc36742278782084e0978010814f029c2ac421184221bc436090388423082c4678657144e232a105c9171236196448d820b0de60f4ca26881a8417056447d881b253e23a433a82038dda51b41f68e8482af017c3de8157040650920b9c3f128161044199817284031abcadb40c19e66030205dc435017507de9838cae83eb13844d641d989c234da0e9c2610661070609593f4837b049c92541bba20e398c0ac41b98c560e220afc15f0343056432c81a083673cccad2943883430d7432a8b8b12b209ea0c9c03f0fc6209a0bbc67527e22de20afc1590cb22b1a0acc159160e057c55f86451701057e0bb815f0b7a2e040ac8b07028a299c1a785c316e24a2c843891282ef057c5c08159160e0fb42e1817716e1057e0ac8b07028a299c1a7815f133a064c9818b5e8327057c0ac8b07028a299c4ce8b8110364c5c489858d24ea4a9c5bd945d16e1057e0af8b7102b22c1c5c086ef07da05de1e9864c82bf177c0ac8b0717021bcc360881b154e0dcc2f3857516be32e42be891282b3057c55f881b02b24f7c5bd415f903605dc1ae83e305822df4a25815f170105de1f6881b1cca05645bd4173869e4f6c9cc915520e613e40fe938e82bf2a2c5bd415d877248b20acc6571701055654f865914ca055454c8a97144e2a720aac657153d04ce37585bd0265053e12b8f34829b0d0c58541499c921b7c73041378ae6265209ac8ad12dd04ce91f8121894a198208fd311137d046e54a89bf262e2ba2058c0b113e50466097811517b60dc208ac8d711ca045446e8515282e51c208ac8e70232162408a88df0cae238408d86b5234a154a08dc8e702321624378865726ba234c47088e5210a4f7c46a41158232239c08a88e48233239c46b811911be49c446c411991b2235c2bb88e50ca6238433c847d0236362c08c86df070a405208dcead11b5046646b8d8b11c211f44728679022f0e147ec41158de21624085865311c1042e2e293b082133a749134103906611f44bc410191b2455447540ff8b92))) (q (ReplayFast.packedGroup 6 0x3fc32b8b548327206c1b3807503260704044820313ce28fc964902706d60fb44ef420381fe0f0432b9477140e469c07f8a05102628020e0c07503420666a3b89f48327144c03a80ff0d3619e4a3b947a80eb03fc336881b00ea064c5ab8b750cae1dfc5fd419380ea206c3368193135e2d420c9c81b02cf19d43df40758382080c03a80ff0782195c4098b83234e2d8a03ac0ff103619d410181c12886082c36583830cda18540d086e30782195c3708813070a15cc2338fcf24de01d422884470fce20f4946822904aa088434193d10d3a1bb40b383af03260662101c0ff0382510c365881b0cda2d5c33a865716aa0f14376828307da0f320e0c81b0cda06840e08ab716ae4a7c58041c181fe206c10182c70ae616242c7820b034203fc0e0929f081a01d483742c784060b1c2ff80ff0c2e0ef422283d710210ef640d85ff0342185c03a844f12cd0b1e10581a1058e070422a83bd00e911560d080ff077a092c20643bd8112206a0e0c1c115710b1e30a82030cda0d9c3d882c7157650a429785b903961db2163c367069e19b410581a105fe2c141638e0a85ff0fc484342c78cda3c02101c81b03422b0c0448b0883431b8c0d080ff07a64a220d0c203028a29ac13481590342080c561937d14110b1613481588523195c07f42038406206a134c65901fd080e37180ff07a651320d0c0ff1036195c3bf83bd0dc60b12044d3df011103fe40d9559171606840ac80ff04062b1a0d0c0ff0c2a057a07fc0ff161a206c94f8b8a82ef0b2c1348abc81ff051453780ff134605dc506829116ce0bfc30a8131262a06845634291903605dc506814514de03fc4d182c702b206845639315262e4554091811904a248bc9538b5b078e2de44d592a12b820a42163c14514de05dca3b8a0c82ef206c0bb8b790dea11540ac845716ce4eec5c58675218a129414882c7247d115e07f814514de268c0989315029a2b1a22ac17700962de20bbcb8b135e206a07fcb8b103605dc40d80ff07da555207fd4bf0dea0d241a1834101fe1ac49a740ff836e072c5b780ff2121114e12b8f38863f3cac18f8dcf1bc1007e00f9236888335ec75c81891e3910ee0c082472b7110e69ed939909f20fc41a7840f0822455483980f503fa0ec2219c655270a0fb4686442f894a1992216c3c323cd10ae590840d881a195c58d441da1921a12206cb21081a107458144298cf217f494688270c6510765138b1e881b196458c40e988ba03a2203c53123110a5e6d58269052d101607b83fa88074c8c00141738d5a1b0c8e14089811205ca022c08900890166044805887ff022447e43fb8112435a1fbc0890ecd0f6e044941482cf02240b34219811208621ecc08922590f3e04490d8876f0224a4543b581123b021d8c089271d05960448164875f022490a43a581121c9a1d1c0890f310e860448724873b0224394439581121bfa1c7c08922610e2604490ea870f022485d437f811242f21bdc467078e1ea47e44377a72206b408c43739b5636dc2aa43598c3a0caa1aace5f089629c21a5c58d02c10d1636f881c8673196449e43378b022652198c58902c10ca632b8a8e86472fbca158b2c863f3cac85f82d71e5d0c0e21c84410ca10bb66d483771bc509de4ec867513ad04662d880fb27e2252a07dc0fb125625742d8932b041503ee13b80fb1216046481d82ed0a52254a176c0fb0c26242a08cc0fb121604bc08a82ed02320534181411981f6242c309811905db256c091812f299205044a985ff0d8a03ec48586f520722f6c30c427784ee254c12892f912b509de097811504ee094407d890b22aa0bb447c42778d8603ec13b890a85fb4ec40bc4133a9b6186a07dc95d025e045417e895301f60c7c468814f0a5222f207dc2fd12a6256c09980fb0b62431218fc95b0cda0bf475e895286330d3435283159f06386a181d31511f104ce097811512ba0c0c4a98315117a053c468895b026619b475e41338606254c4ad85ff0b620c5445e812f022a24ac973813312710c564ae895b0b624a7c47c91b30dd90c1e9a585ef00261c02181c95d05fb256c94f88f905bb0d744ac817883bf0fb490741798caa09ea047c2dd0d3e1992046ca7b12fa026c4f2408b89b207bc0f98113048d022617e8307011e0234044812f0fe50226046808f02f2022491487fe811302340478803011a05e4047808b01120c0c3e3821b03bd0c0e046808f0606510c3fa865727be22420efc12703bd023618c83030112023491c847106290c66097923910290c2e0aa944302290bfe9d5815882f30bf40bc87e1011e1f6c91c87ea811f0c0c0bc82ff0632023c18f880d061621e218fd22b24521f92047c319112e0c7c1818323011e023491293b311150c8e378887e863f05e4add431985fa0c1e418880d106d0bfe17e808f011a0bfc418924d106d0bfe18181790cda035c17f880d0fd248a443c42ffab7a05e60bc889d05fe05e617e830b01920c641838179063e0ca4a3583228653070caaf432382f2557c0bc86c1154e0c1c044808d06460f7c17b8ddf124e0ca46eb84790dba36b42af8ddc864729dc0e3830702f24eb481b9520863f0c7c26f4179860e023c044817906460cc41e18dec86630c642e98323011e02241838e03011a376c6de83df1bee0c6436b8337105e0fc440f4329811202341e18dd682f3) (q (ReplayFast.packedGroup 6 0xd741f290330d96082a110c11b025e29540aa8a950d960d7484783ed04330f94819820b87820ea2103c11b16562fb44de821f0dae4a6c03a4203878226fa0d0c07d2071057637a815c82370684322811a83eb01d428a81610ae651c20dfc127025626a20d0c1a102360ff4600812f152a26fc601835d07c60b0433a946d0eca2fdc09882ab0cd633345e341a1945604bc54a811b03422fdc16e8c008343095c946935504f5046e09781a1152a2ba408d8bf72882068457481bf137e04bc54a8c010cea0aacad381aba62a049c08c411f825e2a54a3b8a2a823706840978a9515d20d3c08f80750342195413d811b174204bc54a89bf03562fbc4208bc7026204f20d5cba3037d046e0d0811b03562fba08dc1a1137e06fc0fa8a2b025e046c08c92a7178e150c03a41f5834207d40978a95137e046c08c820302622f1c1e882b683eb06844df812f152a080c091813103ea2f1a101c1a115d204bc98a8a94837f068460141b39a8601d20d5cd5300e906860b081a10b1e16240d581b313522b4498b892c8367068429181610ae6163c2c481ab10b63a4445941ab825e25d408a81a5a66229f20d0c075025e06841a581a514fa49c432c8a8c834b06840d281ab036605842b9865921f226da0d9c34b177e194c5e2945d178106ae0d281a1069601d409b8237178904de03a813702c106960d0834b025e05544da8adf1d2a000a0d0c5d30de604bc0d085c3034a29240d98114834b06842e185d30de606940d58127130606ce0b683d323563a9a0d5c5c300ea05842b990af128106960d2931511d906961339315130506860978155136a2b7c98b893a83270fb4a3f41738766182c3068465036501fe04e852880fb06fc64a807500fa124c24c8c9300fe324203ec07d02e60af410181a3034105ce1018193034a05ca0c9c19300fa1b0c36086c50dca471c8c6807509b616540d5895f1921064e36186c10cb618a403e82b5034a064c15e82a918da326c6308c99190e000427c820707b631920b9c07d0d561b041548172840701f415e8c96834b06940dfc2bd00f9069603a8193190e325407c807d0d861b0432d82a9056a18a431d800118da324c1808b41046a13a42498c53071e325c9bc81a318ca07e46304189893201d207fc49300e901f603a807d01fe064c36186ab0d821b140c48c43186a03e418081bf187a119c2608203057e30cc32d82350c5253445a08761221a431c616879b299a49a461f8173188213a424988c1271a31142e58c470b2a33a40d28c3b043230ba101c189299d06fe0c494cf0312310c2468c3f0d861b0432d863b189213b43148499188a01f407c80ff186a064c15f8c330416080c1d8418980fa03fc0c986c30d8253740df8c830442327c653865b0c523254159820b18e6318ca6990df0e1244cc0c48c66844306fc1108ca3092e329c11482b3192908a636186c10cb618a407f8c830326537403e86c518e6534c86f8709226606042ca42218d861b1423380ff190601f43728431299a3c8ca768c5518e618a45a041bf80fa03fc36186c5093612541108c7f1902119ca669197037e13046278c69190a0c1434c90ec8443125424d82210566324436291971925088603e8301093e126c07f81930d861b0436282bf0cb608841148c6f18ea10c4a6681bf238e082c7bd8c4d18f231dc62f8c5709da081c30042218c52125424f849b0326537436086c529a6437c3849133030208842ca8ca08443060436086c500fe1654652407f8d8a1b0c23386e5044101f607f81930d861b043628c8d186e31eca6e807d0e12437c03a849b092a32246459197037e196c6358c8f296d01f60c986c30d8a1b1c18d8c8904aa4814708807d00fe31ac628803d0302316464382ed21ee056c057846e84ab064c18d8c890d861b14372849508ce322c110d4cd2131080e61781f9186103fe10182210c860a9c07f422998e231ca07fc0ff00e908861538c3884171b0436281a50b2908268918be284071b0c6e041bb892201d20c9c19303761b948c682032132533426d42038d861b1423382b9192201d415c849b192906ee15c8c93057201d424a8c9483431b04a10419385720aec61c41598d0205620b7cc190cea306a0acc679183d03fe64a8495192501d60ac80ff00ea035a0acc81b052205643bf93f082b305641488b7282cf4e2c02c415f87e241cc843816f081e4e649ed830f01ea17341fd415982ce056431480ff296a2e1486441598c52206c5c28159058245840af8ac327be2c220acc1670c522e1440d807501fe19640ac928d260a1a720afc35d0c522e1437683ed0c522e1407f86cb07060f040af83c9074d059e134815903761fdc0d081930382206c0b386790d3a39949e8833308520fd4863839c838317f408692510ac64e620ddc15911ea06860c9812f13ba0e4440d419381fe064c37983d32922206a0ccc6790dda1a6c3758209078a1a7418683b6832727d41348159025e42da0b3c5fd0cf218c427a93b080eb206c09781670326068403a8a530dc603fc360866d037627744b88ba50476086c185416780ea297c0cc866b14d6059c0ac4199a92603fa0c9c07514d601d40d08f7f24fd01d616280750342066440d8075032628240e0929f13cd070603a8193141219d407f86cb078210720c9cd29029e064c03a86750cf20704294899e8383) (ReplayFast.packedGroup 6 0x1b9a10cc07d0d7d079e9f8826704ed00de01b80311b2907863de8f84832701f4a0686d0829713e41fd40f180fa022c820409d87a2193203dc0f10cb201ec04e8b2b00f6027459280f101da195c59340ed944e01d203dc0ed03c208640c0819300f6052c03a822915be05b40f3851117d9079e0f380f08453064c2e9814b00ea03c428785c307a63f8210cc19301e208a410c834b1ef221a400142198432052a114c14b20a201d20c9c19301e205842c48a0b029601d4828892c832703b407883d32b1a052c26086f3215a4d3c0f081c70c9a0f7c505816100f616240a2804f00ea4e4421d90f7082e4b049e7886f067611246a0858305ae28520a5c0f1028a1bcc0f0814b141608a45658a73123e0d3c0b68193071508a603e80f102c216240768a0b028a1bcc0f091071cc62a345708bbf28be24f2110c81d00e9052e03e80ed01e21bcc5538b9b044205840a58592844301f407886f301da078465c807b154e2b2c5cd891f02da21640f3c3d31d450786078864501e201d404e81e7164e07842068659264a2c920f0c09d01e20f0459581e7164e204ca2e8b22813b0274097822103c22a32110c12f013a03c454982210cf20ca2110c09d01e20ca41e4809d044229240788a930782399407886cb07da217a110c12f013a2a4c1f8927f14d5080e33a8a6a813b02740928202813b03c404e8221288608a41e1820300ea03c45f685d30dae15ec7f2858d066e2f12114c09d0442080c12a8229065e03c4a21807504d20a34838898501e10a360768445089611345c793ad142909a633c934d089a100a12ac0f10786510c076858d099e174c222865700ea4d345f486fb051908a6078809d04060884a2183c30302104c20786a10d3a03dc1f983f50dd219e433e8389000251d412c83d90ba63e7c1508d608443027457380f11dd20884a2e8ade844303c494586570b7a2b9c9d88ae284070784101808917e9080e07886590451027611080f104d2080c04e82290ca6095204ec09d05230d3c17f425584aa2b9a134d477044109561c88ae28453080c570422184520d9c07692f301e2029c1148255013a102c56f838104410956971809c845307841148a2301e21bc40f38a25145201d403e867901da4cac8838a0e845303c432b82290406095403a80f10de24d745ff858926b22f1212ac07501e21bc49ae858904aa2fe49ac8bc084ab01f403a8679265640e45ce9359171d08a603e80f10de240e403a822907e20952114c075045209565738acb197e2b92114c09d04430d3c843409d81e20ce404e9477118d027649f80ed0432247c4a08271013a24f210cc93f128219d4105d32b00e9081e6d88074840707841ae8bf303ce25645f841e78cae03c20f0c65901e106a67ec90f7090d042614a86cd06ba2932078c07503522fdc08480f08383112c03a41a9980604245d080750a22195439041098212300a08fd3ad06f211b2084c07d02122fdc3348c010cea03b41388a2b019241046948b2c8237195403a8ba304f50426076811f013a3002076c109035203b45748c030112046a0dfc44900e906c6288807481db04241ae8c0301da300493f958b07da2e9c13d41098382046c0768109288606c457389830de206a432c8ae1029e01d45a781bf13d1070608d80ed0212510c0d88ae70de20cbc4f4865915c2195c03a8ae31a8606fe0d08aca8363042407681a9069e06c44de9303178a4c54091943b07ae1ad448c41b1823602240d4c12f01da042454a9443038106662bb80748237046c0978a5501da0424596858f033103b6076810901f60ce40768941025e046c076811511fe06a404488ec835303b408480fb155e03b449688b3025e045497281a5889a01d2076c0ed00e9067600a81e081e32e842259357180103b60ce80f10cb606740d88c03034a300498b927f15d20fb414a86cd01d903c60d281b1024e395c08d819d18060694596821b0362049c078818103522e840f38099013628ac3358c0105f20db416086a51c3506a622f866927d64fcc2719379035106c6097819d152903c60ce812f152a06040d2812f0bea06740788db5178d06964df819d837e06942bf81090cae0e344dc847d1faa067487d41a5821206fc0d2865724f6049c32c81b1262e2b8c5138ae683632b840d88bf08333195c08d8b27105a0424378865926ba2cac5928ab326fa06620dfc109037e1624101821b1352196493889b68407046c32c865716562c945138b26837f06940848589037e0604097815b0dbe38920d2c12f021225d410185890349080e101927b0211080e09781c19492046c52a8a930cae4f7c547412d81ea0e1a092c1c108710426092810917da046c591812f01120552092c12d0212080c08d82071656195ca2e8b268213080c0968125023604bc5248ab315be2b9c10f8ae5174a423c20989e907da0c9c08482c128963ba2084c3e307ce0d340db810906d5081e10f9342840704b4092811b165a2ba41f8908f17dd04b609289bd025e25d44c1811b0112263a092c125025a26fc365820306ba50c2096c125040e0fb493f89ba824b081c08d8125165a082c1f6927f165104961ae812517de1b2c10c8207024a0fb493f8bea824b0884103811b06ba087c84783ed07ea0fcc1f283e3036e0b041058875180219d433181e106461814303812d024a0ccc8c183ce8417))))) (q (q (q (ReplayFast.packedGroup 6 0x57460a81d5014230ac520806f169229ac0a7804d003601720aeca4100de2d245d28c2a814304bc5f180a114d633744978db48143028457e806f025e29ac5a480891855028603780a100f604bc53581d517c62d2444c8f5107da05742ef8c2b0297103c20886ef10b61bb407a832d03fa052a0aec383025e29ac5f18167182905460378b4914824b24615411fa8ee0132050cbe30a4a01bc5a4807115fa0fc40978a6b021a10e41a781b90dd901c61ae905280df01bc03d82fd014203ec60a8f2100e22ee403a850f28062f8c2e9857b203e446484d859680e30bf405080af04e219b4037807b01f6305444f83431d960bdc167826f19a201c408f944517c502860978a6b13ae0bf4050931702320544ad38c1482a304bc53589d7014201bc98b811902a206dc03d889f0b823be41f683e506c6057466e81d70bd215ccabd8bb928e630aa0a8c12f14d602841a7815106d905760978a6b262a02820a8c9d7025e29ac17e81270232569c0a840a1825e29ac17e8afd26ce0ff40db80a1023208944eb81bd02ba3052112cafd26ce06dc17e80fb02a33054037911900f502861fe806f077619349aa864e80df01bc1c58c1480df0e3417e806f13ae0e3c0a68afc80df0bf444f80fb03963054174806f04f202a43af93f914d649541ea815102324e2c5f1406f85fa227c03780a10b420b2c805406f85fa072c01d806f22a616f456c8c2b113e13f449a86372abe08947a286b708364ec413d82a706050ba60e58ad91b3e0904037900b0b4213f449a81ef05d20f9a1d4d0af00e90bf609782fc873b15fc03a42fd871630541ce89d7150a2bf453582fd00f64c54091879285fb0e2c60a839d13ae09a437a83a50cde30ac0e5934f2a72263443685bd05f90e9e9d8827a874b14a4731804c873b0e2c60a8a8515fa29ac1c7c1ab262e046495383512ad106ae37683ed03550e360a28a6a871730ac11bc23700e906ae04e81aa87034ff4071437995fa19d457f4351825e080c1a1835306a2013412b820925a201d21a9ca430cea29021a8c65527290c2e4ca80748407080c55841c9ab0a1a4a0b7c1c900f505660ac816e861314bc03d4307921a01d2173c35d04310b0e83789b0855b17342024281a4b601ea0e2c1c5082109ce761826785964eb40fbc45903ed09762d9807a841b1c0403d41c587da04220cec3f5076906667c4858b08ea445c13992ac809f058403a8331141603c402782ac82732bfc57e8855159d03ee07d8343297e0fb409c80e1019e071409ed19d00f504e6ac68343297e04f40528138827b0d0ca5f92f3126904e6159828081f75634ad383d310410136610804d107e1fba026c04d060d031610d812713d501360268b3f02724a9c0268b3f02720514552835304d21bd406289cf033206740db820d247e04f45d7826701f6496a09ed31503ca2bdc04d83fd252604f451b420d984616f43758675184106760268b3f028a2a941a9936727cd066629788930b8e1db414284d30b7104f6173842082732f640978aa506a6030e09e8074809b03144e78139033a086c4a9812f154a0d4c0268bd9033236d2026c12f154a04e41a9888f06da0d34297858b1c5a4d0409d931515ee0c2c13d804d146e0e44611404d827204bc5528353111e03144e78c23009a2f64297858b268238b409d931506da2bdc1a6830b018609ea026c2d126064b9472986a506a2013412e8c210eb2386c93f876b06120b0a0cec379027203144e78353262a067457b40fb818a03ec10693ba833b06742084353818a0e0209cc40b018a273c4468c0b02720e2c1fa83f3025e2a942e1859b242e17ac3758573255e13b4209926306a603e409183a529e637921c5c0c51816423c4e740c5818a2cfc1c583ed07e23d4457b438b8dde16f444484a5104a0b0474b8c20818b0e2c06280c887170e34183c38b181503ee51b8123154a4f9c4e780fb1bf62cfc10d823b184508362c5820d060d031609786f5071e03141cdc9212ad103166108c23071a19d4134839b018a072c0f7945109ae4bf21cdc83f0dd50e3e1c6866f04d10e366108c2322be556a1c5cc23135e30821c0c9cf0246049c098895326822f621bcc12f154908960e58d8f07cd07de2308378828f0e045eb81f700ea0e2c604857b184619140a392171811051e59e8c090ec6089492b814712a107de03a838b18122eb4287838d184630242878645167a491486881f712a10e3603a835d1836308c23e86cb061a0e140ac901087172abc611438187020e2c335838d01ae2f921c6c381071605345f28655000610ac0978075070a12ec1c789370b0e0894932838d00f6072c219438f8d960d741e18313061a3f621c6c15b0f7238ba1c5c659070f0a5c03a93e104f50e0660f865918550a5e6dd835d052e34ba0fbc1f700f50d162a78f7a855b1bc42fb82ad068902069bc80811ade138a1a5c64900e90cee03a8023238a0d12108c58f0b1208443e44339a62a0062131c8b7269a22e203ec07d04c50cde03e8cc4866701f483f424380fa090a0abc07d02ad0ca603e839a864701f45c8431b80fa3d1a186c07d14f10c2e03e90f085ff01f488342ed80fa2a9a163c07d1ae10b1603e9158856f01f48ea42ab80fa2e22150c07d13f10a5603e9220851b01f4a1f426980fa4102124c07d0491099e03e92d884ab01f48df422980fa) (q (ReplayFast.packedGroup 6 0x802101c42f0393072c1a241c58396557a05bd19d039500be017944681631bd43ca804f025e0894025809da62a0db457f86a5069a0c54013402f909a52fc097804f06860d2401782b9288e027455880b1016e0b4a058c12f10320d24147864d041e0fb48b6919d052d02760278343013a012c98a804b06e219549aa80b0827b04bc9588655009a113c09e40bd99ce3a941de8ea0805f00bc37a840122d500be1a1804f0dea0e9437a8805082a0d041a48343025e013c08c802f0c26080c0e480bd0576071437e837726d20d4c1bc94530ff2188a101c09301221fc416a8960805f02741a1804f025e195403187f105aa00ba04ec09d009e080c9ca826905723f8c15d86211ac60eec7e74203a522511a04ec04f0cb5014e13087dc809f19641e9812f00a603ec118864d058e013c3374081999e06ec723405382c215cc198865707a604bc025815b00a639140a483d50776391c1ba8cce80a70cc4097815b07a6012c32b81610ae6119c6fa8e4702920f1466782bb021e3ca4040404b80a6012c37a809d07a6195c505812f083e37e4864409d825e012c02994c92ad202741f683510dd9014e37a85f700a61bd400f92f300c506be55881b114f5014e09186f5003e07b402981191cf603ec0f981af1d32061c0258594835f048c02986f501f60e92029c6f5003e04bc07d81f307a60584856804f26f202d4975833a80971bd42fb8123254e0cc408c8053035e04bc13285bd04060ca4112804b024e269a194c74b02320b4c09382770dd50b4e53d808d036237ba101c1230662014c0d78265254e1bd42fc82d30aae1114097925304060134442928905150b4e62e854b19ca16ac26e8fc7134d0996953812300a60cc49bc83770122018ca5e41af866207cc953937903da4c041bb40538dea014c2fb416b8cea2eea078c02726ae0132029c3d100a60ee4a5e40538dea048c1e883310232014c2ab86b50d7a0ca415e82d301e209941dd83d51a2903c60c7818319d60f546764053857a048c8e386f507a20cc408c85f9025e0b4c0b581f303da016c07d86f5246603c494b80b5297e033c029416b8662048c1e88119025e1d2c1e683c9035e10a40c2816b1a2a0e3415982a71a120ae468583b1088510a666f83c51ce906be19883d10232063c0c18ced071a09ec32a833102460f4408c812f071a060c0c781af19561d2c0d882b3054e3fe467082b919c633bc22194d30d32270c487404b8662009c3d883090096155c844804c883b3a8c0c18f0a88333f842cf8eda882730149ea8b38881b0c242aa405d825e017453d94771425101e2e1838b1dfd080e11289e504d219a40268ab114d6080c83d440586120972201c22513ca2ac41018d2887fb4d3413d4075894201d21fdc47700e90f562468074879b142c03a43c98a2e01d21e2c49500e90ef624b80748777126c03a43b7893a01d21d9c58500e90ebe28a8074874f123c03a438f893e01d21c6c47d00e90e2e2bd807486e7160403a407b8b6a01ea1a2c5b700f50cf62dc807a865b16ec03d4303896201ea0e7c1cf00f50bf625a807a85d312cc03d42978b9e01ea148c5d100f507460e8807a8397072c03d42458a6a01ea0f0c53700f5050e1228142806f00dc0f0428f81f64d3a13cc435068900de011803684e71174203426f8d9610b20a1c28f0285098630a87ca844b2ac403a8203044a013401390c5094a4cac9ab8a7b088a446a11ecfef004d089601381e300962974558929f05ba29420fbc6090d9a0b9a0f1c155046e2ac20ebc5971461074e4d7802682bf0fc40af8410838b00cc039817b06ed06f62c5957a837304bc53d419d92d6087c4fe41779e0e1b7c78d415d8b16046209eca7b04ae284a050c36511c501c69ab802680df4be4026405da6a601d2013c071014204f4297802700ba19ac037889f04521bdc097801b03c205742f793a9050a447a00dc66b0b16006c1b98e2d02ed0576050805d004e04f40978a6b00ea48fc8c6807113ae01bc5a4811904364c5c57e829704f64e541c28d7c80e3028409e80710b7a21b209ec07b0b9201c661583a70caa0176050805d1772009c038889f04e64eb413081f680e301bc4eb8b4900e22bf41f8813d014201745dc8c2b00de2d241f88e6504f6009c0d086f7113e14bc90e812f14d64c5c08c81d32b0d01c603780a100ba2ee401381a10dee227c038807b0a5e4874a73815d0b7a1c0495b81cf02cf19b43bc833d01550576050805d1772009c0d0806f0dee01c403d921d0a5e275c6158b49113e4ec413d8151851a561c08c821b03890176615804d025e29ac02e89d700de2d240928afd014205442de85c901b321b403d405d80de2d24050812515fa017461580d9043604642c581510b7a17ca0a8c6ef0dd60fb4084937281b310441f69385021206dc13d81e3269a13247a5405d80de2d2401382d1113230546ff821f211e4fc42f5819d0825009e0138bb9148201bc5a48c2b065e2d3c03a4027814201bc5a4889f00ba275c0138a3102a20fb41f88afd0a520e9401480d9009a1b8c22f8ece804f106403a8a4100de2d24615802724da3052013c06f169202842c58119004e0a4457e40278142162c02e89d700ea14a401383a5009a01ec37185ef08be118c2e4907510a241a411e405d814229040378b491856057460a805d0b1617c408c405d825e) (ReplayFast.packedGroup 6 0xe1c04e82250052070c01381c501520c249d986f701920c6493f83ed281e006c9888118838b2f94215929f15b902760148225038604c404e41c38386276205bc02704f6099405b82d72b39070e4c48089132d06ee96680268163569c05841b99aaa06e41dd83c501be3ee42eb8fba83733c0c6aa8e21031e468472141999bde3b6c0ed8e48831b0b04132403380660d8c120823f29ee53120b9c40314b905be02691631562433c57f4147871e35620a1c249057d04fe7e48d5d03763f4a09cc12f0271026604c8123039607b204cc4c1004e04fc253911708ea0264930413f804e2f940918bbb29463d52074cbbb02460d9c0ea88090e964fec7928309088a4ccc253802681932d2c30a853b114e27640a38aff07e24c5c08c801b233a0c2205ed2a7005d00964538bfb1105003e0078029019209a40138025015302a48048f3115fd02a68048b4a804b003c1ae8a21036e003c0548025259e172400740a980524bcc07d80a904a203a40b7862708ca050c05e81c7007209b416093be817b03ec01492f301520944ad0816f0c4e050c1e580e908ca4f4c09781ed07ca424c09f914f0636091c08c80850f761b341cf839304f60e141be80bd031a001a0a1c0fb01520944074802925e605bc31384652b42050c06482690796504a0a1c02901f602a412880e925e605bc3138465038e0324134802700724f4c32a827b272a050c1ad824e82df1aec0b940a9825e02a4134803a815302a491980fb25e61bdc22f88c31a3642a431392d305660c1a054c07f0152048c1b88a5d15624b2481383ed1d0a04ca054c00f03da06dc01380a90a4e40d209cce9b156103ee07d803a826729441f88a5c821b032c0e1934e81f703ec02680290a51036e27f80da8213298c55840fb809a00a4111857301f63a0400740fb851e06e403f8029009a088c147825701f62e641b8853f026503ee014822303320e7408c40af825e297203fc02900fe27f452180af233a270c1f683f10cf227cc084827a815f072c01380af04f602de340916113961bb2057c029001e029432a866e814b1b8c01483a480ff00ec407802907da0d4c37640258052287c0978a8917ca00ec134842b065e0094026825722aa2b741ae82db00524b2450f402582f200a450f8be50cf200941348d29085500960019465001f072c0078097018e034406980d5004a07241348ec4801f00a400786b90d761acc150400f807601fc00781c9067a1af41f283e919d200a425483ed04023fb2007c03b00fe09a4014800f00f62a440f78da101420fa410a93d3019a0ba405a40a1901641f417492b9275d003e01d807f00521af412283e920d650e425c894f20fa01340f7800f0c4d01fe134802901be0a5c03d81c90d7a129427d84ff24fa009ca1c82c5027100ee064802980520fb405b803a805300ec0e5852700fe0284026802907c60d3452c8026805300a407d803b03960094050804d0582009c2ff8267014902a60b589c280ff01fc1f182c10142013401d81cb0152009c0db90350bfe199ca3684a505c605aa054c0270a4a454203fc03b039600a407d835706ba089403f852508562f940448adc80ff02841ab822500760f841ae834d039606dc02680270bfe0dac81a82511d860434567403b8142013401d807f07ce0b0401385ff2abe029633192ff02d501fe1f6919d007707bc01480fb004a02a4052807f052e00ec1488380807700a407d8025015201fc052803a80ff05bc03d8245059900ee01480fb038a0a5c4d0807e805300a40e2802900760fb40579157039102be01d8029039602bc56c80a1012e24d427e820d13fd00ee05780270052072ca0783e50d7a0cf401d84a502734ddc13d40af8052072c37b8229027202bc1f341398052072c03f80af85d607ba03fc02703960fa435e86b70d760d7419e807b094a484410a8cb126ee0c84328827a8053009c014807f182e2eec25380a1009a17fca1a91f0805300a4aaf407f8052557c050804d004e19d403f8eb1175101fe0138855047100a6014807f015e00a41a18c170142013417b8a6d004d02be01486f7034201fe1478ba8805302840268271025e089401385ff02720bb437b80a1009a09c40978225004e17fc09c80af0cda01fc1658029058e0b3a03fc0a1009a06dc138812f044a009c2ff81390126075c03f85c1259e2f920ebd4eb03ad04e6900813884e309c4147c7b1004d09c604982710472028402682ed0dee4a4ca75894f03ad09c60db80a1009a09c40138cd100fe2f92138c5c1259e2e6201dc03b15b20cf403d9211228a401c27e860f03de24d417083e70d6e0b9432882a708350986097822484074acc19e40a18caa0a3c1018261004a009c138827b272a0e14301932705a6198c16082d5014234b46fa950e85ab2e64376852507da500435442d3871a172480b428f8406009c13885bd0caa09ec9ca8603261a2d62136c65504cb009c13d939522c108561f483e7042a4a62101c261004a072c10193b30dee0a4414b8da103de029407182c901420fa492086bd06c60cf46f3950e84c305e43149395004e180c1369208846310647ed4203839607240b7807b012e1ae421f826083c351b402686630c0609ec33284a50bf6072c101833d0d7a09140f08f330462098633582cd13264fe4313423183961af41f483e5063a032425482970d26))) (q (ReplayFast.packedGroup 6 0x5cc08f800f0162162c4f28807037a00840078807002e27f4015806f009a04944f9808f061217248ce909107da14842b881b707d6058c2548cb6811f003c0268553051a023a058c0fb013b005c007806f023202c44b589e513fa0a2c1ce836d1b724f24a59809c8163005c08c80fb009a02c44cb8a5d04ae5542058c04d023203ec007806f015625f40738257296602c2057c1050e5d02b6097947714b90296097804d014a51dc4be40a5809a02ac08c80ad029e029401340ad802e0fb4099941f021102ae10d823b018a2ac2038c00f0156467403840ab802e003c964919d06123a6c05740a5801e2eec3d88071861204e2037c06f07aa03c2037c033009a08f4521947704fd00ce00a8017801e02f400b4025838201c200bc0c1015604bc00780b7044a0094336826b014a00cc00b825120ea446c0268445037500ce013866d001e00cc9f5804d0bfe3af49008afe8067009c01d8251006601bc007866d04d6117c0a0827d0c2256d42cb827326dd029600780ab007602dc012812f044a0b44252918d014a1094298802b189622041748123034e067c2e4932d015a395c9f540ad804e013406485a304b214b2052c4a5001e02ac05b80250cda09ac013812f044a029405683030b9203cc9f5804d244a0b0432082c7230103ce007803b04a200cc82c903101924ea4929813b0b2d0326013800f009a17fca1985a2815b003c336826b014a4f4c9dd80f305c208340e781d102cd02963368461015a138a012c027025e02dc11280c1004a2bfc1a780a50f622eea052c8a7025e02941124025801e19d418c80250dd616f42e48405041a074400b84a504a243141b7804d02463e144c9407f801e02cc07c867501921bac2de85c900fe101404d92aa81f3081c60b40b7825e030405b804d023603e4091823702dd03e605b804d01f2111403840f9801e155c140852101f1046e0078155146a095c44288350c32111409186a30aae0a0407cc6bd0b923ec2060d355015502de32a80aa8167081c5d440b186122bb2055d395004e09ec0558603001e17242de8121080902ae9ca86ea8153290c5dd809b13b1023e22283fc80ff170c51a405981ba427a007c07f025e003c54480ab03c6003e03f8059029a02a4047800f0006271c74a8af0814b4aec00b400f804e26bc007405980b202a40528a3480b302a4047800f004e01644d789c680b3016412b804d016204c432a80b6816302a4007811b00050166054800f00b2074c0014059811e394c05489c7248e455402c40a980fe2a14054807f01622b7410481aa816301fc055c04b018502a6047807f0096030c4d940a5811e0d9c50f8b3b251d023e03f803b0dea0e6c017400f811e003c052408f97762f94013808f009a1f34054812f22c502a60978be5011e01342cc807f1562092c058811907a20dea047c027025e2ac45f2807f02f2180c8ba82c125264d1457f407f80fe023c052cbe504fe39a4061409986e60c2a047c08f013204bc03f88bf01850266047807f002a04bc04c87ed12d609dc4be80ab1d0e052c42d823b07ea0fcc15686ea813304bc04784030262030a047c027224600542158d29143d01fe03f808f0182023c01386751a51003e052800e811f09fc5f2808f015200ec007835d014a009c5dd885b023202644ac8371027a09ea047c1d5016600ec2ef808f11422d2c57f834f02bd023e00780a5004e01fc33a80c1065e4a7c567808f0f621bb416081cb285903060138675001e029458987b10dda072c4e581e0816702bc0978a1a81574e2c9ea80588153053400a409d836e16f410640819f4e346407f8d1480fb08c4030c711078a3f5c76c859f1fa1006e32b86250d96006c35c86bb0485006e0308625053a09bc1af94110d961af400d807c80c3189403083c30d96086413c80bb036900a60408e44804b00944324017802a00a40e780cb01be18dc35e834308020f9c01382c106c61aec0e6833d094a108437182fb002e12bc912804c805302740668015067e0b248c0802905e602cc01180e10156030204ec015013a0634ab4802e813b005404e80a9068602ae00a80ab0d7a03e4371807b07ba108207cc6bd05ea0f8403dc33d200e01ea054c18d0046027435e802902a202a407180b305fa03e417940a9802a483401386bb0d6e1af4054804d038652b4211842107ba0cf4252921126ee09ec153865083871af416083e1040506361a1801482a3027435e80150cda02ac174833d07c20d0c17a40ab834219b41b286bd27a602ac056834705f20c0c07cc3e1067902a635d84af06c60d9435e92091c120f8400b833c813b04bc04e8c170052005488881e707da38e408c409d844a009c0148675013a02a416f804c81535424054869a81934fc44e340a9888a0ebc1e389c708be4b94001409d804e005420582d1013a013433580270cea1a74193818d05e9027613d86030cea49fc98e92f920461a749f1806b0602536407c84e90eee0dfc88683f90e81006e33684de802b009c00a8675003601342ff90c50dd612942de831506321af48f8825c802b006c013804d00520274ac5827b025e089400a8e6917ca06949584015969600a44ec8407182e02a429083090b92467400a85a48153229c14a8150813b006c0268b4b15fe049413f401b84c2006c04e82dd004d02760138367013a071200dc367004e) (q (ReplayFast.packedGroup 6 0x3c1e9804b00f600ac0d2807f003e01740468eb3139900ae025804f001e00ac3799289004a027402e407b801e1bcc944802b004a017403d807f013b2f7450e808d11ea2f5a03fc04f009501ee025800f00ba05842b98dd5001e00ac00f81610ae60b0c027c1f5001d012e027802b0006012c061404d9bea39141dd8e488097012c00f805d0056102c0018131132100be2b9830a804706949a6401f801e1bcc21182af001e1bcc2118343001e1bcc21182bb001e196400786f300f6007c0c0802f0cae108c01181d50056102c233822124e63f1c03f804d1bd23c147e68d2729c101361dd804c80ff35846918d0f045632d40fe8922809b35747f0807f1e15008e00780fd016a4bac011804c805f003c017800f0de6282c176407f83fa354203dc02f001d01d61c68e3e80bb003c02e81610ae604bc0278155011a2a8c031c3af28e1013e027800e805f00ac0178160809f282c027405d801e04bc02e81151416055411b800f025e00ac09b8a8680bb003c0158161030200be01785928077333c1e28e468057003c1e9800f00fe0174015803b267e1364772403b801e00ac3798ee505de108a015c00f0de64a24007805d02c205142c6802b007601d403188cf13c6049c4b44075801e05842c688cf001e01740a2833113e228cc4f1819712d100ee007802b0cae00ec32c800f00fe11140b0858d066215cc03d88cb11920e341d7807480f7003c0b0807f0aa201740a2858d066201ec51689e113da065c4b1407b888a01ec9a68a2e80f7003c2b983af029201eca5e94af155a063c115403b801e00ac32b805d02c21634198840b00c6027401d8127132251744b2409d91965174464402b801e19140154063801e058403f86571bea15442c68e491c8e018c1e2868d199d00ee007816100fe154402e81450b1a0cc40aa83af00f6018c98081990fbd00ae0078659001e00ec0a2807f0cae37d402e83310056026c04e897b155208741c68f06813b027457a8197139902769be8835024e261a04dc15515de4df4604407b801e15cc20e81488057003c0b0803b0da6051403f86571bea15442a5805d066215cc205802b13220ebc7e981931e760e344e4402b8056049c7248e47106a0ebc6cb402b82aa0874015403b801e01fc01d845f02c216340a281150cae111404d800f02c20cc42c6807f088a051408a845f110a01ec4a2409b910a254201dc00f02c2163402e807f0cae37d42a883310ae6102404d809d071a00ec4aa89472642249204ece591bfa077478c409b917222eca2e88b4811b1964007407f801e058403f82bb0dbe2c7203fc00f0cae058436f805d028a163405c8220809b195c026405d801e1bcc0b086df2466195c02e858d066242b403f868d26f2373415d82b50552021c1ba80630a6240f4184873d0ebe0bb449a83df001e0bcc1988b6102c21b7c205831f0002023406d808f061e027404d85c91f9902767508fd31f320fdc7eb409b96c20f542e48fe0811f3f3c7f183d51fb102362838fc70ce24ba4508407f801e0cc40b0805d0dbe195c36986f3215a088418682ed083e4a243434071a39e0882037c1cb067901760078ee5001e195c0b086d30dbe1544989854b028a163437990ad00c6043c037807100b901eea2e894c80e307cc045954a80df003c0b085510c42195c36986df0a961bcc0c982f1245a07c41ee824280bb003c3798143168d01362438220806f37d401b8fb88077170c4a3403787763ef2019d383044100ae1d785ec804f2bcc5508c1b01122ce2012c657001d0086807901f077a361200bc00f0b12005653a800e80270e342e48440801f00cc0978017002600845898b4b13fa0054007845f14ba00ac184828106d2009c0918e1b0cea27541b84021804e004c00b89fd0042265c26087b10049008600b8b4b0136003c0d892a1099a1114252802100560c22010c00f0aae048c0f281b700560cf2009c015001e008418480130076013401b805d035e01bc0d88a4313b202a407481e5036e01ea037c013002a003c010830900ba06bc5098bbb01122b3c0fb8a6280bb004c00a800f00420c2402e8a1314f62eec0448e8725922b3c0fb86e916b101760388013002a003c010830900760174054809b00de0232038c03b12d640bc4ec405d802a003c010830900ba2794521806f811227cc0fb872080bb0134007802106121344222855301560572026c013078e004c013807f007700840098025801e0c2400b803b01b2072c0868be7052e0cf49a781ef0142033410a401380420054007845f0612494c9d48b33004a162c9a585ef00260832012c0170ded008601085c91386009c8b9816a8043005432a800f002a09ec1c681d90ae652ca00ac015004201341e38025016500560078017002a03ec097805d0b16027202ec021009a003c0378a43142627944b5808f03620704091805d09a2103435181db108501be010806f009a0294038408f8042013450981c124bd01be00b8015009a005c05689fc804301bc00b80210162023c59b94b2811f00cc07d80b7011e25aa05bc0330042023c2038a34811f04bc08f808e816304bc00b800f002a023c1848021009a02c405b80bd8716485a05bc04d001e03ec0108309002e005404780b11d360672058c00f1d3628d2047c02101f6005c0aa897d080e2972015d009004d0086019812f002e) (ReplayFast.packedGroup 6 0x3a06bc0d7001d03be00f8358814f029c00740e99026003a073c01f11e103961b0800e817f007c05f40e1803e187206dc01f1159033600f89a48193502400740c58b1e003a061c6db001d0306378800e817b1b5400740bb8d96003a05bc01f085502d600f8b108167007c59e40b1803e2cba056c01f121102a600f8900812b007c52b4091803e296a03cc01f1209019e36f800e80cb007c4fd405b8db2003a028c58d001d01262c4800e808b007c7a9402b83aa00aa020c3d7001d00fe01589728073007c1c58b35165e280c598401b801e04bc04a80450b1a00e4024803f008204fc36c8659087a4e0ca5282550035010615a8038807f00e4a8c800f00b63e6c05a803f00020c0401c8095008a16340288657232e12248e78fc909ca3f8402083d903fa3c2a024c039056a003c02d804900720254022858d025e1b6432b86590912088421e93830342529202dc2af0071012600f84e51f36012430e8fbc809302d401f8001060201ac022809500a202c41d183a10e120c5c75181a3033e357472495171e1500fe14e8039801e0254022858d0cae196401c829b1bea016c7f14039801e00e402486571e76357401f823500ca3c2a024c2bb0091016e0578fc88093003c022809503463a8c0d38e49020a3cec0248f0b03f2016c7ed8039046a01ac7cd830101ea195c6ce8fd325aa473c2438fe3203610941e740659aba3f4c02880ef00f21c2486f80ac80b70254022918d1fa63cec01c82350506009402d8f9b057e068c7518f0b03f203d41ff80a880b7003c00f8095008a46347e9858d00a2196415d8d5d04423fe42338def09820cd48f582d10e1202fc86f80651fc500e600082a9001e3cec04a80450b1a01446ae80670da60a8c32b86591f36213c9e687090e161e2c38b80b31fa608848bc84672706130469c8def0122016c7fc803901763f6c212843709de12b41738385205a197a059d2d5231a054c1868fe31fb60a4c1528397060a487c75182051f7901160078657001e011404480b3016e3f8c6fa8fc90cb202ba05bc5030d2902ce0708488815f05640d284ba808b003c7ef8fd3077a0e9c6ae8fc905763e6c057865905520ad47fc80011e763f6c02280b3104e02dc7de8325063a3f8c7c7865f0c5e1eaa059c00f1fa63f7c1de8d5d012a196415482b51e760e9c7e48ff91fb6011406e8001046a08b415d8f9b07063c2c0bf80f500023a8c69e81f9064a0ffc7f14045817a0e0c7ef83bd1aba0aec7cd80011e1601142b08ea2808b007c07a84ef046a0c0403683ad1f7a02cc02280650d3502f600f800f1fbe0ef46ae83a71f920aec7cd80010602015404a8827221a02dc7de8f0b14ea03d42b088c11d4607f40cd83ad1fc21b2c1ae8b610173103415b40b7860202cc05ac0f51e1502ce88688c1016307ec78540af9fbe0ef46ae82bb1bde3e6c15a8f3b0552000411a825b015b0194054c3851fc5025604a8fdf004a02a47e983bd074e35747e49379021e0aec6f782a9056a1a5c7cd80011e7609d47f140a9804a02a41ba8d5c8153009404a8fdf076e37d47e440a189b208a204ac00f012a02a405686f10bee02bc0ea85df1e1602847248051025e19648bc938308ce449c26092571d46530c0fc8f3b02d2554c6f793791ab902be00780a9004a1bc405685f7239e0284a748220815b00940568fc9012a0284724812f020637d47e940ad815202540508e4900a204bc00f800f0f72045445686590cae014c6fc8d29042102a62c98095801e007c01280a91fa6162478580ad03aa0e3404a40ad815a357478580ef0142392401e853b00a202bc76d81070e5d02be0288f0b014214ec0568d5d01de392401e9301015e3a8a056c00f004a02a47e9806d0b120284724868d26f20ad415d8def0cb20aa479d8f9b1e16010c113800104be52bc11a8b410e323a8c1fd8105072902ae0d080528153003c8c6858900a2473c5878fe08143003c09780851f921b4c05080510cb2195c8e792731fc202a42c48b0e8153014c26e80a38666105a050c123025e014408a808504424de415a82bb1bde0aa479d8f9b06720002042c2472632003c369861f05550146785812f00a235740c08195031e55d47ef8e49014604441109127231a4c045b5823101be083487b848280a3003c09780a9083a392402880a1030202ac2c494b102b6044c04240ab801e0604054841d1c920144a8d8f9b26f237bca0e80e51d4602842c985511f92011c32b82a9056a0dd40008f3b1fa608d45a0830104b6109c23f8165050d02a600780a9025e06040528e4926024de40f587b90cae37c2054c00f030202842c4868d295e196411340a5a29e032ca0e40a1801e04bc78581811fbe062c0c88ea31c92453c8c28a7501a2029a04ec2a9000102266fa932880ff05dc007407b803e0e2c2e183a914b501767f5800e8057003c01586590cae017456d8ad701da2b5202ec00f005604bc32c865700f601745eb801f024a10aa02ec01f001e00ac097865700ba01ee00f842b148e2a1c9ef8a8280bb0224215402b801e04bc02e86f10cb2195c0158a8717ae2f7447a81b3143a06845cb402b803e003c1e0805d025e510c0ad86570cb210ac03d802b150203b4541407b926203b4499405d803e10ac001821f017a000a027c01f0856049456b81b31591012e1e0800e8057049c10d8e24803f)))) (q (q (ReplayFast.packedGroup 6 0xa002c0250009004600183831c7a003400c8e30800b001400d83c5002637d400881168027000c03b80bb014e0882007ce3105b238f2002c009001e014400f8b61239e009c00d802d09fa004c6ac80711ab6016c046846709824e343ce879f0e761c7c002819f199e343c41c80a11969001604680030706060467390e119fe00240288467098204bc68781ad01ee07e47bd950302e207540f48005013e32d2009c00f0012000c05d81a3002500b6001877d00364ed402c818101c60cac0ba820f077e0aa400183831ac6343c6aa8ce719fe13b407b831103fd007e1c2801f056a007c14e82af1a92000c00083010176358c6b084f90706343c07a81fd0712029c003401f80060e0c00f82bb1a4635846b182a309f200040358235061e0a1c8868d0f03fa0e8407b801a803f000c004800f03020e0c0088d631f423fa47a081a3034e3aa472787c30e7e431c413809c803b000c05d887680270d7415483aa80230234007800900a2056404380990975003e00d800f0c2a000c05d812f138a007c008802f012600740168031012e1a349ba8060801f023400787d30426000a007c00f000602ec09789c5003e00bc008801d005a00c406380d101a60354346937521ea004a017c0090b26000c097820d0126004200fc003025e4ed4008400f800604bc44380108007002401a808d004a0314028812f0006012400f400380060234004803500a2009401b802f003608848bc817f01be03746a6953b0d2a003c0198001018a3f0c9cd85e3007100ce0128003001200d40a98051005e023401e817f01ba00cc14c403d811a002401a815300a200bc8bc8220806b000c0bd803502fa037c241903d297a4a94017864700fa0cb2017c003005e002201bc487091200d406f817e805f068ca574003811a00dc0018025001215cc01e802f00da0c2c02193df181100be01e80090ae6170c03a802f27aa2bca01ec0090ae600f4031830b016500f601780b0800700f401b80b7000600242b985c300c64e6456d403d804a00dc004812f00a2011c08a803d00b6026c047808128ee015a047c09b011e4f549ef8948813723dc479945d11dd023e03c80ad28ba02a2045cea101723c1a023c01b004a0024028808b06ea4de415482bb056a0004a99804701ae026c0478efb1e0a3714776810f04ea1a5c788409b801201449bc8e9f1b5e3a4c73f810f04ea1a5c754408f803613a4004805106ea4de40c1809b1f2e37a47228f3704ea51e434b808e813707e4004805106ea15440878e3d1c62026c34b80cd1f860f6a06bc0091d423f1478385510173060c723404780d60f547508f071bd63e6479c81f90992011c18082d921da0f3489c408b825e0024028802527224c649e7801b04420eec8e7848925aa35846b180e10dd206e202bc1a11195012602b81a50091015e004857320de01260018bdd075e006a017c02f0011010e1858aea807b00240288409003500de01280570012031401e83750912038401b8d54807b00240628049025e022c05c85df0086035c06d81150206356401e8f07258e04c401540db825e0024024808b053d035e05c808b00120124062812f02063a82021c009018a0124097808b0172015c081808b0012012406285df1d424de403b8fbb1bd6033402180f91e0e060c0ee81f9116206fc48e40b980ae04bc0048049018a022c0ad8e431c1e03842448e471c4a07e405c9379056a0aec154800d1c6238f400080eb236208d41ff8e4e817304bc0048049018a022c0ad80571c860384244803a80af04bc0048049011603140ad80571c1e026c667804d025e002406280490116015c0ad8e0f013600ee01d801a81374de400682b505760aa47188e3d023a000202bc05707e2036c0788129016d022e004804901360234233812f018a022c06b409b804a026c057c0c129ad026e1108009018a4de4024812f049a002406294e8810f08bc33c8c12810717f49a6844527c611cc1a5407f976e1a045d940098012006a036c30b1809015605b94230aa900e60018039004602c201cc3f100462baa013c05924f1002603f808d004a04bc04180151bea009c00480ff071e17946ac82bb05523e64000806b00720ac40778fd703fa015407091b11fb1015634c809b0769002601280831bea009c07b807f011a3f5403684e901e60aec02a82b505523e7479e80090d2e021c11680af236245dc7df8dc71f2207eca5c40af81be14140bf92351fc9020e03f802501063f2c1ea8fd50912473c28180e122e1020e03f8025031203fc7e2848901c203ea03fc025017601fc041818901fe3f14053c35d0619020e03f8025011a3f2c1ea8fd50112122428180af1fcd01fe01280a70552000403f8083056a0aec0468df5004e02e407f8385001102e607b806b01ca02ec1c18f991e720c04413910d04b637ac7fc8fd109ce0e840fd81fd03f23eec7eb8ea107322d840cd80b8814f03f40798df5028e3f5203fc0e5004a04bc05380d50d1a01fa07ec0fd03120e3c6ab40fd9f960eec6af40fb81fe3f1428185011c2903e67e2810f1ab103ce07f83c51abd01fe03f8d5f07760f147e585d71fa901fe0c4838f01fe355c2eb8d588043172401040279e1a03fc783400f801e0e3c1e2807e804300840138d7b01fe3622013c38f078a404a00fc01f004d03c600f81348103007c209400f8102) (q (ReplayFast.packedGroup 5 0x19e4048401f803604bc004811507e205b41ce838d0ad900760468aa280371a2433c868b004e007c1f8801b00d60074928401f803e3e8c007852100aa007c33c81a500560ecc014402b8a9204ac014c0090159009e9be801f8cf2007c04680b2803b104400e840e803f0d3c33c808d00120fc48438950803b07e4096401b869e41ca000c2bd000100660618000802702f4000401185660002007c0670001003615c800080170a9c000400980820002003c04b000100160d089ec80070004033834a800300941c2812f00120014062800301d200940468007001a003c0ad80010015003e3e4802312f1002e00e8cce800304bc0048005018a000c074815b001600949bc82bb056a0aa40008011115237e4562400d8006001400480c5001a0aa4009800f28ce0322007c009018a4de4052930103e10036003800d034a0234012838502b2358c1dd801a801b000c00580070012001406280bb138a15cc8e6835d039650e2005c007000a03040468025001215cc1c2800b001a069400781a124de01fc33c8484801f000c07480c11f9e0684233400d800a03040018025070a001c04680e90012031409781590342119c7e78053037e04ac5d58e4f071a06a2005c00301d203040978ab50342119c7e781a50f59001e0018005011a0094074812f000e2a0454380ed0465001e00380050182000c01280e9011a0e1425d81a108ce3f3c0058bd704162e4a005c7e701da094a003c003000a03a405b8025001203140038933126e0e44462400780060014074808d004a002c0038a19142e03b450e4007800a009400c8007001a003c00ec04d0075003e001808d004a03a400480c5017604bc051400d800a0064003800f0006023401280e9001a0a8c02280bf0002122400e8e311c9e391c12b862f17a5003e0018009018a02ec4e2808d004a04bc5cf94a5009a00a2006c019004a0074007800c803b000c00480bb06ba0c34062812f010a088200cc009018a4de415d82b50552000400e80a50021002e001800501d202340128009018a007c005937905760ad41ba801906262f5c2298a1c8033048c00180e9005602dc0128009018a00640c18027065e3a4c7cc930103d60fba013c123000603a400480c5025e22a450c81eb071a4c04045400b800a000c01280e9000e2864057838d1ab1001e002800b000603a405b808d004a0cbc6a482af0546011405f8d230912001c12b8bd28017000c046802501d204bc1898bd7143a356412b84870016348a00fc003004a03a405b808d001215cc0c7818500320c4c5ee8bd7274615bc2084019804a000c07480b70012031405d823b1432077c73240138646) (ReplayFast.packedGroup 4 0x4456d84bb27b5004600180b70002003c0468007010600369ef8ad480170094006800300160024046811507662a04543934d03123d2a006c003001608cc00483b30229002e012808d000e007c0058a4b003a4f7c550400b804a001c006800b00260052006c003003206941aa82ff007d002e001801100160034000808d003e0064007802108ce0bfc483803e80433eac6b98f771e920cbc18082351a561d6486f934d0511007e03d81550182024400780250216025200bc951024a02b200acaa900361bb2009c06907e20242001c00f004a0224000812f0012005400b8013003e443c02f80028027004c0ab8002803f00640d08015001204bc00b8073003e1af4a1c401f801e04bc00a8009002e009404680131c5a0cda00bc017002a003c0128089011a000400c82ed0006509c13c801f16c201ba00fc001001e0094044802101b10056007840d002a032c067801f2406017200fc00f081a033c065864b0002003c01280890041005600785550a6215640468019003e00541769548803f007c00ac00f0029007e007840d004a02240048001025e007c1428020803f002400780072b5a00040c38559088a0094044808d0032007c0d0821704c6459467b83bd0f81007e2228409243636fc131401b800e006c340867915f5006e097801f0036))) (q (ReplayFast.packedGroup 3 0x2442d80788003000c046800700160064000800515ea2b6c2fe81a5263647b456681a113e100160008019011a002c002800d01664df40d08064800b000c005800500020234007885b17ad003e00180010bfa003405b931b0169003600d93da800b004c000c00500020052002c0030002006404680070012002c080893104ae4d3405588c48003002c0008005000602dc04680070c52013c006400580224b5c0054001801e0004041800b0036023400c80171a52001c9ed8004802f000c42d80b6802300441d9801300220ecc00ac08d000e002401180e71cc9004e04680070012002c00b88f68023000c0038629016e) (q (ReplayFast.packedGroup 1 0x1c004800b0002003c4a6945f15e5003e004800b00020694007824b11e5003e00281250015000e0018ad6801b000c5e94005800602dc000800b004a) (ReplayFast.packedGroup 0 0x4bc04680250012000400680050016001c09280028013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38278 : (runProg 6 (evenMask 217) (s38278,get4 s38278 0) p38278).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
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
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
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
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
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
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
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
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h54 h58 h61 h63 h64 h80 h84 h93 h94 h100 h104 h107 h110 h116 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3653 u208 208)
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
  have u188 := (R Z3859 u208 208)
  have u60 := (R (R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64) u188 188)
  have good : Claims4 f s38278 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4239 u117 117),(R Z7808 u104 104),(R u1 Z3 1)⟩,⟨(R u7 Z719 7),(R Z5248 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u93 Z1582 93),(R (R Z5833 u60 60) u117 117),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u57 Z2515 57),Z7023,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u84 Z179 84),(R Z4666 u60 60),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z915,Z5376,Z915,Z915⟩,⟨Z1788,Z6422,Z1788,Z1788⟩,⟨(R u63 Z2836 63),Z7207,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4831,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u7 Z1135 7),(R Z5587 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2021 71),Z6770,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3325,(R Z7440 u80 80),Z3325,Z3325⟩⟩,⟨⟨Z546,Z4956,Z546,Z546⟩,⟨(R Z1340 u94 94),(R (R Z5696 u60 60) u100 100),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2253,Z6871,Z2253,Z2253⟩,⟨Z3613,(R Z7623 u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4358 u120 120),(R Z7847 u104 104),(R u65 Z22 65)⟩,⟨Z775,Z5285,Z775,Z775⟩,⟨(R (R Z1656 u80 80) u94 94),(R (R Z5858 u60 60) u117 117),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u116 Z2598 116),(R Z7068 u80 80),(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨Z270,(R (R Z4721 u60 60) u120 120),Z270,Z270⟩,⟨(R u84 Z1002 84),Z5403,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1839 u52 52) u164 164),Z6614,(R (R Z1839 u52 52) u164 164),(R (R Z1839 u52 52) u164 164)⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R Z7250 u28 28),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z431 65),Z4852,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1172 71),(R Z5615 u60 60),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2083,Z6794,Z2083,Z2083⟩,⟨Z3382,(R (R Z7474 u80 80) u104 104),Z3382,Z3382⟩⟩,⟨⟨Z580,(R (R Z4999 u100 100) u120 120),Z580,Z580⟩,⟨Z1386,(R Z5730 u60 60),Z1386,Z1386⟩,⟨Z2313,Z6894,Z2313,Z2313⟩,⟨Z3689,(R Z7696 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4482 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z845 65),(R (R Z5308 u60 60) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1704 65),Z6006,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2648 116),(R Z7123 u104 104),(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4772 u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1023,(R Z5449 u100 100),Z1023,Z1023⟩,⟨Z1924,Z6728,Z1924,Z1924⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7284 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z476,(R Z4880 u120 120),Z476,Z476⟩,⟨(R u84 Z1213 84),(R Z5643 u117 117),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6819 u28 28),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3430,(R Z7530 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z626,Z5037,Z626,Z626⟩,⟨(R u84 Z1429 84),Z5763,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u63 Z2404 63),Z6928,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨(R Z3967 u60 60),(R Z7738 u28 28),(R Z3967 u60 60),(R Z3967 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4543 u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z891 84),(R Z5353 u100 100),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1756,(R Z6194 u28 28),Z1756,Z1756⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7163 u104 104),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z332 71),Z4794,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5482,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R Z1975 u110 110),Z6750,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3120,(R Z7365 u104 104),Z3120,Z3120⟩⟩,⟨⟨Z492,Z4927,Z492,Z492⟩,⟨(R u121 Z1277 121),(R Z5667 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u43 Z2198 43),(R Z6845 u28 28),(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3500,(R Z7589 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5202,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u93 Z1490 93),(R (R Z5783 u117 117) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2459,(R Z6982 u28 28),Z2459,Z2459⟩,⟨Z4071,(R (R Z7760 u28 28) u104 104),Z4071,Z4071⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4266 u100 100),Z7820,(R u1 Z7 1)⟩,⟨(R u7 Z725 7),(R (R Z5254 u100 100) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1604 u127 127),(R Z5840 u120 120),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u121 Z2535 121),(R Z7028 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4679 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z940 u20 20),(R Z5380 u60 60),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1816 u100 100) u107 107),Z6502,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u63 Z2842 63),(R Z7217 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4835 u120 120),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1143 7),(R (R Z5594 u100 100) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2035,(R Z6779 u80 80),Z2035,Z2035⟩,⟨Z3351,(R (R Z7447 u28 28) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z551,(R Z4964 u60 60),Z551,Z551⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z5702 u100 100) u117 117) u120 120),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩,⟨Z2280,Z6878,Z2280,Z2280⟩,⟨Z3637,Z7639,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4423 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z780,(R Z5289 u120 120),Z780,Z780⟩,⟨(R u1 Z1666 1),(R (R Z5866 u60 60) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2613,(R Z7075 u80 80),Z2613,Z2613⟩⟩,⟨⟨Z290,Z4734,Z290,Z290⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5409 u120 120),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1883,Z6713,Z1883,Z1883⟩,⟨(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),(R Z7256 u28 28),(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨Z453,(R Z4856 u120 120),Z453,Z453⟩,⟨Z1184,(R Z5628 u117 117),Z1184,Z1184⟩,⟨(R u57 (R u43 Z2097 43) 57),Z6799,(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨Z3388,Z7494,Z3388,Z3388⟩⟩,⟨⟨Z588,Z5013,Z588,Z588⟩,⟨Z1390,(R Z5736 u60 60),Z1390,Z1390⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6898,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3696,(R Z7707 u104 104),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4490 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z853 65),Z5319,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1723,Z6026,Z1723,Z1723⟩,⟨Z2655,(R (R Z7132 u28 28) u104 104),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z319 71),Z4777,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u93 Z1051 93),Z5454,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1937,Z6734,Z1937,Z1937⟩,⟨(R u121 Z3046 121),(R (R Z7297 u28 28) u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z480,(R Z4886 u120 120),Z480,Z480⟩,⟨(R u84 Z1225 84),(R (R Z5648 u60 60) u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6829 u28 28),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3446,Z7542,Z3446,Z3446⟩⟩,⟨⟨Z632,Z5042,Z632,Z632⟩,⟨Z1433,Z5768,Z1433,Z1433⟩,⟨(R u63 (R u43 Z2413 43) 63),(R Z6940 u80 80),(R u63 (R u43 Z2413 43) 63),(R u63 (R u43 Z2413 43) 63)⟩,⟨Z3986,(R (R Z7743 u28 28) u104 104),Z3986,Z3986⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4562,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z897,(R Z5358 u100 100),Z897,Z897⟩,⟨(R Z1760 u100 100),Z6350,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u126 Z2815 126),Z7181,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4801 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1108,(R Z5486 u60 60),Z1108,Z1108⟩,⟨(R u7 Z1984 7),Z6755,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u63 Z3231 63),(R Z7378 u104 104),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z499,(R Z4934 u120 120),Z499,Z499⟩,⟨(R (R (R Z1309 u28 28) u30 30) u154 154),(R Z5680 u100 100),(R (R (R Z1309 u28 28) u30 30) u154 154),(R (R (R Z1309 u28 28) u30 30) u154 154)⟩,⟨(R (R (R u43 Z2210 43) u59 59) u171 171),(R Z6851 u104 104),(R (R (R u43 Z2210 43) u59 59) u171 171),(R (R (R u43 Z2210 43) u59 59) u171 171)⟩,⟨Z3506,(R Z7593 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z683,Z5214,Z683,Z683⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5818,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z6993 u28 28),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨(R Z4107 u117 117),(R Z7767 u28 28),(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4291,(R Z7826 u104 104),(R u1 Z14 1)⟩,⟨(R u71 Z748 71),Z5261,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z5845 u60 60),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2548 121),Z7046,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4695 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z947 84),(R Z5393 u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1822,(R Z6538 u28 28),Z1822,Z1822⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z7233 u104 104),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4842 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1149 7),(R Z5605 u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2042,(R Z6784 u80 80),Z2042,Z2042⟩,⟨Z3357,(R (R Z7452 u28 28) u80 80),Z3357,Z3357⟩⟩,⟨⟨Z559,Z4984,Z559,Z559⟩,⟨Z1373,Z5710,Z1373,Z1373⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z6886 u80 80),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3645,(R Z7648 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4455 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z784,(R Z5294 u117 117),Z784,Z784⟩,⟨(R u65 Z1689 65),(R Z5970 u80 80),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2634 u52 52) u59 59) u179 179),(R Z7085 u28 28),(R (R (R Z2634 u52 52) u59 59) u179 179),(R (R (R Z2634 u52 52) u59 59) u179 179)⟩⟩,⟨⟨Z294,Z4741,Z294,Z294⟩,⟨(R u84 Z1010 84),(R (R Z5415 u60 60) u120 120),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1899,Z6718,Z1899,Z1899⟩,⟨(R u121 Z2953 121),Z7271,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z459,Z4862,Z459,Z459⟩,⟨Z1198,Z5633,Z1198,Z1198⟩,⟨(R u121 Z2117 121),Z6806,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3415,(R Z7517 u104 104),Z3415,Z3415⟩⟩,⟨⟨Z596,(R Z5018 u120 120),Z596,Z596⟩,⟨Z1421,(R Z5743 u117 117),Z1421,Z1421⟩,⟨Z2339,Z6910,Z2339,Z2339⟩,⟨Z3866,(R Z7718 u104 104),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4502 u100 100) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z864,(R Z5325 u60 60),Z864,Z864⟩,⟨Z1731,Z6058,Z1731,Z1731⟩,⟨Z2665,(R Z7140 u104 104),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z324 71),(R Z4782 u60 60),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1076,Z5465,Z1076,Z1076⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6740,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨Z3103,(R Z7322 u28 28),Z3103,Z3103⟩⟩,⟨⟨Z484,(R Z4891 u120 120),Z484,Z484⟩,⟨(R u57 Z1244 57),(R Z5656 u100 100),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2177,(R Z6834 u104 104),Z2177,Z2177⟩,⟨Z3470,Z7549,Z3470,Z3470⟩⟩,⟨⟨(R u93 Z644 93),(R Z5047 u117 117),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u84 Z1437 84),(R Z5772 u60 60),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2431,Z6955,Z2431,Z2431⟩,⟨Z4022,(R Z7748 u28 28),Z4022,Z4022⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4623,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z903 84),Z5363,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1764 u100 100),Z6374,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2825,(R (R Z7192 u28 28) u80 80),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z340 7),Z4807,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1121,(R Z5492 u60 60),Z1121,Z1121⟩,⟨(R u7 Z1992 7),(R Z6759 u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3302 126),(R (R Z7406 u80 80) u104 104),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z514,(R Z4940 u100 100),Z514,Z514⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5687 u100 100),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R u43 Z2215 43) u59 59) u171 171),(R Z6858 u104 104),(R (R (R u43 Z2215 43) u59 59) u171 171),(R (R (R u43 Z2215 43) u59 59) u171 171)⟩,⟨Z3524,Z7601,Z3524,Z3524⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5219 u120 120),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u63 Z1560 63),Z5823,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R Z2501 u104 104) u110 110),(R Z6997 u28 28),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨(R Z4116 u60 60),(R Z7777 u104 104),(R Z4116 u60 60),(R Z4116 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4308 u60 60),(R Z7833 u104 104),(R u1 Z18 1)⟩,⟨Z768,Z5272,Z768,Z768⟩,⟨Z1641,(R Z5853 u117 117),Z1641,Z1641⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R Z7058 u28 28),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z247,(R (R Z4713 u60 60) u117 117),Z247,Z247⟩,⟨Z969,Z5398,Z969,Z969⟩,⟨Z1829,(R Z6558 u28 28),Z1829,Z1829⟩,⟨Z2888,Z7244,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4846 u100 100) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1165 71),Z5611,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2052,(R (R Z6788 u80 80) u104 104),Z2052,Z2052⟩,⟨Z3375,(R (R Z7469 u80 80) u104 104),Z3375,Z3375⟩⟩,⟨⟨(R (R Z571 u28 28) u140 140),(R Z4991 u100 100),(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,⟨Z1379,(R Z5715 u60 60),Z1379,Z1379⟩,⟨(R Z2294 u100 100),Z6890,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3661,(R Z7690 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4462 u60 60),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z823 1),(R Z5303 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1698 65),(R Z5990 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2644 116),Z7100,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z298,Z4746,Z298,Z298⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5444 u100 100),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R Z1920 u117 117),Z6724,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2961 121),Z7275,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z469,(R Z4866 u60 60),Z469,Z469⟩,⟨Z1206,Z5638,Z1206,Z1206⟩,⟨(R Z2131 u107 107),Z6811,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3422,(R Z7524 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R Z620 u29 29),Z5031,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u84 Z1425 84),(R (R Z5748 u60 60) u117 117),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6922 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨(R Z3927 u100 100),(R Z7733 u28 28),(R Z3927 u100 100),(R Z3927 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4524,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z884,(R Z5348 u117 117),Z884,Z884⟩,⟨Z1743,Z6126,Z1743,Z1743⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z7153 u104 104),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u71 Z328 71),Z4789,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1088,(R Z5469 u117 117),Z1088,Z1088⟩,⟨Z1969,Z6744,Z1969,Z1969⟩,⟨(R u116 Z3114 116),(R Z7355 u28 28),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨Z488,(R (R Z4898 u117 117) u120 120),Z488,Z488⟩,⟨(R u121 Z1270 121),(R (R Z5660 u100 100) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2188 u110 110),(R Z6841 u28 28),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3488,(R Z7578 u28 28),Z3488,Z3488⟩⟩,⟨⟨Z654,(R (R Z5054 u60 60) u120 120),Z654,Z654⟩,⟨Z1443,(R Z5777 u60 60),Z1443,Z1443⟩,⟨(R Z2451 u127 127),Z6975,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨(R Z4042 u60 60),(R Z7753 u28 28),(R Z4042 u60 60),(R Z4042 u60 60)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4659 u117 117),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z907,(R Z5370 u120 120),Z907,Z907⟩,⟨(R u43 Z1770 43),Z6398,(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨(R u63 Z2830 63),(R (R Z7197 u80 80) u104 104),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4811 u60 60),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1127 u94 94),(R Z5501 u60 60),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1997 7),(R Z6764 u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3317,(R Z7427 u80 80),Z3317,Z3317⟩⟩,⟨⟨(R Z541 u107 107),Z4947,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R Z1336 u94 94),(R (R Z5691 u60 60) u100 100),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u43 Z2246 43),Z6865,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3548,Z7612,Z3548,Z3548⟩⟩,⟨⟨(R u7 Z710 7),(R Z5243 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u63 Z1572 63),(R Z5828 u117 117),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u110 110),Z7005,(R (R (R Z2506 u80 80) u104 104) u110 110),(R (R (R Z2506 u80 80) u104 104) u110 110)⟩,⟨(R Z4206 u100 100),(R Z7798 u104 104),(R Z4206 u100 100),(R Z4206 u100 100)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4243 u120 120),(R Z7809 u104 104),(R u1 Z4 1)⟩,⟨(R u7 Z720 7),(R Z5250 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1585,(R (R Z5835 u60 60) u120 120),Z1585,Z1585⟩,⟨(R u57 Z2518 57),Z7024,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u84 Z181 84),(R Z4668 u60 60),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z917,Z5377,Z917,Z917⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z6430 u104 104),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2837,Z7208,Z2837,Z2837⟩⟩,⟨⟨Z387,Z4832,Z387,Z387⟩,⟨(R u7 Z1137 7),(R Z5588 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2022 71),Z6771,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3326,(R (R Z7444 u28 28) u80 80),Z3326,Z3326⟩⟩,⟨⟨Z547,Z4958,Z547,Z547⟩,⟨Z1341,(R (R Z5698 u100 100) u117 117),Z1341,Z1341⟩,⟨Z2255,(R Z6874 u104 104),Z2255,Z2255⟩,⟨Z3632,(R Z7624 u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4359 u120 120),Z7850,(R u65 Z23 65)⟩,⟨Z776,Z5286,Z776,Z776⟩,⟨(R (R Z1658 u80 80) u94 94),(R (R Z5860 u60 60) u120 120),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u116 Z2599 116),(R Z7071 u80 80),(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨Z271,(R (R Z4722 u60 60) u120 120),Z271,Z271⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5405 u120 120),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R (R Z1844 u52 52) u164 164),(R Z6634 u104 104),(R (R Z1844 u52 52) u164 164),(R (R Z1844 u52 52) u164 164)⟩,⟨(R u57 Z2945 57),(R (R Z7252 u28 28) u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z440,Z4853,Z440,Z440⟩,⟨(R u71 Z1174 71),Z5625,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z6796 u28 28),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3384,(R (R Z7479 u80 80) u104 104),Z3384,Z3384⟩⟩,⟨⟨Z581,(R (R Z5000 u60 60) u100 100),Z581,Z581⟩,⟨Z1387,Z5732,Z1387,Z1387⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6895,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3690,Z7698,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4486 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z847 65),(R (R Z5310 u60 60) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1706,(R Z6010 u104 104),Z1706,Z1706⟩,⟨(R u116 Z2649 116),(R Z7128 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 Z315 7),Z4773,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1044 u29 29),(R (R Z5450 u100 100) u117 117),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1925,Z6731,Z1925,Z1925⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7286 u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z477,(R Z4881 u60 60),Z477,Z477⟩,⟨(R u84 Z1219 84),(R Z5644 u120 120),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6821,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3441,Z7535,Z3441,Z3441⟩⟩,⟨⟨(R u93 Z628 93),(R Z5038 u117 117),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1430,(R Z5764 u117 117),Z1430,Z1430⟩,⟨(R u63 (R u43 Z2407 43) 63),(R Z6932 u80 80),(R u63 (R u43 Z2407 43) 63),(R u63 (R u43 Z2407 43) 63)⟩,⟨Z3974,(R Z7740 u28 28),Z3974,Z3974⟩⟩⟩,⟨⟨⟨Z87,(R Z4546 u60 60),Z87,Z87⟩,⟨(R u84 Z892 84),(R Z5355 u100 100),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1757,(R Z6214 u104 104),Z1757,Z1757⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7164 u104 104),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4795 u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1103,Z5483,Z1103,Z1103⟩,⟨(R (R Z1976 u104 104) u110 110),Z6751,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u126 Z3201 126),Z7367,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z493,Z4931,Z493,Z493⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5668 u100 100) u117 117),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u43 Z2202 43),(R Z6847 u28 28),(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨Z3501,(R Z7590 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5205 u120 120),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R Z5784 u60 60) u117 117),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2463,Z6985,Z2463,Z2463⟩,⟨(R Z4074 u100 100),(R (R Z7762 u28 28) u104 104),(R Z4074 u100 100),(R Z4074 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4267 u100 100),Z7822,(R u1 Z9 1)⟩,⟨(R u71 Z742 71),(R (R Z5255 u100 100) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1606,(R Z5841 u60 60),Z1606,Z1606⟩,⟨(R u121 Z2541 121),(R Z7038 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4683 u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z942 u20 20),Z5390,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1817 u107 107),Z6506,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u63 Z2843 63),Z7220,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4836 u60 60),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1145 7),(R (R Z5595 u100 100) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2036,(R Z6780 u80 80),Z2036,Z2036⟩,⟨Z3352,(R (R (R Z7448 u28 28) u80 80) u104 104),Z3352,Z3352⟩⟩,⟨⟨Z553,(R Z4979 u100 100),Z553,Z553⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z5703 u60 60) u100 100) u117 117),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩,⟨Z2281,Z6880,Z2281,Z2281⟩,⟨Z3641,(R Z7644 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4426,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z781,(R Z5290 u60 60),Z781,Z781⟩,⟨(R u1 Z1668 1),(R (R (R Z5869 u60 60) u117 117) u120 120),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2626,(R (R Z7077 u80 80) u104 104),Z2626,Z2626⟩⟩,⟨⟨Z291,Z4736,Z291,Z291⟩,⟨(R u84 Z1007 84),(R Z5410 u60 60),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1893,Z6714,Z1893,Z1893⟩,⟨(R u121 Z2949 121),Z7265,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z456,(R Z4857 u60 60),Z456,Z456⟩,⟨Z1186,(R Z5629 u120 120),Z1186,Z1186⟩,⟨(R u57 (R u43 Z2099 43) 57),(R Z6801 u104 104),(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,⟨Z3390,(R Z7502 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z592,Z5015,Z592,Z592⟩,⟨Z1391,Z5738,Z1391,Z1391⟩,⟨Z2332,Z6900,Z2332,Z2332⟩,⟨Z3756,Z7708,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4494 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z854 65),Z5321,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1724,Z6030,Z1724,Z1724⟩,⟨Z2656,(R Z7133 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z320 71),Z4779,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u93 Z1054 93),Z5456,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6735,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z3048 121),(R Z7300 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z481,(R Z4887 u60 60),Z481,Z481⟩,⟨(R Z1232 u120 120),(R (R Z5650 u60 60) u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2164,Z6831,Z2164,Z2164⟩,⟨Z3447,Z7543,Z3447,Z3447⟩⟩,⟨⟨(R u93 Z635 93),(R Z5043 u117 117),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u84 Z1434 84),Z5769,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u43 Z2414 43),(R (R Z6941 u80 80) u104 104),(R u43 Z2414 43),(R u43 Z2414 43)⟩,⟨(R Z4002 u100 100),(R Z7744 u28 28),(R Z4002 u100 100),(R Z4002 u100 100)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4563,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z899,(R (R Z5359 u100 100) u117 117),Z899,Z899⟩,⟨(R Z1761 u100 100),Z6358,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u126 Z2816 126),Z7182,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4803,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1112,Z5488,Z1112,Z1112⟩,⟨(R u7 Z1986 7),Z6756,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R Z7383 u104 104),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u43 Z500 43),(R Z4935 u60 60),(R u43 Z500 43),(R u43 Z500 43)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z5683 u100 100) u117 117),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R u43 Z2212 43) u59 59) u171 171),Z6852,(R (R (R u43 Z2212 43) u59 59) u171 171),(R (R (R u43 Z2212 43) u59 59) u171 171)⟩,⟨Z3517,(R Z7594 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5215,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5819 u117 117),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z6994 u28 28),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,⟨(R Z4111 u120 120),Z7769,(R Z4111 u120 120),(R Z4111 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4299 u117 117),Z7827,(R u1 Z15 1)⟩,⟨(R u71 Z749 71),(R Z5266 u60 60),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z5847 u117 117) u120 120),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2556 u117 117),(R Z7048 u104 104),(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4699 u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z948 84),(R Z5394 u120 120),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1823,(R Z6542 u28 28),Z1823,Z1823⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z7238 u28 28),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4843 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1158 71),(R Z5606 u60 60),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2044,(R Z6785 u80 80),Z2044,Z2044⟩,⟨Z3359,(R Z7454 u80 80),Z3359,Z3359⟩⟩,⟨⟨Z561,Z4986,Z561,Z561⟩,⟨Z1374,Z5711,Z1374,Z1374⟩,⟨(R (R Z2290 u100 100) u107 107),Z6887,(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨Z3647,Z7667,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4456 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z811,(R Z5295 u120 120),Z811,Z811⟩,⟨(R u65 Z1692 65),Z5974,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2635 u52 52) u59 59) u179 179),Z7088,(R (R (R Z2635 u52 52) u59 59) u179 179),(R (R (R Z2635 u52 52) u59 59) u179 179)⟩⟩,⟨⟨Z295,Z4743,Z295,Z295⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5435,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1902,Z6720,Z1902,Z1902⟩,⟨(R u121 Z2955 121),Z7272,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z461,Z4863,Z461,Z461⟩,⟨Z1202,(R Z5634 u117 117),Z1202,Z1202⟩,⟨(R u121 Z2119 121),(R Z6808 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3417,Z7518,Z3417,Z3417⟩⟩,⟨⟨(R Z597 u80 80),(R Z5019 u60 60),(R Z597 u80 80),(R Z597 u80 80)⟩,⟨(R u84 Z1422 84),(R Z5744 u120 120),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6911,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3868,(R Z7723 u104 104),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4506 u60 60) u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z869,(R Z5340 u100 100),Z869,Z869⟩,⟨Z1734,(R Z6062 u28 28),Z1734,Z1734⟩,⟨(R u116 Z2694 116),Z7145,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 Z325 71),Z4784,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1077,Z5466,Z1077,Z1077⟩,⟨Z1956,Z6741,Z1956,Z1956⟩,⟨(R u116 Z3105 116),Z7325,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z485,(R Z4892 u60 60),Z485,Z485⟩,⟨(R u57 Z1245 57),(R Z5657 u100 100),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2183 u110 110),Z6835,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3471,(R Z7557 u104 104),Z3471,Z3471⟩⟩,⟨⟨Z647,(R Z5049 u60 60),Z647,Z647⟩,⟨(R u84 Z1438 84),Z5774,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6961 u28 28),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z4028,(R (R Z7749 u28 28) u104 104),Z4028,Z4028⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4639 u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z904 84),Z5365,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1765,(R Z6382 u104 104),Z1765,Z1765⟩,⟨Z2826,(R Z7194 u80 80),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z341 7),Z4808,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1123 u94 94),Z5494,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1993 7),Z6760,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3303 126),(R (R Z7413 u28 28) u80 80),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z522,Z4942,Z522,Z522⟩,⟨Z1317,(R Z5688 u100 100),Z1317,Z1317⟩,⟨Z2242,Z6859,Z2242,Z2242⟩,⟨Z3545,Z7605,Z3545,Z3545⟩⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R Z5220 u60 60),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R u63 Z1562 63),(R Z5824 u117 117),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R (R (R Z2502 u80 80) u104 104) u110 110),(R Z7000 u28 28),(R (R (R Z2502 u80 80) u104 104) u110 110),(R (R (R Z2502 u80 80) u104 104) u110 110)⟩,⟨Z4191,Z7778,Z4191,Z4191⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4322 u100 100),(R Z7834 u104 104),(R u65 Z19 65)⟩,⟨Z770,(R Z5273 u117 117),Z770,Z770⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5854 u120 120),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7061,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z267,(R (R Z4714 u60 60) u117 117),Z267,Z267⟩,⟨(R u84 Z998 84),(R Z5399 u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1831,(R Z6566 u28 28),Z1831,Z1831⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),Z7247,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4847 u60 60) u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1167 71),Z5612,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2053,(R Z6789 u80 80),Z2053,Z2053⟩,⟨Z3376,(R Z7470 u80 80),Z3376,Z3376⟩⟩,⟨⟨Z574,(R Z4992 u100 100),Z574,Z574⟩,⟨Z1381,Z5725,Z1381,Z1381⟩,⟨Z2295,(R Z6891 u28 28),Z2295,Z2295⟩,⟨Z3663,(R (R Z7692 u28 28) u104 104),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4470 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z825 1),(R Z5304 u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1700 65),Z5994,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2645 116),(R Z7102 u104 104),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4748 u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5446 u100 100),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R Z1921 u117 117),Z6725,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2962 121),(R Z7278 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z470,Z4876,Z470,Z470⟩,⟨(R Z1207 u20 20),(R Z5639 u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2136,(R Z6813 u104 104),Z2136,Z2136⟩,⟨Z3425,(R (R Z7526 u28 28) u104 104),Z3425,Z3425⟩⟩,⟨⟨Z621,(R Z5032 u117 117),Z621,Z621⟩,⟨Z1426,(R (R Z5750 u60 60) u120 120),Z1426,Z1426⟩,⟨(R Z2347 u125 125),Z6925,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3947,(R Z7734 u28 28),Z3947,Z3947⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4526,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z885 u20 20),(R Z5349 u120 120),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1744,Z6138,Z1744,Z1744⟩,⟨(R (R u116 (R Z2713 u100 100) 116) u120 120),Z7154,(R (R u116 (R Z2713 u100 100) 116) u120 120),(R (R u116 (R Z2713 u100 100) 116) u120 120)⟩⟩,⟨⟨(R u71 Z329 71),Z4791,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5470 u120 120),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R (R Z1971 u104 104) u110 110),Z6745,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u116 Z3115 116),(R (R Z7357 u28 28) u104 104),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z489,(R (R Z4899 u60 60) u117 117),Z489,Z489⟩,⟨(R u121 Z1271 121),(R (R Z5661 u60 60) u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u43 Z2191 43),(R Z6842 u28 28),(R u43 Z2191 43),(R u43 Z2191 43)⟩,⟨Z3489,Z7581,Z3489,Z3489⟩⟩,⟨⟨Z657,Z5193,Z657,Z657⟩,⟨(R u93 Z1484 93),(R Z5779 u117 117),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6976,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z4055,(R (R Z7754 u28 28) u104 104),Z4055,Z4055⟩⟩⟩,⟨⟨⟨Z163,(R Z4661 u120 120),Z163,Z163⟩,⟨Z908,(R Z5371 u60 60),Z908,Z908⟩,⟨Z1771,Z6406,Z1771,Z1771⟩,⟨Z2832,(R Z7198 u80 80),Z2832,Z2832⟩⟩,⟨⟨(R u71 Z361 71),(R Z4826 u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1128 u94 94),(R (R Z5503 u117 117) u120 120),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2016 71),Z6765,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3318,(R (R Z7434 u28 28) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R Z543 u107 107),(R Z4949 u120 120),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R Z1337 u94 94),(R Z5693 u100 100),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u43 Z2247 43),Z6866,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3550,(R Z7613 u104 104),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z713 7),(R Z5244 u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1574 u29 29),(R Z5829 u120 120),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2507,Z7012,Z2507,Z2507⟩,⟨Z4210,Z7799,Z4210,Z4210⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4246 u60 60),Z7814,(R u1 Z5 1)⟩,⟨(R u7 Z722 7),(R Z5251 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u93 Z1590 93),Z5838,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u57 Z2524 57),Z7026,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u84 Z184 84),Z4674,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z928,(R Z5378 u117 117),Z928,Z928⟩,⟨(R Z1814 u100 100),Z6446,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u63 Z2839 63),(R Z7210 u104 104),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u1 Z389 1),Z4833,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1139 7),(R Z5590 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2023 71),Z6772,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3327,(R (R Z7445 u28 28) u80 80),Z3327,Z3327⟩⟩,⟨⟨Z548,(R Z4962 u117 117),Z548,Z548⟩,⟨Z1355,(R (R Z5699 u100 100) u120 120),Z1355,Z1355⟩,⟨Z2257,(R Z6875 u104 104),Z2257,Z2257⟩,⟨Z3633,(R Z7633 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4362 u60 60),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z777,Z5287,Z777,Z777⟩,⟨Z1659,(R (R Z5863 u117 117) u120 120),Z1659,Z1659⟩,⟨(R u116 Z2602 116),(R (R Z7072 u28 28) u80 80),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z287,(R (R Z4723 u60 60) u120 120),Z287,Z287⟩,⟨(R u84 Z1004 84),(R Z5406 u60 60),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1871,Z6638,Z1871,Z1871⟩,⟨(R u57 Z2946 57),(R Z7253 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z446,Z4854,Z446,Z446⟩,⟨(R u71 Z1175 71),Z5626,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2089 57),Z6797,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3385,(R (R Z7480 u80 80) u104 104),Z3385,Z3385⟩⟩,⟨⟨Z582,(R Z5008 u117 117),Z582,Z582⟩,⟨Z1388,(R Z5734 u117 117),Z1388,Z1388⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6896 u104 104),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3691,Z7701,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4487 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z849 65),(R Z5315 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1712,Z6014,Z1712,Z1712⟩,⟨Z2651,(R Z7129 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z317 7),Z4774,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1046,(R (R Z5451 u100 100) u120 120),Z1046,Z1046⟩,⟨Z1928,Z6732,Z1928,Z1928⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7293 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z478,Z4883,Z478,Z478⟩,⟨(R u84 Z1220 84),(R Z5645 u60 60),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2160 u58 58) u170 170),Z6822,(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,⟨Z3443,Z7539,Z3443,Z3443⟩⟩,⟨⟨Z629,(R Z5039 u120 120),Z629,Z629⟩,⟨(R u84 Z1431 84),(R Z5765 u120 120),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u63 Z2409 63),(R (R Z6936 u28 28) u80 80),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3982,(R Z7741 u28 28),Z3982,Z3982⟩⟩⟩,⟨⟨⟨Z88,(R Z4548 u60 60),Z88,Z88⟩,⟨(R u84 Z894 84),(R Z5356 u100 100),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1758,(R (R Z6310 u28 28) u80 80),Z1758,Z1758⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7166 u104 104),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z334,(R Z4796 u120 120),Z334,Z334⟩,⟨Z1105,(R Z5484 u117 117),Z1105,Z1105⟩,⟨Z1977,Z6753,Z1977,Z1977⟩,⟨(R u126 Z3204 126),Z7370,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z496,Z4932,Z496,Z496⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5669 u100 100) u120 120),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u43 Z2204 43),Z6848,(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨Z3503,(R Z7591 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5206 u60 60),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R Z5786 u60 60) u120 120),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2472,(R Z6987 u104 104),Z2472,Z2472⟩,⟨Z4079,(R Z7763 u28 28),Z4079,Z4079⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4271,(R Z7823 u104 104),(R u1 Z12 1)⟩,⟨(R u71 Z745 71),(R (R Z5256 u60 60) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1614,(R Z5843 u117 117),Z1614,Z1614⟩,⟨(R u121 Z2542 121),Z7042,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4685 u60 60),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z944 84),Z5391,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1819,(R Z6514 u104 104),Z1819,Z1819⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z7222 u104 104),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4838 u100 100),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u7 Z1146 7),(R (R Z5596 u60 60) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2038,(R Z6782 u80 80),Z2038,Z2038⟩,⟨Z3353,(R (R Z7449 u28 28) u80 80),Z3353,Z3353⟩⟩,⟨⟨Z555,Z4981,Z555,Z555⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z5705 u60 60) u100 100) u120 120),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩,⟨Z2284,Z6884,Z2284,Z2284⟩,⟨Z3642,(R Z7645 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4437,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z782,Z5292,Z782,Z782⟩,⟨(R u1 Z1672 1),Z5954,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2629,(R Z7078 u80 80),Z2629,Z2629⟩⟩,⟨⟨Z292,Z4738,Z292,Z292⟩,⟨(R u84 Z1008 84),(R (R Z5412 u117 117) u120 120),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1894,Z6715,Z1894,Z1894⟩,⟨(R u121 Z2951 121),(R Z7267 u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z457,Z4860,Z457,Z457⟩,⟨Z1191,(R Z5630 u60 60),Z1191,Z1191⟩,⟨(R u57 Z2102 57),Z6802,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3412,Z7508,Z3412,Z3412⟩⟩,⟨⟨(R Z593 u80 80),Z5016,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1392,(R Z5740 u120 120),Z1392,Z1392⟩,⟨Z2334,Z6905,Z2334,Z2334⟩,⟨Z3823,(R Z7713 u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4498 u100 100) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z856 65),(R Z5323 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1726,Z6046,Z1726,Z1726⟩,⟨Z2657,(R Z7134 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z321 71),(R Z4780 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u93 Z1060 93),(R Z5461 u120 120),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6737,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z3059 121),(R (R Z7302 u80 80) u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z482,Z4889,Z482,Z482⟩,⟨Z1235,(R Z5653 u100 100),Z1235,Z1235⟩,⟨Z2166,Z6832,Z2166,Z2166⟩,⟨Z3449,(R Z7547 u104 104),Z3449,Z3449⟩⟩,⟨⟨(R u93 Z637 93),(R Z5044 u120 120),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u84 Z1435 84),(R Z5770 u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u63 (R u43 Z2418 43) 63),(R Z6942 u80 80),(R u63 (R u43 Z2418 43) 63),(R u63 (R u43 Z2418 43) 63)⟩,⟨Z4006,(R Z7745 u28 28),Z4006,Z4006⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4566,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z901 84),(R (R Z5360 u100 100) u120 120),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1762 u100 100),(R Z6362 u28 28),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u126 Z2818 126),(R Z7189 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4805,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1114,(R Z5490 u117 117),Z1114,Z1114⟩,⟨(R u7 Z1987 7),Z6757,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R (R Z7401 u28 28) u80 80),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u43 Z503 43),Z4937,(R u43 Z503 43),(R u43 Z503 43)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z5684 u100 100) u120 120),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R u43 Z2213 43) u59 59) u171 171),Z6856,(R (R (R u43 Z2213 43) u59 59) u171 171),(R (R (R u43 Z2213 43) u59 59) u171 171)⟩,⟨Z3519,(R Z7596 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),Z5216,(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨Z1553,(R Z5820 u120 120),Z1553,Z1553⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z6995 u28 28),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,⟨(R Z4113 u60 60),(R Z7771 u104 104),(R Z4113 u60 60),(R Z4113 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4303 u120 120),Z7829,(R u1 Z16 1)⟩,⟨(R u71 Z751 71),Z5269,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1637,(R (R Z5848 u60 60) u117 117),Z1637,Z1637⟩,⟨Z2560,Z7049,Z2560,Z2560⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4704 u60 60),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z952 84),(R Z5395 u60 60),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1825,(R (R Z6550 u28 28) u104 104),Z1825,Z1825⟩,⟨(R (R Z2876 u120 120) u127 127),Z7241,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4844 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1161 71),Z5609,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2047,(R Z6786 u80 80),Z2047,Z2047⟩,⟨Z3372,(R Z7461 u80 80),Z3372,Z3372⟩⟩,⟨⟨Z564,(R Z4987 u117 117),Z564,Z564⟩,⟨Z1375,Z5712,Z1375,Z1375⟩,⟨(R (R Z2292 u100 100) u107 107),Z6888,(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨Z3649,(R Z7668 u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4458 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z814 1),(R Z5296 u60 60),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),Z5978,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2640 116),(R Z7090 u104 104),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z296,Z4744,Z296,Z296⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5439 u117 117),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1908,(R Z6721 u28 28),Z1908,Z1908⟩,⟨(R u121 Z2956 121),(R Z7273 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z462,(R Z4864 u117 117),Z462,Z462⟩,⟨(R Z1203 u20 20),(R Z5635 u120 120),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2126 121),Z6809,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3418,Z7519,Z3418,Z3418⟩⟩,⟨⟨(R Z598 u80 80),Z5029,(R Z598 u80 80),(R Z598 u80 80)⟩,⟨Z1423,(R Z5745 u60 60),Z1423,Z1423⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6912 u104 104),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3895,Z7729,Z3895,Z3895⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4522,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z873,Z5344,Z873,Z873⟩,⟨Z1735,(R Z6082 u104 104),Z1735,Z1735⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z7147 u104 104),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u71 Z326 71),Z4786,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1079,Z5467,Z1079,Z1079⟩,⟨Z1957,Z6742,Z1957,Z1957⟩,⟨(R u116 Z3106 116),(R Z7338 u104 104),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z486,(R Z4895 u120 120),Z486,Z486⟩,⟨(R u121 Z1265 121),(R Z5658 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2185 u110 110),(R Z6839 u28 28),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3472,(R Z7558 u104 104),Z3472,Z3472⟩⟩,⟨⟨Z652,(R (R Z5051 u117 117) u120 120),Z652,Z652⟩,⟨Z1439,(R Z5775 u117 117),Z1439,Z1439⟩,⟨(R Z2449 u107 107),Z6964,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z4030,(R Z7750 u28 28),Z4030,Z4030⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4641 u60 60),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z905 84),Z5366,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u43 Z1767 43),Z6386,(R u43 Z1767 43),(R u43 Z1767 43)⟩,⟨(R u63 Z2827 63),(R Z7195 u80 80),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4809 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1124 u94 94),(R Z5496 u120 120),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1995 7),Z6761,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3306 126),(R Z7416 u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z525,Z4944,Z525,Z525⟩,⟨Z1322,(R (R Z5689 u100 100) u117 117),Z1322,Z1322⟩,⟨(R u43 Z2243 43),Z6860,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3546,(R Z7607 u104 104),Z3546,Z3546⟩⟩,⟨⟨Z705,(R Z5235 u100 100),Z705,Z705⟩,⟨(R u63 Z1563 63),(R Z5825 u120 120),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R (R Z2503 u80 80) u110 110),Z7002,(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z4195,(R Z7787 u104 104),Z4195,Z4195⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4342,(R Z7836 u104 104),(R u65 Z20 65)⟩,⟨Z771,(R Z5274 u120 120),Z771,Z771⟩,⟨(R Z1654 u94 94),(R Z5855 u60 60),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R Z7063 u104 104),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z268,(R (R Z4715 u60 60) u117 117),Z268,Z268⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5400 u120 120),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1833,Z6602,Z1833,Z1833⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R Z7248 u28 28),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z428 65),Z4849,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1169 71),(R Z5613 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2054,(R Z6790 u80 80),Z2054,Z2054⟩,⟨Z3378,(R Z7471 u80 80),Z3378,Z3378⟩⟩,⟨⟨Z575,(R Z4996 u100 100),Z575,Z575⟩,⟨Z1384,(R Z5728 u117 117),Z1384,Z1384⟩,⟨Z2306,Z6892,Z2306,Z2306⟩,⟨Z3665,(R Z7693 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4473 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z827 1),(R Z5305 u60 60),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1701 65),Z5998,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2646 116),(R Z7118 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4749 u60 60),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5447 u100 100),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R Z1922 u117 117),(R Z6726 u104 104),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2963 121),Z7282,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z472,Z4877,Z472,Z472⟩,⟨(R u84 Z1209 84),(R Z5640 u120 120),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2145,Z6814,Z2145,Z2145⟩,⟨Z3427,(R Z7527 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R Z623 u29 29),(R Z5033 u120 120),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨Z1427,Z5761,Z1427,Z1427⟩,⟨Z2401,Z6926,Z2401,Z2401⟩,⟨Z3955,(R (R Z7736 u28 28) u104 104),Z3955,Z3955⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4539 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z887 u20 20),(R Z5350 u60 60),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1746,Z6142,Z1746,Z1746⟩,⟨Z2731,Z7155,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z330 71),Z4792,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5471 u60 60),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R (R Z1972 u104 104) u110 110),Z6748,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z3116,(R Z7358 u28 28),Z3116,Z3116⟩⟩,⟨⟨Z490,(R (R Z4901 u60 60) u120 120),Z490,Z490⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5665 u100 100),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u43 Z2194 43),(R (R Z6843 u28 28) u104 104),(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3495,(R Z7583 u104 104),Z3495,Z3495⟩⟩,⟨⟨Z663,(R Z5196 u100 100),Z663,Z663⟩,⟨(R u93 Z1485 93),(R Z5780 u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6978,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z4058,(R Z7755 u28 28),Z4058,Z4058⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4662 u120 120),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z909,Z5374,Z909,Z909⟩,⟨(R u43 Z1773 43),(R Z6410 u28 28),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R u63 Z2833 63),(R Z7201 u80 80),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u71 Z363 71),Z4828,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1129,(R (R Z5504 u60 60) u117 117),Z1129,Z1129⟩,⟨(R u71 Z2018 71),Z6766,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3319,(R Z7437 u80 80),Z3319,Z3319⟩⟩,⟨⟨(R Z544 u107 107),(R Z4950 u60 60),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1338,(R (R Z5694 u100 100) u117 117),Z1338,Z1338⟩,⟨(R u43 Z2249 43),Z6868,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3609,Z7614,Z3609,Z3609⟩⟩,⟨⟨(R u7 Z714 7),(R Z5245 u60 60),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u93 Z1580 93),(R Z5830 u60 60),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u57 Z2509 57),(R Z7017 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z4226,Z7800,Z4226,Z4226⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4248 u60 60),Z7819,(R u1 Z6 1)⟩,⟨(R u7 Z723 7),(R Z5253 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u93 Z1591 93),(R Z5839 u117 117),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u57 Z2525 57),(R Z7027 u104 104),(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R Z189 u100 100),Z4676,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z938 u20 20),(R Z5379 u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z6494 u28 28),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u63 Z2840 63),Z7212,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4834 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1141 7),(R Z5592 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2024 u104 104),(R Z6774 u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3328,(R (R Z7446 u28 28) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z550,(R Z4963 u120 120),Z550,Z550⟩,⟨Z1358,(R (R Z5700 u60 60) u100 100),Z1358,Z1358⟩,⟨Z2260,(R Z6877 u104 104),Z2260,Z2260⟩,⟨Z3635,Z7636,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4422 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z779,(R Z5288 u117 117),Z779,Z779⟩,⟨(R u1 Z1663 1),(R (R Z5864 u60 60) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2611,(R Z7074 u80 80),Z2611,Z2611⟩⟩,⟨⟨Z288,(R (R Z4724 u60 60) u120 120),Z288,Z288⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5408 u117 117),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1879,(R Z6674 u104 104),Z1879,Z1879⟩,⟨(R u57 Z2947 57),(R Z7254 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z452,(R Z4855 u117 117),Z452,Z452⟩,⟨Z1182,Z5627,Z1182,Z1182⟩,⟨(R u57 (R u43 Z2095 43) 57),Z6798,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3386,(R Z7491 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z587,(R Z5010 u60 60),Z587,Z587⟩,⟨Z1389,(R Z5735 u120 120),Z1389,Z1389⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6897,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3692,Z7705,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4488 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z851 65),Z5317,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1718,Z6018,Z1718,Z1718⟩,⟨Z2652,(R Z7130 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z318 71),Z4776,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1049 u29 29),(R (R Z5452 u60 60) u100 100),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1931,(R Z6733 u80 80),Z1931,Z1931⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7294 u80 80),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z479,Z4884,Z479,Z479⟩,⟨Z1222,(R (R Z5647 u117 117) u120 120),Z1222,Z1222⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6824 u104 104),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3445,(R Z7541 u104 104),Z3445,Z3445⟩⟩,⟨⟨(R u93 Z631 93),(R Z5040 u60 60),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1432,(R Z5766 u60 60),Z1432,Z1432⟩,⟨(R u63 Z2411 63),(R Z6939 u80 80),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3983,(R Z7742 u28 28),Z3983,Z3983⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4561,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z895,(R Z5357 u100 100),Z895,Z895⟩,⟨(R Z1759 u100 100),(R (R Z6330 u80 80) u104 104),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7175,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4797 u60 60),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1106,(R Z5485 u120 120),Z1106,Z1106⟩,⟨(R u7 Z1981 7),(R Z6754 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),Z7377,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨(R u43 Z497 43),(R Z4933 u117 117),(R u43 Z497 43),(R u43 Z497 43)⟩,⟨Z1288,(R (R Z5670 u60 60) u100 100),Z1288,Z1288⟩,⟨(R u43 Z2207 43),Z6849,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3505,(R (R Z7592 u28 28) u104 104),Z3505,Z3505⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5210 u100 100),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5817,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z6988,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,⟨Z4082,(R Z7765 u28 28),Z4082,Z4082⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4274,(R Z7824 u104 104),(R u1 Z13 1)⟩,⟨(R u71 Z746 71),Z5260,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5844 u120 120),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2547 121),(R Z7043 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4688 u60 60),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z945 84),Z5392,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1820,Z6530,Z1820,Z1820⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z7228 u28 28),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4839 u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1148 7),Z5602,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2041,(R (R Z6783 u28 28) u80 80),Z2041,Z2041⟩,⟨Z3355,(R (R Z7450 u28 28) u80 80),Z3355,Z3355⟩⟩,⟨⟨Z557,Z4983,Z557,Z557⟩,⟨Z1372,Z5709,Z1372,Z1372⟩,⟨Z2287,Z6885,Z2287,Z2287⟩,⟨Z3644,(R (R Z7647 u28 28) u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4443,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z783,Z5293,Z783,Z783⟩,⟨(R Z1680 u161 161),Z5962,(R Z1680 u161 161),(R Z1680 u161 161)⟩,⟨Z2632,(R Z7081 u80 80),Z2632,Z2632⟩⟩,⟨⟨Z293,(R Z4739 u100 100),Z293,Z293⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5413 u60 60) u117 117),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1897,(R Z6716 u80 80),Z1897,Z1897⟩,⟨(R u121 Z2952 121),Z7268,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z458,Z4861,Z458,Z458⟩,⟨Z1197,Z5632,Z1197,Z1197⟩,⟨(R u121 Z2115 121),Z6803,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3413,(R Z7512 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R Z594 u80 80),(R Z5017 u117 117),(R Z594 u80 80),(R Z594 u80 80)⟩,⟨Z1393,(R Z5741 u60 60),Z1393,Z1393⟩,⟨Z2336,(R Z6907 u28 28),Z2336,Z2336⟩,⟨Z3854,Z7714,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4499 u100 100) u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z859,(R Z5324 u120 120),Z859,Z859⟩,⟨Z1729,Z6050,Z1729,Z1729⟩,⟨Z2659,(R Z7136 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z322 71),(R Z4781 u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1072 u117 117),(R Z5462 u60 60),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6738 u28 28),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7303 u80 80),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z483,(R Z4890 u117 117),Z483,Z483⟩,⟨(R u57 Z1239 57),(R Z5655 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2171,Z6833,Z2171,Z2171⟩,⟨Z3469,Z7548,Z3469,Z3469⟩⟩,⟨⟨(R u93 Z641 93),(R Z5045 u60 60),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1436,(R Z5771 u120 120),Z1436,Z1436⟩,⟨Z2429,(R Z6949 u28 28),Z2429,Z2429⟩,⟨Z4010,(R Z7747 u28 28),Z4010,Z4010⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4578 u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z902 84),(R (R Z5361 u60 60) u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1763,Z6370,Z1763,Z1763⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7191 u80 80),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z339 7),Z4806,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1118,(R Z5491 u120 120),Z1118,Z1118⟩,⟨(R u7 Z1990 7),Z6758,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R Z7404 u80 80),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u43 Z512 43),Z4939,(R u43 Z512 43),(R u43 Z512 43)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z5685 u60 60) u100 100),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R (R u43 Z2214 43) u59 59) u171 171),Z6857,(R (R (R u43 Z2214 43) u59 59) u171 171),(R (R (R u43 Z2214 43) u59 59) u171 171)⟩,⟨Z3521,Z7598,Z3521,Z3521⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R Z5218 u117 117),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1559,(R Z5821 u60 60),Z1559,Z1559⟩,⟨Z2486,(R (R Z6996 u28 28) u104 104),Z2486,Z2486⟩,⟨(R Z4114 u60 60),Z7776,(R Z4114 u60 60),(R Z4114 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4306 u60 60),Z7831,(R u1 Z17 1)⟩,⟨Z761,Z5271,Z761,Z761⟩,⟨Z1639,(R (R Z5850 u60 60) u120 120),Z1639,Z1639⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z7054,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4711 u117 117) u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z958,Z5397,Z958,Z958⟩,⟨Z1827,(R Z6554 u28 28),Z1827,Z1827⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7243 u104 104),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4845 u100 100) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1163 71),Z5610,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2049,(R Z6787 u80 80),Z2049,Z2049⟩,⟨Z3373,(R (R Z7463 u80 80) u104 104),Z3373,Z3373⟩⟩,⟨⟨(R (R Z569 u28 28) u140 140),(R Z4989 u60 60),(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,⟨Z1378,(R Z5714 u120 120),Z1378,Z1378⟩,⟨(R (R Z2293 u100 100) u107 107),Z6889,(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3651,(R Z7689 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4459 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z817 1),(R Z5301 u60 60),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1695 65),Z5986,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2642 116),(R Z7097 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z297,Z4745,Z297,Z297⟩,⟨(R u84 Z1013 84),(R Z5443 u100 100),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1919,Z6723,Z1919,Z1919⟩,⟨(R u121 Z2957 121),Z7274,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z464,(R Z4865 u120 120),Z464,Z464⟩,⟨(R Z1205 u20 20),(R Z5636 u60 60),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2128 121),Z6810,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3420,(R Z7523 u28 28),Z3420,Z3420⟩⟩,⟨⟨Z599,Z5030,Z599,Z599⟩,⟨Z1424,(R (R Z5747 u117 117) u120 120),Z1424,Z1424⟩,⟨(R (R Z2345 u110 110) u125 125),Z6918,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3923,Z7731,Z3923,Z3923⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4523,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z882,Z5347,Z882,Z882⟩,⟨Z1738,Z6114,Z1738,Z1738⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7152,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4787 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1082,Z5468,Z1082,Z1082⟩,⟨Z1960,(R Z6743 u104 104),Z1960,Z1960⟩,⟨Z3107,Z7346,Z3107,Z3107⟩⟩,⟨⟨Z487,(R Z4896 u60 60),Z487,Z487⟩,⟨(R u121 (R u93 Z1268 93) 121),(R (R Z5659 u100 100) u117 117),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R Z2187 u110 110),(R Z6840 u28 28),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3475,(R Z7568 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z653,(R (R Z5052 u60 60) u117 117),Z653,Z653⟩,⟨(R u84 Z1440 84),(R Z5776 u120 120),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6972 u28 28),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨(R Z4038 u120 120),(R Z7751 u28 28),(R Z4038 u120 120),(R Z4038 u120 120)⟩⟩⟩,⟨⟨⟨Z141,Z4650,Z141,Z141⟩,⟨(R u84 Z906 84),Z5367,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1768,Z6390,Z1768,Z1768⟩,⟨Z2829,(R Z7196 u80 80),Z2829,Z2829⟩⟩,⟨⟨(R u7 Z343 7),(R Z4810 u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1126 u94 94),(R Z5497 u60 60),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1996 7),Z6763,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z7418 u80 80) u104 104),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z540,Z4946,Z540,Z540⟩,⟨Z1328,(R (R Z5690 u100 100) u120 120),Z1328,Z1328⟩,⟨(R u43 Z2244 43),(R Z6864 u104 104),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3547,Z7608,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z707 7),Z5239,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u63 Z1571 63),(R Z5826 u60 60),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u110 110),Z7003,(R (R (R Z2504 u80 80) u104 104) u110 110),(R (R (R Z2504 u80 80) u104 104) u110 110)⟩,⟨(R Z4205 u100 100),(R Z7788 u104 104),(R Z4205 u100 100),(R Z4205 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4343,(R Z7843 u104 104),(R u65 Z21 65)⟩,⟨Z774,(R Z5275 u60 60),Z774,Z774⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R Z5857 u117 117) u120 120),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u116 Z2589 116),Z7064,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨Z269,(R (R Z4716 u60 60) u117 117),Z269,Z269⟩,⟨(R u84 Z1001 84),(R Z5401 u60 60),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1836,(R Z6610 u104 104),Z1836,Z1836⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z7249 u28 28),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z430 65),Z4851,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1171 71),(R Z5614 u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2055,Z6793,Z2055,Z2055⟩,⟨Z3380,(R Z7473 u80 80),Z3380,Z3380⟩⟩,⟨⟨Z576,(R (R Z4998 u100 100) u117 117),Z576,Z576⟩,⟨Z1385,(R Z5729 u120 120),Z1385,Z1385⟩,⟨Z2310,Z6893,Z2310,Z2310⟩,⟨Z3670,(R Z7694 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4474 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z843 65),(R (R Z5307 u117 117) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1703 65),Z6002,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2647 116),Z7121,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u7 Z312 7),Z4768,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u84 Z1017 84),(R Z5448 u100 100),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1923 u117 117),Z6727,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7283 u104 104),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z473,(R Z4879 u117 117),Z473,Z473⟩,⟨Z1210,(R Z5641 u60 60),Z1210,Z1210⟩,⟨Z2151,Z6815,Z2151,Z2151⟩,⟨Z3428,(R Z7528 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R Z625 u29 29),(R Z5034 u60 60),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u84 Z1428 84),Z5762,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u43 Z2402 43),(R Z6927 u104 104),(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨(R Z3963 u120 120),(R Z7737 u28 28),(R Z3963 u120 120),(R Z3963 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4542 u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z888 u20 20),(R Z5352 u100 100),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1755,Z6178,Z1755,Z1755⟩,⟨Z2735,(R Z7158 u104 104),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z331 71),Z4793,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5481,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z6749 u80 80),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u116 Z3117 116),(R Z7359 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z491,Z4921,Z491,Z491⟩,⟨(R u121 Z1276 121),(R Z5666 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u43 Z2196 43),(R Z6844 u28 28),(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3498,(R Z7588 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R (R Z673 u30 30) u142 142),Z5198,(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨(R u93 Z1487 93),(R Z5781 u60 60),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2454,Z6979,Z2454,Z2454⟩,⟨Z4060,(R (R Z7759 u28 28) u104 104),Z4060,Z4060⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4663 u120 120),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z910,Z5375,Z910,Z910⟩,⟨(R u43 Z1782 43),Z6418,(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨(R u63 Z2834 63),(R Z7205 u28 28),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u71 Z366 71),Z4830,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1132 7),(R (R Z5506 u60 60) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2019 71),(R Z6769 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3321,(R (R Z7439 u80 80) u104 104),Z3321,Z3321⟩⟩,⟨⟨(R Z545 u107 107),(R Z4954 u100 100),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1339 u94 94),(R (R Z5695 u100 100) u120 120),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u43 Z2251 43),(R Z6869 u104 104),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3611,(R Z7618 u104 104),Z3611,Z3611⟩⟩,⟨⟨(R u7 Z716 7),(R Z5247 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u93 Z1581 93),(R (R Z5832 u117 117) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u57 Z2512 57),Z7018,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z4227,Z7804,Z4227,Z4227⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38278 ok38278)
