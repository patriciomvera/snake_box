import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s31470 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 105565330522123) (lf 90117) (lf 90117)) (node (lf 11476983971) (lf 8264952087519248678956) (lf 11476983971) (lf 11476983971)) (node (lf 47834057990211) (lf 138000118751274) (lf 47834057990211) (lf 47834057990211)) (node (lf 2007253) (lf 7453205264187376533526) (lf 2007253) (lf 2007253))) (node (node (lf 106507) (lf 123156845821996) (lf 106507) (lf 106507)) (node (lf 32438747504683) (lf 8264979113515059462196) (lf 32438747504683) (lf 32438747504683)) (node (lf 16174915729) (lf 1130500273559961622) (lf 16174915729) (lf 16174915729)) (node (lf 3227925) (lf 8191147093527231856678) (lf 3227925) (lf 3227925))) (node (node (lf 5570256915) (lf 136353669906516) (lf 5570256915) (lf 5570256915)) (node (lf 132504104607919) (lf 954863183272247350) (lf 132504104607919) (lf 132504104607919)) (node (lf 8120901717) (lf 1103500667773452336) (lf 8120901717) (lf 8120901717)) (lf 3457353)) (node (node (lf 33537051025429) (lf 7527109337371195686940) (lf 33537051025429) (lf 33537051025429)) (node (lf 34638576050203) (lf 136352327729252) (lf 34638576050203) (lf 34638576050203)) (node (lf 13134604253569890156580) (lf 6051198665889813790732) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3441021))) (node (node (node (lf 1204359) (lf 117654589980683) (lf 1204359) (lf 1204359)) (node (lf 99517145063557) (lf 837764095536480300) (lf 99517145063557) (lf 99517145063557)) (node (lf 1663051) (lf 1130512367248523272) (lf 1663051) (lf 1663051)) (node (lf 136356019486902) (lf 127553415659542) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 7526974222789667537028) (lf 12080463924) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26941055131661) (lf 8265060178308352278580) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916691) (lf 1103492969715548186) (lf 14295916691) (lf 14295916691)) (node (lf 3178789) (lf 7453277332776530870314) (lf 3178789) (lf 3178789))) (node (node (lf 117110136283283) (lf 15033253984) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959873587) (lf 8855446061760190873654) (lf 3959873587) (lf 3959873587)) (node (lf 1558297154224209946) (lf 1130514570432561222) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3359067)) (node (node (lf 1302559) (lf 8855355975473992138780) (lf 1302559) (lf 1302559)) (node (lf 4094074909) (lf 1080980466318393428) (lf 4094074909) (lf 4094074909)) (node (lf 15906480301) (lf 7305604284502109274124) (lf 15906480301) (lf 15906480301)) (lf 11543863340))) (node (node (node (lf 2483134469) (lf 12886179868) (lf 2483134469) (lf 2483134469)) (node (lf 6715398561535624495238) (lf 9150548925446248644652) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 182524098199620) (lf 1130500272888872972) (lf 182524098199620) (lf 182524098199620)) (node (lf 974943) (lf 765696603209416730) (lf 974943) (lf 974943))) (node (node (lf 1695889) (lf 116560715481146) (lf 1695889) (lf 1695889)) (node (lf 130304007577741) (lf 98962758123572) (lf 130304007577741) (lf 130304007577741)) (node (lf 9003002017000365523092) (lf 1130496975964553252) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3457325) (lf 127556905418814) (lf 3457325) (lf 3457325))) (node (node (lf 84023517546408279781031942) (lf 6641602571436743295004) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3557072917) (lf 102261427224634) (lf 3557072917) (lf 3557072917)) (node (lf 6376087631) (lf 8191029983444245594120) (lf 6376087631) (lf 6376087631)) (lf 3457381)) (node (node (lf 14966579351) (lf 9150666010240467468316) (lf 14966579351) (lf 14966579351)) (node (lf 5570650179) (lf 1080981565830103126) (lf 5570650179) (lf 5570650179)) (node (lf 132507057856689) (lf 8191327223218675843084) (lf 132507057856689) (lf 132507057856689)) (lf 1138778))) (node (node (node (lf 319495) (lf 116559507521576) (lf 319495) (lf 319495)) (node (lf 97318121824421) (lf 1116987273641771052) (lf 97318121824421) (lf 97318121824421)) (node (lf 6375989323) (lf 1130500273425743892) (lf 6375989323) (lf 6375989323)) (node (lf 3211529) (lf 1044943975939096608) (lf 3211529) (lf 3211529))) (node (node (lf 3288473609) (lf 116561923440716) (lf 3288473609) (lf 3288473609)) (node (lf 385063) (lf 864793395250806838) (lf 385063) (lf 385063)) (node (lf 122609976533143) (lf 1130525563401519142) (lf 122609976533143) (lf 122609976533143)) (lf 3522875)) (node (node (lf 85231410240267290920763402) (lf 810733701544968220) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 135252212596886) (lf 116561118314580) (lf 135252212596886) (lf 135252212596886)) (node (lf 193520556769312) (lf 7453277314084833198088) (lf 193520556769312) (lf 193520556769312)) (lf 3424627)) (node (node (lf 864779649745649808) (lf 1116998271979421736) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 55531042021443) (lf 123152416669792) (lf 55531042021443) (lf 55531042021443)) (node (lf 2023651) (lf 7969732111551181389844) (lf 2023651) (lf 2023651)) (lf 1008892087766876188)))) (node (node (node (node (lf 155659) (lf 1080963975456096310) (lf 155659) (lf 155659)) (node (lf 15235113123) (lf 8855247897879028072492) (lf 15235113123) (lf 15235113123)) (node (lf 963883583311200390) (lf 1130480481410842632) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8121147495) (lf 7453223278585886048278) (lf 8121147495) (lf 8121147495))) (node (node (lf 1155211) (lf 131952938975276) (lf 1155211) (lf 1155211)) (node (lf 90068884478223274941366282) (lf 8855274923874838855732) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 131955221430416) (lf 1130514567211335702) (lf 131955221430416) (lf 131955221430416)) (node (lf 3277079) (lf 972868784883220518) (lf 3277079) (lf 3277079))) (node (node (lf 14161191059) (lf 14362132566) (lf 14161191059) (lf 14161191059)) (node (lf 132504104607917) (lf 963870382527004726) (lf 132504104607917) (lf 132504104607917)) (node (lf 136904298930391) (lf 138001997414462) (lf 136904298930391) (lf 136904298930391)) (lf 3391821)) (node (node (lf 88521223397525) (lf 8264979100320919928860) (lf 88521223397525) (lf 88521223397525)) (node (lf 11584834534455803985946) (lf 136352327729258) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 136905372803241) (lf 666609714825691148) (lf 136905372803241) (lf 136905372803241)) (lf 3359103))) (node (node (node (lf 1335435) (lf 9060565082) (lf 1335435) (lf 1335435)) (node (lf 774711505958748292) (lf 105564659728428) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 58829979607107) (lf 1130525561388253192) (lf 58829979607107) (lf 58829979607107)) (node (lf 136905775456473) (lf 8191327228716233981974) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 139275) (lf 12886392886) (lf 139275) (lf 139275)) (node (lf 26941055082509) (lf 9150503893848021368884) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933972254741) (lf 1130493677161185312) (lf 48933972254741) (lf 48933972254741)) (node (lf 3162407) (lf 7969903260431649685546) (lf 3162407) (lf 3162407))) (node (node (lf 117110136283269) (lf 868452) (lf 117110136283269) (lf 117110136283269)) (node (lf 12550840499) (lf 1080963973644058678) (lf 12550840499) (lf 12550840499)) (node (lf 15101305037) (lf 1130522267282505802) (lf 15101305037) (lf 15101305037)) (lf 3490139)) (node (node (lf 6375612447) (lf 963856089278496796) (lf 6375612447) (lf 6375612447)) (node (lf 4228341807) (lf 116555346919508) (lf 4228341807) (lf 4228341807)) (node (lf 7584178255) (lf 7305631306099873546252) (lf 7584178255) (lf 7584178255)) (lf 12214951990))) (node (node (node (lf 9463472261) (lf 123155772080156) (lf 9463472261) (lf 9463472261)) (node (lf 819750800901554310) (lf 94565114265644) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14832738507) (lf 1130514566540247052) (lf 14832738507) (lf 14832738507)) (node (lf 210014640521278) (lf 1044942876024799258) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1302663) (lf 12483117114) (lf 1302663) (lf 1302663)) (node (lf 1062946280693907596) (lf 1116991671688183860) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 48934106488855) (lf 1130512369127571492) (lf 48934106488855) (lf 48934106488855)) (node (lf 3244337) (lf 8191327254005001420868) (lf 3244337) (lf 3244337))) (node (node (lf 963857191810515078) (lf 774704903854850076) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 134152566751380) (lf 102261695742010) (lf 134152566751380) (lf 134152566751380)) (node (lf 123160269340878) (lf 6125057697579801018376) (lf 123160269340878) (lf 123160269340878)) (lf 3457383)) (node (node (lf 53328528777233) (lf 6715425583125804515368) (lf 53328528777233) (lf 53328528777233)) (node (lf 13624713411) (lf 1080987063388209242) (lf 13624713411) (lf 13624713411)) (node (lf 974947) (lf 8191029990041315360788) (lf 974947) (lf 974947)) (lf 1106020))) (node (node (node (lf 1368199) (lf 11275124776) (lf 1368199) (lf 1368199)) (node (lf 128104984289447) (lf 6863008549512073887796) (lf 128104984289447) (lf 128104984289447)) (node (lf 778319) (lf 1103490770289606676) (lf 778319) (lf 778319)) (node (lf 3178765) (lf 7453232293481722200100) (lf 3178765) (lf 3178765))) (node (node (lf 11879456909) (lf 13691027532) (lf 11879456909) (lf 11879456909)) (node (lf 11745452199) (lf 963875885588070454) (lf 11745452199) (lf 11745452199)) (node (lf 9076770979996205891734) (lf 1130511270018580522) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3277119)) (node (node (lf 87421711769747) (lf 9150395794262824747036) (lf 87421711769747) (lf 87421711769747)) (node (lf 3691421737) (lf 1117010368217940054) (lf 3691421737) (lf 3691421737)) (node (lf 15101305049) (lf 1044942874816839688) (lf 15101305049) (lf 15101305049)) (lf 3252619)) (node (node (lf 1335331) (lf 954855486019764264) (lf 1335331) (lf 1335331)) (node (lf 55531042086981) (lf 1080987063388258400) (lf 55531042086981) (lf 55531042086981)) (node (lf 2056403) (lf 7969876226739257507860) (lf 2056403) (lf 2056403)) (lf 819747500218302504)))) (node (node (node (node (lf 548883) (lf 102263641948218) (lf 548883) (lf 548883)) (node (lf 55528894341157) (lf 8264961094718503436332) (lf 55528894341157) (lf 55528894341157)) (node (lf 963883583311200390) (lf 1130488177992351752) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 974935) (lf 7969741119849947774998) (lf 974935) (lf 974935))) (node (node (lf 1155085) (lf 12886376500) (lf 1155085) (lf 1155085)) (node (lf 102815948431523) (lf 105565196599348) (lf 102815948431523) (lf 102815948431523)) (node (lf 1728595) (lf 1130493676758532122) (lf 1728595) (lf 1728595)) (node (lf 3244315) (lf 7453367402570055188518) (lf 3244315) (lf 3244315))) (node (node (lf 7748434236364146507923) (lf 15033172058) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132504104607889) (lf 1008906378532306998) (lf 132504104607889) (lf 132504104607889)) (node (lf 136354006221012) (lf 134704670638142) (lf 136354006221012) (lf 136354006221012)) (lf 3391829)) (node (node (lf 121506840682645) (lf 9150422815860589019164) (lf 121506840682645) (lf 121506840682645)) (node (lf 137451504287898) (lf 963882477289128012) (lf 137451504287898) (lf 137451504287898)) (node (lf 136355549880488) (lf 7969660049559096819724) (lf 136355549880488) (lf 136355549880488)) (lf 3539327))) (node (node (node (lf 1597603) (lf 9329000550) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 918828888023990316) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385788735498) (lf 1130484879725854732) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136905574121688) (lf 720660606935629850) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 385055) (lf 12214550582) (lf 385055) (lf 385055)) (node (lf 11068316686594672459788) (lf 954862083894837300) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 12544308436063486509076) (lf 137999447212064) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3309863) (lf 909823886718648368) (lf 3309863) (lf 3309863))) (node (node (lf 954862087049461892) (lf 16107044966) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12282388627) (lf 963875885856505914) (lf 12282388627) (lf 12282388627)) (node (lf 14832738461) (lf 5460866824533992112136) (lf 14832738461) (lf 14832738461)) (lf 3408225)) (node (node (lf 4228112407) (lf 1080949679992815644) (lf 4228112407) (lf 4228112407)) (node (lf 1581232) (lf 117654455795798) (lf 1581232) (lf 1581232)) (node (lf 925775) (lf 7453232280287582666764) (lf 925775) (lf 925775)) (lf 1572999))) (node (node (node (lf 10000375941) (lf 131951865233436) (lf 10000375941) (lf 10000375941)) (node (lf 22542605918217) (lf 1008900881376870444) (lf 22542605918217) (lf 22542605918217)) (node (lf 14832738501) (lf 1103464382010146836) (lf 14832738501) (lf 14832738501)) (node (lf 3227907) (lf 1044946174559731738) (lf 3227907) (lf 3227907))) (node (node (lf 1695903) (lf 14362869846) (lf 1695903) (lf 1695903)) (node (lf 3288719403) (lf 98962892423220) (lf 3288719403) (lf 3288719403)) (node (lf 103367511432038939215151126) (lf 1130496976098770982) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3473717) (lf 1044953874094030918) (lf 3473717) (lf 3473717))) (node (node (lf 1269787) (lf 774704904928591900) (lf 1269787) (lf 1269787)) (node (lf 4228309031) (lf 1080966172667363386) (lf 4228309031) (lf 4228309031)) (node (lf 1008928926440472734) (lf 1044925282630533128) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3506539)) (node (node (lf 1297089471455674384) (lf 810740298748952616) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 14161600707) (lf 136347495727194) (lf 14161600707) (lf 14161600707)) (node (lf 679987) (lf 7305604288900155785236) (lf 679987) (lf 679987)) (lf 1106026))) (node (node (node (lf 2751602697) (lf 98967589650476) (lf 2751602697) (lf 2751602697)) (node (lf 128104447385737) (lf 8264961099116549947444) (lf 128104447385737) (lf 128104447385737)) (node (lf 13893198023) (lf 1103500665894404116) (lf 13893198023) (lf 13893198023)) (node (lf 3293453) (lf 909817289648881700) (lf 3293453) (lf 3293453))) (node (node (lf 1187977) (lf 136353133035596) (lf 1187977) (lf 1187977)) (node (lf 91882494582086001678942224) (lf 105565330948150) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 53332287348821) (lf 1130514568553513002) (lf 53332287348821) (lf 53332287348821)) (lf 3457347)) (node (node (lf 711654513434574986) (lf 7896026204447548293148) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 171527438237736) (lf 12885770330) (lf 171527438237736) (lf 171527438237736)) (node (lf 1013431976714764448) (lf 8191264170624869285896) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3449251)) (node (node (lf 3422871587) (lf 92366091010088) (lf 3422871587) (lf 3422871587)) (node (lf 954875284410613892) (lf 136347495743588) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1728691) (lf 1044943975133790228) (lf 1728691) (lf 1728691)) (lf 92368305733672)))) (node (node (node (node (lf 1138821) (lf 12885770251) (lf 1138821) (lf 1138821)) (node (lf 99517145063587) (lf 9150404810258172526636) (lf 99517145063587) (lf 99517145063587)) (node (lf 5973254153) (lf 1130496974085505032) (lf 5973254153) (lf 5973254153)) (node (lf 7986667575) (lf 7453277321781414592534) (lf 7986667575) (lf 7986667575))) (node (node (lf 81000834017446539126980612) (lf 12080332852) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 837764100167843978) (lf 105565196730420) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 6107619411) (lf 1130500273828397082) (lf 6107619411) (lf 6107619411)) (node (lf 3178785) (lf 1044946175365038118) (lf 3178785) (lf 3178785))) (node (node (lf 10182981046450943836164) (lf 16107044954) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 8855301943827497287824) (lf 1080963973643976758) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 52232909840411) (lf 1130512371275055172) (lf 52232909840411) (lf 52232909840411)) (lf 3539285)) (node (node (lf 990879889489084564) (lf 1008911880117026844) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 4094124085) (lf 963886875335639124) (lf 4094124085) (lf 4094124085)) (node (lf 58830516477995) (lf 7453160222693544607756) (lf 58830516477995) (lf 58830516477995)) (lf 11275427880))) (node (node (node (lf 1409359877) (lf 1117024658312331376) (lf 1409359877) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 954857686116761644) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 112163810721930) (lf 1130493675819008012) (lf 112163810721930) (lf 112163810721930)) (node (lf 2056429) (lf 6272640667264605274138) (lf 2056429) (lf 2056429))) (node (node (lf 1187979) (lf 12214681654) (lf 1187979) (lf 1187979)) (node (lf 95119232770189) (lf 963869283418030132) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510330671253) (lf 1103500666699710496) (lf 121510330671253) (lf 121510330671253)) (node (lf 3244331) (lf 909835981346619454) (lf 3244331) (lf 3244331))) (node (node (lf 10256632915856606773254) (lf 136355548954736) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3557187621) (lf 1080969476168351802) (lf 3557187621) (lf 3557187621)) (node (lf 6510338139) (lf 7453151213295266594824) (lf 6510338139) (lf 6510338139)) (lf 3514795)) (node (node (lf 10805829783) (lf 85769021325340) (lf 10805829783) (lf 10805829783)) (node (lf 1597507) (lf 1008923971121053782) (lf 1597507) (lf 1597507)) (node (lf 843855) (lf 7453367388276404027404) (lf 843855) (lf 843855)) (lf 14228217940))) (node (node (node (lf 13221666949) (lf 100066832859176) (lf 13221666949) (lf 13221666949)) (node (lf 3288670245) (lf 94565114347564) (lf 3288670245) (lf 3288670245)) (node (lf 15906480269) (lf 1130493676355878932) (lf 15906480269) (lf 15906480269)) (node (lf 3416479) (lf 7453232291282698944544) (lf 3416479) (lf 3416479))) (node (node (lf 1140957193) (lf 1572966) (lf 1140957193) (lf 1140957193)) (node (lf 3154468903) (lf 1080962874132447284) (lf 3154468903) (lf 3154468903)) (node (lf 122610110881943) (lf 1130512369261789222) (lf 122610110881943) (lf 122610110881943)) (lf 3277113)) (node (node (lf 50031738724379) (lf 6862999529118679597084) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638307581975) (lf 1008918479602712652) (lf 34638307581975) (lf 34638307581975)) (node (lf 193520556818520) (lf 1044926382142177288) (lf 193520556818520) (lf 193520556818520)) (lf 3457393)) (node (node (lf 106113677893777) (lf 864793394311282728) (lf 106113677893777) (lf 106113677893777)) (node (lf 8338874188302428700867) (lf 131948912394330) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2007267) (lf 7305631310497920057364) (lf 2007267) (lf 2007267)) (lf 16644137080))) (node (node (node (lf 756683911430455428) (lf 112161729380396) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1044928033423917192) (lf 8855256909476329340980) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16174932173) (lf 1130491477466808342) (lf 16174932173) (lf 16174932173)) (node (lf 3260687) (lf 8191264186018032074788) (lf 3260687) (lf 3260687))) (node (node (lf 1204243) (lf 14227898452) (lf 1204243) (lf 1204243)) (node (lf 106114751783085) (lf 918834386387435574) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526963769431) (lf 138000520953904) (lf 66526963769431) (lf 66526963769431)) (lf 3293511)) (node (node (lf 1286173) (lf 819740900933943324) (lf 1286173) (lf 1286173)) (node (lf 34638710399003) (lf 123158188081248) (lf 34638710399003) (lf 34638710399003)) (node (lf 6913024067) (lf 1044957168468213768) (lf 6913024067) (lf 6913024067)) (lf 3219847)) (node (node (lf 11208532131) (lf 6862999537914772619308) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 137997837049864) (lf 1630279) (lf 1630279)) (node (lf 958565) (lf 6051225692985136201750) (lf 958565) (lf 958565)) (lf 1080958477897957420))))) (node (node (node (node (node (lf 155653) (lf 963870384875814966) (lf 155653) (lf 155653)) (node (lf 12013854883) (lf 810742497637990444) (lf 12013854883) (lf 12013854883)) (node (lf 56630151012419) (lf 138000521404464) (lf 56630151012419) (lf 56630151012419)) (node (lf 2007221) (lf 1044923084546768918) (lf 2007221) (lf 2007221))) (node (node (lf 221195) (lf 11543543852) (lf 221195) (lf 221195)) (node (lf 58827026571307) (lf 837768493448773684) (lf 58827026571307) (lf 58827026571307)) (node (lf 16175079569) (lf 137998776123414) (lf 16175079569) (lf 16175079569)) (node (lf 3293461) (lf 1044931881713664038) (lf 3293461) (lf 3293461))) (node (node (lf 10134659219) (lf 14362034262) (lf 10134659219) (lf 10134659219)) (node (lf 106114751766697) (lf 954863183406465078) (lf 106114751766697) (lf 106114751766697)) (node (lf 8120967257) (lf 1130522265537675312) (lf 8120967257) (lf 8120967257)) (lf 3490121)) (node (node (lf 18143888187405) (lf 7822257242551085383708) (lf 18143888187405) (lf 18143888187405)) (node (lf 32439015923739) (lf 12885770342) (lf 32439015923739) (lf 32439015923739)) (node (lf 1603345245796859940) (lf 6124985642184786214924) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3473789))) (node (node (node (lf 1335431) (lf 117657073172566) (lf 1335431) (lf 1335431)) (node (lf 99517413499013) (lf 837764095804915756) (lf 99517413499013) (lf 99517413499013)) (node (lf 50032947060803) (lf 909801899371872264) (lf 50032947060803) (lf 50032947060803)) (node (lf 2039929) (lf 1044942875756363798) (lf 2039929) (lf 2039929))) (node (node (lf 7527046280383705464964) (lf 131953475846196) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 33538124898341) (lf 918833286741590068) (lf 33538124898341) (lf 33538124898341)) (node (lf 14430134467) (lf 1130514567479771162) (lf 14430134467) (lf 14430134467)) (node (lf 3195173) (lf 909820588183765034) (lf 3195173) (lf 3195173))) (node (node (lf 99516339626117) (lf 131956428636256) (lf 99516339626117) (lf 99516339626117)) (node (lf 3959840803) (lf 9150593966940080570422) (lf 3959840803) (lf 3959840803)) (node (lf 1558295504352788506) (lf 1130522267014070342) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3391835)) (node (node (lf 2214846491) (lf 954848889621086236) (lf 2214846491) (lf 2214846491)) (node (lf 4094009373) (lf 1008922871877861460) (lf 4094009373) (lf 4094009373)) (node (lf 131957301805228) (lf 7453178237092054122508) (lf 131957301805228) (lf 131957301805228)) (lf 12080701492))) (node (node (node (lf 4630618117) (lf 116558702215196) (lf 4630618117) (lf 4630618117)) (node (lf 783718705347707014) (lf 1008900880974168108) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1495237412451287052) (lf 137998105034764) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 974911) (lf 7453250302382673575962) (lf 974911) (lf 974911))) (node (node (lf 1302667) (lf 123157785346106) (lf 1302667) (lf 1302667)) (node (lf 130303739076749) (lf 98962892341300) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002018649834291348) (lf 792723702222815268) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3522861) (lf 127557845057598) (lf 3522861) (lf 3522861))) (node (node (lf 118209782145171) (lf 6862963500321660567580) (lf 118209782145171) (lf 118209782145171)) (node (lf 93091568025196665124454420) (lf 102261695660090) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6376054863) (lf 1044917586049024008) (lf 6376054863) (lf 6376054863)) (lf 3506533)) (node (node (lf 999887088878043286) (lf 774711500924616744) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 6644392003) (lf 1117010363385987158) (lf 6644392003) (lf 6644392003)) (node (lf 16175177905) (lf 1044953870201716748) (lf 16175177905) (lf 16175177905)) (lf 15033491552))) (node (node (node (lf 581639) (lf 117659019165736) (lf 581639) (lf 581639)) (node (lf 92919941079177) (lf 1080958476085968940) (lf 92919941079177) (lf 92919941079177)) (node (lf 647243) (lf 134700107022356) (lf 647243) (lf 647243)) (node (lf 3227913) (lf 8191327234213792120864) (lf 3227913) (lf 3227913))) (node (node (lf 3288604689) (lf 117661435084876) (lf 3288604689) (lf 3288604689)) (node (lf 516143) (lf 837769593094619190) (lf 516143) (lf 516143)) (node (lf 9076798002144061571270) (lf 138004279902246) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3162431)) (node (node (lf 85232590831888008332066826) (lf 810733701679185948) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1107986125593821334) (lf 1080980471687282772) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101321433) (lf 1044931879700398088) (lf 15101321433) (lf 15101321433)) (lf 3473779)) (node (node (lf 1008894837821505680) (lf 7822338313941447966760) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 5704884293) (lf 1080987063388242016) (lf 5704884293) (lf 5704884293)) (node (lf 2023635) (lf 7453232284685629177876) (lf 2023635) (lf 2023635)) (lf 1080949681804935196)))) (node (node (node (node (lf 286731) (lf 102263910252602) (lf 286731) (lf 286731)) (node (lf 1351717) (lf 9150395803058917769260) (lf 1351717) (lf 1351717)) (node (lf 113263053914246) (lf 1103463281693196296) (lf 113263053914246) (lf 113263053914246)) (node (lf 8121147479) (lf 747680005676646422) (lf 8121147479) (lf 8121147479))) (node (node (lf 1269899) (lf 136350985551916) (lf 1269899) (lf 1269899)) (node (lf 90068884532267570048622602) (lf 918839889180065844) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1080987069697327248) (lf 1130525562327777302) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 3293463) (lf 999890383050096678) (lf 3293463) (lf 3293463))) (node (node (lf 10403111059) (lf 14362165334) (lf 10403111059) (lf 10403111059)) (node (lf 132503030833297) (lf 963870382929657910) (lf 132503030833297) (lf 132503030833297)) (node (lf 136904298930389) (lf 111058526748734) (lf 136904298930389) (lf 136904298930389)) (lf 3457357)) (node (node (lf 88521223397517) (lf 837755299309240348) (lf 88521223397517) (lf 88521223397517)) (node (lf 11584825526706189451290) (lf 954875278034370636) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 16644964585) (lf 7231790286609372577804) (lf 16644964585) (lf 16644964585)) (lf 3383707))) (node (node (node (lf 1597579) (lf 9329000538) (lf 1597579) (lf 1597579)) (node (lf 810740302977712260) (lf 105564659826732) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 99739700883462732043010058) (lf 127552476585992) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136905708437736) (lf 1044953870872805398) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 253969) (lf 112162400469046) (lf 253969) (lf 253969)) (node (lf 33538124849165) (lf 7896161325630509187124) (lf 33538124849165) (lf 33538124849165)) (node (lf 12544308436063486623812) (lf 1130494776672829472) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3211559) (lf 8191264189316566958122) (lf 3211559) (lf 3211559))) (node (node (lf 810733704834072708) (lf 16107044964) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12148170915) (lf 100062672502838) (lf 12148170915) (lf 12148170915)) (node (lf 15101304989) (lf 1130525565817438282) (lf 15101304989) (lf 15101304989)) (lf 3277151)) (node (node (lf 2080595991) (lf 1008892084881145884) (lf 2080595991) (lf 2080595991)) (node (lf 4228341791) (lf 1080980466318491732) (lf 4228341791) (lf 4228341791)) (node (lf 7584178223) (lf 7453205258689818394636) (lf 7584178223) (lf 7584178223)) (lf 12483354682))) (node (node (node (lf 10000343173) (lf 10469802012) (lf 10000343173) (lf 10000343173)) (node (lf 1384489) (lf 1080958476085837868) (lf 1384489) (lf 1384489)) (node (lf 15906480331) (lf 1103500665357533196) (lf 15906480331) (lf 15906480331)) (node (lf 3162371) (lf 7453376403172240179226) (lf 3162371) (lf 3162371))) (node (node (lf 1433735) (lf 131953878499386) (lf 1433735) (lf 1433735)) (node (lf 1062944631225090188) (lf 1008905279289163828) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 47834326425623) (lf 1130514568150859812) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260721) (lf 1044953873959813188) (lf 3260721) (lf 3260721))) (node (node (lf 963870385950048390) (lf 8264916049926136627228) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1098977826827436180) (lf 1080966172667314234) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1008928926440472734) (lf 6493992579054663139336) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3391851)) (node (node (lf 1297054836638056464) (lf 7822230227550390878248) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 14161584323) (lf 6845923418) (lf 14161584323) (lf 14161584323)) (node (lf 974931) (lf 6125012668180596998164) (lf 974931) (lf 974931)) (lf 819211))) (node (node (node (lf 1630343) (lf 11275157544) (lf 1630343) (lf 1630343)) (node (lf 128104447402121) (lf 7822239241346715402292) (lf 128104447402121) (lf 128104447402121)) (node (lf 1695947) (lf 1130512368053829652) (lf 1695947) (lf 1695947)) (node (lf 3195149) (lf 8191102056431446442020) (lf 3195149) (lf 3195149))) (node (node (lf 1187981) (lf 13691043916) (lf 1187981) (lf 1187981)) (node (lf 96768768688294) (lf 105565330817078) (lf 96768768688294) (lf 96768768688294)) (node (lf 9076798002144061472918) (lf 1130512369530224682) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3309887)) (node (node (lf 102815008792731) (lf 6863008536317934354460) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120623157) (lf 123158187999322) (lf 8120623157) (lf 8120623157)) (node (lf 123709890961569) (lf 7453376393276635529224) (lf 123709890961569) (lf 123709890961569)) (lf 3375481)) (node (node (lf 2617548835) (lf 954855486690852904) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289283) (lf 1080987063388291168) (lf 117111747289283) (lf 117111747289283)) (node (lf 2056371) (lf 8191237155624174780436) (lf 2056371) (lf 2056371)) (lf 963862688294420520)))) (node (node (node (node (lf 548899) (lf 102263910383674) (lf 548899) (lf 548899)) (node (lf 88253503491431971867082756) (lf 819749696892747820) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5973270597) (lf 1130491476527284232) (lf 5973270597) (lf 5973270597)) (node (lf 974903) (lf 8191102048734865047574) (lf 974903) (lf 974903))) (node (node (lf 42334217805837) (lf 112162266251316) (lf 42334217805837) (lf 42334217805837)) (node (lf 6862972516324592599178) (lf 1008911881727639604) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5839167571) (lf 1130494776270176282) (lf 5839167571) (lf 5839167571)) (node (lf 3277083) (lf 1044942876830105638) (lf 3277083) (lf 3277083))) (node (node (lf 1220629) (lf 819290) (lf 1220629) (lf 1220629)) (node (lf 7084346957107568115856) (lf 100062269751350) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 136354476007638) (lf 138003205521470) (lf 136354476007638) (lf 136354476007638)) (lf 3424597)) (node (node (lf 121506840682637) (lf 918839887569453084) (lf 121506840682637) (lf 121506840682637)) (node (lf 137451504222362) (lf 1008918473160212556) (lf 137451504222362) (lf 137451504222362)) (node (lf 136355549880488) (lf 8191020978444014092300) (lf 136355549880488) (lf 136355549880488)) (lf 10470088732))) (node (node (node (lf 7158066364012550996100) (lf 131950724382822) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 30239724216359) (lf 918828889097732140) (lf 30239724216359) (lf 30239724216359)) (node (lf 113813212455107) (lf 1130485979237498892) (lf 113813212455107) (lf 113813212455107)) (node (lf 2056379) (lf 7305631313796454940698) (lf 2056379) (lf 2056379))) (node (node (lf 647199) (lf 123157516910646) (lf 647199) (lf 647199)) (node (lf 97318390292645) (lf 954862084163272756) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510599237829) (lf 1130511269347491872) (lf 121510599237829) (lf 121510599237829)) (node (lf 3326247) (lf 1044953872617635888) (lf 3326247) (lf 3326247))) (node (node (lf 7822230220957683957892) (lf 16643981414) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12550824099) (lf 105565599252538) (lf 12550824099) (lf 12550824099)) (node (lf 1826911) (lf 7453115184498247565320) (lf 1826911) (lf 1826911)) (lf 3440993)) (node (node (lf 6375596055) (lf 1008892085552283676) (lf 6375596055) (lf 6375596055)) (node (lf 1581216) (lf 117654590013526) (lf 1581216) (lf 1581216)) (node (lf 876647) (lf 1044926382410612748) (lf 876647) (lf 876647)) (lf 1572875))) (node (node (node (lf 11074117765) (lf 136349911810076) (lf 11074117765) (lf 11074117765)) (node (lf 3288670247) (lf 1008900881645305900) (lf 3288670247) (lf 3288670247)) (node (lf 15906480325) (lf 1130485979774369812) (lf 15906480325) (lf 15906480325)) (node (lf 3252619) (lf 8191327230915257237530) (lf 3252619) (lf 3252619))) (node (node (lf 1695919) (lf 1572954) (lf 1695919) (lf 1695919)) (node (lf 3288719399) (lf 98963160858676) (lf 3288719399) (lf 3288719399)) (node (lf 103367511432038939215052822) (lf 1130500274633703462) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3522869) (lf 1044957172628963398) (lf 3522869) (lf 3522869))) (node (node (lf 32437673631771) (lf 8855211860285916020764) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228309015) (lf 954875284074168396) (lf 4228309015) (lf 4228309015)) (node (lf 122609909481630) (lf 6494001586253917896712) (lf 122609909481630) (lf 122609909481630)) (lf 3285391)) (node (node (lf 106113677910173) (lf 8855247895680004816936) (lf 106113677910173) (lf 106113677910173)) (node (lf 15235342531) (lf 7114375258) (lf 15235342531) (lf 15235342531)) (node (lf 13651122103079349665842) (lf 7453178241490100633620) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 1138794))) (node (node (node (lf 9740061023700435124228) (lf 100067101294636) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 128104984289417) (lf 819754094939258932) (lf 128104984289417) (lf 128104984289417)) (node (lf 14966972619) (lf 1103503964429336596) (lf 14966972619) (lf 14966972619)) (node (lf 3162383) (lf 7453367401470543560740) (lf 3162383) (lf 3162383))) (node (node (lf 11879587985) (lf 117661971955796) (lf 11879587985) (lf 11879587985)) (node (lf 11216124826914795126800) (lf 7822338321638029361206) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5973401685) (lf 1130522265135022122) (lf 5973401685) (lf 5973401685)) (lf 3211591)) (node (node (lf 837756402579759242) (lf 819740900128636956) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 171531867439144) (lf 131954281152602) (lf 171531867439144) (lf 171531867439144)) (node (lf 6913040483) (lf 1044946173351772168) (lf 6913040483) (lf 6913040483)) (lf 3473785)) (node (node (lf 6644097059) (lf 8855446054063609479208) (lf 6644097059) (lf 6644097059)) (node (lf 112163408068740) (lf 131948912394340) (lf 112163408068740) (lf 112163408068740)) (node (lf 9224480056518695862450) (lf 8191327227616722354196) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1080956278874701864)))) (node (node (node (node (lf 1204357) (lf 1008918476045942860) (lf 1204357) (lf 1204357)) (node (lf 99517413499043) (lf 864793394579718188) (lf 99517413499043) (lf 99517413499043)) (node (lf 180325813108804) (lf 1130500272620437512) (lf 180325813108804) (lf 180325813108804)) (node (lf 16712130775) (lf 909809593067487254) (lf 16712130775) (lf 16712130775))) (node (node (lf 112711552868493) (lf 123157382692916) (lf 112711552868493) (lf 112711552868493)) (node (lf 837765199679471754) (lf 7822338320538517733428) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6107586627) (lf 137999044558874) (lf 6107586627) (lf 6107586627)) (node (lf 3211553) (lf 8191327237512327004198) (lf 3211553) (lf 3211553))) (node (node (lf 10182981059645083369476) (lf 16643981402) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1466419) (lf 1116992771199811638) (lf 1466419) (lf 1466419)) (node (lf 50033349713947) (lf 1103500669115629636) (lf 50033349713947) (lf 50033349713947)) (lf 3359063)) (node (node (lf 990879889489084556) (lf 105563586068508) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4094124077) (lf 963886875604074580) (lf 4094124077) (lf 4094124077)) (node (lf 1630361895557480490) (lf 6125012663782550487052) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 11543085063))) (node (node (node (lf 2483101701) (lf 94568469331996) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120685952419553286) (lf 8855392013067104190508) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 113263322349706) (lf 1130494775330652172) (lf 113263322349706) (lf 113263322349706)) (node (lf 2056413) (lf 7453232287984164061210) (lf 2056413) (lf 2056413))) (node (node (lf 1187975) (lf 131953610063926) (lf 1187975) (lf 1187975)) (node (lf 130303739125925) (lf 8855401024664405458996) (lf 130303739125925) (lf 130303739125925)) (node (lf 9003002018649834406084) (lf 1130525562998865952) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3260715) (lf 127556636950590) (lf 3260715) (lf 3260715))) (node (node (lf 10256777031044682629126) (lf 6715371533333206204444) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3557187605) (lf 918836585679126586) (lf 3557187605) (lf 3557187605)) (node (lf 6510338135) (lf 8191020976244990836744) (lf 6510338135) (lf 6510338135)) (lf 3375461)) (node (node (lf 14966595743) (lf 1080949679992897564) (lf 14966595743) (lf 14966595743)) (node (lf 4765294659) (lf 8855446079352376918102) (lf 4765294659) (lf 4765294659)) (node (lf 1974385) (lf 1044942875085275148) (lf 1974385) (lf 1974385)) (lf 14362402902))) (node (node (node (lf 13221798021) (lf 102265856147496) (lf 13221798021) (lf 13221798021)) (node (lf 26940786647049) (lf 1080958476085919788) (lf 26940786647049) (lf 26940786647049)) (node (lf 8707854107422429315212) (lf 1103473178103300116) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 3482023) (lf 7453250305681208459296) (lf 3482023) (lf 3482023))) (node (node (lf 2214731789) (lf 1572970) (lf 2214731789) (lf 2214731789)) (node (lf 4228243499) (lf 1116991671688282164) (lf 4228243499) (lf 4228243499)) (node (lf 135804250415303) (lf 1103492970520854566) (lf 135804250415303) (lf 135804250415303)) (lf 3359035)) (node (node (lf 32437673615379) (lf 7822230220953321111580) (lf 32437673615379) (lf 32437673615379)) (node (lf 100617327796375) (lf 112163071803468) (lf 100617327796375) (lf 100617327796375)) (node (lf 1585320401457315872) (lf 7453250292487068925960) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3482023)) (node (node (lf 123705863938193) (lf 837761896781660200) (lf 123705863938193) (lf 123705863938193)) (node (lf 1613893) (lf 136347495776346) (lf 1613893) (lf 1613893)) (node (lf 2007251) (lf 7453205263087864905748) (lf 2007251) (lf 2007251)) (lf 105563585478663))) (node (node (node (lf 92368171745412) (lf 116559775957036) (lf 92368171745412) (lf 92368171745412)) (node (lf 1044931881915957384) (lf 9150404814656219037748) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 16175079631) (lf 1130493676490096662) (lf 16175079631) (lf 16175079631)) (node (lf 3293455) (lf 7453250308979743342630) (lf 3293455) (lf 3293455))) (node (node (lf 1543675923) (lf 14227914836) (lf 1543675923) (lf 1543675923)) (node (lf 132503030849709) (lf 918834386655871030) (lf 132503030849709) (lf 132503030849709)) (node (lf 8120901719) (lf 1130511270421233712) (lf 8120901719) (lf 8120901719)) (lf 3342663)) (node (node (lf 18143888236565) (lf 819740901202378780) (lf 18143888236565) (lf 18143888236565)) (node (lf 33539064422427) (lf 1117015865776078944) (lf 33539064422427) (lf 33539064422427)) (node (lf 55531981545509) (lf 5534689831825006821388) (lf 55531981545509) (lf 55531981545509)) (lf 3375485)) (node (node (lf 11476967587) (lf 7822230229749414133804) (lf 11476967587) (lf 11476967587)) (node (lf 6912794691) (lf 137998105485324) (lf 6912794691) (lf 6912794691)) (node (lf 958549) (lf 6125012669280108625942) (lf 958549) (lf 958549)) (lf 1116987274916986924))))) (node (node (node (node (node (lf 286725) (lf 100064887095350) (lf 286725) (lf 286725)) (node (lf 15235080355) (lf 810742497772208172) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821735768159698950) (lf 16845283390) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2023543) (lf 6125057705276382412822) (lf 2023543) (lf 2023543))) (node (node (lf 352267) (lf 11543560236) (lf 352267) (lf 352267)) (node (lf 58827831877675) (lf 837768493582991412) (lf 58827831877675) (lf 58827831877675)) (node (lf 131956429406412) (lf 1130511268676403222) (lf 131956429406412) (lf 131956429406412)) (node (lf 3162391) (lf 891803990382592038) (lf 3162391) (lf 3162391))) (node (node (lf 10403094675) (lf 123159664394326) (lf 10403094675) (lf 10403094675)) (node (lf 132503030833321) (lf 954863183674900534) (lf 132503030833321) (lf 132503030833321)) (node (lf 123709622509781) (lf 1130525564072607792) (lf 123709622509781) (lf 123709622509781)) (lf 3195211)) (node (node (lf 10478020867438799962132) (lf 7896044218846057807900) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 11584834534455804051498) (lf 131954281152614) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 6912794663) (lf 6272559594774731063308) (lf 6912794663) (lf 6912794663)) (lf 3506557))) (node (node (node (lf 1597575) (lf 9060532314) (lf 1597575) (lf 1597575)) (node (lf 6641602578041397330052) (lf 8855274919476792344620) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 58829979623499) (lf 1130514566271811592) (lf 58829979623499) (lf 58829979623499)) (node (lf 8121147481) (lf 8191246163922941165590) (lf 8121147481) (lf 8121147481))) (node (node (lf 7527046286980976582794) (lf 136351522422836) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 24741897609229) (lf 918833287144243252) (lf 24741897609229) (lf 24741897609229)) (node (lf 1744981) (lf 1130525562596212762) (lf 1744981) (lf 1744981)) (node (lf 3227941) (lf 7453367404769078444074) (lf 3227941) (lf 3227941))) (node (node (lf 117108525670533) (lf 136354475212896) (lf 117108525670533) (lf 117108525670533)) (node (lf 3959840787) (lf 100062404050998) (lf 3959840787) (lf 3959840787)) (node (lf 12765570287405265141786) (lf 1130525565549002822) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3440987)) (node (node (lf 2214846487) (lf 954848890023739420) (lf 2214846487) (lf 2214846487)) (node (lf 34638576148511) (lf 116555078467668) (lf 34638576148511) (lf 34638576148511)) (node (lf 7584178279) (lf 6272613637970259607564) (lf 7584178279) (lf 7584178279)) (lf 12080734260))) (node (node (node (lf 2483200005) (lf 117658213859356) (lf 2483200005) (lf 2483200005)) (node (lf 819747502366670982) (lf 94564711612460) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 182524098150412) (lf 1130511268005314572) (lf 182524098150412) (lf 182524098150412)) (node (lf 7986733119) (lf 7453277323980437848090) (lf 7986733119) (lf 7986733119))) (node (node (lf 1433739) (lf 12483067962) (lf 1433739) (lf 1433739)) (node (lf 792728653582860428) (lf 98963160776756) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1761367) (lf 1130500274499485732) (lf 1761367) (lf 1761367)) (node (lf 3178801) (lf 8191246189211708604484) (lf 3178801) (lf 3178801))) (node (node (lf 118209782210711) (lf 864785696924467228) (lf 118209782210711) (lf 118209782210711)) (node (lf 99517816152213) (lf 1008908578226700346) (lf 99517816152213) (lf 99517816152213)) (node (lf 105784551419033653416149022) (lf 7453178234893030866952) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3539301)) (node (node (lf 1318945) (lf 774711501729923112) (lf 1318945) (lf 1318945)) (node (lf 97322144410151951708749891) (lf 123152148201562) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 16175145137) (lf 5682272796012252938260) (lf 16175145137) (lf 16175145137)) (lf 15033524320))) (node (node (node (lf 1122439) (lf 123156577386536) (lf 1122439) (lf 1122439)) (node (lf 128104447402149) (lf 1116987273641803820) (lf 128104447402149) (lf 128104447402149)) (node (lf 6375989319) (lf 137998641905684) (lf 6375989319) (lf 6375989319)) (node (lf 3260681) (lf 6494001601647080685604) (lf 3260681) (lf 3260681))) (node (node (lf 9731940489) (lf 13690945612) (lf 9731940489) (lf 9731940489)) (node (lf 11879702699) (lf 837769593363054646) (lf 11879702699) (lf 11879702699)) (node (lf 8191327264458147414166) (lf 1130500274902138922) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3211583)) (node (node (lf 85232590957989897477251082) (lf 810733701947621404) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 135252212498582) (lf 1008923977160851542) (lf 135252212498582) (lf 135252212498582)) (node (lf 123710025179297) (lf 909801896486092808) (lf 123710025179297) (lf 123710025179297)) (lf 3506547)) (node (node (lf 8265006124671624773776) (lf 918826689000734760) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 6778626117) (lf 1117015860944076896) (lf 6778626117) (lf 6778626117)) (node (lf 2023603) (lf 7453250299084138692628) (lf 2023603) (lf 2023603)) (lf 1116978478823964700)))) (node (node (node (node (lf 548875) (lf 102263910350906) (lf 548875) (lf 548875)) (node (lf 55528357437477) (lf 864791195556429868) (lf 55528357437477) (lf 55528357437477)) (node (lf 117661100425350) (lf 1130484879457419272) (lf 117661100425350) (lf 117661100425350)) (node (lf 8121147447) (lf 7231871356900223533078) (lf 8121147447) (lf 8121147447))) (node (node (lf 1400971) (lf 100067638165556) (lf 1400971) (lf 1400971)) (node (lf 90068884532267569981440010) (lf 954868686199095348) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 131956429406352) (lf 138004279771158) (lf 131956429406352) (lf 131956429406352)) (node (lf 3162395) (lf 127554489401382) (lf 3162395) (lf 3162395))) (node (node (lf 12013723795) (lf 131955757547606) (lf 12013723795) (lf 12013723795)) (node (lf 106114751733905) (lf 8855401025763917086774) (lf 106114751733905) (lf 106114751733905)) (node (lf 1117015867454570708) (lf 134703730999358) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3490125)) (node (node (lf 86322065875085) (lf 837755299711893532) (lf 86322065875085) (lf 86322065875085)) (node (lf 102816351084699) (lf 963882476483821644) (lf 102816351084699) (lf 102816351084699)) (node (lf 16108036264) (lf 7305577262904345001996) (lf 16108036264) (lf 16108036264)) (lf 3408255))) (node (node (node (lf 1335443) (lf 136348770959450) (lf 1335443) (lf 1335443)) (node (lf 810742502000967812) (lf 105564659859500) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 99740291179273090748661770) (lf 138004279656456) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136905708437720) (lf 6125039693076896153626) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 385041) (lf 116560447045686) (lf 385041) (lf 385041)) (node (lf 11068316686594672508964) (lf 954862083089530932) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 12544308436063486623764) (lf 1130496975696117792) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3227943) (lf 1044946175633473578) (lf 3227943) (lf 3227943))) (node (node (lf 954848892909928580) (lf 16643981412) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12148170899) (lf 1080963973644075062) (lf 12148170899) (lf 12148170899)) (node (lf 14832804045) (lf 138004280197194) (lf 14832804045) (lf 14832804045)) (lf 3318163)) (node (node (lf 4228112411) (lf 85768752807964) (lf 4228112411) (lf 4228112411)) (node (lf 11732412989545260630046) (lf 1117009263874359380) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 925799) (lf 7453223273088327909388) (lf 925799) (lf 925799)) (lf 12483387450))) (node (node (node (lf 11074084997) (lf 10469818396) (lf 11074084997) (lf 11074084997)) (node (lf 26940786663461) (lf 1116987273641672748) (lf 26940786663461) (lf 26940786663461)) (node (lf 13758980237) (lf 1130525561656688652) (lf 13758980237) (lf 13758980237)) (node (lf 3187075) (lf 7969903251635556663322) (lf 3187075) (lf 3187075))) (node (node (lf 1695879) (lf 13691781196) (lf 1695879) (lf 1695879)) (node (lf 1062946280693858444) (lf 1008905279691817012) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 52232641372183) (lf 1130525563267301412) (lf 52232641372183) (lf 52232641372183)) (node (lf 3309873) (lf 1044957172494745668) (lf 3309873) (lf 3309873))) (node (node (lf 963870386419851398) (lf 774704904525938716) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 134152566636692) (lf 102261695758394) (lf 134152566636692) (lf 134152566636692)) (node (lf 123160269340830) (lf 7453223270889304653832) (lf 123160269340830) (lf 123160269340830)) (lf 3441003)) (node (node (lf 10625756950164884652048) (lf 7896017203845363302440) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15235326147) (lf 7114358874) (lf 15235326147) (lf 15235326147)) (node (lf 811091) (lf 6272586620770541846548) (lf 811091) (lf 811091)) (lf 1106022))) (node (node (node (lf 1122313) (lf 131952670539816) (lf 1122313) (lf 1122313)) (node (lf 97318121808009) (lf 7896026217641687826484) (lf 97318121808009) (lf 97318121808009)) (node (lf 1695943) (lf 1103492969312894996) (lf 1695943) (lf 1695943)) (node (lf 3244301) (lf 1044926384021225508) (lf 3244301) (lf 3244301))) (node (node (lf 10805715081) (lf 13691076684) (lf 10805715081) (lf 10805715081)) (node (lf 1450033) (lf 1008911881861857334) (lf 1450033) (lf 1450033)) (node (lf 9076798001593970114710) (lf 909820591069544490) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3350935)) (node (node (lf 102814874558611) (lf 864791194482688028) (lf 102814874558611) (lf 102814874558611)) (node (lf 8120623145) (lf 12885721178) (lf 8120623145) (lf 8120623145)) (node (lf 15101304993) (lf 8191246156226359771144) (lf 15101304993) (lf 15101304993)) (lf 3408249)) (node (node (lf 2885984291) (lf 963862685274521640) (lf 2885984291) (lf 2885984291)) (node (lf 117111747289221) (lf 1117015860944126048) (lf 117111747289221) (lf 117111747289221)) (node (lf 1859795) (lf 7969885233938512265236) (lf 1859795) (lf 1859795)) (lf 92368037265448)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080966174479351866) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274414891845003001860) (lf 819749697026965548) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4765294601) (lf 1130493675550572552) (lf 4765294601) (lf 4765294601)) (node (lf 7986798679) (lf 1044926383081701398) (lf 7986798679) (lf 7986798679))) (node (node (lf 80999653353768227677749252) (lf 116560312827956) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 783720904639398026) (lf 105565196681268) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6107603027) (lf 765696606900404250) (lf 6107603027) (lf 6107603027)) (node (lf 3293467) (lf 8191246172719034187814) (lf 3293467) (lf 3293467))) (node (node (lf 46732801187861) (lf 835674) (lf 46732801187861) (lf 46732801187861)) (node (lf 8855234388183685070992) (lf 100062403969078) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 136354476007636) (lf 138003608223806) (lf 136354476007636) (lf 136354476007636)) (lf 3473749)) (node (node (lf 121506572181645) (lf 954868684588482588) (lf 121506572181645) (lf 121506572181645)) (node (lf 1126002723126591642) (lf 112157300392012) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7181459531) (lf 1044916486805815308) (lf 7181459531) (lf 7181459531)) (lf 10470121500))) (node (node (node (lf 1089541) (lf 131950724382826) (lf 1089541) (lf 1089541)) (node (lf 56628540153895) (lf 9150503889449974857772) (lf 56628540153895) (lf 56628540153895)) (node (lf 927853687049044106) (lf 1130488178260787212) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 958525) (lf 7453205266386399789082) (lf 958525) (lf 958525))) (node (node (lf 647215) (lf 12214632502) (lf 647215) (lf 647215)) (node (lf 97318390292621) (lf 8855392017465150701620) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510599237781) (lf 1130512368859136032) (lf 121510599237781) (lf 121510599237781)) (node (lf 3162411) (lf 909834881834975294) (lf 3162411) (lf 3162411))) (node (node (lf 954862087519248516) (lf 16107044970) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12550824083) (lf 105565599350842) (lf 12550824083) (lf 12550824083)) (node (lf 53332690034775) (lf 1044912088490803208) (lf 53332690034775) (lf 53332690034775)) (lf 3473761)) (node (node (lf 6375858207) (lf 8855446047466539712540) (lf 6375858207) (lf 6375858207)) (node (lf 12953452704) (lf 117654858448982) (lf 12953452704) (lf 12953452704)) (node (lf 7181492303) (lf 7453250294686092181516) (lf 7181492303) (lf 7181492303)) (lf 13691314252))) (node (node (node (lf 13221601413) (lf 94569274638376) (lf 13221601413) (lf 13221601413)) (node (lf 26940786663433) (lf 9150593961442522431532) (lf 26940786663433) (lf 26940786663433)) (node (lf 13758931085) (lf 1130488178797658132) (lf 13758931085) (lf 13758931085)) (node (lf 3293443) (lf 1044953871141240858) (lf 3293443) (lf 3293443))) (node (node (lf 7600842271574581133446) (lf 15033958496) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4228259887) (lf 1080962874132430900) (lf 4228259887) (lf 4228259887)) (node (lf 119311441748119) (lf 137999849865254) (lf 119311441748119) (lf 119311441748119)) (node (lf 3178809) (lf 1044957173836922968) (lf 3178809) (lf 3178809))) (node (node (lf 32437539397651) (lf 9150359765465805717532) (lf 32437539397651) (lf 32437539397651)) (node (lf 3691307031) (lf 963882483328925772) (lf 3691307031) (lf 3691307031)) (node (lf 1843297) (lf 7453232278088559411208) (lf 1843297) (lf 1843297)) (lf 3408241)) (node (node (lf 123705863954589) (lf 864791195287994408) (lf 123705863954589) (lf 123705863954589)) (node (lf 14161633475) (lf 131948912361562) (lf 14161633475) (lf 14161633475)) (node (lf 2023669) (lf 6272613642368306118676) (lf 2023669) (lf 2023669)) (lf 16107233392))) (node (node (node (lf 756683911430455428) (lf 102266124582956) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 792726454291169416) (lf 819754095073476660) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14966972615) (lf 1130525562193559572) (lf 14966972615) (lf 14966972615)) (node (lf 3211535) (lf 7453376408669798318116) (lf 3211535) (lf 3211535))) (node (node (lf 1319057) (lf 14227816532) (lf 1319057) (lf 1319057)) (node (lf 11216124826914795094032) (lf 918834385582129206) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 66526426882133) (lf 1130525563669954602) (lf 66526426882133) (lf 66526426882133)) (lf 3227975)) (node (node (lf 837755303000948874) (lf 8264961085922410414108) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1531963) (lf 136352327729242) (lf 1531963) (lf 1531963)) (node (lf 7181475939) (lf 8191327221019652587528) (lf 7181475939) (lf 7181475939)) (lf 3506553)) (node (node (lf 3422904355) (lf 92365822656552) (lf 3422904355) (lf 3422904355)) (node (lf 116561454579844) (lf 136347495776356) (lf 116561454579844) (lf 116561454579844)) (node (lf 2007157) (lf 1044953870738587668) (lf 2007157) (lf 2007157)) (lf 94567328858156)))) (node (node (node (node (lf 1335429) (lf 117657073041494) (lf 1335429) (lf 1335429)) (node (lf 99517413531813) (lf 8264979109117012951084) (lf 99517413531813) (lf 99517413531813)) (node (lf 1477229060987322376) (lf 137997836599304) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 16712130743) (lf 972859988790198294) (lf 16712130743) (lf 16712130743))) (node (node (lf 112711552966797) (lf 12080414772) (lf 112711552966797) (lf 112711552966797)) (node (lf 1417261) (lf 7896125296833490157620) (lf 1417261) (lf 1417261)) (node (lf 14430150867) (lf 1130511268944838682) (lf 14430150867) (lf 14430150867)) (node (lf 3244321) (lf 1044953871946547238) (lf 3244321) (lf 3244321))) (node (node (lf 99516339626131) (lf 15033204832) (lf 99516339626131) (lf 99516339626131)) (node (lf 3691421747) (lf 1008906378800791606) (lf 3691421747) (lf 3691421747)) (node (lf 1558297154224275530) (lf 1130522266879852612) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3408215)) (node (node (lf 990878240020267148) (lf 105563586117660) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4094124061) (lf 8855401042256591503444) (lf 4094124061) (lf 4094124061)) (node (lf 16175177933) (lf 6272586616372495335436) (lf 16175177933) (lf 16175177933)) (lf 11543830572))) (node (node (node (lf 4630585349) (lf 98966515908636) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 963864884297777196) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1679437) (lf 1130496974353940492) (lf 1679437) (lf 1679437)) (node (lf 1941725) (lf 8191102050933888303130) (lf 1941725) (lf 1941725))) (node (node (lf 1302673) (lf 136351656640566) (lf 1302673) (lf 1302673)) (node (lf 97318390243469) (lf 9150548929844295155764) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002018649834406036) (lf 138004279853088) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3309867) (lf 972888576092618814) (lf 3309867) (lf 3309867))) (node (node (lf 10256777044238822162438) (lf 756690506419077148) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4094074917) (lf 954865382295502906) (lf 4094074917) (lf 4094074917)) (node (lf 6510338127) (lf 7305586267904576503816) (lf 6510338127) (lf 6510338127)) (lf 3391845)) (node (node (lf 10671579287) (lf 85769021341724) (lf 10671579287) (lf 10671579287)) (node (lf 5033730115) (lf 117654590095446) (lf 5033730115) (lf 5033730115)) (node (lf 24696987696) (lf 7453376395475658784780) (lf 24696987696) (lf 24696987696)) (lf 14362435670))) (node (node (node (lf 73735) (lf 12886278184) (lf 73735) (lf 73735)) (node (lf 2751766537) (lf 1116987273641754668) (lf 2751766537) (lf 2751766537)) (node (lf 1695823) (lf 1130494775867523092) (lf 1695823) (lf 1695823)) (node (lf 3383707) (lf 909815090625626144) (lf 3383707) (lf 3383707))) (node (node (lf 3288473613) (lf 16107700336) (lf 3288473613) (lf 3288473613)) (node (lf 385067) (lf 1116991671688314932) (lf 385067) (lf 385067)) (node (lf 119311441649815) (lf 1130514568285077542) (lf 119311441649815) (lf 119311441649815)) (lf 3473723)) (node (node (lf 50031738740763) (lf 810733700873879580) (lf 50031738740763) (lf 50031738740763)) (node (lf 100617260679318) (lf 1117004870659801164) (lf 100617260679318) (lf 100617260679318)) (node (lf 193520556818464) (lf 1044928581165465608) (lf 193520556818464) (lf 193520556818464)) (lf 3506545)) (node (node (lf 123708011454621) (lf 105564391292968) (lf 123708011454621) (lf 123708011454621)) (node (lf 6778560579) (lf 1117024657037197402) (lf 6778560579) (lf 6778560579)) (node (lf 2007219) (lf 7231862348601457147924) (lf 2007219) (lf 2007219)) (lf 963856091493089308))) (node (node (node (lf 92368641532038) (lf 117659287601196) (lf 92368641532038) (lf 92368641532038)) (node (lf 1044931881915941000) (lf 7822257255745224917044) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 16175079629) (lf 1130494776001740822) (lf 16175079629) (lf 16175079629)) (node (lf 3178773) (lf 1044928583178731558) (lf 3178773) (lf 3178773))) (node (node (lf 1812111379) (lf 14227947604) (lf 1812111379) (lf 1812111379)) (node (lf 106114751783081) (lf 7896161326730020814902) (lf 106114751783081) (lf 106114751783081)) (node (lf 6510288981) (lf 1130512369932877872) (lf 6510288981) (lf 6510288981)) (lf 3408201)) (node (node (lf 18143888236557) (lf 8855256896282189807644) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638576115755) (lf 12885770340) (lf 34638576115755) (lf 34638576115755)) (node (lf 1603345245797105732) (lf 5682263784414951669772) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3391869)) (node (node (lf 12013838499) (lf 7896017206044386557996) (lf 12013838499) (lf 12013838499)) (node (lf 6912860231) (lf 137999447662624) (lf 6912860231) (lf 6912860231)) (node (lf 958517) (lf 7453178242589612261398) (lf 958517) (lf 958517)) (lf 954862086109429812))))) (node (node (node (node (node (lf 548869) (lf 100064887128118) (lf 548869) (lf 548869)) (node (lf 12013887651) (lf 810742498040643628) (lf 12013887651) (lf 12013887651)) (node (lf 118211393151171) (lf 138003608412254) (lf 118211393151171) (lf 118211393151171)) (node (lf 991351) (lf 738672806421889046) (lf 991351) (lf 991351))) (node (node (lf 614411) (lf 11543593004) (lf 614411) (lf 614411)) (node (lf 90067113590792198824411146) (lf 837768493851426868) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 123159128408208) (lf 1130512368188047382) (lf 123159128408208) (lf 123159128408208)) (node (lf 3227927) (lf 909818389160509478) (lf 3227927) (lf 3227927))) (node (node (lf 12013707411) (lf 14362116182) (lf 12013707411) (lf 12013707411)) (node (lf 106114751766673) (lf 8855392018564662329398) (lf 106114751766673) (lf 106114751766673)) (node (lf 136903762043093) (lf 138001863180350) (lf 136903762043093) (lf 136903762043093)) (lf 3293515)) (node (node (lf 10478020865789331144716) (lf 837755298638151708) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 11584834534455804051482) (lf 131954281152618) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 13208400238163494748198) (lf 6493920523659648335884) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3539325))) (node (node (node (lf 1204363) (lf 9328967770) (lf 1204363) (lf 1204363)) (node (lf 810742502202319010) (lf 918839888643194924) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 58829979639883) (lf 1130522262853320712) (lf 58829979639883) (lf 58829979639883)) (node (lf 1693419988264583256) (lf 1044943975268007958) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 7527046286980775231620) (lf 102266795671606) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 33538124898317) (lf 8855355988668131672116) (lf 33538124898317) (lf 33538124898317)) (node (lf 46734814781461) (lf 138004279803930) (lf 46734814781461) (lf 46734814781461)) (node (lf 3309861) (lf 7453376411968333201450) (lf 3309861) (lf 3309861))) (node (node (lf 117110136348821) (lf 835684) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282405043) (lf 100062672486454) (lf 12282405043) (lf 12282405043)) (node (lf 15101305045) (lf 138004280164422) (lf 15101305045) (lf 15101305045)) (lf 3473755)) (node (node (lf 4228128799) (lf 8855392004271011168284) (lf 4228128799) (lf 4228128799)) (node (lf 4228341815) (lf 1080980466318475348) (lf 4228341815) (lf 4228341815)) (node (lf 925803) (lf 720652910354235404) (lf 925803) (lf 925803)) (lf 12214919222))) (node (node (node (lf 4630683653) (lf 10469720092) (lf 4630683653) (lf 4630683653)) (node (lf 819750800968704134) (lf 94564845830188) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 13758980293) (lf 1130512367516958732) (lf 13758980293) (lf 13758980293)) (node (lf 778303) (lf 909811792090742810) (lf 778303) (lf 778303))) (node (node (lf 1695883) (lf 12483084346) (lf 1695883) (lf 1695883)) (node (lf 1062946280693907620) (lf 1080962874132348980) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 52232775720983) (lf 137999715647524) (lf 52232775720983) (lf 52232775720983)) (node (lf 3211569) (lf 1044943978355015748) (lf 3211569) (lf 3211569))) (node (node (lf 819742003734659206) (lf 7822194192156302082076) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 134152566751396) (lf 102261427306554) (lf 134152566751396) (lf 134152566751396)) (node (lf 123710025162959) (lf 7453205256490795139080) (lf 123710025162959) (lf 123710025162959)) (lf 3359079)) (node (node (lf 53328528793629) (lf 774711501998358568) (lf 53328528793629) (lf 53328528793629)) (node (lf 13356277955) (lf 123152416637018) (lf 13356277955) (lf 13356277955)) (node (lf 132506990739632) (lf 7453160227091591118868) (lf 132506990739632) (lf 132506990739632)) (lf 819207))) (node (node (node (lf 1237127) (lf 11275108392) (lf 1237127) (lf 1237127)) (node (lf 97318121824393) (lf 9150666019036560490540) (lf 97318121824393) (lf 97318121824393)) (node (lf 647239) (lf 1103489670777962516) (lf 647239) (lf 647239)) (node (lf 3293449) (lf 747687702258040868) (lf 3293449) (lf 3293449))) (node (node (lf 10805715085) (lf 123158993305676) (lf 10805715085) (lf 10805715085)) (node (lf 11879702695) (lf 918839889314283574) (lf 11879702695) (lf 11879702695)) (node (lf 9076798002144061571222) (lf 138000118300714) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3244351)) (node (node (lf 85232590957989897410068490) (lf 8855247889082935050268) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1107986125593821334) (lf 117660629942358) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101321377) (lf 127552476135432) (lf 15101321377) (lf 15101321377)) (lf 3539315)) (node (node (lf 1008911880453079184) (lf 918826689671823400) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 6778691653) (lf 123152416686176) (lf 6778691653) (lf 6778691653)) (node (lf 2056419) (lf 909808493555859476) (lf 2056419) (lf 2056419)) (lf 810740295393411083)))) (node (node (node (node (lf 286739) (lf 102261695397895) (lf 286739) (lf 286739)) (node (lf 55528894308389) (lf 819749696221659180) (lf 55528894308389) (lf 55528894308389)) (node (lf 117661570228358) (lf 1130485978969063432) (lf 117661570228358) (lf 117661570228358)) (node (lf 974951) (lf 7453232285785140805654) (lf 974951) (lf 974951))) (node (node (lf 1663115) (lf 102266661453876) (lf 1663115) (lf 1663115)) (node (lf 102816082665643) (lf 963875885453852724) (lf 102816082665643) (lf 102816082665643)) (node (lf 131956429389968) (lf 1130491477735243802) (lf 131956429389968) (lf 131956429389968)) (node (lf 3195163) (lf 7305793449980110340134) (lf 3195163) (lf 3195163))) (node (node (lf 14161207443) (lf 136353804124246) (lf 14161207443) (lf 14161207443)) (node (lf 132504104607913) (lf 9150548930943806783542) (lf 132504104607913) (lf 132504104607913)) (node (lf 123159866687700) (lf 138002265882686) (lf 123159866687700) (lf 123159866687700)) (lf 3375445)) (node (node (lf 88521223348365) (lf 8855274910680699322396) (lf 88521223348365) (lf 88521223348365)) (node (lf 137451504287914) (lf 963882477154910284) (lf 137451504287914) (lf 137451504287914)) (node (lf 16644907176) (lf 7453151215494289850380) (lf 16644907176) (lf 16644907176)) (lf 3506559))) (node (node (node (lf 1597587) (lf 123154631311456) (lf 1597587) (lf 1597587)) (node (lf 810742502202318980) (lf 7822338316140471222316) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 99740291233317385855918090) (lf 1103463281961631756) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1121531563521933528) (lf 6272613645666841002010) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 385035) (lf 117659958689846) (lf 385035) (lf 385035)) (node (lf 11068316684945203691532) (lf 954862083760619572) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 12544308434414017740820) (lf 1130500274231050272) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3260711) (lf 1044953872214982698) (lf 3260711) (lf 3260711))) (node (node (lf 954862087519248530) (lf 868454) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12550856883) (lf 1080963973644107830) (lf 12550856883) (lf 12550856883)) (node (lf 14832803997) (lf 138004280361054) (lf 14832803997) (lf 14832803997)) (lf 3375457)) (node (node (lf 6375596059) (lf 85769021243420) (lf 6375596059) (lf 6375596059)) (node (lf 12953452704) (lf 9150666041026793046100) (lf 12953452704) (lf 12953452704)) (node (lf 7584145455) (lf 1044925282898968588) (lf 7584145455) (lf 7584145455)) (lf 1572871))) (node (node (node (lf 13221568645) (lf 10469851164) (lf 13221568645) (lf 13221568645)) (node (lf 2751782949) (lf 1008900881242652716) (lf 2751782949) (lf 2751782949)) (node (lf 121509793849485) (lf 127552745021452) (lf 121509793849485) (lf 121509793849485)) (node (lf 3195139) (lf 8191264180520473935898) (lf 3195139) (lf 3195139))) (node (node (lf 1433759) (lf 14228652116) (lf 1433759) (lf 1433759)) (node (lf 1433647) (lf 9150593965840568942644) (lf 1433647) (lf 1433647)) (node (lf 103367511432038939215151174) (lf 138004279885860) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3424565) (lf 8191327255104513048646) (lf 3424565) (lf 3424565))) (node (node (lf 7896026205551422750854) (lf 774704904660156444) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1499191) (lf 1080966172667330618) (lf 1499191) (lf 1499191)) (node (lf 123160269275294) (lf 8191093033839028895752) (lf 123160269275294) (lf 123160269275294)) (lf 3457387)) (node (node (lf 10625756950164884652048) (lf 810740297943646248) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13624729795) (lf 131948912345178) (lf 13624729795) (lf 13624729795)) (node (lf 811059) (lf 693635710636474388) (lf 811059) (lf 811059)) (lf 1138790))) (node (node (node (lf 2751537157) (lf 136350717116456) (lf 2751537157) (lf 2751537157)) (node (lf 128104984289445) (lf 819754094268170292) (lf 128104984289445) (lf 128104984289445)) (node (lf 1827023) (lf 1130514567077117972) (lf 1827023) (lf 1827023)) (node (lf 3260685) (lf 7453250307880231714852) (lf 3260685) (lf 3260685))) (node (node (lf 11879456905) (lf 131955086458956) (lf 11879456905) (lf 11879456905)) (node (lf 11215841098488869093392) (lf 105565330915382) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1777753) (lf 1103492970789290026) (lf 1777753) (lf 1777753)) (lf 3547567)) (node (node (lf 6862900449933387776138) (lf 7822239228152575868956) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8120606761) (lf 12885737562) (lf 8120606761) (lf 8120606761)) (node (lf 15101272225) (lf 1044943974328483848) (lf 15101272225) (lf 15101272225)) (lf 3424633)) (node (node (lf 2886000675) (lf 963862686079828008) (lf 2886000675) (lf 2886000675)) (node (lf 116561924366530) (lf 131948912361572) (lf 116561924366530) (lf 116561924366530)) (node (lf 1859763) (lf 8191246162823429537812) (lf 1859763) (lf 1859763)) (lf 92368305700904)))) (node (node (node (node (lf 1106053) (lf 12885770247) (lf 1106053) (lf 1106053)) (node (lf 95119098552483) (lf 819749697295401004) (lf 95119098552483) (lf 95119098552483)) (node (lf 5973270537) (lf 1130494775062216712) (lf 5973270537) (lf 5973270537)) (node (lf 7986798647) (lf 7453250300183650320406) (lf 7986798647) (lf 7986798647))) (node (node (lf 81000833945388945089052676) (lf 117659824472116) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 837765199746654346) (lf 105565196697652) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 5704933443) (lf 1130496975293464602) (lf 5704933443) (lf 5704933443)) (node (lf 3522845) (lf 8191264187117543702566) (lf 3522845) (lf 3522845))) (node (node (lf 10182836931262867980292) (lf 868442) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 8855301943827497320592) (lf 100062672404534) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 52232909905995) (lf 16846225470) (lf 52232909905995) (lf 52232909905995)) (lf 3490133)) (node (node (lf 720662262378037388) (lf 105563585986588) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1126002723126591642) (lf 963886874530332756) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7181262891) (lf 5682272791614206427148) (lf 7181262891) (lf 7181262891)) (lf 11275395112))) (node (node (node (lf 872488965) (lf 136348770959466) (lf 872488965) (lf 872488965)) (node (lf 88858040197222780681601030) (lf 954857685848326188) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 113263389532298) (lf 1130491476795719692) (lf 113263389532298) (lf 113263389532298)) (node (lf 25502318652) (lf 7453223280784909303834) (lf 25502318652) (lf 25502318652))) (node (node (lf 81605370723245044590002182) (lf 12214648886) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 130304007577771) (lf 8265105214304626065460) (lf 130304007577771) (lf 130304007577771)) (node (lf 119311307415701) (lf 1130514567882424352) (lf 119311307415701) (lf 119311307415701)) (node (lf 3195179) (lf 127556502716478) (lf 3195179) (lf 3195179))) (node (node (lf 1237015) (lf 16643981418) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 105565599383610) (lf 1482805) (lf 1482805)) (node (lf 53332690034767) (lf 6051198663690790535176) (lf 53332690034767) (lf 53332690034767)) (lf 3490145)) (node (node (lf 10805829787) (lf 85768752889884) (lf 10805829787) (lf 10805829787)) (node (lf 12953452704) (lf 1080981565830021206) (lf 12953452704) (lf 12953452704)) (node (lf 876623) (lf 909804095509348364) (lf 876623) (lf 876623)) (lf 14228185172))) (node (node (node (lf 11074183301) (lf 98967321215016) (lf 11074183301) (lf 11074183301)) (node (lf 2751782921) (lf 94564845912108) (lf 2751782921) (lf 2751782921)) (node (lf 14832738445) (lf 1130491477332590612) (lf 14832738445) (lf 14832738445)) (node (lf 3318163) (lf 7453223284083444187168) (lf 3318163) (lf 3318163))) (node (node (lf 1187857) (lf 1572964) (lf 1187857) (lf 1187857)) (node (lf 401455) (lf 1116991671688265780) (lf 401455) (lf 401455)) (node (lf 122610110881991) (lf 1130511269750145062) (lf 122610110881991) (lf 122610110881991)) (lf 3227961)) (node (node (lf 50029725442067) (lf 6715425576528734748700) (lf 50029725442067) (lf 50029725442067)) (node (lf 7986405415) (lf 112163071672396) (lf 7986405415) (lf 7986405415)) (node (lf 53332690018337) (lf 8191102041038283653128) (lf 53332690018337) (lf 53332690018337)) (lf 3441009)) (node (node (lf 123708011454623) (lf 7527091329569755938856) (lf 123708011454623) (lf 123708011454623)) (node (lf 15235375299) (lf 136347495743578) (lf 15235375299) (lf 15235375299)) (node (lf 2056437) (lf 720657308400746516) (lf 2056437) (lf 2056437)) (lf 16644104312))) (node (node (node (lf 79174032212100) (lf 12886310956) (lf 79174032212100) (lf 79174032212100)) (node (lf 1044931881915957412) (lf 819754095341912116) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 15101190349) (lf 1130488178931875862) (lf 15101190349) (lf 15101190349)) (node (lf 3244303) (lf 8191246171619522560036) (lf 3244303) (lf 3244303))) (node (node (lf 1450129) (lf 123159530176596) (lf 1450129) (lf 1450129)) (node (lf 97318524526761) (lf 918834386253217846) (lf 97318524526761) (lf 97318524526761)) (node (lf 6510288983) (lf 138004279935018) (lf 6510288983) (lf 6510288983)) (lf 3260743)) (node (node (lf 837756402512576650) (lf 819740900799725596) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 34638710399019) (lf 123158188032096) (lf 34638710399019) (lf 34638710399019)) (node (lf 7181492323) (lf 1044953869933281288) (lf 7181492323) (lf 7181492323)) (lf 3187075)) (node (node (lf 6644129827) (lf 92366091108392) (lf 6644129827) (lf 6644129827)) (node (lf 116561924366468) (lf 1117024657037197412) (lf 116561924366468) (lf 116561924366468)) (node (lf 991349) (lf 5903651740395191353366) (lf 991349) (lf 991349)) (lf 94567328989228)))) (node (node (node (node (lf 1597573) (lf 1008923973604081750) (lf 1597573) (lf 1597573)) (node (lf 95119098552453) (lf 837764095402262572) (lf 95119098552453) (lf 95119098552453)) (node (lf 180325813092360) (lf 1130511267736879112) (lf 180325813092360) (lf 180325813092360)) (node (lf 16577650871) (lf 999881586957074454) (lf 16577650871) (lf 16577650871))) (node (node (lf 6346382602072256233604) (lf 12080431156) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941055131685) (lf 918833286070501428) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916739) (lf 1130512368456482842) (lf 14295916739) (lf 14295916739)) (node (lf 3277089) (lf 1044957170481479718) (lf 3277089) (lf 3277089))) (node (node (lf 117108525670547) (lf 15033221216) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959857203) (lf 1008906379203444790) (lf 3959857203) (lf 3959857203)) (node (lf 1558297154224275482) (lf 1130525565414785092) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3490135)) (node (node (lf 990879889489035404) (lf 918820093004709916) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4094074925) (lf 116555346821204) (lf 4094074925) (lf 4094074925)) (node (lf 16175177901) (lf 693631312589963276) (lf 16175177901) (lf 16175177901)) (lf 11543085067))) (node (node (node (lf 1409392645) (lf 100066027552796) (lf 1409392645) (lf 1409392645)) (node (lf 100617059377319) (lf 963864885371519020) (lf 100617059377319) (lf 100617059377319)) (node (lf 42336231399437) (lf 792710508083281932) (lf 42336231399437) (lf 42336231399437)) (node (lf 137455329968348) (lf 1044926383350136858) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 1433745) (lf 12886425658) (lf 1433745) (lf 1433745)) (node (lf 130304007577765) (lf 1008905279020679220) (lf 130304007577765) (lf 130304007577765)) (node (lf 9002984002601856041108) (lf 1130494776941264932) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3375405) (lf 999910174259494974) (lf 3375405) (lf 3375405))) (node (node (lf 10256777044239291965446) (lf 8855193845887406506012) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4094074901) (lf 954865382698156090) (lf 4094074901) (lf 4094074901)) (node (lf 6376087639) (lf 7453160220494521352200) (lf 6376087639) (lf 6376087639)) (lf 3424613)) (node (node (lf 14966579355) (lf 1116978477548781596) (lf 14966579355) (lf 14966579355)) (node (lf 5033746499) (lf 117654858530902) (lf 5033746499) (lf 5033746499)) (node (lf 16175177961) (lf 8191264172823892541452) (lf 16175177961) (lf 16175177961)) (lf 1106010))) (node (node (node (lf 188423) (lf 112161460944936) (lf 188423) (lf 188423)) (node (lf 3288670217) (lf 1080958476085936172) (lf 3288670217) (lf 3288670217)) (node (lf 5302214727) (lf 1130496974890811412) (lf 5302214727) (lf 5302214727)) (node (lf 3178761) (lf 7453376406470775062560) (lf 3178761) (lf 3178761))) (node (node (lf 2214731785) (lf 16644571256) (lf 2214731785) (lf 2214731785)) (node (lf 4228243495) (lf 9150666023434607001652) (lf 4228243495) (lf 4228243495)) (node (lf 122609976631495) (lf 1130522264866586662) (lf 122609976631495) (lf 122609976631495)) (lf 3506491)) (node (node (lf 50031738707987) (lf 8264952078723155656732) (lf 50031738707987) (lf 50031738707987)) (node (lf 135252212596902) (lf 116561118265428) (lf 135252212596902) (lf 135252212596902)) (node (lf 1585320401457315872) (lf 7305703361494888349704) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3359091)) (node (node (lf 123708011454609) (lf 1008911880922333224) (lf 123708011454609) (lf 123708011454609)) (node (lf 46734412128323) (lf 123152148234336) (lf 46734412128323) (lf 46734412128323)) (node (lf 2056439) (lf 7453223277486374420500) (lf 2056439) (lf 2056439)) (lf 85771235835932))) (node (node (node (lf 92368641532036) (lf 11543461932) (lf 92368641532036) (lf 92368641532036)) (node (lf 1400875) (lf 837768492777685044) (lf 1400875) (lf 1400875)) (node (lf 15101173905) (lf 1130496975025029142) (lf 15101173905) (lf 15101173905)) (node (lf 3195157) (lf 7453277330577507614758) (lf 3195157) (lf 3195157))) (node (node (lf 1812127763) (lf 131955623329876) (lf 1812127763) (lf 1812127763)) (node (lf 132503030849705) (lf 954863182601158710) (lf 132503030849705) (lf 132503030849705)) (node (lf 66526963769429) (lf 1130514568956166192) (lf 66526963769429) (lf 66526963769429)) (lf 3424585)) (node (node (lf 15944730714125) (lf 864793393505976348) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638576115739) (lf 131954281152612) (lf 34638576115739) (lf 34638576115739)) (node (lf 1603345245797105700) (lf 5903624713299868942348) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3416479)) (node (node (lf 15235063971) (lf 810742496966901804) (lf 15235063971) (lf 15235063971)) (node (lf 6912925767) (lf 137999716098084) (lf 6912925767) (lf 6912925767)) (node (lf 2040053) (lf 8191048005539336503318) (lf 2040053) (lf 2040053)) (lf 1116991672695062580))))))
set_option maxRecDepth 524288 in
private def p31470 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39480e4f6f817a030c7b75071a0e241cc618817b186941ce0c1817d18a941c662b8c8f02fe30da837c0610cf21abc05b85b904793e9605b8fa50d6d41763bb86b4a07b417481e8c3c80f7013403d506d8ac613a2835ccf108e233aa834c437208e10f4833c037012d41960f785850479418e3b486aca0c304e463f505f81c20374604505d85520a84660505b8d3a41663b486629f67018412a8fb2a0af165c66e505588c6119c829ccdd08e23362828c05f016e3f440a0504f898a13342a98ce0a09b169c17a504b8f161b6a693c5851a4d41261aa8b2aa08f023c2388437089a311a822c0e301c2304a821cb83170b16b45c250418d6e3f84178503f898e2ed281ec29f187140ee66e85851a413f8e7f18098a0731de43354f759eea0bc281bcc93194616142388c9e9dd7174c31b8eeb0ebd40d66238ff3189940ce2bf8f898ba63e2439d50319e3215fa3c0c7810c6d40be075902d80a6027a80fc0670092407a815c7790d6d3f3e7e786aca05307741db502780c240227f9c4751fe540961f28f1aa047068c0be80b7012e408633987770cd1407e0728076a03b0224024809ea03718cc2d38b4ca033019c80bc077202b18ec024804b0339297e2d38a5e9f0b11ac7c2501388c6119c69050118cee02da807c7690de94036030806319b1402e0f4829aa01307bc11c50038092400a803ccfd200b16141df8404a007019c03b4f8581123e12800c23701fe1b3636686ae9fff035c7fec0651f0d3fee1df8ff9899a10127fbc02d05353fd67da8cae9fe713842a94ff188c6119c7f7ccff08e233f27f6c597077e1464218422f811608ba7f5c04b1e253f9e2388d249f9b017c7e6465381da3f9a326c05f01c2097c05b86730cee1934329865f0d0e3fa60398003027113ae02684ea85e70bcc05b4fe7809a01e27f2c09505de3f8e3358fe18ef21b1a03ac04b00e93f7e02580ed00fd3f760478fdb88d603527eccfd1016d3f367e680b69faf1da43434b85970e16cc5c24fd581c63dda7e9c06900f13f463438fcf8ed219da7e6c6790d9b3c8409c42f38cf60bcc32bc6570d993f2e12f8c109f93165c6444fc78106021464b4fc58112063c7b746d580be0d041b881390daa3f0e3bb868498b302240bc817b013e014462c4fc180e63dce05b8f730cbd3efe2db80b69f7b1d4c3494fbb8c66080414d4f2b9e560bba7dcc30300f13e367c686a89f6f06ac09c4fb583163e6a7d9c03900e53ec613180789f5f1ddc3544fad80ca01d27d5c2cd1f5307ec14d4fa781ce0eda7d2c7790ce93e8e0718fa09eff3dfc33d4fa183963e7e05b8f9d9ee61a627cdc6331f33022c0b94f978206051a7cac2371f271a243a986ae9f2304e40398f8f8d0a3e363bb865e9f171de433f4f898f161d7a7c3c04900ed3e1622684369e2b023c78a4f8380be04e27c0c68b03de3dfe11b8f7d8cae1ac23a5c77f0e953de635880b70cae19ea117c6331ef1089e113801d045d3dee0f782369ef3042c0bb4f7785de3dd605b86c51ee71ddc3394f7184de0eda7b7c051013d3db60fc82409ed7177c2eb862a8eb312dc098465b8cb61d627b4c04f1df93d9e07280789ecb13ec43e4f6381da01d27b0c6331ebf022c0bb4f5d8bd2177c205840d08ea139a79ac5031e6918b630085070c59081610182050be53d6e300863e9eb318243134f5782b206127aac6070c913d4e31385f70cb21db27a7c6031e9d197632e877b8ef618da7a8c77d0ab1133e30a83ff099d3d3e19383489e9b18747a44f4b8ab61df639886598cb21df431b41fd83fa00ca367c5590e221dfc39841ff8c6e07fc3674f498bfe18b23b0c7610ba51c4e3b887129e8f0d2402b82289e8b1ca439c86de9e871c3c390c78b0e411dae390878b0ed53d06267870f0e371e2c38d4f3f8c660e441c9833305293cf63b886ce9e770ed479cc3110602035279bc2e905293cd6313848f8ab21dbc3b88732890b1214060848e9e6717ec27984930955137e27084df022101ee032827100f53cc61a28107025510d61e7843488e3023c23883cf08753cbe30183469e5b04ac016822a9e571aa4794c7770d890e5631983949e4f11d40e084e10a951b8e3bb86e29e4b030406881e29e4701ac20546f78dee3c863a986889e3f0ca41a34f1d818e03340194f1b8bf2160c78cc6370e7e07fe3b8878083fb07f40ff85f29e2f01ac23884089e2b11cc21d4a5b8b3a168452d4df381ea01da6f7c0ed037207826e4cdf31b9213246f7455d8a721572789c0ed1e23019403b4f0f820604b2786c5a10c7d18c62ff86309e1711bc2464f0980ca03bc136807889d701941388078886b023c238843489cb13ac2f184e49e0f15b431f4f0588de123405e854e9e07309428c8c289e033bfc2724ef3811e0f247794eff88da153603583c7081515262a680d10a913bf603280f100f13bee0dd85671df311bc2a74ef780ca11b42054ef580ca03c403b4ef3888e11ac21a4ef188da10222edc5e90bb63bbe298863e9ddb18dc3908eeb8f161dea774c20105253b9e3b6873d8efe1cf2772c2ad1dc718dc360875b0f053b862f485db1dbf16842a0c5290c7d14962a084630a491e263c587889dbb127c25080328b5716a42d580b69db7080417482489db314d424c851c9daf13dc76b4b6589f6140c5b24b6996d213dc5bd46278bee189a76bc3ff0835) (ReplayFast.packedGroup 6 0x30ea866c0fd01f6324c1178c7ca19733941c08cf8a193023485250c78c6602341598298a0b7416c0e550c587020582861c0bd0625430607f8138a17f126429a851ea17b01a47b650bb810a0a1a7ddcfbb016d05ce045863b0c660b9c18980bd01d205cc7b08105033d42e631c8633059a0b2c85ac2e50535429631990a4a147017406f81a5039604e4842cfd70d393f2e3a986ba8fa308fc1179085102108fe11f90a319323f2c3e88c55047e092c83b50a38fa2315411f824b2146019402580ef00f1428e60888110bd6177c1b088110bd6177c85a8067047e092c85c825d2146324285cc811216f17ac2ef835ea16b0b9c1af50b3851242c604a90af8d7a42b63968670a1573244854c0e9057a0c4a853c08901d20af481650a584020ba414d509f9142213e47e8115109d1f46089909f047e092c2eb85df11420dbc1a087d1126e3244315807b1822095c12f8c9319320b9c851c1f90485428620a8c9ca13f175c2f58348a13b07141d9509b8d7a005484bc72d0ca942561179094a11b0b9c120508b803601240cf81749f3f3e7c0e74fbb8ea619e2408c8111f760e9c45c48119f7618cc408908b212e31dc8468103028e070484cc6471949425e117908b1f7642340828f61212b06fc847c6471915423631985d70bd642341a48a86a11b18cc5728369047d422e3198ae506a63eea7b6c2e71ed93eee45c88db0bae17ac3198c9b0766022c0db8fbb02ee04141a44fbb847e0da445047238efe1c8a3b7c7710edd3ca633d80b69713326c1178c828f1f1c7c39c878e8e231dfc388423f90d604f6319813d0f222e2411f822f1e5233e4641805f211632c40d2908d019e03440df8d15211e339c14d8fbb0062335421d82d31a1e021c2308fd4a11f11a4847508d845e3ca4641908b1962069402f8cf9171218ec319817702e600b40178105033e4234673908f08ba118c849c43b1a1d423e16880851fa942361178c83034a017c31983890536027406982cf086e343c04384631fa9422e5c48f29211608bc641805f19f218cc0db817702e63ed4016802f020a05e46218c650102037401f80950cd61de433a908d0536034c167843b1a1e118c05b8efb03663452846c639059228b2845ccf90c660ed40db817702e63ed4016810502f2310c632808101ba00fc04a866b0ef21b1c17782cf05a2422614d8ce69e5308bc79490858bd6177c1b0423f993608fc3c88f29876229da578c6b51e520bba53bc63315e108fe53b85eb0bbe08fc1af4a778f2204f48428a77192542165c48fbb210a0ec451650858c72423c1634af195e22cda53bc79104620ec453b4b898c72023404482c90fed29de3198b37193617ac2ef835f15e11e4609e879106060c14821479194ee326c3c885eb0bbe0e9c8458a1695e30e9c5784a77845e29dc181888694ef17ac2ef83610f222bc41d38c8306aa3354511c2691a2d1e463198a2306062cda09ec13d064718cc464418b8c2214ec324413d97120c8c64d822f1906017c14e838919ce0a0453b8cd51ef61ac4396868b0bd6177c1b38b17027a3d840d081bf1a2a14fc09f413d86462e2464d822f1906017c14e838919ce0a0453b8cd51ef61ac4396868b03161b84377879101f204e409e81b30c22192253bc22f0bd6177c1b08a7707622bc253bc5d70bd60984663834714ee08445934b89864642141178c83211a42245c4508d845e0d54641508388c6343a1c4c08b0c660e225c4c22f1906017c045829d0bae177c3198cd5211a331c13181f904ca098460e82990c5633e48408ce701c20a840398c430cc241fc3bc8c650cfe03ec841836b17114236045829d0bae17ac319820b068e42347b080cf052e339c1528c4320fe3194848c341114142362f585d704160d1c0828c6506822a62844c08b053a18cc1aa83b3076233540db82fd04c23ed414b8cc718860a94673508599360c8e1d383228e0f0b941d8438985320a5c01680cf1ec10c8e84285eb0bbe0c8c117838886470a743198c970e0e02340f4829883170e6c0c5908507160c8c190831f0e0e08bc04585d70bd6177c319836115e229dc1d98349036e04140bb4707853a18cc64b808d05320a5c00e803103f6080405f80d3059e0b9421d8c911926326465182a900c208dc0438463186a1ac4051872d087a1c1c21683bd08aa3272842d085074e42242f585df211a0ec4578835f211f0994653508d84de329a844c29d0bae17ac2ef8c91053e0a9464c8c35068e4224845c35f04d2329a844caf114ee0ecc1a086db18a942161d3822f0bd6177c1c4c36111710c960db8fb483170e6c1c38389064a0c8418f8281210a062a843c04901ca3c420c5c29d193630748438c43045e320c072901d031632c40d2907f18ca017c09c86850d121ddc3a9867d0d5e420c7bd804519aa098c6635087854a0a84663826d19f1421664d9087196206dc7da8c4301b24212843c0df210908be0de822ea10b420402e829d00e6197c33087770ef21aa433f8f7b19aa420c62182a50542331c1308cf8a107022c319907f18ca045c0bc817302ea02f400d809ea0ff022c319907ea103022c31980370072310c632907f820a06340ba4fc586420e9c1c346db81ce3f1232ec65d0db541f664b8597194541ee0268efca0f3094c66e4f039e06304283bc04b1df9414e232846120a541d612d8cbea0e7)) (q (ReplayFast.packedGroup 6 0x20c0e281370386037c0d080d1017a0174840813b0d0a1ddc3348699219a07342aa8487087a11548338c42a19b02f4061817b02fa3194621805121571154050508181a2032426285490ac6344c2648d09078e1022837c6910d1e1da43bc86870d3604ec7fcc1cd098a15542a44fd986a63352192c03720dd08ce06f80af034202f40679053046632641928c91218e325c16c8f9104960c642e28ca6864b037c0d08251064908ce0d090530466037c02e808321821a1434487770ea6197c33c8fd918823fe401b825100e5414e06f825505a63e427ecc05d0342430434487530d0a1ddc334823301be3f6419280df017a033c1258313053a42041709052a103020c06780c30c6607a4002829b187a41be0be8094a0a7020c0d0906e9fb301740d090c10d121d4c35d86af0cf2020c06f80bd019e07bc16c80b71f2208f41258313053a16d4144423381be068405e80cf00ba08cc04190c10d121d4c33c86af0d763f64125825504a23fe4869831321520a7466081ef05b243641444ff98342033c86882d91fe202da7ecc0df03420c961708f908467037c05781a1019e08cc7c882d305b232648698c96846702bc067824b04aa09448558c98815f068406880cf018618cc0db80af21b6414c1198cab21f233441c4829b053a00b40188175087605e466e808721f60c940e590a30d3e43343a98c5d0cde41fc04a8c3a8467432487f8fd908d208ca7ecc0850102021c61e82839f0a33c2119d0c9036e068402e828319ce32b406f82e3016e436c0db90c9195a037c829823285073fe482990db034201741418003210204e416d8fd885073fe482990db0342033c06480c300ba18cc1418175005a03e409c86850eee197c039824b04853fe606c9102850706dc03682831ff20a0c885817921fe414c86d81b70342017405b86730cee44243bb876922021a6434382a1027e441c657510b85b60b4467c428382f243fc0d0805d0506440c88482dd016d442682990db036e068402e86730cee1ddc3b486990d0e04e409f80fb220a441e29d81cca20b30dc83f8c56a20705443e881b701be30dc7c28597196d0a0e0bc81510fa206dc0d0805d01b2440414e8283016e19cc3bb865f00e6092c1d98172a203036487f905321b6068406880c900ba0254336866b0ed21de43438675027e02dc26284cd05b6103c68450ffa192414c86d81b7037e068402e8d15197633d406f808505b643fc05b82338ce619dc3bb87690d321a1c11950ff837e0344061846321fb34ac238843b1a4a0f2420a8d1ea0a7436c0df905306a63452878c5971a55414e05781b70342034406780c300ba18cc878832519aa32ac82990fb21f233441c4829b053a00b401881fb02ea10ec65f817919ba021c87e87790cd6025461d90d319a60b5412d8f76a1fb1a6c0e550f9815e05443e890f920ad43ee01b8039187641fc62e50f9815e03440618471087633641e490f7882a335a87ac3531a1d43c61a790db21e20d4c879c0d1019e03240618d0f087600c412450f1a192436c0a887d10b2e43be1a98ce6a1b702bc0a887d1045e31f48648c7f1f92034406184710876321c1e48415190902be0df822f015e423e8478c82997b033c06186331ef608dc8058c7e815f06dc0368cbd015e3fe606f9045195d02be65e80af02a21f440db81a1019e01747fc825504a232bc86890db0ea61a2434f82329ff302bc0d08ff905be3e42875c0cf018618cc7bd8237201632b27c8c05d1fd21cb43588237001e00147c84cbd815e06fc0d080cf018601743198cbd1ff20b7c87790eb1fd21cb43588f7b046e402c67a4fe980ba199c3458fe8a1df32f47fc82df015e06dc0d080cf00ba037c06c8c3720fe434c62b8cad01f643b63668f7a9f9f3f3c11d50eb997a191c7fcc0af036e06fc0d080c300ba18cc8408cb11a2a037c039865f0cc61ddc3b486850d3a04e409f80f90a763fe2870ccb708e232d27fcc17502f2073265ec1b70496094465e81bf1ff243848758647199943ae0df90c721d3191c67a50e78ea61ba2872ccad218e32a265ec0bd019e037c06c8ca9197a30dc15e90e38b8a0c52870c0af02a21f440db81bf0342017486d87530d121a7c1198647197508ce0d080c300ba18cc1194ff9815e05443e881b70342030c02e86331962331c06f90c719ce436c3a986890d3e08ce09c81cb01f24382057c1510fa206dc0df81a101a2030c02e909506b202bc6588d1504aa0944119823501be33e466390c719ce02142348597016e343c33b847108761da468483b90dea3fe27cec0b71f3a074284ac22f212a320a86fc179039502be0db80cf018601743198359210232c406f80730cbe19843bb87790ce61a1433590df015e0b4c16c8cf919ce0e24869829b053a310c016809521c305e40ba50df836e32c406f81bf1a2a068402e90df18ca03ec09d84cd1a1211c4687808708c202da86fc1b71962037c0df8d1503420344061805d0c6641fc0828c4302ea02040bc80b708c211948348d0ea1bb33e41ac8c80a1b70b640f780850cf21abc86cc0b70b6a08f286bc0ff035602141c0835902c243047eb8690a1ab1cb435e50d18c663314672808d1f51431e0fd90c68df706b404190d08ddb1bb437d50d3811218cc15a8296a1a30eb40b086eb0e5a1a52810d021016d433e33a80b6864b037c06c8cab064a) (ReplayFast.packedGroup 6 0x3fc84483a72145446602e803b04b601cc33187690d920bd262cc06f219202bc0d080bd00ba3d1c0e0911918f6331c6488c3918b233041c09088a23301bc06780c90bd6177c0fc826506c209027a3cccd04ca3d1a88bc673016d444e7c28d0ea21f0e0450d510988d216ec057806f21923f1c0d0805d220e097c8474f478bae17ac0fc8f47044d441e88582d519cd423e05b86730eee1b1417a4fe7819e030c31981e903de441a354c46108ca343c2d5c4711a1101be037832585c20b8c66a4233861e0ed2037c6a90b5602bc0378ce11a2a32941198cf507020c9423184671fb33f9c6954325846633d40f780af194a020c0d080d10186017405b86750ef21adc146859721f908ce0578ca50106068406880cf0192030c02e8633053600c40f481fb08763334695825108c60f0c2c2840b1a4901be354832500de08cc7ec80cf2212423c12a825121a144263239080a11f11a40d0805d010602dc33987770d8a0f0c32380cf018618cc6738cf9052e0a742d682f0846702bc3238c9a80df08cc0dc8325076a11a405781a1010a01bc6498c9903de0954884432588d21aa405780d101860c943e88c93211e41f4238843b193e43961e490a0a11f02bc0d080d1019e0324061805d0c660a6c86990c7006207a461a8c91010209441e185850816327a192c23303720c943238cb0864b11a435481a100ba020c05b806f0ce61ddc33486470106033c061863319ce0a5c869829d064a310a800c64719cd01be23486a90342017404180b70cee1da435686750ef21c1433987770cd208cc0dc80d1018640042388437087610f41e48f85211e31140378c4702fa41a2622c08319ae30ec01e817d012d01be041805d0b0a4024037841520463112847ccb5206f10546595001810611a43198647180a343c28c8f818b2e2d0c7bcc43106f60e0c1e0c641078116d631985b5196132f62cb8b428d5308cc0dc85ab015e033c31980df01c203646478cb1197632bc61b90d31f0a32b42daccb70702165c28c8b4287873de411c4233846616ac84743c187820f0c77545ab846602bc2f585df0c6607041b38c8318ee31f42d5825504a2320463d90c718fe0e042da82350b662b922dac233038231f42d58255190202bc63b8c8304a231ec8638c7f070216d43198b4c8b6b07041198c7d0b5609546408c8d015e31dc641825118f6431c63f83810c66169c2e28b4e8b5708cc0e08c7d0d5202bc63b808319060b7c0dd8c7901be17ac2ef8367034201742d582390b6a32042c28c8708e2322423180b70ce619d43bb87790cd21adc7c08c7f0702165c14645b58d5202bc63b80831906068417683b514ee16d488446a9819e030c31981e903de0a6c63f45ab80ba08cc0e08c83015e31dc63e81bb18f2037c65e808305be17ac2ef836703421ac4354872d0eee19ec362900121ba0ed417a85ab14ed40060e08233037631e406f80af18ee020c63e8c8305be068402e86b10e5a19ec05b86ad0ed21ae43388f8118fe07bc1c085b705193e0605781c118ee020c0dd8c7901be033c0618633052e434c14e8325186532f604182df0342034406780c30c6632f435886ad0e5a1da433d86e7016e0eb41c08c7f053600c421d831388c63222119c1a1019e0174119903720020b7c1ac8257221e439488980d91f0206ec18990eb186e1ab48698769195a445637390da9f030d6416f81a1019e01743238d05189a434c8608f8119e9444e1ac825705be06847c850e188c6119c87050e5846640dc8008359026e17ac2ef836704ae443c02e82ed01c2191c8728313a21e06ec1da8312a1cb020c16f8633222633d41c090e515c9444e0d080d1019e030c319829b052e00c414e843b1eee118c6955111853a0a5a887c0af0c8e43e2800d03704ae02bc64d9001206d44362cb8ce6a2130b8402e80e1016e19cc33b87770ed21b1435682f5047216ec2d29042a20f0a6c6565103837632c2800c3552102068402e82e1200144060708f90a1cb06842d9823b0d621cb433d8fbea15b025485686b08627020c1ac82df034202f4067805d0376430434487530d5e1aec875824b04aa094465790e5062607bc1c090ff853a0a1a87ccca50376323a86cc63315d60e9c5995037846632ac0dd8ce11fb3191c66a466f80ba09442d4c03b00e508ce0578fd90466326c07f90a302f2419a119c1a11fb219bc82980df038a033c061805d0c660b7c7c8824b04a216a414b903701fe4304851868702f205f43b482330dce0ed41d68381187a429c6605037815e033c05e8c9921c6329a2d4c66f03423f6406f82df1f22094482981370bd6177c1b380af0b521f4464c8c91218e325c11983090b2e40dc2d38b2c8b53068406f82df038a017404180ff2182428c34486870ea61da411986790dce0ed418480b7075a056458b85a9163119be7ec81c5026e02bc0e180df0342033c02e8c9319aa03fc860866f21461a1c61d817902f61da462e86e71ede436466882db21b70e041d64fd986aa3f6286cc29d00ba434c15c8cd3197e0b5412d803b05de01cc866d0590d9119be0578c930106037c0d080cf01860174319817d0396422434f83810ea633443378297053a00dc04a508981fe020c8378160a103033c061863303d207bc8445067838a04dc05781c320ce341c20a84191a12344c26b85630a91419e0578c9b01fe))) (q (q (ReplayFast.packedGroup 6 0x554057806f21923f1c0d0805d016a06e40dd85a91f92070c7f68381016e19d43bc868f0d6e057c2388c7520de03fc0b0506f9ff2410e3238d2a9ff30e042cb85190a360a2c1468c070c860e8c8904c7599161464644415f8c8e349205ac15500de068463a81c1016a3f240af8ff9192e11c484183810626410c02e9088992f07040aa80af00de43247e381a100ba32d46438c9701fe41ba7fcd0c922493f2616e90c905c6339a0afc0b518ea07040aa80af00de43247e381a100ba02dc33a87790d1e1adc64b8471206e057c0b0800f01fe3f24146415f98ea02d481b86770ed21a1c33987770d3214cc0d0815f07023fe465850378ce61ddc34c806f219240dc6564c97990e33ac68480ff218902d663a81c1192e410c03790c902aa449405a815702b205e459c80af1f8e068406880c900ba05ec0be8463208e32246378c491a42429c7b78ccb053a00ec0f682870d721da43288687002a32141dc84c50811449e3b48650a24b118c8354c9780de432464b90ef85c644a264bcc75038205640bc8155167202bc03790c91f8e068405e80c300ba02dc33986750cee1ddc3bc87690d321a3c35b87050d0e42ac6358471192e440c65b91090b2e10b4145843d01260a740528c36992f055c0ac817903822ce4057806f21923f1c0d0817b02fa325c64284c50a92333e2aa81d0992f314c61990a7199d31ae0bc8cb502f605f46358c47214e3dbc64b8cc8a15702bc03790c91f8e068402e80b70cee1da43438c7f21de430263ac06f02aa3fb486481c3015e3f1c0d0805d0b520e0416d80b718ea19d43bc868f0d6e0584007828d0c8e349423890f09fdb11a4692846318b131d60bc806f219205540e185a905b60e040578fc70342017405b86750ef21adc7f68d25197611c40bd817d1a5631d462685971ede0a741454fed8c8e16a66848d1508e2146468741c3a0d6146467a4155a15616a403790c90c66449c0aa81c31686339c8928b878b2e343a0e1d12702aa3fb42d481a100ba2e1c0e191032112320a0e1d127038544ae07f8c7e970f449c0ab8b86a24f3fb42d483f900de43242ef85e9038a06ec87c8ce7224a320c27684cd1a1e165c28c8bb482ab05542d48467015e01bc8648fc703420174893912b1fda16a4057806f21923f1c0d086750ef21a3c0b180ff1905449e0aa85a908ce02bc03790c91f8e068402e815f224e44ae05b912985ba339a893c5a9034219cc33b87770ed21a6434381c30a66440c7fccf471ff232120e1cfed015e070a7f6c5a908ce02bc03790c91f8e068402e81371e8e339c16e80b70cea1de438291251fda343a892c5a901a2030c21d86a9882a0f2468341558b520fe4057806f21923f1c2ef85e902b205545c381c5037206ec87c8c8309da339c26682dd176a165c3545123899a04ea5c3c1790b52119c59c80af00de43247e381a100ba339c65882dd02f605f405b8c65188619d48538f6f0ef2331c14e864f0d6e2e1a87fc26106c23db2855c0af01a2030c88f90e5087533a621e8436999f31fc6198c7b1ede325e0f690fe990b017409d45a9815e01bc8648fc708ce068402e82e3016e19cc3bb8699190a447c2d49023195a325c81b806f219205e40bd8c5f00a242ac67445a9990a447c1c080af00de43247e384670342017417180b70cf21d4c37486730eee197c59c80cf0192448c02e824b04c209a42d48ccea247091c1a783aca24307dc0fa8eeaa23f01bc86480af223b41f43e850f38b2e10c2855c0bd018642aa849c37f06f23baa81bc1a10395325e03790c9195a02bc64b81a1187a05f40e55023837643a2642c06f219203440618421086e111c7c2843d190a33a620a8ce8990b191c64281bb2125321681b82db08ce02bc03790c91f8e017464281c1194a347c8118c4c990b0b6c23380af00de43247e3805d21e632146198c77204700f481150f3815e01bc8648fc708ce068402e82db016e19dc3b4868721e6428288dc4c5223303fc09d50f9a206345259ccb3919f22ce47f890f8a2130b6c1c080110026059c214828ca1f302bc03790c91f8e2ce467282db0342017405b86770ed21a1c0578b391932068402e86471a0a070464090f381fe0d4c09c4f798c8e341259ccb39015e01bc8648fc70342017488390f3220632c464d8c0519ce34540dc9043190602dc07f86750d521de42cb85190d1e1c147bc8166a1e701bc8648b39015e18cc82190f9191e32b41da8381166e165c879504388c6410a87cc1bb03722ce403790c9220e02bc7e381a100ba02dc33c87530dd2191c87c8cf519160e041a983aca1fb0a7c17750f381a2030c3239093037632dc238843b196a0f2481b509381a2030c87e5043a1c211a423381bb1fb131662388d2a8d5306843548d0f21e611c41a78d09099a41425c3c06f2192339c0578fc701a2030c02e803b03da005414483b90b2e424a59ccc59038a0ed459c85a720852ce60e2806f18b20ed486480af0c6644245b98b39170e0a1464b8ce70c8e057c0ac83a719ea07048518c7ea21301bc8648c59220e07141da80af034201747e382f30b6e2e1a62cc1c500de432406780c90c7244242e383b5220e316416381f904ca090a7a3cd150382320a62cc5bb015e01bc8648fc70342017488c8f4718b2446c1508a2d0b6e0bca88dc0af038201bc86481a100ba325c6738c7f02fa) (ReplayFast.packedGroup 6 0x1aa466986a101a6153c20b87598ac6337a350c08d0cea1de432786730eee1a84041805d0c660a5c14d829d003a00b40f481fb197e00ec12d8015042603f419b8417082a317466f875919ad1aa61df805d016e19dc3b486f5002243da211c08d0106017405b842f002218cc17290c71efe0a5c14d829d004607a4354911308463482889c475187303dc06a44238cea1de432786730eee19a4041805d1992311c01d84228d53020c02e80b70cea1de432786730eee19a461c803b21fe337461d83bf0d5143fe02e858504a20f0a61cc6750ef2193c33987770cd2020c02e8ccb18720efc01b86a98d520252878c2e3010606b402e80b70cee1da437a801119e2334487f8ceb1fe611d48788c7ea1ff004402e83bf21ef161420284c508de154a878c55301fe0d642629050a1a711bc2b1854ea18b0954847c3591f2134be16a82df19a533ce2b18cf29a3f03fc1ac9050988b0a74114442f885e3114666c4711a4a10547798d1e988b10bc0418d2b188a035c07080d91a0a313468a8f7f19ea165c1c0908f1a5e0b9c31982690b8a276c18a825d057a3332847c63301c2341406c8c4d1efe33d40568ce103de0a3435c87690d5a423c2d68b5121531714697508f815a017403890089ff333843198d251fdb16145a64f7f85ca434a622c42f1a5634542178463010601740d682e3016e19d43bc868f0d6e31148648cf50b2e0e047fc8cb3851a003c0b04c45885e118c04181ad00ba0b8c05b86750ef21adc6708c4519ea165c1c081ef051931162178ce108c6020c0d6805d05c602dc6228d0504aa32cc2dd8f7f017e034c244843d1fd940fe2ca8eea9fdb118c05b86750ef21c142d385ad085a004c1e14f7f9a0a0954046801100ba18cc14d806f03d211b41e185851a4932ce171908e988b023433a87790c9e19cc3bb8669085e020c02e863305ca434c14b829b189a0a740f4803708473fb404a84230d53055c00a442f8c8e32cc81f8f7f0c8e0b740478469035e020c02e80b70ce61ddc33486a919f2311421746a99efe1aa40088ce985ce0552622c2a108d633a47f646a99efe3114323808f0d51426e2c290f6988b191c6228cb381b210ba622d03f0c8e0b747bf8471011e11a40d780830022017405b86730cee1ddc3b48669213634247c28ef308d610dc21d843d004a035465980f50b0a3114655509ba1363dfa0aac08f02a9426e047801102ab11ac07b8155087540fe3238f7f011e40fc354c0d308761aa42d4503fa0023dfc0478633053600c481bc46b0875408e2d385ad203605644de4fed806e02627bfc5190c8e343a67dd0590d7132f607080d9188132ce02e86ad082a335c67d81ef04aa08e264bc255078501be319808d0536008c03745b598920b241e0c2a1221d01be31c8633011a0a5c14d80d503f601ba0e1c5bb05e9055601280d4815f3dfc05b406f81d60b32008c0af002203640378c351f0a447a037c01101b20344319815503760f0482381c30b6a01bc68a8b879a560e0465e406f8b6a070c00880d901a20f04823863300de2d0c3238b869677131409d406f8b6a034400883c1038603648238155037606e42ef85e90702320c687859700de139c81f8d1280df0554068806f002203842da83812192432c05e856f091a2ce62e28d168b6b01bc86481552046339a0e1c01101b203441e0904702aa06ec2d49043078205540dd806f2192070c2d483810c66165c46443c182aa06ec0dc801101b201bc8648633078241bc59c83811686165c2da9042967317a42ef83f909da34546418c43099a3e145c38bb4878305540dd801101b2038421785b5208614641e08d048b6b191c7c28c4c878301bc864801101b205540dd8283085e0e040dc83c101fe02b40578fc7019e0efc28c8c4d0b2e02d46668261214e074c854442f9a2a310c28c9112878331d47c28c32850733d461e85190505055600880df01b230dc7c28cb700de432465685970c6632c40aa8381077a2d0c659842308aa2cea0aac01101be036461b8f85196e01bc8648cad0b2e038465780ad015e3f1c06485eb0bbe32c42da83811976070463c80ff016a43fc65440b580ba00ec0f6909b0519004605781550022327c238911e80230554057806f21923f1c0d0805d016a00440dc81bb1f923fb405b86750ef21a3c35b87050782058c81b912a878310bc238906f218a03fc0b3839d07020e0c6028d151a1e0f04879442f990e33ac68480ff0702059a008c0b5015e01bc8648fc703420174319801103823f242178c9708e22ce481b868f0ef219d487880b6a06f058c0b280ff0702320a59cc06f02aa3f2405790c91f8e068402e9125206e02da217c0b502aa0344319842f167231ac23890f1a106419e1c085b7168531ae65a901302fa411a59cc179085e01bc0aa80111f92070405a8b39015e43247e381a100ba02dc33a87790d1e1adc3828c6b08e2431407f81670702419c65850c599063224855d10921e531ae684838118d510be037815500223f240e090c9224a42aa008c06f1f9201bc59c81551fda02d405790c91f8e068402e80b70cea1de438286b70d1e3f1c0d0842f02ca058c008906f0702342423890f31a1d10be05e80c302f241bc8628d09196211c40bd817d1a1e3194621859700a210bc21e80a0a18b18cc1c08c6b168611c4844c64721e141be8748ce6816b)) (q (ReplayFast.packedGroup 6 0x19d43bc8705061643242378c04999b0c2c17390c90196020c008805d21de02dc33a87790e0a191c664cce702aa2fec6874c859672343a623c2e7219201a406580110c662e1c2a98ce9188e0e045a1880b0b2e444c6904c47898a017467584e1223231fa5c3c6331a4a33d42388b86980b032c0418cf5199a34ac5fdc3bf21e506be0d681af1a2916ae7e780b686270b647bd430b8196004418580f70626117484182fb0b550c4e18580f70196020c008805d0626345468e846f0346154c19282fb098a02dc68486771fe61da4641868719090c4e18580f7180a032c041801100ba18cc0d78313064a02dc33a87790e0a0bec684806b08e2343c59c80d505ca3e046734b39811a443441542fb99aa18cc2c28825104e2f4c5a080d50b4e0b945ea8ce705f60a14523431386163354065846d1a1216145e985a716722f52185c0cb002217ac2ef830b188e2fec62c84711fe60d9c189905506b216dc58b4c5988ba00442a790131de6158c68c84191a452fee22e80110a9e0fe48098ef317f5311e234846708c631640af430b835a020c02e830b08de0c9405b86770ed21bd434387591eba0c2c23781ad010601740088325016e19dc3b486f50eb219cc3bb86990cbe153c2aa8553098a2ffc77d8c471fe6074463c4c47996a0734337817902fa33248538c46a0170c2414b430b9a52402c0658633061611c4884838121122d0a884c06b002241a63238cf501ee41a2185c0cb002218cc0af8585104a2f4c5a083810c8e169c67a830b17a9402e192900b08da057a805cd29035a020c02e80b70cee1da435680d3018e032c319858516820e041d3864719ea402c11e509b8de61de43825069811a0b9406a4437811e10da811c35104790c2e1728633011a0a5c18580d4a03703cc0f14d298c8e3382217ccd11efe30ea0fbcc431efe339a065c42f019607dc06f8d1c83ef07dc81190c91a52032c6848cf908e2441c841901a83ef408c217801103ee054431d86331df603dc66b80890f5a066c0ac8794990b03fc64250239a52032c684902308e2420a811c325203734a4217801103ee154c26280cb010601746848ff3190603fc0d58fe3816e3f4409d4d29885e00440fb854f0196105c2b18d129a3f068c6584d1d9df632c23acc0110a9e1d641dc83bf085a31ae047843a8eb3119c0088553098a153c02e8405082e16143ac4b5198ba16b45a84c5d8c66406c5a740cb885e00442f585df0c66032c06b80df01c2036419181f5070231ac0448c5d08de335c8238efb196e32d46558ff306ce31e4679c35919bf165c5724c5d885e032c06f80d918d60224070832303ea0e0406b801103ee335c7c28c5c99af01a417380d498d73bec61b4c5d8c663bec65b8cab0b2e3fb2191cefb195d07d677d8cad1efe30da0abc68f0d6e1c140fa40cb81960e04191815718ba10bc23980110a9e023c239843708e2054431d8633208e024477d847d18d6066c811898e98bb10bc191808f08e610ec1e4801117f6153a0abc42f00220c8c239854f011e10ec1e48437087a11c406582db035a020c02e80b70ce619dc3bb87690cd21a1c5fd8d19007a055c7ae8ce919fa411c150809882af0c8c047842f08e610ec1e484710022153c1dc80cb05b6020c0d6805d016e19cc3bb8bfb1a3200f433a87790c9e19a40f7801502ae41a25fdc417082a158c68e4323835a10bc008805d17f611742a9854f098a155462e83231a423fcc64480ff02761a143bb86991df6074465b432381962fec1c0842706453176008845d0a9e117c2164bfb81960b6c0d6842f0106004402e80b70cea19dc3bc87690d1e1adc382868717f607d46908ff308ea31746444bff835a020c68f4bfb81960b6c04181ad00ba02dc33a87790e0a1adc347842f002207d40fb854f085b105c2b18d2883ef11bc21741f587020b6c0d680830c66146c8848597085a0a34409828b087a003c0f681f703ea0a74321816102f20e8c0498eeb17f62ffc02980a688470d447bd40cb835a10bc04186330196023c2388473086e10ec21e80310792337c21190a505360a64172829d08ce336467e8d1904aa00f48238fe319ad337e00884730aa61314047843b07920ee4012803108e201743198423214a0a6c19282e5016e19dc3b486f519e6337c66c4cf380ba426c202442388e61084211906a819706b421780110196119c8098463224a01ac7f9808d214a0c4c77d905506b232dc8298cff05ca444a065c2e3035a10bc041801100ba02dc33b87690d0e032c86486a919d63fcc23a8c5d18fd1aa6864846f084700442a7841719e5032e17181ad085e43c421186a9085e06b4171808300ba02dc33b87690d0e032c7aec01100ba33647f9847518fa317688d855281970234171805d016e19dc3b486870ce61ddc36280110c66317406580d30aa6131466f8ff309ae43dc12a8f5d223f0a6414e82ee9ebb00c47ae50f780ba437409f8c8099bf023433b87690d5a19cc3bb86c505c6004402e863319fa095466b829d053200b40f48237069e0d640a38c8699af0b8c1774c5d811a00443198297053a317423a806e98bb19cc3bb86c505c633f412a82ee8d5302341718083035a017405b86770ed21ab437a80110c660fe43548cdd207633fc12a8239047607a4009834f06b20a6c2028c89019613140a646a98106017405b8011077e) (ReplayFast.packedGroup 6 0x1bc6518c931916069c0388efb191d322e2c2808700de326412a80e100ba0d442d54c598362069c0388efb18f130e628b8eea980b33748628c8897f701bc00885df0bd206c40d3807118f2154c2a78bd98aca13a2412c01101be03847fa8cbc86470efc22f80871a5e18cc045801102ee03e4117805d016e19cc33a86770eee1de43b4865f0c9e1a1c3568323104a288e63e904f02752096319808b002205dc08280f9045e01740f7801500723184629825506b23dea191c633011600440bb810519ca317c7d98cd082ab442c8838ce4819701bc3e880110c66055464d808b02ee00bc065859702cf40dc68740cb82aa032c1728ce682ab0044191882521920b9c0b38154904b0c8c03780110c662094511808f08e210ec64f802f02ed288e4128325064601bc3e880110c66288c045817702ce008401782e517b2165c2058d2097b308bc6788c7f03622f56319808b002205dc07c822f00de1f4402e808708c6165c6688c7f06b204e434487530cf202dc06f80d9195a3ed461e4a2380de004464f880b00d60234172911321312096191806f0022288c1918011104a154c262854f07f20c942ef85e917aa08bc8364bd587f2404c037805d1926328c4058585077e431c2028c910df207ac128872d0d6208e2412c32300de00444128a23811e10ec01783c91ec24282412c32300de1f44008882502ce0b9484490e8904b01bc84c41678c7618cc0b3480b80de4472191c80b01a603348648155045e18cc06380110645055603787d10022055483e480b80de11bc06980c70fa20044319880b104a05dc016829b17f6165c0aa846d1a4120962368c9e9017034c008815500de01c419280d3018e1f440088633101608bc0bb802d01f20a6c0af80df01b243a42cb8cb71f6a3122405c45d01a6031c03787d10c66324c651907d010e431c7bf829b192230d40f480d921fd0c8e0bb802d06451cae3238fd882bf117403787d100ba057c04280b70cee1da4343859719ba10ac644415f88ba034c063805d02be334463f808706b202dc7e890608e0b0d8484646a9836232242a2c59718fd10ae1ac8138877b161466843238bd6177c1b0824883eb0b7c668416781163e6c0bb8021020a035407480f3033d032e03780110c66326c673808b0195057e03780110c66328c67880cb9fee05da038c1b1036a322c1178ca480df01bc07080df02ce057c00880cb03ea0b9c0aa83231a1e165c0388a2313e10c8e00880cb00de07d4173815502be035c31983811686202c66b846f211107d60af8011019601bc06c80d703ea310c0448f851a1e165c414830b08da035403889f105fe2f642d68bd286173354684858517a507d6065815f07021d620afc06f01c2037c0af8167864633a20afc06f01b2037c0fa81f702be4324874415f80de036421780df03ea004406581670616057c035906886171614412906882cf032c236815f0b0a2f4c2d386472152311a038c07100df01bc065863302ce419c037846921063454238846718b10a1e85b83b121b1059e037830b019600442f585df08d2119c2319125011a42947ec8efb18b20ed42388ff306ce4364687406f9872020c02e86a9061601bc8649107016e19cc3bb86c50196059a0e1c069081d059e88383b104be41345b8406f98721aa4065808300ba0c9405b86730cea19dc3bb87790ed21b1434786b70e0a1ab40e1806f02ce34242388d0f21e60ef477f8d0682cf032c13f8ccd064a30e4041863307022d0c0b3800f050e0a84823905700ba095467e900880df070c61c808300ba0c9405b86790ea61cac33a87790e0a0c2c065801117aa34246648ce700d611c40378d0f017e3bfc68383bd0856106421e840f1a26121c26284d70aaa151468a4bd5838630e4041805d064a02dc33b87690d0e2f547ae8d2897ab30e4041805d064a02dc33987770d8a1aa412a8c0517aa33f62d682f4980b070c065906b084243c45c34bd5811a02dc33987770d8a18cc1e181e9223d070e61c808300ba0c9405b86770ed21ab435481c317aa0e0466a82550b0a40225eac0cb0eb318cc5a185b31681070e1928c390d52032c041805d0c66070c66a8ce704aa02342c28bd3078607a42d386a185320a747ba41c39872020c02e8325016e19dc3b486f50d52070c66886a10eb234a2350c0d308d61a841df8cdc838730e4041805d064a02dc33987770d8a1aa412a81c30196161468c8bd48d530c2c065808300ba33e40d682e3016e19d433b87790ed21a3c35b87050d0e1aa467e8fef180a43248558ce4980b11b467c81ad1a3e334a354c30b19f206b4041805d05c602dc33b87690dea19d43bc87050022349486486a9082e30148698d029a4b33a423787589a47017412a8f769a3f3de4008855309c2131487b4d198b4e2f4a674cf7919f1321668284cd1901311e5ec85b317a91aa63238cf88617032c008830b00d20b9c354845d01ee03542db882a8d531aa461cc1ad1a3e3bec0d746a98d520c2c17390c900d2032c041801100ba33347e480b70cee1da43438c85188e30e48004c8581ee055464280d4987318cc61c4ccd88de33245c3c647170d33262368d0897f711b467546a986160b9c86480cb0106004402e8ccd21de02dc33a87790e0a33243238c050a9e33a43548bfb085930e61c0880b1871333618590c90106017466690ef016e)))) (q (q (q (ReplayFast.packedGroup 6 0x2c52511c6330a32146c6038d2716562b8c2ca864386fe0de43218eea901b1a243e8c0f70d4311bc06a40cb8c6601c404682e501960a6a344c0110813191c61441af9f7243620aed1270cd9032e01680230bd6177c3504099a0420262038c63300e244740d681ab035e343c66a8ce719063fcc2cb8d09061616140ae8b4c80e301c400885eb0bbe032c1b3911d08121f444068c1d1a1e335464180ef0b2e0d543444825802230741fc806b0b5201e40258049202a41c44d7468981fe01840088c1d07f201ac3198ae5162e05642d4897b08ea154c80a84c502821a243a986af1ef6092c03c480d8bd6177c1b380710c660e044068cdd191201840f780ff06b22b9432385b31a5608f423a85530d621314396868b028120362f585df06ce20343acc3510eb120865c3880f8a3231d41ac8ce0901b0e04405c63319bd1f4620485eb0bbe032c1b387d11a1e33546848c830b0a165c82447d18bbe102488e85eb01960d9c31983810fa23374644903b06b22b8a3e8c409223a0e042f585df01960d9c21d868508de03bc03285df0c6617a42a7855309d2159403b804b009240541d9907112fd1d661a98c7c8e5718cc1ac8c870a8a3fb2354c27300f11a160088633182e33cc607443b87021d6428c8684881344742f585df01960d9c03880111832339c6788cd118fe0194077806101fe0d6423183bd21d211d42a984c517fe050434487530d5e3bec65680db187a012403c8f09049633040f58236877b30043198ceb077a2b8c58a8b2b05f70dfc1bc851b03eb190c81f41578c8a0ddc1be8c388197032c88e8409087603bc35480cb223a10ec17d8ff307f21024077806700e2055c6878cb10b522ce42cb80d5203207d44d7817d1885055e7f983f9223a3f1c39583811fe603bc033863308c6165c4078b43102614640ab80d519761de433a80b701b607d462646a982ce03bc03385eb0bbe0d7c0a380270036035417e8f6285f7102407786330fa2343c66a8d0905f616142cb86a88fa303bc033863307021f4466e8d210b0a317440680d505fe01f23e8c3810c6610b42cb8b4d1a4e338a21dc0cb08de10ea354cb4d02b240644de46a186be051a21dc46d0876410c687443b887634541c086858b2e3fe221dc5190c8e165c185442d84e610ae2e2858c881300443198c17183a30941c0859716863c0c7f98fed1841059e80c8dee8197032c77d906e819733c42318cd100c2004460c80ef00ce01c47e38cad0196059c05b80db187a022406a81f5809203bc033901900f20bdc80e416788c6334403086770ed21bd48378ff30aa633ac26283bf077a1012065d00108de33d203fc04f04e601fa038c07105b60b6466a407183ea339a037c2731a2d004603780110c6601c464d808b02ee00bc0b3806f00e21f4406582b999aa057e864910c819701bc0388b89019606cc0d28d1d1a29032e065807119f201bc5c48c9b0c66022c0088177020a31944128fb30cbe1ddc342867305a6021c07c805d016e04ec22e8461098a154c68a407180e211c4047842100de0044319815f193e05dc017843b08e61caa0afc08f002218cc0af8177005e40da0afc06f08d64394635407180de1f4403890c9101608bc35480712192202c319808b002205dc08280f9005e00b40658825045e01bc3e882e302be01742048d21191231bc6788039010a3efc034805d0ce619dc3bb87690cbe1a1c039813b0272092c262834f0571102603890c9101618cc045801102ee041407c802f005a032c412822f05c6057c02e80870812118c05b440980de1f44864854500d2017433986770eee1da432f86870b2e33ac62f906100720d3c039813b0496131415cc24101a61022038c15f019601bc1928071045e3164065815f064a01c4412822f057230147f742b9864a032c0af807117aa118c1c4829d010e18cc045801102ee03e47cd8179104a08bc02e80b70ce619dc3bb87690cd2197c343842b085a43ec04a8c3b00e60ae483a442d810e325a215c05d190210ac669407180de00444058c991946327c649808708c610b40d880711fe631da216c25501c2023403787d100ba18cc05b86730cee1ddc3b4865f0d5a10b463b83590b5608dc2d281e90d4110b612a80e100de10b40818fb318a910b6035808d00de01743378073192200d401e81fb00660f1c64e415f819601bc3e8815f2192202c11788250d52202c00882e307f2404c4108a23085a3be2511c633011600440bb80f9045e0b8c03787d100ba021c2a280b70cee1da4343846f1676154a410c80b0c66022c008817701f208bc1fc901300de1f4402e8821010e02dc33b87690d0e15142cb805d224633d2410c05d19e232246958085099a3f8a191ccff0b2e33920afc3f9019601bc1928c8b045e057c038846f17f5057e0658325191618cc045801102ee03e401685df045e20941fc85e902be0c8c2a9906d0a9d0c8e19280cb1916022c11788250c6600440bb802d01f2057c1fc901300ba208405b86770ed21a1c51180cb064a322c11788210c66022c008817701f220941fc9013064632141c48c97853a348a410c5e90bbe0fe42768087191234ac81d84cd1041321667f90dd1902321404390508647322c045822f104a18cc0088177005a03e40af83f92026017419190e919fe02140f7903b192d057e31980d30536057a645c3f92026) (ReplayFast.packedGroup 6 0x16dc2d38cf122220bca14bc1cf017a033c0618071076a17ac2ef86330d1207041b382fb052e0a6c1e08cab17fa31e41ac830a87830a742f585df06ce436469781ad01060f040718a77084e10ec63e805f085d10ee53b8061085f169c179430ba1b2146c319864314ed0bee2f585df06ce0ed469786330b520bec6558cad18f20d6434242fba1b2146c31980e314ee109c2a285970b2a3004668835917fe2b843089092839f01c41da8d2f035a00440e78c2519ba018417d86471a56421c67f8cb701c6020c31d8c4903360a0c0be80d3133a153c2db85551f3d0bee0088c25076a07d6217804901ca10ea0e7c071076a07d41858689039e1aa45fe8cab0bd6177c31982fb1fe60d9c63c90d914ee0d6428d86438b2a190c57042fb97fa32ac3198cb50b0a2dbc59a82fb17051aa669780110d52421c60b46a9a10e06b404180e300c2118c05b86770ed21bd4008846f0aa613145ff8c0f1fe6401461041cf8a6634bc0d680830c76066c14180d30a9e154c2aa84c5039e32ac8708c3700c2037405b8bff0cee31e43b48ff30dea401465a41cf835a020c07186a9187605f43ed81ce8d5306b40418061039e05f42318bff016e30cc33b90350ed20efc2c286f508091a2603886a9210e1a22354c3b50c76066c354815d19751aa6319815d180e31341fcc17d132e25fc17d899c861734bc0088c1b19a632bc7f8815d1a0a421c185437f80c2408a185c061035a020c62080db016e19dc3b486f50506034c2a984c517fe32047f990068507023431c86331f560a5a0fac071076a0bac14185b500ca07d404480e50d4107d603883b50b5218ec31c86330592066c0fa830b050601c41da8d2f08de153c2aa83f883eb18e41648633180232b461e817d132e25144bf899d0a360e6c1bf81f48b6b00443198c190b2e0e0459b428380e20a0a2d4c6330646432c59b43c180460074008807718350c2e1e08c3a85070a0c185443b80223c44612442f99e233fc31c86330b690fe6030863b0c720b240cd83f9085e10ec319910f207a013477a443b802218cc1e08c08885f0e043198caf188205f44bf43f9835a020c6728c3d195a05f406e81cf839e26744cb869f084e3eea1dec679016d0a0e0308071076a34bc0d680830c660ef4141838107f20a1c28c8cbb01c62cdc21380b70cf21d4c37481f687f30574682428381220a0c14343bd8c7618e431982c903360ef41c083f9085e14641e08c4c885f18cc59943f98c6632bc6208d0502fa14644c343bd987a32b467a817d0a32265a185c15d19c107de1a890da82bb146414340cb82f20582038c0110c6601c406180cf017a03440d080cb1936328c6088c93010e018416f911d218e3dfc14b829b08c6324461a829d003a01040ae809901b63c4c647415d8022304421e8efd060a1222065c071019e030c0088633019630740ae8ce716720a6a0aec0cb00e233546878011183a05741fc80bd019217ac2ef859703ee0d9c641830b0376440c1de80490d52345a1dec63b1886066c0be835512f50c2e64185a906aa2c5a0fbc011183a02f40dc81c100de20920d7c01d00f1032e03880cf018600442f585df0c66032c6128cdd035e0d9c644835903ee33c414d880f1a5907de319838115ca16cc57141af81962cec03840cb8c6601c406780c301960a6c018815d01a2032420540cb80e207dc0dd85eb0bbe06bc1b380bd0192032c7c3830a864b018486b430b8bd6177c1b3863b0c66066c18583810b2e0ecc59b430b8c6630046688c3d18fe32b41ac817d12e625ac17d897a83ef17ac2ef81af06ce05741fc8071019e030c31981f7053600c477b868883ef43a41c08821101506be0ae83f900e202f406780c30c6606e40e08689203207dc00e8049053606ba0fbc0bd019201da0d7d0e907022e1c3198519197631342cb817d13190576041807103424034809832502ba343c66a8d0921020efc2c281af190603fc185859719ce07dc8638cc70082005432787790cea1bcc05b8ffb01b643e2185c1af190617ac2ef836719aa34242c29048835f335468485850c7604dc0dc8f4719621464185859719ce07dc7bf817d033626b20aec5df00e2033c06185eb0c662f5403885df201a020c06780c30c7617ac3198a2306ce06bc0dd83bd04fe431c7bf82970536066c14e81e908761cac66c8c7d195610bc65f83bf01fe05f402080db002a057404a472b80220d64607842d191910ee008843b182e10b4671443b8e5610ec2168d268e5718cc5718b1502b225e221dc01118423024609858502fa25e21dec0cb077a10b43958ce2835f17ac2ef8a2306ce01c405e80cf0192030c319843b0d1241bc2168297035e0a6a511c5df00e217ac0dc81c10d1210b41af83b321b21464670835114452f5666e903b16760d9c644835915c62cac1c085a719e22bbc8058b2c96770704821472b86b21cac1c08c7e877b18cc1de86858702337a065c01118320e04342407180e2023431982e50536008c00880cb182203bc06a8c9b0c8e11bc65240cb8c6601c404682e5053600440658c1d1673203c68b40cb8c6601c404682e50536008c40680ca901f03bc011801d0d51203607b846d01a9032e3198071011a0b9414d80230fa2410c3198071011a0b9414d8023052e203407785df085a032c2f58367035f007459c880f035d2ce66718a231a4e)) (q (ReplayFast.packedGroup 6 0x28320b9c1b100be05540a885eb0bbe08bc1b0881107620a0c83f817283eb18cc672835307f107860d8815502a217ac2ef822f06c220441d880f9020a07d40b98ca903c2315a0b9c1b100be0d4c0b941f58362331463081e186a61b520e7c087045e04ec133407780e205442f585df045e0d84408806f076243642138079049604e4043808b0c6607843ac8d2f03ea01dc10581cf019e06840df909506160df42048fa902e510260d08cab18ae43ac07d86cc82e718cc0718f77016e2b8433b82850ed2317c343817286fb01c431d863920fe0dde17d845a861743643198c0321a234142cc851715c20ddc1be86451dd5073e1178151102207d4204808b0c76175c2f586331f3605dc0168105033e0d2404e822c827b0d5412989d480f301c4037813900e21024032813d017a01e209ec07108120194045863b0c663e6c0bb81051ece067a09cc5eb0bbe08bc1b083b10116004460e8c1b181e073c16a8353027227548528253182d01de1da822f03c217ac2ef8367039e021c1258151027a34bc86c84270852109413381b10a36033c05e830b195e32ac65483591fce43ac358872d0cf6195405b80dd220a03ec03b430b836234bc11781e1050641fc21d80e3016e3ddc339829d0eee407434c90de85070c2c1418545207a3dda2a2cc41198a339415280410131146e11781e11a5e099c045863302ee03e4082851b195632a462b835903d6011411b8015212e1ac228dc633011605dc0828f9b02f206c4697822f03c23e8c21dc1e119a6318466290dd03d63e540b94267845e31e46408c7b034e038c7bb829d053e0e2463f41cf810e092c0a8813d045e022c00885eb0bbe307460d8c0f02ae0b5402f81b1076a411409c8389214a0a741b38f77084e43620abc087036e3e6c0c481791f6a08bc0088c1b181e417c6048c0d05aa017c0d8803f02ae025433587790cea02dc2308efb1851055e008829d05420e2460c413ba192151440b4139810e08bc0088c1b208a303c609805f0362055c60680fb039e06fc6148461016e19cc33b87770ed21a6434381d1027204ec1a7853521b1073e008822f181e017c0438f9b02f2072c34e869f0ed21d4c3438679027602dc262845d08c2154c61441578022306460d8bf90c7218cc83f810518120b247b082a1145a28a40df8a1b0b32055c614417381f604e2037c07102a201bc0b9824b0f22099c0e7417380de01a4038822f011617ac2ef863302e606dc0bb802d0e0905ce03790c900d201c411781510bd6177c31c83b306c205cc4088f6d211a0b2c0e7801d01d201e20e7c06f2192073a217c08b037e1f4203bc045002901be038822f0bd6177c1b3806f02a220440db808b0c6605dc016842f039e006c01080f300ed10be31990b4850f0a1c86c41cf802230942cb8c1880df01c400881cf183a01bc008842f183907d60fa90d8839f01c411785eb0bbe0d9c0e780ef08123c42217c40901de3eb2204c04b011618ec319908a87f32b841428a0c83eb10940fa835315cd0a1e2128ae6847f013478441f598fa0d4457341e180be018463e41cf82a2204404580110c6630942cb8c1905ca0a6c0168f61037e1022038c0712192447403881cf047e073c03881e103ea33e48648ce71a1e18e42cb8287198e0b1c14f8259138d0a1e0088287183907d600881f51839073e0e783f907020ec431988be87f301c486481e10c8e3bec67a41f584ce0b9c03481f5003a090a1a3c1b901a90a1e034865283eb099c0798fd283c301c48648069002218e40f081f5183a343c67c8ce70b2e03c411f8079009601340249015058e40f48388950847f004460e826b1a2d07d60f083b500e24324008823f03ea309211fc07103c20ed411f834707020a1c078806900ed0f060fc8228868f03c41da90c900d20d1c024807904d633da1a3ccad180218ec319819b07f230f2185c0e301b63102143c63b0c7218cc0258049202a013c838845b130e26342128980847f43242da41e180e201a400882e7039e078460e41cf80e20b9c0348011039e30940f0c2670486007477e41cf80e2073c077826705ce06be03481af0485073e00881cf0022432460c83810b2e18cc5a841cf8b8a30b20b3c011185905767d2828c80e3073c77d81cf02ba01c46528011182203b46498c9b0bd6177c2f483b106be0a1c1a8853f0a722ba4576856f02ce139a0e7c15d19260184651808700e2326c6978c99047e18cc64781a701c644740468463016e19cc3bb86c5039e3ddc17a829d0b4a0a640f483c2839f004460880f1049a32442758ca682bb01c4008815d183a343c0f0830b0376073a185c011183a03b42eb85eb1a2a146468b84eb1fd6331c1a38c650682226217dc04f1de907860ae8cd500e233e41698061010632c40d180e3210602dc33987770d321b140f0825305ea16ec6678f0485e7184c77541e19962068c0418cf901c6335403082d3210602dc33987770d8a0ed46878011183a345428c80f11a2e13ac0f08cc703d60f0c17a85a516e107860088c1d00ca092c1268079009a331a0e7c3b101da019480b81e082bb073c77d815c852f146c775415da0860a5c03885eb0bbe05746708c0706be0d44185429780e20ec20e7c0711a5e06b404185eb0bbe18cc1da81cf0186033c14b8cdd19fe32dc03080e30c8e34ac0e08367191229dc1ac8ae10702) (ReplayFast.packedGroup 6 0x155c3218ea88cf3038416a869d0d3e1da43a986630d9601cc17a803d0b763a9422a84888cef03840bd905b1f6519c60dc8cef1cf6019c0a3801b084e06e40338147020637940c9810f00360534073825501c201840d6808319de0b543218ea9097a3ecc33283510ea622a445686d903ba0dcc27f88b28c87038404484dd09b23a9c75584651eee0a74051841508aa3a921cbc75b0d81032e1c48077072e032a2dac28d0d721da432140cb8b6a032a29ec1a701c207bc04282d501123ecc32f86630eee1da435a869d0512072c14e829f02f240bc71b40cb810a0b540338d551c76396407081ad070219546f18103028e02f40e08e970a7a1de434786b7051a0ae400780ca8a7b017433a869b016e14f40e8465582f6175e21481ca872f0e2403b83970bad194e16a86438d5a01841a8813b1ef5102e0708fb2872f07bc0dc808505aa019c0a3814d005a006c01780f9021a040c1cb8643194235146e980e104aa00e4329840b05120d2414e829f045a38da329c1b51c9e138426c8e4b082e3932205c1ef00c2021435c86b70ed21de432886ad0cea005480480b707f611742058e4a8c87039c044838103c205e4050809f03c61684294863f0c061804636884f150d175e1c480771aaa38ec0dc8067028e040c6f1825f007203e400d8381035a038402e8cdb010a109c0bc81610d221da43318072884f039c04480a1013e3b7c0f14389871239142138e7e8b6f019c0dc8146884f3a840fbc2df010607bc1c0828d0d6e1de437281ad03ed0e2603b8427071216d61d78351115116a62d082c68b330374150817d0a35153e07c810303c215162a2817d02f6363a2a2cdab02fe376a28dc08507020a3435e872d0ce2078400180948a2f0b5421d44238d721da4356806105aa108a21dc0e305dd04f61a8813c83c302140d6838103c20582213c2d51cf638ec04281ad07020e2472c80e3203e36c4150817d05161af439686710d2a109a214c0850d3e1a6c3a987790d761a3c65944099fc21ada1c4c0670372051c00d8388875742c4145438980ce37ca03bc07707123a1c7588ea31c36391c07f81ab05a601841aa825321d90e261c48e451cfe3a8470c808307020b7c0f7828d0d721da4343815e87130b5484384090712390c70b8db5010606b407f835901ba0eac73784011cb605f40d6815f210a072a200c04d1e250eae06e806100ca07ac1268041046e1ac4396867b0caa1a2c05b801502820ee420084c51de23a9a1c4c2d5010a07bc1c483ab1bf9109e04a800302c10e260f7808500c20b541ac842706b207bc042806105aa0e041c4828c884f368c150828907130e2435c440985aa39ec71d8e0f1b6202140d6838101fe0a8414586bd0e5a1a540b0817d02fe39641fccfeb1bc50e263b486ad07110eae1c0828d0d721da4356806105aa01e41c4c2531ef5057e0d6806106b2430203bc07702be391a178c0e106ee0a2435b87790cea1a6c36380b7039a0bc422e855506fb16ec246437781c201cc01e8eb501120a7422a80a2864700c4116430b804200bc205407780ee39fc73d8d551c76383c03c822e85730214044828d051607b414e902d1cd108be0d6805d05aa43043438769222901de03c82df045e35147228dfd01c2095403b422f85be020c0d6822f070207bc14686b70ef21b9486d422f845e3a82143c1bb0aca078a141c06b0821099e0dd8552845f0b7c0d68e171ab607d612a910083c30a340e7cfcb0d2505de07a848882e71cb4375413d85be01840d690db027a3dea09dc2530275057e7438eb11aca386c16980e104aa055e0d5815586aa3e4209ec6ad0ed21b9a09dc2571ac104e6575807986a20d4c707407783623e42038c7770d1901be00885eb0bbe18e4319807102a208bc03783b106c2204403b8c25191243d40328ae100f243246788285141a0b24163804901ca3ec203cc5eb0bbe01c4117836100de0ec43198077191243d467f8d0f03620044612808b19ba41e409e8079196e06dc7cd8177031203e463786d5199609c4696407980ee01bc67f907919ba0ec42f585df00e208bc1b08c8921ea343c3198ae1100206c402f82d502a22044071807919e20e2414e85b71fa901e67bd82851e5501de03881510bd6177c1178361102201e40af807100ee06dc7da807918863e6c0c48c65007e05445c4805f00de33e40088c1d0c66022c0bb802d02f2021c66a835504a604e409d8ce7071242e41388d1682770b4c06e8f7b054242b209cc07900e2004460e8633011601dc0db817280f301dc03881b71f3606247da81510bd6177c1178361102201bc1d8863902ae4364213842500f243240aa82c9027204ec0e78263207a0d4c50641cf80e201bc03b81b702ae18cc045817382ee006c77e413b80e208bc03781510bd6177c1b0881100f2432419141398c72432416480870c6632046298c3318fe00fc06e82a10276286c1d5809880f301c40a885eb0bbe08bc1b0881100de0ec403b8157036e3ed431d86390eb20ddc143407780e205442f585df045e0d84408806f076201e41258077196233e415c81511712069402f8087102218cc1aa82d315d62b842138fd5053a0a141c48ce680ef01e4125807100de04e404381510bd6177c117836110220ec431c90d9084e109403b90c904c6055416381cf03c23d8406781f502e632a46568353053e))) (q (q (ReplayFast.packedGroup 6 0x1bc06582eb1bc90dde14e822485d7039c0708ea3035a020c169808900c2102c32f86ef08ba0bac06a40cb80a2032a09dc22f05a6421c0378077069e07bc09d853d1aca391c72e825507560c4c6f386ab1efa40ac333828900a203ac1bb453d83de0b4c1a7853d04aa35141c08693051a40ac372453d83de0b4c1a783130d561abc815869f051a0a241c0829d053e351471a8e3701c214f438581a71ba637f486f86d782063dbc33bc6770cab052430f835e827707bc169834f0276359412a83130d563df4815866705120a7436d840b1bcd04ee1a7813b03de0b4c18986ab1efa40ac333828d05120e0414e8d450db6102c6e9435d81fa0782191c35d0bca0d92117c06f00ee0d3c71d8e871cf639fc1c082db045e36c4150828b0d76439c349422f9c763a1c0d68e7b05b60e0473f806f00ee0d3c04490871aaa03841178e0f00ce1bec72c83ad0caa1b9c3728de30dae40ac0288103051a0a2c0f481ed053a00cc7348323066e097c1b846fb9c7606b41c087410df6063c6f146fb9c760e040d6874102f20b6c07e86fa8e83039c16d82b90e7f1aec87383ac86ef01741bb465583461952178c2d105e1146e16d851a8647007c191408181023f9204cc08101310f0e03083c28b5701842d5473980963c4205ac0850169078616d81e08e6f0b5417a472d85be2ffa395c06320c91ca62308ffa8e3f015c796471796ca2da2386c06b10191c2e0d290528e130044781407380ba01ca2c0c5f90b0105860418160846f018411b4289810a0a220b1c08302c502560408094880b018c20241658106059211ec061047908e603082388477018411d414180be050209fc05f027d025e0408096868717f41a144b18bf612c2257c5fb095d12b62fd84ac851b02141464431810e10c2255c5fb09550a2e042828a8b0717e42c1457d8bf215f22bfc5f90afd01d603380748e0b1dc43b046ff8ee21bfa381c7710e7d1c063bf8708802b1da400a46d78ed21b5a352c7690d491a063b486808ddf1ddc88b464b8eee192a370c6ef0dc11b4e37786d28d871bbc36146978dde1a5a37ac7390e6d1bc639c87288dd71ce438f46e98e721c5a36cc7390e191b5639c8702878b1d6c1e246cd8eb61d3a365c75b0e911b1e3ad870a8d831d6c38046bd8eb61d02328c78b0ca11ade3c587468d4f1cb435346b58ea61b6234fc7530d3d193e3bc864e8d471de435146378f0e18da358c7850c6d1ab63c186368ba71d9c2e946a98eca174a34dc7630ba519463af85d2878b1bc41e240158ca20052327c64f0029192e32580148b33037c02e85988d270e040d682db07590c4e03083128d1f03fc02f8fb68c87068c321468d81ca1a260248fac838711b40e1468580d24232316c61b0c5919fe0468f368cef015c79840a78112029a051c08901450d2e301834a848301a41204439811e10e2124c069049109160348244848701a4121424780d2091a14dc08d05350a4e0468292852b023414a4675811a3ba214cc08d05310e463198390897b180425e414780ce051a0a6c0670299053e033814e80fb019403e40a18112028204fc089013d029604480a48297019c0a5414980ce0522261c601098512fe30084be8977180425d44c18c0213021a4c60306910d36301834c8c5717fc315462f8bfe18ba1c9c63307250e3e319838e82e3022c0b8416f811605ba0bac08b02e91036035840c881f01ac2074673884201ba338c6031e3d0f3e1e78f168cd7013c789466380d23b6a329c0111851155e0088c26884f004461244238022307a1c4c011182905de0088c0c8197063c21340b788b218fa03bc07701963a1c7588e471d460b4c04181ef02ee397407180b71b6e0a8412982f0816f3ac40bb8e5d1c8e068c7518083203e35941d580b71bcd0bc65788288816f040c028825501c607bc169806100ce051c0a580bd03823afc211829d1ede05e407182f10cbe198c3bb87690ce61a7405b81cd08ca155c1c4442383de0b4c03082890d6e1de433a80b708ca3ae477f84dd1d6a106475e43ab834619da1c4cebd09ba3ae20bbcea303de391c0418eb105a619ec6f381771b6e0374150803f02fe42ca0bbc67b1bce391c0bb8d6500723ac407080fd03723a8c0f7808305a634340338147005a006c21381791f66197c33087770ef21ad433f8289022e0a7414f8337045a39c20bbc0e72005032e03b8389019619c416a8177075638ec6a28da31c8638d412a8081054207bc14484090a2d0eae0d683ab00c2108c6ad8db51cb6038412a803702fa166682d80728847020c16a838103de0a342cc82550845166616a8d470b3234ca1d5c08305aa39ec6aa8e591b620e04070817d006e0a841d541778ca6390c6da867b1bca05fc73d8d5b04aa038403081ad010600e416a8fb30cbe198433187770ef21da4339866b0d9202dc04b82f5087a11742dd81768ca719ec16a80850ca6374c71d8d451b4607bc15082890d721da4331840a8ca7021433d82d5035a0e0434281ef051a1ae43b486528d0f34e40bf8d328d0b02146d88de3054203f40bf828b039e058233dc1b90cf3019c7cb40cb8712032c338ce451cfe16d6750808307020b7c0f785b48c87020c07e817b02c1032e1c480770196390c73d8d5b010606b403082550ce2396c33b8de50206014403381470296070475580d1017a038416a867903a2) (ReplayFast.packedGroup 6 0x19a234ac1ef05b20a2435c90630d23092c1bbc35106250d1e09c8179016a0b640f7808500c20ddc6b28d33070206b4044828d0d7240ac7eb90cf02be117469f8067068d0dde05a82d903de0214030807700ca0ddc6db8381035a0a3435c902b1fae433c0af845d1b3206e406a83930f590dde16c81ef214e41cc14e82890d723f5c831815d1bde0bdc0af80791c12093c18942f78ece386a0aec3030d1904e60bc80b500ee04e41bb8d651a660e04853815d1a9a0bdc1c9824f13b50dde1bb86698e7215121bbc1790cd107960d681a31cb905760bc9073013e351c028817b1a7104e603b80cf05b207bc042806106ee07942b381391aca35c41c081ad08d2057209cc077019e07942b38def064619a46db8dbf1b3204e4234853f0e5919a6839804905ee3eb21bbc2d903de0be41bb85d79b6e0aa61c081ad06a20aa21bbd0a720e635346b2824f02790a2e2e1863e8503159c0f340b58502355405a8db101b239ec71d8e8705b60e0414583770bae39621bbc2811aaa39ec74382db016a36c406c828b081639a401b8e3b06ee1a041258669012e025414e86911bc610f40d6805d0106337466d80770d2a11741de82b9a1ce0ae234ac0f3090e12242e18f068d230ddc33e80fd0276045c08c81e9066e0f8c112805b1d210a2e71d8e7b0502355405a8db101b200dc348807304ba39a471d8db102fe378c02b824b02fa396473d8e8707020b6c15c86e520560a3414581e918891a460be8e5902fe378c743865f0dc60ae6349834f0cf601e205ace3b1cf602d472c8e8705720a046aa80df07f10f362e2848c816b0ae405a824b00ee0a046aa8e7b1c761a440c78de300723a1c07e837703c219f40f481ed022e39a419b83cc857302d403b82811aaa05e415c46918502355405a80770573429c12e8e68816b01dc1408d551c7639ec05a8e5901be0ae43408e868d1314b431f468186ee197c0398003000a07821bbc38105b601c482e8377001e0a3215cc0df01d205e40bd90a71bc639a4028809f053a19dc16d8e86816b01dc1408e7b1c760ae47438d55016a063c6f180fd007207841bb81e903da1a44734868100a60af408b8337044a09bc74c43cd80a60af41124377870206b40b042b980ee0a0473d8e3b02f23a1c05acd55214e39a40748cdd19b60b6c1c080b51bc61b6c0288195058218fa05ac2b90d721a9401d81ed01fa0d0406580b5042a0a741ee809f00aa3a42140ce7b05020f346d88e3b06ee39640be80db1d0e0fe616d83810bad0dde6d8824b1cf63f7c6f18e8702fe00fc07e82db070206b409d816103d207b434886951cd21a0486a804d022e0a2c19b8376879b0a04125807701de1a22140ce7b079a0fe403b8e591b62036c71d817d01de08fc734840b05021ce46f143f987f201da140c1ed01fa01141a086a30cfa1a0c03886a70c860a041094787825a04d40838f2e8baf068c2eb478581de3c423bcc03f0ef11e0e262814887f303bc7fe43cd9cf638ec03b8e87079a36c41fc823f1cd10fe60f6813b07f10f3673d8e3b1d0e0e0403b823f0d1a39a41e68de30db6063c1818def07260c8c03c88a6879b07b416d80fd008a07841e680ca87e3016c1f8477f829200bc1414779854a032a351c0450682045a327c3ab07e90f8632e8384878b0f1434d411b8106018401a805100a601540398de51cde3a9433080fd03d60d047c586a30c9e046c1f082148cdb025408b86810cd91dde23a82828ee3040c0a3812b069e0cdc3b4c74706251d9e1aa868e88170a9420547658a5a12f23b1c4e105051d8623684868ebf16fc31f419581d6065422b80a08eb700c41f947598bfe18fa3a9c4cd0281174e37085d2839f05840e7828c8e9f00b411642eb85d61ae23a4c45901451d1e35786b506e11d0637d8d988e7f1bec69f470b85a2410414446fb86aa0c4c7c9868e8dd71bac35446e78e4214dc28e46d7834605ec01c85988cef07b401d828919f601ca205c04103da02548578288879b0a740bc907285e3021414f81ed05e10f2e07a81e287570f341e585f285870b0c31f422f80e63e3c34740cb83da0d0414482130d4a1ae203bc06f00ee0d3c11780cb1d62391475082db070206b40f782a98e7e0a3209dc17f06b9032e065822f075604ec7218ea31b6a396c0d6817d075e094c1548d5b006e1662154cdb51cb6390c0be82a91cde094c42e82711d590aa6169824d01ba01041548080875708bc129806f00ee08bc09d8e43019636d406e834f0756356c01b840b0b733df433380728b6b03d4243440b9d4636d41918d5b006e06e406e82d3069e08dc11d81e903d639bc29e8081053a102c6f2810300ae052430f835f068a08b2205c0dd035a020c16980610b723dcc205453d837205e40bf8de5020619da1d5c0ed075639bc28bc04d1e210eae06e82d303d60aa47958236827708bc16980cb00de01dc1a781ef0276368c15083ab051104ee0f782d302760eae35c906304a608da175d063062504ee146828907020a846db40cb845e421c0658eb10b6a3912065d087045e01bc03b813b1c863a8c6ad81ad0196396c1d58de5069e1c2c70b8ea301c2095416982eb046e00140f5859900e639bc0bc86670dae195c14e851685d70d3c3858e171d46038412a86af1efa3ebc34f86670d8a072c337851702f239bc14e86d681970c8c0dc806719de)) (q (ReplayFast.packedGroup 6 0x1ec72841398ef2059208bc195012f18fc03ac2c10e91010600280b5012e010408b813900ea34cc06d8d46822f025c05a81ef000a02b40ab815c80eb07bc05680d707020a3435c86bb20c6439c1bb824b00ea01e434940418082025c03b80b503de0014056811702bb0aa46b24117815a3f7c1398ec11fbe092c08981ef07020c9414686b920c60d1c189834f0cf5010604b8113016a07bc00280ad01ae01dc08b80410bae01dc05a8005015a025c0bc90a702ae3534127816082af035c0288f10822f05e415c81f71a66045c0b041399b6e036c72e4097816a07bc03b8005015a025c09c815d047e07940ab80fd03c2093c73841e58396379c6db87791ce1072e0f7815a82bb01243348de71dfa09b4738813b869a424209ccd6506ba34e204bc179012e04ec2a290a702ae05ec09c4157849e377a09dc097049605e40f782b9022e34cc6db8efd049e013409d41178496429c346824f1a99025e0b08117047e025a08bc1ef02b6045a04bc16102f20ae404b81571bde057409e8db682bb0574839416183de35940adc38106a20bac1464157854e1cfc3a0804520e6046e14e80ca822f379c0bd8e5c812f07dc69c400582b6025c7218ced016a01dc1768ea305be06b412b835102ae079470b8e6f1d5a09bc00282df04ae0d440f28e6f035a33b417680fd007201cc32f866100e23ebc81c823703d2045c6da817f02c1045e12b803900e619847c580fd02360af4853822502f20cdc08b40059bca00146da803700e6197c33080711f5e40e411b800f0396058604a816106f23b920e5c17d1cb614f433d400585be095c1a881e51cde0af485386db02f2396c2cc81cb000a1a74831823683cb07ac3378f8d046d07361938f2e82b701dc04b8d5b016a0734127815a839b025c75180771ab602d40ad835105be07ac11b86af0d6a03bc1b883410e7237920adc23f1cdd054e07e86a2820307fc1a140978202025c03b80b502a6391c12b8da3006e01cc32f8faf06ed054e723815304ae069c71a815b0cbe19bc0398e370072429c0c78dd282b70b640f78faf20ba0c4c1d2828c82a7391c0a98e3504ae03a416c81ef06a20c4c35586af1efa40ac34f86670512072c039829d02f200d404f41539c8e0b640f7825706a20c4c3558f7d2056199c1448073053a00e436d8dd2812f01dc07b8101016a095c04b413b9b5a04ec6ef41198382051a04bc101016a0b640f7808500c201dc21481cd035a07941bd8db7006e01cc32f86611f5e417481c8f8b06260a34144834f02a6056c152867b012e192c7388de7087a0ee408c84a507be0fc475a437b835a342c0f282d903de021403082ed0122102c36d8de701fa00e4039865f0cc23ebc82e864b1f160c4c813828d051215e430b838306f6054c08c84970ca21afc35182b0878b064c31f41cd80ee02d4080842905b207bc042806108060ff414683810706342c6db803700e6197c33086651f5e1bbc81c8f8b0d3e0c4c813845d069e185c1e28de70cf639740be8097039a10f42aa848b0b8a3b021e2c07107890ff616c808500c21ae4815905920c6433c039902708ba00f401b83fd1b7215346de440380ee02d4080851b08520b6420584031cba1b5c6f38051013e05e416c808500c2072c2cc869d0d3200f483186ef1d6a409c22e83fd0a9a3ae2201c06705b207bc04280610db6379c07e803900e6197c7d786ef0c96409c22e83b908063ae420884e108d23afa28dc2d903de021403083810d020a340bc86b92056429c82c9063219e19bc039902708ba00f41fe8e730a9a39d21e2c0fd02fe192c0b18097023215e4201849b07be0f12214c2d903de146c70d83810d020a340bc86b920b219bc0398e09006e10a228dc2d902ad10a68538d9888170a7415e86771ce10fe61aa8f82854f1bec7044139849e395a080c07701ee02d403b81011c8e351416c813902f23ff46d1840b02cb08fc71b413985b207bc0b28da3047e38dc152813882cb0b640f790a720e638dc14e8139849e0a241a882ea820302d416c81ef010a018403b81390a6e079402083f9184635946a3838103c2146c214828d02020a9c0e686bb20563ef4867877b0dce05921fcc2d9081616dc16c840b047e0fe472b404181220b640f7817902fa15146a38e5d00960e0414686b91fae1a940af8e010a9e01d411f812b0496395c19b8041054a084a29bc2d903de0ae429b8d65070204ec372828c8a6f0b6420585370b6f08fc738453785b207bc1c081e102760c9414680f90d72418c1a385b7047e0d3c6ef831304963f7a15cc09105b207bc0bc817f03ee35943438381051a0ae435d41f783ee379c0258fdf04961bec70d81b90ee10d1e6e38fdf049601e41894139816a0b640f7808500c204e41a381e50e5a35946a38381064a10a41468d3f039a1aec81585551f7a433c0b285371ae23c9c2338d6a8e5b3ff46db83f91b550d1e09c80b505b207bc1a38d650702078414680fd0dcb1aec15c8d38868f04e405a82d903de1b946db838103c20c9414680f901fa366435c85b71b1e01d4831834f068d1b9603b8049016a19a477e82731d811a461258fac8cd30b640f78381051a1ae483186911df90d1e1258312827302d416c81ef010a018409c834703ca19a46b28d330702022414686b920563f5c867815f08ba34fc03380d5038211a46b846699ffa) (q (ReplayFast.packedGroup 6 0x18ac0f1848d0a9f17141db45198dca1ea42e980c30172009c00c81e3025a1aec2a74079818e030c045881d0a961bca002c6f70f52174c03c86950f821b94047808b011a001406180b9004e006428c872903c604b42a787948d2b1a5438587298c5a1ef2385c7a1050a030c05c80270032078c09686430a721f8234ac0c30172009c00c87f5103a18b40f1812d0d2901e638585310dca1ea42e9808f00f21ca439685b3104d1cb6212853910351ca6417853910551c2e37b870b0c5617fc343863f0b6e1c662e083b08e17186c40e8539103d1bde37b870b0f5116fe29885be8e17131437285d3018e030c2a883a70df7387c1aa8e8a8def1f0429a87c48de70564373cdff06aa38f2372c0c5005209222dfc0c70172023c044802b00320fd422d85bf09191b6e18a83b68daf078c1d946bf8a120dda334c7a90f421afc2e986d70f2a17dc3e083210736022400c808b02b218dc33486e10db60e1c152835106a60ec46fd85371bf11b6e1908d9706a60e1a104c3a704111b5e34187c48da31aa437484aa8d7f1ea43d085f7073619643b685030c1a189a35dc1590f811ae618783b08d4f1af436846678112023418486668d07022404586828d4b044c0ce466f8a4e1414153454f8112022c337854e8d470a14334469d8aea15fa34ac7df10560a14321c08d0c861a540be817f1ba91a563218089011a36140bd8da48d0f023c03746838a5607740cd4681892a12b233ec7950f4a04543dc46778da61c62337c66f06b237146fb81831b2d19be044808b1c5a372c0c18d9a8cd30234045838b192a1972333c59f0591198635686bd0af9192e10683d08c870224046808b1b3a38bc0c18dcc84130e6c104454f8112022c2a6c54f0a9a375c0bf8da68a9f153c7184617847e0eda2ebc5390a3d174e01380c3028d16de06380b9091907860f087808af30de4255454f9b9e060c6cf454d82f605f46c4454585d20804121453d9f1e3e0a29bc2610781148617381f904c2090a051c0550145146e4f583e513c5082614283e0840f081c10485f289373b6427c85350e461cc42ad449783f20994121443188be0efc202909b0861122e2b2855081e703cc0dd80d488bb11746b182571d051176129825f1ab1115e1f38f1a885315d42c0441180ae04c2205c05f1fc5102616882ef081242ea0d7c0d3018206ba201c1bd0216053a1fec27f071d0fee16083f781d2028a1f8c3b3032218fa1f7c32f071d0f7e298809d033d0f761a98e1087a315cc2bf43c58ae640ca1dcc5270c7d04d629384ba825f04d400d812e874b12ec2f18f48870b0fbc00f83f687071ab432d85bc86f703ac05143798dd21ac21bbc61b1e910dc629c855a86bb0ca41ca43578e221cf42be85cd09550d1e1948348864b187c27642f78c3e0d82175c49d097d0ae635682a98d9a166a153c49d09790a26301863e84db0e442ee863e844b07741d942158e2214ec109c7310ab107fe29c852083ef054c0f4c49503cb1c940f0c7130959076e34b863683ab08740e64125824a13020e7c4ff095a044c0cf81c50ac1072e2ea863e832b076c0ea80d48327049c1a5416586120ed20b1c77b063e412c1c5416186520e3a0aec31f0715056e093834c816b0c0c1d84079816a01e41aa8e8682af15d42cd4153892a148a09dc0610df2403c7be9011001608e208dd0390de5045e0dd80f50d4103be02f84cd0e521bdc0a040cb85aa0eb205bc52b033d012602480a0816b01e470d40af8b42116a054c26f21c5025e1a98f8280ff03bc03f4077820a06dc0c4816e80eb089c114832b069101c614f81ed0e1501b6041806105be06b405740458a5a3d6a020c52f0c7d00561e983d10be500460778738800b01dc05a800501ae02b40088cef19e200546ad80df01b2396c6da80cb19e233bc020806d1cdd010612881eb1bca3a8c1a083510e8e08da00ac011000a02a405580ad016a01dc00a8e5b0082036c6da8cef01ae012403a8cf1016d010672d8e4319da01846f2823f01fa05ec73781eb008a054c1a0867d0d0601c47d7864b0d4e190c0b1849b049e07ac11b82390af2084c190839b06a20d5c2e98384802b3fac03b80111bca08fc09d8e6e8023001406b80b500ee010400880df01b200546508e351b46025c6e980cb80a2045a05bc1950c7d025e12b8e4700220d446508769068238dc036d0a700a6064c04b4015800a010406c80ad016a00546db82570395005602080b504ae0054002804101be02d40f780ad00da056c72e406d83de1b6c14e82890d723f5c8318313069e19ec03c82f6802b001402080df016a07bc05480ab015a018403b806d1cba376c1c080fd00720a340e786b902f2418c00a90a70772395c128902707f604e472f406d808202d412b80050082004405480ad01ae02d403b815701fa00e40e5806d016e014c7388341069a215a05bcd0d015a035c03a83c5214e027c08d8e7080db00e40f7806100da014c02a8e711d6a0d04065829d016e05e40ae86a2816f343400880a508ae02da036c03903de0184036826f1ce20d04065829d013e028c0bc84550d463ad40aec67d0d06192c35383dd042901b603a8d0d002201b413c83c5214d055e0f7815b1bcd04e62368f228083001405a80770082351472381391ffe368c06d8e351fbe08fc71b82a50d2904e60568dd31ffe368c09c824f1c6e) (ReplayFast.packedGroup 6 0xaa4393426d8c6609b2616c36f10d5306e60d8b3898532f5460e4c2787ce3cca1f0c98d063e0f825ffc65917fd30965ea8bf78b4e2fda611cbd50b4e2e9a610cbd50b4e2f0260fc5fd022a078260ec5a715a9058e2fe8163167d306e382874c98330bb41664c1797aa169c5f14999982e0e844cc4c1796ee17f45ea498987320e844c44c1586d62c72609cbed06d62c7a608c4f31209303e1cc83a11319303632c8c0b8eda1d1a604c967073a2a221c5c6370d5a1b84366838a980f1c0c6014c0587422672601c3e7085130061b6888c97ff1db43134bfd86d60dbc42c4995951a0e844ca4bfb86120ec204cc20105d20a6a021cc2f18a2017c6398c6318ce316c6348c0b036a010c16f846501b2026215cca811596257c15c8acc93070e641d0898297f32abc4ad8a7d15660ae62fc8575073a0ae25eac57505710e2e2cd85cf0aea0e2c5414b8995060e744b04b8789fe13c455e4b83950e0e744b24b6f89fe22923d0c52b0f41020606e808082ab095c0aa40ef836603ba0fac2d303e92da6078873890570e747ab47e585d21f923b8c82710551cde3008770891706ec24540a981ee02a204bc1b1012d1cae071873685bb0b7439545e785ce179a5a8c0d1167731ac03747e98a0e1fa233ac2e90ce92ce62bb859a966f17941c74b33865e0d7a578c20f0afd16e62de81c505da0eda1d2c63d074903ee1f2858281630b9c12340ad83f2091201cc35504ae03ec01c80ad1f0602c405585b9047502b601c82570d163c847be8665047602b40394aed8be20d8a573c3290721098613090bc95cb03ac052423783d6093c11b42d983de0b62571c39911212b861f4842894170e841d18a0a94ef149c25e4a23925623bc1f488fe81cb07ac16f8236809303940244a1b83f608a2506c4ff1ea519fe100867e93d70b7c1a885aa93c703b403e45ed81be01ca2f3c269048d17660fc8248840b17842ec85e70bda09a410282e70485013e0278f10930315cc398873d0af91f6e2c287da92e714b42604945892a12aa3bec77d0ac120e62b1854a906f15a431f42a78a5e0a9a419c5150a2620be296849d098120b62f885e509d920ae76384191da1209e20a84171d95207e06680bb08a6207c24448259ade104c6b448098b3e18fa339c4b71011109e0668065004a31ac0f9c673084d07c60f981f10ca1208e3018eee90430b7c847417b82f638cc0bf8da882f7060c0bd8da0903f009400b859d07e52076108858290371cf438e48118ae615f2407c1c51e952026012801707e9201630d862a8fe7124c25547ed8c3a1fd23f5c7ed0c361faa3f4c61b0fd11fb63e187eb0fd213f43db47eb8f8613dc3dd47e980d6019c24e84e88f571e5c40487a6879b01ac03380651aea35042648d6c86cb0d94035806900ce01943f984e5079a35d46a08d571ada0d542648f4d10050f361b28f4906ca1fcc033806b09ca033405d861d0c620f343d5858909191eae3f587e90fda0ffc3d543cd819a02ec034825704be0f3474047f3819a03241bb85508dd708f47c981408abf161476943658f9a157c31484ef00d2019c01280170dd6141c3e187b70c1e156439787890c9216b41b287d50f4e16243cb87c907ea08d41f383531c191bae3e6855f019a0324035806900ca154440785890dd6355c74a85c51d02097c3f946eb8abe1f3440785890b8a20143758796901f033405d848c8f5701ac03480671c4a0d5474a455f89de0334064880d0f4e1ec431585e50c361eec2a887c300d2019c37d83a70f560e441d98151038a157c39887bf0e4642fa406c61d0c55202e00b80230b4208b2404c2350f99201e3e6880587fe1eea400c12d06991fee3d3879706d21e8a3fac06900ce0c9c1b147f387fe1faa375c06b00ca094c12b8d5e84271d0410946158c2a1bac26747ef8926133c2ac871b0e5d1f961008545060a0a52065c1a701951f8614d87df865e0e423eec1eb0fb70b8411c47c58a5e12ea3e0cf1d1e451ee60d38fa08f5b081412040ff835603fc0a047a9820e0074195812a85b30b6411e47a58c063c323d0c19b016e04147af4795913a212c08a88f88f231e4c3db81150f451e2e0348243005203523bcc6330c7d1dc624e861f0be51d9e1f387578aea15f23a4c3e50af91d1e30386268e8313f439fc3e706ad129e2e684a70b011cb62be84410e531b643a1470b8c3e138a373c32d02420d2a35dc5390a39199e2d0809d0591174e00287290e16001439485d30dce20122e9c7cf046a001435d8667000a031c06287ad0d761ca401482410ba600ac30d82830e5a18a41d38e0b1d0a3a242d284c910451cb6046808b1cfa38fc1c08e8c8ccf199c37b47298cce20cc2d988348def163431546bb800a199c35d87d90dee1c2e3f785a50fe11bde1b687a88de71c0c3ab46e78b4a201a372cf1907a11aee41c880906da1fca351c089011a0c0c334c21d05890c861a98e66800b1eb43d4800506421e8434187950dca1afc2e980c70186022c3e081590aa61b9c33482850a7e208a334c08d011638e41a88e40864300143d48669105a1fec1cd86830fca0c840ac86a3106d001633480050fb11a562fd807986420822002c0c701721bdc002872900f2186c31585bf090d1466106858280f31bdc3de4005800a1bdc37287a90ba6146431680790fb9146637b80c7018602e428c87dd0c36)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2eba2bbc15716fd14362498704871b073c13f86330a621d64210838d0572166c2ba8bf6871b18cc29887590b4e2f720e7c38d0902236c147809d052211fc0e78b9f0bea2e8a0e7c09d052211fc21081cf04da2482148c0250521073e04e8829179a11fc3038bc709fe189c3b681cf0e7a17342bf8af1041627c418182cc82bb010c147815d08f2009463544818a6218cc3ac893687bf156c25681c502260f7a1c6c27f08420e3445084810a1a0ae44cd450d8b3615d460e44818b4e2b1a15cc09d0a6210843a886f102a6054423582b888ff14c404781dd08fe066c0b58fda871b0a3c13f88a1071a1ff40ae438d88fa14c43198759013a10841c683e104da226a1f0cad718322b3a1c6c5310c661d642108ac115922afc1c5c57509fe30e215ccc6b033a00bc00f81308523033463541cf8a621db43ba87110dea073a136c4950a62113439287230e261cc40e7415d8a62023c23c848104da05ac06a404787ce0e32021c47104fe10840218047026605744c183a10732261c148857513150a4624a8399074218d42cd874d0ea21bc428e844d0a7e26244c28ee10522264430387050a1a0c74277870b12d505760ae8c090b4e04ca0aec15d026609fc2108bf9171215d42cd87510de2113423e82b882bb29fc1ce895c8267303c5c14047808609fc210838b008e04cc0ae85fd17aa169c5d389bb136a2d2a0aec5fd04fe10845ea85a7179d04ce021838b04fe1084099815d134a12544c6831f0bfa26e41f0877b0e4214743228eeb0ae626f20aec27f08420572148c50902c7186c271415d82ba17f459f8b5f169105760ac815d0dbe1bc40a981628267010c1c58b43135e2e7c08a8bcd063e17f43c08f3d0686083c4f880b516e1011e2fe827f0842011c5ea891302662cf44d1815902ba1b743668b39174904ce023842104fe17f45ea8913092a04cc4c5831f136e15dc3078c1a8267108413f85fd17aa26d42d98b46808f09fc2108917008e2cfc4d2815902ba1b7c37881ff08fa2e8a023c91704fe10844d38133137e11f44d98291008e1132099c421022a26d45a4847908fa111c6358b45005e007c29c83e7026637aa4d3c4950bfa09fc21089a90b12269c49e89b9131a26f410783e7063e15cc3078f890b01269e24a8115134e26d60ac81531e8a05724d3c9a7169126a62e382e508d61f924d3c58913b62d34107857307ce160425789958dd21d0a1c5c04304fe10845fc85fb0ef61c844ca8bd507162a0c560815912c126565438ac512ca05640a947e5853600c463547e1892a13fc226850d0e4917d630385391e690a4627f892083d30d840c0c1bd021605c2040c0f50919010e4ca804308e2108413f81e90a520a4414786331dc218fc2fa85dd0baa060404085a704fe1f943f08c230742269a3f0c27f135226ec4d886070aea12542cd874d0ea21c14378831d02a625f40a887e093530e8408a8bd513522f3c24a84ad0e2a1b3459c8bee935313bc27a84e318411f964e083a11849020647e8ee1136a1f944dc89a901021d1a4d4c4ef09ea138c4d447e59dc20e8455c87e50ef52ae660684ef09ea138c5da49b597b626fc24a83a1022a1e043bd87130e4212b428e84ef0a7e138c5e147e58e4226d20c0c1e91dc21f94614899b1dc2169c0c049b59772054a0c0cac712ce2b5424a85750b361d343a887130de2054c28e81810a7e12b455d84ef09c51f9656e8ac512ca2acc30384950fca2ffc313876d0e221c8c61a47e589de13d42718ab883d32fa42fe8b9b0fca17f40f48c170742169c4da41e98b4e07a2286c713067e12b20f4c1e90a1a26ea0f4c5fd074204546128bd509fe07a45e74b9b8bfa30ec5d18bad173e26941d0877b181a1c8427784f90d762e6c1b584910e162c1261dc921187626bc1eb89be987717f41d08c3309fe3032619cad917b50796226849509fe07925f4cbe91336226c2d38c329873166c3a6876f0e8d30d60a98181095930ce5638ad5183330cc2264be995ba2b1456683d715652ee60a88390975715cc3304b7d89fa07a60f4844c96bf0f9c08a849506f212ba56cceed08992a3618d83909337169c55a47e598460e843f2450d8bfa15d45ea859b07421d4428689b09333082c60c49958bfe18cc224863e909f18ac318861b0a1d1f962d389a68ed7169c2d98be88ebf169c2d98baa8e2f169c2d98ad8808711e4021450d8de2113624a86ba87af125435d84ff008d0ad624a82b502a50e365628acd15ba125427f86bb056b3d0c25541f78a7e2ee2040c3e706ae1db2023c60703ed010e021844904d9010e635802f003e04cc1e48bfb0c6611c413f8421087a0a740a88171017a06f402382b5060a11f454685fd089217141458fad0fca010c427879517aa2664040899483ef1dac31341838e061d9a023cc6b005e05c40db81bd071a05445fd82910c660a7422682cd186a2df4635801f045630dc12585fd08fa31ac017801f02660f241eb83d508e209fc2108449008e17543af899901022d7c4ca8bd4810313f40408997133614e41f38ecc810317f41d0811517aa07dc5b640478be613b428687171972312c68d8c711a223404023818305aa020261bc4490eb12df661a8bfb08fa31ac017801f02660f244ce8b7916fa2d845b881150a720f9c6f54c3582a22fec13f8a8d88422a645468a91152a054c619c5750553) (ReplayFast.packedGroup 6 0x7962478746839f0f94414417187ce0f7a021c0430b3a2bc20a9c39f0d6104061cf804784223c6a021c1e502a6010c2ff81010842011c0b8826d15e105c62fd89b3135e25941ea8950808f05c4021c1e502a6010c21082a3008e0a940e78bec854b0f5c3338a52808f011c56942a394922b145ed8bc7073e0e2a0e7c5fb057229941cf8c3280872bc402183090842054c080899d013a2dc40e7848082a7054c3198c3715e109b63198eee82e317fc3bc8af10a6205c20a9c15303cb11ac5a14157892a15e20a9c1010bf610840f282a3054a0f842ba826d092a055c226851d02a62c9c0a8839f0fbe1dec5918641063a19420abc5750e4e1bc436686b102ae0e7c13f83ef14320c7430986a887c329741cf8afa854b17ec21083e1054a1d2c5788443129614c43bc85d513e20dac50842a5884213d452189ab073e0a945c985310ef217544f8836b162113d627a85db0ccf0e7c4ee45db929214c43bc85d513e20dac50744f589fe17ec3a384430eda28c41f4835687c317ec1f082b9149e0e7c3bd872102a605443ef8c1487c316cc5e542a38bf610841518ad715922b3c1f08575092a113413f872507de29ec3098a930e090a8e238842115e2199c0c1870b0e96257c50085db0a621de42ea82a309de13d42718ab68e9712542ba86070bf6113439287270e0a1b3418d83fd02ad1c2e55f89ff09fe0a8e2ba87470eda1cf43a5857f0546055a333c42115820f5c5654443873e26f21efc7570e2a12aa1eac39f15b10b2e19d8eea857317ec1ef428f873e060a136c5b317ad07960f2830908d610dc021c1710086199a0f2c28f03ca09b45bd842102e2010c04e82cb04162e045ba844d180e1c92136c26d02e2010c3338305131109b6210817100860274333826d060a0ae20f2c42103ca2dec5c08b75089a1c9439387030d9a055c13f8b5d13162b820f2c3d516d612545bb8b590a0207921eac5fb09fe0f541efc7e115b10f565b6857515d62d5a147c42107aa05c41478ac9159e125422685390e4a1c8c389873116de0f7a147c42102e202741478a9087ab11c4210843907aa110c56b8aa915922b3c24a83e103ca09fc2778987170d110e44d84ff152a15d4221849503ca2a2a221caeb153d0e2e27f85fb181907961f484ab0e2a1af436386cd15c2110c0ab820b012209fc1654101967a26142fd8421134604541d081e50c462a1c080847d07161c2c10887810ef63cf43908343063a2c7c2268b168e17108459f438b87162f82080c43708720404069803105290e2e5e6842116f907964d183a1022a17ec238842103ca11f421b84390e16034c0188295138204020f2c5fb140e0e2c2fd81e504222ce63c08f3d0e060d0c2e7857e940f2ce45fa49a38bf610845628a0713460e8c23e877b159a1c842264b4388fa10da59fca4916fa294a0f2ca4903ca294a59ec17902e22bc259ccbcd03ca2f8259bc20f13892ae614a838e930b05e45788171157211f41d08115166e16cc4c2842114a22df45234b37884216cc5e58b7d17bd2c9e526844d14a92bee2fd8be515b22f424c2c21107ce261255cc17915e205c455c8183074616cc5024ab982f22bc40b88ab90746280a55ccaf10bf6108455c4af188d610da575c3e910512ae63bd87211582113423e8aca93b709fc0ab470b8742045438589da95270c6c1c74985822a261421447ff8ffe1d0a543c32f07de187433f835e94b318741af4a3f86a613422bcc5fb0af1285e2fd86ad0d7a300a4f8c9a907dd27861b588b893bf18744df49dd8bf6140460649a98cfe2cca0c1c5fb03061e023abc6bd0ead029e381857e80a7014c053444f889e1e02179c31d05e510d62f2862a854b0fa42fd86b10f022f5436c870308860a945704101822a0e842fd84350842276c4d4810093b717ec5198a5914ca0fa435886e9096212bc27784910926058c51f49c18202024c35886d906d6110c1f483ef164d04065ca83ef02011c2e08a83a10bf628cc52c83e90d620dac3748a17096212bc27784f509221c2c51f49a9812626a24dfc5890c5526f610887e4936b15d433049a98d621b641f18442934f17fc3bc410194662bec108831d020126961088ae09347281c1d185fb140e2b4c55283e901261ac436c84429323014c050498d8aea1d224c5c20b041e0b1c18289e0930b1d0c3a286d30dd226141a1498986de277a4c3cb3709c526162e884ae905315f477387468fff1ba4258474d86ae302a227c7030e910de61bc84b083c3124c0f0417180861d3422782c905960c141c78393066605c4115474d80861d323fec15107251f962ba90308e9b18cc31f85dd071d1b7e296844708d612ec24f8c6a8dbb023c76e84bb097a0f2408f80328c8b11ac63546358a0624722facc05153115de0178c6a88ff14ec5d841718036007c0b880d118d5049629683ed02490e362fb85fd0ffd057606881468087010c298809d02ba0e3423f8f5f033a104409882cd003a0b9414d447f805a00bc14d80d318d50e3606780d10fc90e2e6198bec85730dbc4ee428f84da2a4a0e7c26d16f10576021815d039e0a3c15c85a716c50ae614781cf04fe0e2c15c85a7084215da1c5c5a716e50a461b58aea851f0e340e7828f04fe1d7c04e829108fe0274210838b0572055c2d3826d17c50e2e2d38bcf07162f221c6c1cf071a18cc29887590b4e)) (q (ReplayFast.packedGroup 6 0x2e3c2ed8bc08087058c07382a30a92010a048c4910571010e0c5852f0086245c48585f90ef61c8485f8ed90ffa054414b827f0b9e024444340438bf218cc2ba80430b4e26143ab8297121a176c4714043920617e435683970d7a0cdc54386330a76169c48c85db00861ae44f28227055610a473c843f0b2e0abc43f42ab841e10820c5c2ab0bf22a1c32c871d0f1a062c48584f18ef61c8485f87fd02a20234179c7071e7d062e5da8b17173e184429d818b09e2124c51f42ab8bf22a1c31985750556176c17989850eae16cc14b8b9085e717e435686bd05e628f45cb89a517190bce35c89e513d20fa427889ae855717e435686bd0f0215d454382ab0b4e1d5c14b8b9d161a125417942ab8aea17e454382ab147a08441e88bb28557169c5d082ab16310f7e18e86190e090aae18e86190a190a8e0b1863302c20a8c2ed88a10cce17e42ba89850eae0a5c54e42a38bf21dec39088a10bf215d42d38ac71576126414b86ba82c7039c54386330d52055c0b186c70a721ee408fcad30b4e2b542ed811f153d058e07386a90c362a1c0b183df0556047c4df839f0a4614e41518a390d9e28ca151c39f152a0a8a155c39f02ae17fc2d187790a5e0aaa291c39f13850f7e0b1839f01ce1aa40ab86330a62194431682ab855614e41ef821314710f7e1cf83df0b4e28ea155ca5f0ab9084e27e821282c7039c3548157150e148c38b811f15460aac44a411f8c3614bc24e8507105212f402c83f3023e0f1c0b1811909d10aae1ef82aa8e2f14e444c46d58daa1d0a291c0e70d52055c31985310ca2148c38b83770c5a13bc1098ab28e2f055c31985310ca21c5a291c5391316169c29146a98d52058444e87b9873e220a363cac1073e2912354c0e70a921b1c0b088170d5220641cf87b9008621e410786b910a921e629c86b9044e21e473c481990321c5c35c8857041a21c240cc5390e2e010c35c82271cf21094449481782c2205c354c6a91141205e0b086330a6219443dcc717073e297a363c1610aba199c1cf887e8ccf16cc56145db8a6219422aecac5073e2922291cac7073e292a0b0c0e702af0ca457385db0691039e46b8afb01ce058429185f90aba055c4c288da82af2d6c15a815716a515760738667153216cc54b42978ef61c8430890bf0d8e0a5a291c5230aba28b42d98a2a8abb17e40bc8a27130a196431b877b153220645b388170e621e3436187210422062c76c87fd05c6118c13f82ad055e03743dc855c944f17e41cf8a99151e15d4212861109323b6439287270e0a1b3418d83fd0b35148e2fc8b5b144e2d5454585750c2212641cf85231dd61b1e0a88a8c82c32bec073816081f7084407d42b58bf214bc41483db136905862fc8a9116ae2dc4514839f0d5a1af436340e791b6234c57d83290aea233421282b5065226ac467852f024e039c0a881ff0e4e1b340b0859a856b13f415a47fd8ffa42fa43cc42510f1297652e839095b30e7c56c4aff8a7214ec5db4afb8c6614c43288af591ba2bae2d388da95b33bb485f4ad78bf226d2048c21101211f8629c853b1205039e3f080e694bf16cc52f4aa5841a215a379c6f30b790f7e27e83e7092a0f7a551cac5154a1b3c5594a9f955e2a8c3678ac0945f17e4517839f042240c2155c3e709fa17e44ff8a9f0ab21cc439e87010cb22b8415584448d8f0f9421482111451199e1cf887682af1b1c54c84fd07ce199c0ab46c78d8e23324edc20b0ce10ad621283e9128a0ad438a81510d9a276c1ca4acb87560fca55fc01505051f962fc87e495730fa44a289950b052ade0688486821f043c0a5475d8eba156254ac6c710f1058613f8160886f11cc21b4a93894617ca52ec1510bad283e24a832909fe283c39285d702a22b9a507c713141e12b2527c7210a3d293627b88f2842b13f410a8f32941f044c1a446cf87c613f4367894493d32bfc1b489e893cb2bd41b489e48ebb1bd43ae49c3941e0da44e14a4387c615e2518c3e31e6528461b588b08d8f125421284fd07c612ac22086c70e29172e2e585788baf12542eb4a0788e2138a4e0c36f10b926f649284fd120126ce3228890935f124c2bc49ab81160e424d4c36b10e5268e3ef816b133b0524191498b8a722b124c4c329130f049c1a44985884a1d5a199c391072602341994965811602341c9416d82da0e424aac4fb12090cd652690bf14810cce199833500652546045808903392536454836910b9079e0f3819a82bb11c421b815d09d9191624088de8a471dec39090bf0a462d542128b6681cf06640ce80e703cd116e322845a876b0dac45941d983b20ed2414c49d0a0e12ea3f0c0cf1e7d1d5e3bd87210d5a1b340ff86bb02a217342cd827f07251a961f7861f135102462fe87810d5a3cf41cb8343055e0244352474b8a0630320b1c49d02c51c2e16b8f768d530e7c4434667873e28b2328c59d0eb1110e2fc84428c830e7c10883d488ff14e423f41638a0e058a2edc189076513d61cf8954891f0e841cf894c89030dac454444d8a0615fc224cee70c4d108610889c287c3174415c404395e2010c1ebc6010b3a14b43bc43d58f020ae679e870306860ae42c0438b8bee303215cc3db02261302152c589061e09da151c5b30bfa2e942218a368087010c578859d17f611ac2248c6b0ef200c42ee8ab906020ec2021c043119d) (ReplayFast.packedGroup 6 0x79e045808903cd1aa63b88d768d4b050c274869d82d2139a333c1dd046519560ee80b68c8b0c3c2e34641836e3d7a208c19f0336041420846138176033424344a389460f622f9c61f152513c627888de8baf14ec7a841e78172030c0f345d1817a2ada2cdc1bd0291165606790c28abb06f408581468a3f109c0cd819f0116147c082805900de0f240194523873e0e6450e451f806200b45a88f5e8a3b1304286c5f10691029e05e80a689e32704448416988ea3c8a088c169033206e408844d5864e1352271c38110b5135632a832289a30f1c240442988522752267c50312a9124608e803289030cac1968032872f01a41cb447f89aa17ca226cec30c8e3b5221fc46f090d10de6a184cd1add10a61d389d88843126429f84ce87fb13ec44b43e1913214fc44b43df8fc2244429f890487ab13f452643b588ba253442b43318c3a0cc2084c52b0eb1041e08381090be50cc6198835e872f019c19143938a0221ea19ac4fb0a0223ca179c90109e6243a151c8bd06d221ba08cc4e90232138a14bc48111210a3e2f28f4884ef09ec28b827684ff124c4f641ff855e3cba0b6c75f11f9047e08f893682c7293c3bd411f8b4e24e2053c0c10aa5024624981708087010c48e8043014e0244197832902a1029e05386a50546029e053809100860542053c987023e1a940488043014e054645a836b1139047e0b681ff00860244053847f0bee244c44e836b14262c241cf828e814f010c0488913141e23e2048c2970087010c0488329065e047c0538c131599029e053811f01220ca444d40a7814e047c048832f0769047e048811f02a2058c19789e082c7047c021893682a3024408f83291141047e08f80a70a060544053809106521c5c13f415d886e05720a8c091065e010c32283291121047e04880a7065e058c4d440a78086222c02185f901220c6c1948575014e17c4452852f0c81024617986a5023e02441da815085e7047c0a88091076a0a8e1f7867f02da268a08fc091023d0a3e24c86b10de20a3a0a8c09112420544048889a82a3054404882f305460d241c88189066a2194119876a866b0db445942f38122235215cc3eb09810546048804302a22b3a15ac05b07e60ab6018822883171e3c2684151930e029a048c0910a0605420b0c113031505460b0809102a2221c155c5f9073e30320a8c16102a2024402182ab056a0ab435289a8855b14e42fc839f101e0ab215ac6a50c890ab62fc8211073e18dc3ab86c3075e165c15642ab82da058c0ff89a882c715d4303816282c30244281816085531db4391828f9772147a0b0c16102a2024429c827f8e8e1dd437a909d0ab507fe1f7867f134505860b08890826f04dc191415183fe1a940a88a11012107fe048816111320ae40ff8a4917a608442b98f591dce15fa0ffc60702ae08442d98a4682c70844226415182c22262048c1610086029c1558091093a14bc2fc853902c60e440a881ff04220e7c3c086b10de20bcc28f41ff94ca15d41fe85a714ce0f5c51a8425055207fa0b1c39102a20ff456e85a707262b7c3a883d70de22aa421281fe81230aac053852f008605842fc809107de1f7c33f81511666178c29c816304fe1bc419a851f04220e7c2e685d107a909fe358839f051d058e15a8adc81230aac053852f008605842fc839102a209fc0b18bc3161e29042ba831d0c2608441cf878101223baa13fcabd217e1c9c1c786cd04fe0e4e56e85750b36169c212839315bd058e24c816287270f5c55442f38b9a0f820c5c3db098505864c380a70316283c0b08916857313e448142af84320884019416189fe05820c5c8fd0316029c15188ad06da21841c88349031208cc3af418b96c2029c28181618c0e062a053c043125a010c0538a55055e2b3c108839f17da285c0b040a7814e010c147ca650b662982053c161055e0ae419785dd0636010c053828f126d029e02185f915ba29ec2ba86131592125429c87050e4a14742d3842515be029c55442b982c20abc02185f905722b745ed839f0ef61c8452e42b9851e010c15ac5b315b50ab617682ac855f0abc08f42a3865205b415142af808624dc02181610652180c155867104160e440a885d70e4a1c0c57085a711e2029c49c42ab8086246a151c3ef0cfe27c430f89a2852f010c496429185222a420c5c9db02ad058e2fc81630aea299456c8bda82c7062c1cf833502c628620c5c7810d620f7c37890bf1635058e1ef872482c3010c48041578c4e3b9c34e411f80862492053c59d04d9010e05380431239029e05380431241029e02180a70086055c46a40a79102029c44d82110fc9039e2fc9030814f0e7c44d4043814e24a405380e70086055c0b18a870c66047c2fe86331226261447485a70a621944495411f958214e408f40a78086058c0738a8702c2029c2fc877b0e42245c0c5862d11f9062e2eb87d302a20bcc1c940a78aea17e431982b50ef61e0439080a70b4e26140c584950bae054414b88bb0bb622aa0c5c575145e14c432888fe814f029c108887e814f15d4053416181ce055c45085f901ce010c0ab81630c660ad435686bd02c2169c4c289b507ce062a14bc613151a3baa0c5cab50bb62a6a0b0c7671559010e0b180e70086058444e85fd03162f342788bbe8317058c0218161113a17f448986330eae26142d38595052e))) (q (q (ReplayFast.packedGroup 6 0x39418980e11b0236146c382b3015106be103829a8313119423081891b1904fe09f81af098d0b6e06880bd091906be0d782d181c603846bf800f1a6106be09f82d10d92416427181af1a610b4616d813f05de135c6c086631b0a0b4487e44e3827e365413482651b0e3604070877a85b704fc16d84d784ca365216dc13f1b020b6c263cd87075b09a46ca42e39b163bfc6c641b7837206dc17142db85b634c401d834f05de068407080730cbe1b8c0a28d8885c71a3c6bd414581c20b543c483ad053a0a7c0a242db835e04fa0a2cd8506ea19d209fc13f0c5e34c209fc2e3027e06e46bf80df00ba07046c98d8905de0684039866520b21a7c0a2872f1b0a11a416d4145827e06e46bf81c11b260bbc0d0814510c614ec0e842e3819e00ec6c0820183f2090a09fcd7b0c5e159c6bd82ef0342033c698820101be0b8c263813f1e421994039803b1b2a125c6c042018b6235fc6c481b71afa0bbc101820109c63612171cd3109ae0b8c01d85511b010b8e177856701be06841718073001214f2171c05d05de068406f82e31f81131e69882ef019e36442638d93037e06ec6be8d7f1b2a037c24b8567045e00ec6c042ef85de092c317c0bd00f90bbe0678d311b2a125c17745b1819e090a271c39509c5135e233846908c636346c984d71b1d025e32f8fc3012d159e1a98d888aa33654067849689d726946c442e385c636221b9cfad1a610bbe12e8d80835f09ac6ca404d8ace1542007cd95001e01346c6400f81da003c6c1826b035e007c7d6400f81da13ac6c089e30496362431786af0d6a3c841398d8706a20dcc6bd800f05de36421b9cd8908da06e44d4877e85df36240d8837309f604fa11ec2371b0106262388d8e801f06c416a800f1a6203840aa825f1b063fa40b98657075a0bbc17a8375053a19d46c280850b621932007c1891349002e0d8805f06b2002c808905120c6003c11e400b8012002c37547dd859e0b9c6c18d8903de0d6407fc23d1f2603fa37cc1a71b1119ae0a38d7a829f1314266814e877703d46bf41af835e3c8a1d5c4170ac6364216dc08505b64042143c069186230bc3bd80731b0200d40fc803d00660eac6c541898cd6159461880ed050e062478585db1065068e0d081a5034635ec6be84d902160522126c2cf05a20b4c6c28d83040209ac121414f829e35ea026c24d009a361a126c27313c5013677a80ed009e362c4e0804d1b0209346c1826b00f9093612683bb0b0a1be47be87dc938313144e089c31af5270626689c108de364a4e1c1b90292006c77a49c1898a13242668d910916364a347c68f1af926f60d081a9034a364c6bd846f0ac613642a849b5849a09546ca8d8100f634c24d7c4471b1507d60fa8d7a9357423c6bd43bb8b0a0eec2338404935313844d2c6471b25268e5ec84ec931726f448dc501123525467978f4f106b015c09645d9848e176413e482b90f620ec08a88708fc72b8c45f472388d21bba37dce6d04ba3562321c7230df50a16093852f12a1065e044808b032e1f8c142864283b7076c415481582920d82351c5a11ddd05f61ae86a3000905ee0bd817c8ff30cbc4d544e9893a1414274435d811a022c1ae42858ff220d41428814930f167c3ac4729888a1ca42c149858b8a164a106c20d13f52556280889492730dbc43346e5867e0d04372457183ba15c248dc50311ed242e7c4857c91e32294108892c8b8f02c42e34887836e406a020c6010081135e26b83ce8eb700743ad46f384ba097c37985828e9b0f8c3a6487980ba017c0318d3c8f131dec12d8788905318f416444498ece140422448198cde149c282881780b212ea3f9c7f309263d02407c52f09811ff659a83a715dd1fd6236840e8fc31624318417d9b1a37640be8dd08fa7362c2098d8c8ef700ec3bd47b98c020ee23c7c02d02551e3601583f28f134334177477b84b601ca3abc0bd01a21222204c36b114507b60f6829f08111d4e6c38d8105e236123a8c3511c091cbe10082e904811c9e17383188b37042c2cd4725809604c238ec22707820f0e193805706910036006801307851a2623485588c93040c0a54435886a3cba2ccc5f91ea6172481844cb824e3d3a24dc5e51e5d10fe1f38501079b11242c1438d9e2a281a199c0670666042c01941f1811a0ba406a418b83661d4a0c4c0f10ac610fa036c7110df900e62ce8688800700e400186230a2500e603687c28007033406485510f86000c01c806d8eae1f5a01cc7bb00ce01ac03484f90e4e0f347678e9b1c5237242c2803880071eec3a88365019a03242a887d70042005c38e87a306ca0e340108017025618443e184f900d23a6c0338e2900d63b3c265818b079a01b40d2836f2146000c2cc406d8c221f0c27c80691d36019c714806b1d9e132c0c583cd1cc606240c78e531b8203643df84f90c22126c2ad845f0e5e1e240f8864906de01b238ec1790255188629d87c2872f1c743bd8623072e18820c5c7251eaa0d540c5477b8fae1c743afc7c30eaf1c9c1b247518f861c9e29d87ba8e4b01a4033872386a60d44709471d8c361c743eb4721822a12c238ec7a30c3e0dac3d347178c3e1fd2383cf4f045507d61aa81f48a13186c28446cf8bf23d2a317c35101c90be618382f901a91426284862e8d9b087479746c7865a0d22361c21d0ce11aee44a836f10c1) (ReplayFast.packedGroup 6 0x9a4215407f80fe05ba055c13d1af901ee03d84ea814f002c072814880ff0dd406540639af606c44d5405f882e1064171401383ea34c2007c4890a521232005c0131b1a119c09d8d93034601fc02f8d83002636340078d7b01c6002c069807f00be360c0098d8d001e35ec07c80ab05a2361c03182e502823614345858502bd002e2c2800a80ff04ec6c980131b1a003c6bd80e5098a13246c8807f0316034c41c407f802636340078d7b09923644262813b1b260084013807f034a35fc08b80d3091501fe0078d7b00be360c1aa84c50216017c6c1813b1b2601fc6be80131b1a038c0108585014e16ac4da842f1b0d029e09d8d930042009c07280871b1e11cc053410b8276364c07280d30aa5017e09d8d9303560ba46c2808501c60b9c6c382d1001e35ec02f8d8903621bbc34c80d301f203940858d7f081606c42628ccf0a95042e0d5800f1af6034c09d8d930026363408584c50992122c6c8410b83560b9c6c382d1001e35ec6c481b105d23614042810a835704ec6c981a38316004c6c6800f1af6008401380e5022e11bc6bf80d5034a03c469881ab098a13240d141ab802636340078d7b01c603e42058087082a363c7798d8a8317008401380e501ae1a8209dc6471b11042e07180f9081503be2c289b5001b04ec0068404814f029c06a407f8216360c0078d7b00fe361c168818a80ff03bc06980131b1a042c6c18585001e35ec07282e51b0a36240f787dd06b201fc26284c91b26068e41c8d9081df004c6c6810b1b0616140078d7b03460d5407741a3801e35ec0858d8303170d540098d8d08ce068a077c0131b1a003c6bd80f90042009c07280d701aa11bc2358d9301de363a085c02d02160b446c382e7075a090a085c1ad001e35ec0c582e91b0a36241a9810a8317020c0078d7b0356038c02f81ad077a3c840098d8d01f200b40728249069e41440c584c50992364c6c8846f107106b600984671b19068e0078d7b0356020c07180f91f99042e0078d7b010606ac071805f1e5205cc3494063801e35ec01380e501ee362466b83591b0501861aa8d82802711b4185400f80261aac031800f1b0e0b9c6c18d8905ca36140df8d8d06a20b72009c10b1afa018c0078d871b120b946c2838105ce360c0f780d301c600bc815828d0b2e31ac6c7400f8026360c0078d3104be042c6be80631b120ba46c2838100c20b440f681a280c3042c6be80630026360c6c482e91b0a0e040078d31021a097c1ca82ed13b2191c1d78efb1b25003e0858d7d00c6004c6c18d8905d236141c0810d072a02fc00d8691001e0b4417681ed1b02098c1d789d88027018c05f801b0026092c12a837280270b440de8d9308d206b4030810b1afa020c0719011201e3ca47be80e5037e36342c287db0b56004c1a78405098a05320dfc06301a60c2a0dec02f037e119c0de8d8c837f0b446c481ad021635f4041806301a600bc3b18d8d0b0a27aa0d6c10b1afa06b46c441bd89c210320dbc2571a61018e0318d8881ff105c6c840638042009c07280ff021635f40d680631b06018404180e3036e3ca48088f7d201e06f426289a91b1a1614202801306fd06f64d280631b0601840858d7d0106038c0d681b71e523df401787771b1a16141a889eb046e26d412b8d811b0e08fc69841b7821a042c234846708c6364c6c68d8f09be0f3a031cd890042009c072806301ff035c0de80d480c7042c6be80ff069e36240db8d8d005a090c1258063035a020c0718021004e00b407284671e5205cc32b81bd01aa03d407b8d7f1b0e10ec065829d0d260dd41498d84837b11bc4d241b781fe36240a1802f050611d44d241a39b2a09946c040e381c60b3c0168243075a361c0d0c2d51b1103fe016824881c7360c16f8d8880ff0b84266858501fd01ee0d08d8d001e35fc23780f100fe36440d18563091a365403d85c51b02361c12c800f1afe17146c380e305ae119c03d8d810b7603c4031806501ca06dc6c181f11b0a021414f8f74836f17146c382d700f6360407881be80ff36540d08d8d037a361c03f81b6837b01ec6c080f108de06846c6824d037a3da4125826b1b0606fe0078d7f03d6038c3ed86af20c61a7c36482f506fa15546c481a703a106f60d087d2836f104c6c541a182d2007c77a415f9efa0b620aac01f1e45002e0058d88827f07ec159829481cb36540728d31001e35fc09f8d83186230bc0af8d8705a6038c0aa415f81a202f406782730b8a0c542468edf0ead055609f8d8302be364c0c481a1010600246be81bd1af636240aa8359036d057e0af81c11af5057e0df8d7d1b1204fc6c1835902be06de7c9813f1b060394698807b047906860728d3100f6360409f8d8300c206847948f7d027e360c6c48351046d055609f8d8303420fe2072cd891b2a04fc6c181a101a202f416f80e51af606f40e081b91afa364c6bf808301be06dc6c385c502aa1a640e885550919055609f8d8300c206840aa41b781ca35ec0dc8d7f01be06f46be80830382364c09f8d830342034405e8255036e07442aa848d027e360c16f8061034216ec39587230d8906de0728d7b037235fc06f81bd1afa020c0e08d93027e360c16f806103421a640aac1890ddd039609f8d8306b20b7c0d080e5036e35fc06f815481cb04fc6c1868b1efa095c09f8d8306b236540d080cf1042)) (q (ReplayFast.packedGroup 6 0x83c2c0429386aa0c820d9c1a90366380a148c3551c410a3e1cc8942851b0dac44a40fd8abe3a7a06ec851022a228a01fc03f01ba0a8407e417f83720ecc2ca40fd81fa05fc336428781ee1232036c4f31e6601b420d42818ae61d22139c4f7093214d430a426d913613f444a423b84761db212dc0190f1909564bf83a712d908f677d823c849b23d408a88988483127409a423d893a3c0409a423b8e221a0211cc26901320b1211bc677068506be2f285dd0bd617c40d7420798120e641d0898e8073180401c41bb83760a02102c6330a3d06c629381b0815314a405441fd8a5a0ae20fdc49d103107d62fd86d083e314bc36e41ef866a0bca0f6c29116e907ae02b81fc83b7178c57641d18bee1e047a987030b921d220e1c6d51dad07062cf8040837f010c2d0826c837b0c340ec41b78d821cd20d8c50b0979062e0c58c2682c705640b141ad80c60fca0d5c52b0ae1069e2d08778834b17e42b9844e8343124c521418b932a15f20c4c3a30f0105ce280874c82df08441e841438afe1a9c0a1415f8746024c77182b0829f0f5460888f6828b14b425d4143863e0e641a1403b8c660cbc01d87de82830a3c797413b8a1618c2085c06b09a103e62fd837881df03bc07c89e681ff0074016812c81f30f8c28d40ef87ce146a072c84d11f6045444f4051833601440cc40d7873a076a065c051014102ce00a840c815b0f942ba872c81571bec12b824f1aa102a62ea85df1e19029e016801b0451025e2968650810f16742a040859582273c4ff864b1585020e1f6897280ff0f0c0e6407b864e3cbc17b8223028600ca039c5a1059901c619381cd1e9e0ec41af80570a6d018e017801f025501865d9853b1789017e57f8bc8809b0dbc451403d8d72163a01dc5ff0c3a20347a68a5906c20ec4102847f0b3500ae13483b08027221c1d8400f8b3e1684244400d81ee3c2a005c39b1501002611181290695001e45483a7117d00060078d87034200042318d8f08ce0182000c0070026002c03d8d310002096c12a804d1b0207e46c14001800e035c03d8d31001a35ec6c481b1000220846c14001801601ec6988001007636040fc8007017e135c1204001801a35ec6c481b100f634c402e800701ae3f040058d89001a35ec0428001001236140158d8103f6013404b803c809b001c05f807b1a62092c12a82411b0500f600380d700f601cc698402b9b1201ec6988009001a35ec0d8800701ae0d4c015400b80163622015cf831f1e1dea005c0070016004e07b8d868017004c0418d7d00120d3c0068d7b0362001c03d8d310016039407a8d7f1f06428c345817902e601fa009c00d1af606c403d8d31069e003c3268d86801f03dc003400d800e03dc053800d1b1a13746c8807b00be34c2006c07b1a62361c0078d83014e13140068d9309b203fa006c2d300f634c412a800708ca00340d483ba801b001c06b85850019003e6c380a7000e035c05c807b1a62002c07281470c3e0d6c12f800f0cbe0a1a007cd871b2a1b8c072800b028e362400380bf092e360403d8d31069e001c0a286f90775001e0038d8d009a003c0158d8305a60b440318d8f010e01ec698805d0026001c6c682551dfe362c01e8fc0809b362423680e5036206d40d38d7b1b2635fc270804c80c7001c030c4711b19004e007802b1b060b4c168807b1a62095400980631b11004e0038d8d001603940a484e10312364a003c00b01ca001c0598012800f002c0728007069e19ac003802b00c1001e0158d830b0a01ec698800f04aa0b4c11d8faf0cbe1acc376807105a2105c6c8800b01ca01cc00389bd080a35fc26281491af606cc6c9846f091501c600580e50027004c3c180a908be11946c780711b2502a6007802b1b060b4c16880ee80e311bc03d8d31082a0eac4d784868027003c0158d8300f6004a015cd9500560ba46c280851b120b3c007807b1a6230c461780711b1a070c09c847107a6363c231859701520994056834f0be60d6c6bd81b10c9902a66c282d100f634c46c0825b05e101c605480711de6363a038c02b05d2361400782d105da165c038824b04ca1d4a038c02b05d236142cb80a9001e0b4417680710ea607e402d8707015902a603d818b1a6101c603d825f1a6100ae034800f00f634c40728fdd1b1e00ac6c6825f00e100ae03480e508da00aa038c069001e039409d8d9308de07c406a8d850b2e01c4237807b1a620eac24640719b2a361416885bb00e2360413287f0801f361c07c80cb1b2a01ec6988c31185e363408585c50282057c6c182e10912003c24681a30caa02ac05483151b02092c01d81eb0472053c7d78d7f0cbe17b2055c07b1a6202ac229818a81570b946c28d8900f634c400580e5185e1de40b782570155068e244800f1e19057e0858d9501ca09a4173878a828336542e281411b0609a439341419b2a17140858d8d00f634c40a08d8f02be062e20a8d8a82bf111c24441419b1a36542e2810b00f634c40a080df1afe053e03d8d31082e12342b78d908283021c1708d8d08ce36542e2810b019601ec698800b01ca050420b848d1b220eac2b78d931afe06a42d5800d069e053a0a0c07b036d045e38e82608217034c06680c701ca1f4427540cb8196360c07c85851b1903e66ca85c508da1fd424686bf0b15038e035802b81aa00ac79140cb9b2a) (ReplayFast.packedGroup 6 0x20c0ca443b9d5e1da474e403f807e3aca21bc5f10942127c03243f7873221d21d6c043075a2a241cd8a0886db0db445d42bd857a0fda1b6c36d10d9104e209894107362562219cb2109fe2c1a217ca7109fe29aa177c39d05dd10ae1d0897c84f7176413d41f787620ecc0e980d480c3018429c81f6884f17c41968118883b3cbc1a6812303290f361e68a830736280a010c19500420d2220bcf2f0692029c41a441387460e744fc42c985920b1a1dec3bb0779102e33780630481102620488ba87f321641b5885687870654194834885bf0b7c1e183a312cd08de1d0823687db0e8c1cf895887ab0b341e9d08704f90f3e34a8b4a879b0e641cf8a1e820f041c09643c3866e0e7c16f43bd940a0e6c1d18a850086258a1ddc39f07320e845108043129d0eb61cf839905be010c51243ab8c3e1a92164c99105910e5e42588e90126220a1cac3a1183d0e0627c890886ff00c400f822886f3166c19143758b6624a21b9c49d09d90d9e19381cd0e3a0d7a1b2c1d307650d6649c889c86a713ec431432982520ca2120c1fb04810d3e40b84bc84830fcc1204347880208ca19ac4990a7e058a0f4c32f03d21f7a194c121006508de2498115046e12b2192c1df06270c341db430b86523cbc1108391068e041409641858cde044c0c242f98a0a09020c2d09d03090bbe0ac865d1f890b7629487a4838312d41a44181865e07041c783910a8a06041b342af8bf21982152c1c100850a4e02d80c883ff0c3417e80cc83e306e40a64025804a06720f5c433050d02de08180cd01d602da074c0e90149000e00181ea80f7000c03d41db80063f720d5c00305f1065600184808287000c79d413180060aba084c00303e103ce00180f28207000c0ca40d580063ce2066c00301a900ce00180328193000c76e40bb8a1e3d32043c211028501ae2d0875880d317fc04340679fd60eda032c00303fd0096320819e80470fac0a240218006048c248401782060522001c0170f62019c001802300420d340a0850b044a1e1a010c02300ce1afc01180210ac6019c00187b100d23d3417782a50ff500860118067004a178c00b80210f6201940d5812b03621edc3c8806b0f76201c2798dec80cb019c30e800300d2019431482790ff500960118067000601a40328021002e3d2428581310f461eec01280bb0f2e0d4c69d83411a9d02ee00187b100d601a403282750606201c3e4879d042239da012c53f0f7d008e3d883b300ce008c0018f2f06ca14cc19a8141069a032405d86730a1e0bc40f140238046019a001c0670006009435f87ba804b009401080030212005c03383650a66076c19a8349025a019c21380cd017612342ed861283b71d7c033410980ce1fa43dd402580061eec03386bf0047033405d81db0919000e00184c500ce008c285875e80471314033875f00ce000c29382ef0fc20d62001c32500ce000c3f680250212019c14985ff084e033405d80170046068c114429380ce1ec4315822d84de0ec2084c0030f62008400b85e5069208940964003898a0b740358021002e000c09881090f2208b4149856f100e37b2149c06700d60a4c31488071be1042603387b1084e005c084852b03ba40a4208880b07f508b60338f49002e17fc21380cd0176008c1bf83130616068c116432580ce18841b242dd85ba13bc3f5806685bb13bc3d880670042005c3188f490bca0a4c0ee82dd069204b4293832506b21632192c06709de1f84177c7cd0b5a1f5216ec7b109de0a4c0ee80671e92178c1bb8021002e04ac0d887b709e61eea149c7b100ce3d242f286311e9a0a4c7b887fa85271ec40338349076e09bc1a7863d0a4e0bba0c4c2930ea2381a033c06706ea03343d88325061e0a1a033c067044a1ec2033c7d7064a1ec416e81890e2e1e9c306837506061e743c983a3084e019c10587c9087e1edc1b987c30a0a149c120881f05110dce281859880cf0b740c487170f4e183403580670042005c1a68f2f025a179419a84e90a663cd43e142dd86e61f5a0c4c06900ce0c8c3eb879306f20b743b783750f620c94181879d0bee06221bfc0c9017615bc0f14325864a1e5a1bec52905110de627d87ba86eb0ec43d8437386e601a403383230f4d0dce1b587a2864b1f5c034806706460c921adc127032617c425e4359884e005c011831305ca08a216ec2dd0c4d0d3e3d88427002e008c1a7828886a7097412b8e6a869f0edc15f8228866b01ac033882c82c70e740b1432586da1e9a190c59d05110c4e00b802304550bd60c8816483b70d942998397000626fc0ed87fa804b109c0358069004a005c2ff86bf05ea021c1f987c90f6a0f9440387ab1d1d062e1f3857303150c2e11987b085eb1ec405d8069061e162413b42f3824e0b4a039c09d00e5076e035806900ce076c19242f1824e143440741e18bf60782177c4270042005c084812c85d3094c6a542e58b3e0a22171c35306a23852148c2911d190b862478a030746258216fc9530742282216ec60b0c1a200a16cc3e50e5101d602d807485ab0f941e642d187420b42128c57304a10b4e29784c281db03b41db42d18e42045411b426384c641ea162c3531d750ae627f896e84a31af436086cb0b021074128858685672a2c1d0899282f70ffc0bd42b1886e35e2150c56309090a7e10e834c85371dac5f542958ae6)))) (q (q (q (ReplayFast.packedGroup 6 0x138c01ec03f0c06025c797834d0bd6088401c803d09720c2a01ec0971e5e17ac01f82210072023c0e68671000a17c43018333028212ec08b863d007a1aa42e8846d04e2050a01ec09704420ccc0a0803c866700fc1a68f2f0bd6144c25a84350e321d62110c03f012e3cbc195834d0252023c0e68671000a0f0c2f5822109720fac12bc5a30511088604b82210282045c1b68097044205042c54221807e025c797832b069a04a404781cd0ce200141e185ef0bd617c430184b50c7e1214040844b08da0f6204bc2210d72088401f80970a26045c2ab8039011e0ad412b80970a260cca12bc58f012f088435c8221011e00fc12b86311e92177c2f2837f012e0d2409483f3074a180c2e285d104e20eda12bc221007e180c12b862b0bbe179404b8349096a0c2e31f85c3076e3c942da4257844209162e283b0844300fc11084dd0442091404783370b220ccc02d8591022e029c50d83c11aee3a7412b82db029210ea122c22109ae18c2110c08f007e180c2898245044208641d8826f0c5620342f185df0bca17840be8349078612d431f85a3096e1fd422583d8855b0d742e94245811e02662688080811f00fc30183370132023c0e68f2f17f606bc2f5832b048a0ab41dc858d086a02ac0e083b1056e138c21d42ad9e5e0cac1a68129039a19c42e983c3055a05042c8833307d61212156c2ad0a25023e5fd803f011e0264301858d061507061a9886e811f088c10d803f01322fec2c683cb011e0f0c1e483330382168424243cb87960ec2199c631066507062898f6b03810f2e01f80990b1a088c10d82bf03e607043188333090a0fac2db83c28667045c1be41c18a2618ac3ac85e503810c2e0b383b904670afc1d84117899e137a01fc03f022e0c2c1998233068f3fac1a6433389b20c2e01f86b90762045c1858435007e07bc28885570c060a2c199837c8617045c1a3814103de0f2c29e83b102820734266830a868f0f2c1d9803f0e3211d202cc059020d045e01f8117068e41ea08bc03f022e170c1d841178766045c1e584f90c6207bc2ab8603051209c478385d108a215060f7837c89f300fc288862b0bca1ae420b43cb97f600fa138cf070795045e1d883b3007e0c3c18485c1022e14f4191847504e207bc185c30b117a20fc43983a3071509c61388f4888eb1444287856b082e17ac3ac445588fa170c41b8af103e50f7627c8d4305620d54585433388a20e1206dc0db1f390c2e185835506a23872185c3dd1d1100fe01f89350b5a24ba156cf2f0bca1bda138c5e5082d08e647e8929122e2ae44764175855a0fd2048c261076100fe30180910c4614440f7803f02ea14f411c8f2f069a17ac2f285ef0096041a11cc24b066e098c1388219043a0c2c14c843a82eb136401fc0910c4607bc28883370a820ccc125853d08ea146c11c8219043a0e141fa830b005e0a6409681751d5e10ec22a8df51caa148401f8dc288eb188c0f7851106fb1fd4354433386660244311851103de155c23a838508a60df223ac5410122188c0f7851108ea1aa4206802f003e200223ac3330122188c28881ef0aae11d402d838507ea0b7415644758122188c28881ef0a823b2c19985570d521034018801f04520b742d38a228667024431181ef0a221504199823906d91136017801f02590cce04886230a8207bc288833300b60db635482db08ea1132199c09106da0ccc01783f5066600bc2a080910c4607bc2888545881a1aa21b6c5a706d9150604886230b1510ee7158e9d06aa10ea27fc4010c2d024627f80908a7b06bc19384c2812307bc048453788da0a1a048c091120114d600a8f1d157d13fe27f863109c6213a27fc4ff0b19147e12f825d04ae3992286c56f076d13fe28684ff09c618c227fc4ff09c6143228dc05900b60d32286c50f109e13fe116814089f335cc2cb8d5c89d71dc441244e98a2e3c44094834c89c715bc1d944e1896e11be1f5846e89bf249427b890e89bb12142db80658a5a10dc0a284bd07d604840ca806489b341dc83d834c89af08b42c644d181a6030479286da899b09843428f2f0f520d3202fcaff00bd02464878091125913261f387ff0ecd02061438081076d017e5dd853f00bd131e3ae85bc88eb11d42a544c39e5e0d2402b8f0e895b3c94040423984720d32250c77d0b5a2f9a24bc5fb0d5a1af41f3857d0b9a15e2248c7ff1021123e27d87bc891b13ec483448b9256169449344878b4e16cc59644818afa173425742d78ac215642de868905ae06a47d1447f95220e844cb446f832a0d22169c3db02260b4a233c4fb11c5119627d884483fb07f41a444638a2a0462230c5e50a2a109a03ac15b024e01d417840dd81ba23fa088c2e7049104360a5814d021a04421f6c8d90b66236a0cac5f103290a9631982a4822f0c2408b435b87360fb20ddc52f06b503d607a81ba840b18ec10243d38bfa1b92199c32712a10c0e2fb874a822f09bc08b429f92ca0cca11cc0590f0d06be32486c70295026614f81290d860c0c23081af047202641e942a7824e0a9a20acebb1ace105475b423986060a7c10e815b025206bc11c8fa70141118610e85a9013206be366821d04ea421c7888669017e06ba081c1030331113e1f383e511c10f4e10e83d30cd1111e3018009159510fe27d88d08653140c45941fd8be207f40cac32b0652) (ReplayFast.packedGroup 6 0x57402c838501de3a4c0b48e2280b7000c00f8035057e0ecc3018f06806b0ec4002803500b60d242f285f1003e000c01c83b303ae05740bf89a280b700e40018349064a0bf400f832d026217942f883b303ae03340ae8407134500d601a801f068a000c01c83b30cf6105c02cc505047900d600282fd00060c9401c83b30cf6075c06685470e1a15bc272401f8762000c79785e5076617c401c834d0cf6268c338807700b60b7418380cb0c06007c03a85ef0d7e164c0558081020e016407780351b7639247118d691d6e3a4c1a880d9045d020628282f9078e090202dc3b1069a3cbc301801f0bca17c402d80050bde000c01c83b30cf6268c08582f902aa041a00fc3b105fa000c01c86bf0325000e01c80030bd6007c040862d09860bda040c01f000602045fd86b90bbe0d9a040c00300ca000c2f58f2f076200ce1378166803f000c2f583491e5e015c01c81f3003e18b406485770259007e0018039003e1ae434385df0bd201bc076847108f200ca00fc0030bd63cbc00f821d00cb164c0b3401f80061a1c2f583491e5e015c2ef85e90072026410c806f01da045c28a81af0785000e001801f076200e430d85c50c5500ce01983b0803f03240404003803e2fec00181cd0072187c19384ad0321007e001800d8072187c038400387620194006830f0612000c00f834c80070194184830f001a000c00fc37f0271000e00680390006007a032c3b10a6e003200fcf2f0be2179400f400d8762000c01c800d00c900ce180830901e60352006c003001a1ae41848033068a105a032c461069100fe02d8286806700e42308f2e801b000c006858b1e5e0d2402b812d0a2a262c0178ed11aee0fd4413400d88c200e2001c03f007214b4190800d000616dc01980650692042c4174065807211c429683210c0604a409080651e461f0410d84d080cb14b41f5837f080e02bc04d81a2806716dc01c8f2f032a101c0404003801a00fc296832100721274301817d00ca138426d8833024200cc0018345002900ce2c58142801b00fc0ec82ad03fa0764156803f0a5a0c840ec8033024200e424e84ad05b6051c0dd84e11e0200341d741bb895a14b41d790a7050e016c23580ae806700e424e8671069a3cbc37385d3025217942f7832b084e00cc27081ba83b300fc2968321007205f403284e1106604840ec813107620bf418682db1e16051c0ed83730bc2128a0ecc17d00ca138401c849d1e5e17bc0ca81bb87b206be0f583b083230d7c29083ae82d30d5442c403f8322121200fc5150f0e007c0b48f23007e139a0c9c58b1e5e09e4195824881573cbc055832b0d0905fe02d81928217146c08540f382fe0ecc07984ec83270dfc791419187620c442e886d682bb19ec363814682830a9c4c58556823326140b3411788e20464017838c81db05740178438811f24ac1f388fe80eb0b9c3d6405b81a6030418a405589d61aa201fc0d10cf100f62008346807300f401c84ff069900f601c803d02463fac83b83131e2100e601e8225007a00fc01c850f05e2023c0ad822d0a5e049c1a485eb0512056c1198074807f00e401e82250a2500e601f81410c6200e426b403f807e00f402a8225022e155c02d40a3850a049c237405b88a6208a02ac03f007a06441c2825b0eb6049c0dd8293097900fe01e8225007200f417981ef007e1aa42368080807f162c01cc03f007a00e402a80ed03220a14093808f02b613841a48589056a17ac4c34055807a14442898055050a138202ac1dd0cce01540b282b480ab049c32a805503ba064c2f581650f72016c0514039807e00f401c8f490bbe17942ed8349024e0e1201cc03f007a06bc0ec8127037600e425e41d9807e07bc1c28557064106be01f803d032314bc2988384807f00fc01e82f101db0894287405b87f6076201fc03d007e18c41788540807f00fc01e82f1044a053c2ab8719051100fe01e852f0a56143c31e805b0c8a016c5fd803f007a14bc295814f06fe151202dc6b900b60d242f28f490b1d016e01e81910a9d00fe01e863b0c7a180c1f8834c807317a424f805b00720fca01ec03f007a13a426c830d01d9050e797827d04f20cac17e824881933c941d9409783ae0eda047c62b0c62179425b8348807b00fc047803d0a4e025c0e68f2f069a00142f5832b02520a241e180c907d6168c35c80970ce207341a6803f011e3cbc06484b702820cac14c81af066e050c2c780ab038210ea0a1c4cd0761032601f803d012e3cbc2f884e30269025e04b86b9011e025c01e80c908fa0ad2064c03d0286024404b803f0a4e180c06481350bc617a47a4858f06fa0704145845c8287025c01e808f028611f435c82b4828700f4047803f019204d42f18070819300f404b860308aa143204bc08f03f2001401f803d012e016c06485270286086403283c30b460f2403782888287149c15a858d028507e601f8097011e00f40648f4d0a4e162c0b3828908a6168a0a1c16708a60a22064c527096e3d3c1a480050bd6138412b4097807e00f40478097026a03240028437028500161ae8004828704d424f85e31e92149c2f482890192050c048840d035e14740948a1b0b461b7c23b83b304ce1dc41ee8d588287164c2d1817d00c9032609a85e31e9217a4293851d068a0484094860306be07e406485350b161aa424787d8812f)) (q (ReplayFast.packedGroup 6 0x940e68013014a17d4056842508fd029600980a51199045e11d8746814b004c0d288d8804b004c31180111365004e0528013022e07341ac40138026045c0e680a5004a0dbc45085a7009904464ad839d14f9009600981170232029401283a1127e169c49e4025839a04444e94013822e073408c802517f603bc3ef80130765046605280250232045c0e68bfb060604741b7889a823b27cc2d68868823302942fb8117039a1e04381813f06de21540b78868822f0294008813881f729a41ce89568193084407340a58192004405280fb022e044456a41178742046207dc0c9002202945fd82e0814b009405280c9816a045c00880250192045c281802511ce17dc3c08703004a047407d8880823b009408b80110192140c00880250bee1ac436c8aa1109228040498aa107ca111208bc38b004a04741d088490d72045c4d085a7133d045e3a387750dea1dcc360876d0e021cf408b411d8022055408e8111154d04763a3876d002204720aacbfb0716004406540a58c6a0e2a012c155014a00941b7886d0b4e30b2012c025039a05540b3c8a30223169c45040a5816a00940e680cb014a05a401281cd0222032c57280a502aa059c1c5417b866a21fa0bac93102de22220b3c62308ca119c7b280930422162c6d74111804a07340658025039a059c052c025039a044409781750f2a0e5c0008325014905d601281cd019600940e6811102ea113c1c58047072505d64aa838a82ab00945fd81cd0d7205540ba808101dd05d60aa83590c4605d41b7885f038207420bac38b08ce069444f4155822205520b4c48d0715059e1fe838a82bb23a41f188f882ab032c4ee86ba827f215c44f864b10e10446282840a804b00940018138804b00940088154804b04fc0ad811106d60092088c11100220e2c277840b07f9056e0088408822300440888155816a032a088c01102aa0dac45581110285055605a801112aa05020a3c36b1155050e14688ac8283032c1c5413f802204f635c813997fa30041fc4131897a0d3c0d684ba8017148c0054023893e008a094c6330301049e2fc890a820714ac0814121875a0b7a08ec73d131a228208cc9bb0b4e26e208bc2810a0615641f2898d0a7214ec22084310835035639f80d4822314041f185f70cb21db42e58626821712c44a2824d108d041e319832f13e202042f0873681030cbc1f7867f010103ce0dc832281df104c1ad83a1051d018e33781fb093a141403183ab02550136026886c81db140c44d400b80162802071c9ff0746257206cc3a1073225aa06ac0d507420e7c4a340d593f60e8c4ad40cb81960e841cf883a819721c41d1883c8193140c064894b073e257a064c3a307422802057c9e1114102ae03085ad00bd028e27e84968137125413f400980123cbc10d83c28133140c44040918a163d32040c379072101fe1c0891e80ef034c124405584aa01540bd87fc80eb122c49440718b5a1f3a032c5a71251016e35680f90af21af425340598bb6177c4df405595d20e9c598404b890e2caa01ec27d022209e201cc573126500d645d80258b5a22da00fc375124d001e0038414800b03c40024015926e16cc499401180060fb2006c50f0a2a186c4df40058a2e3c44025834c80070014001823f007a0eda002c003069a3fac1db800300220d32001c003044a00e400280030996003400f880d0762171400281cd0072000c265800d003e135c406400d800600147a78015001a0bd417240158c0600340128014804316344064015800a01fc19380390c3e000c2658603001a193c0ea8021002a16344068034801b003400240358a2a162c02a40058006089401c8003000a17ac1a48127003e201401a86cd007f2fec2c640358072000c00285eb0692049c00f81231e5e18ec2ef86390bd200d44df817506fe0ecc0c7806f08b603b201ac039000600142f58349024e007c4028f2f076209bc01f401f8a2a0502002c00517f6007a019c1ab0761009605c80c70345008620e821b0446008200fc0050006180c3518484800b0ec40018039003e0094019830f062200141a4812302ea00d440285150c0601543b085310515001600180050066007c187837f03ee03442f285f1014e009401c8147006a201428a869d08c500d62e28033803e009401f8039066e092c17e826f100a09844c58515027e3a7421d8eaf0aba395409e8ec2804b000c297812705e226241a4851b01460cb415e8024803f001400180390c06056c1a68f2f083a04742f885e5003e00cc20381f68067118c31585c107e1007e0018f2f0bca0d3408e815b0072007c315858d000600e4002841d05fa0c34019840706ca038a019c0031e5e179401c800502b619c420e834d023a007c18682fd06ee13bc2f785f102260bb430183b3038a074c33d80cd07e213b4239853307b20f6c01984c7006a16b45ef40358bf21dac52984a107362d12019c5a3053600cc01a80590d9e0e6c2ad8981169d01665d383cf17e500d65948b2f09922c1a019ca631476132452d401f8bca17c429b846280070ec400f85eb1e5e00e400186bf00661ae408c40338066019200fc3b10072007c30f8327000600d403882f905ba111a01ac61f064e0734261852106c5007e1d88003003e0c2400283b303ae11ec06a401f800600e435f801f006a0b7410e80910b26016c1db845d03ae) (ReplayFast.packedGroup 6 0x443ef8f4d1e2213bc03886830a1604ac33e8177034601cc264816c80e720c43fb8813010e2282038c0b50056277c40680c300e20ec413481270c5a16fc24240718056006400889df01161f7c05c80c3004e04ac0f18071032d00ae005802b13be1ae446f402b805623740158aea80c300443f1402b805600440058061010202d403940818056018400886bf0102089405a80ee80e7282c11284f512d1018605a802b00220ef42d681208057028c088802b00c2089403080b500563d34285801100e603e606e85ad01c901ce7a6850b09de01ca015c0610d7200ac05a80608057002c08f8f4d09de00ac00885f900e61e04381849701f20d043f283d1175101ce008807281471ae403040738146125c03980f993362282039c11d0af608440398a390b4a28da051c5f901f22b5c5d58ba8805704f4030862d005620341d98f25014606e4083402b86ca20340158126827b018435c8110824f0cc44ce40638022018a040c0b50101041e0158322810f15cc04340a383fe0ec2031c22500c5018608380610d7e277c31680a30b5a23fc0c1893480c3041c30e801100c23d24277850b00b9018608385490c3a0f7c03085eb0ca618ac135835e80bb17e446788db11a222442ba861100b902ce24a80b28147247c05188fa816707d44a283390e2a1af42c0406180c215241ef88d50ae6277c00885f9022e16b4451890d0c3a17fc1ff827306360ce4059835f1cee099476941178b5a2462030c91f00c217e448484f71ea10446005811e820f002c00a410187ca070c14040fb8ae6049a064c5f91e361e041a087030e26120204cc9830221008e1f3802280e7032451d405d89260b2c0f0405b89fa183c1ff853b0fe5010e2fc80f90682016a011c2130e8213f437e87310eaa1a2420f85610b7a017407081a90e15002e039800301f6010c4aa800b00e603ec11280430046032c31285f90d621e04374809910fe20ac43d8495023a12bc19c857b0e0902662fc86ad0d7a0844080811d07a212a447d404380e6002c01180fb09de0894031810701de149c2fc8099008621d443e817b107503ee005807300460e2c11280ca81db08445524099911e225c41e8335113101fe2fc83c4801701cc001800b123601fc44d800b00fe008c44a889901321d1c24a853901f50266438888f07360e2a03fc00b00460aac43d887f07160cfc08b4043842204040b0811c8017010c07680430016008c065809909de0844080811d07b6044c1e982eb00fd010e00580230281002e005804300460262021c00b01da13bc1cf821102020b4c08e400b8046002c3a3838b0eda1dcc3ba873d0cb61bd40218a01027a27fa021c17900460fdc440879f0f360b5c15281748017008c021802305561d1c1c5877500160e6c37a8a7f027b14e42ac4137842204762fc8b3881f70cbc15440e389f60e2a06dc87710ba192c46c4073802201ca06bc3c106bd01ce01185f910ee01cc46780d711220e7c108878101ce3c6c79e85cf09520d0a039c0db004621dc03982f907b6040444840db887e035e011887705562242039c8d50a06234c46a853903c9008e0088022809b0ecc0ef807c8047008c5fd80d7009a16b403940d7816a008a039c86906de227a020c58709a608c409b402380e6008c31184f111b201045c240738c46236446a85031eb21db439e8281119a16843b9865b0c1213c406b809d01b6237418280e300e5036e1e889990b79035e31188d911aa140c7ac876d0e7a0a0446685a109e2092c07d829d1082035c46e830507aa236446a85030c12038a06bc5031eb21dd437a87730cb6182479a85610b7a11a40e381c90b5e036a011c02311b215cc21f8af508fa073c466402396ca03ec46c8f590eda1c4401188cf184e2342011c62311b22d947ac876d0e7a15cc3a488cd0a26008c20680d71da1046619380270186205203dc3271e5e086c7a7844d00f503ee31180fb0b1d042601480190455010623e83050b3e233402082c7059a421c13a817321921ee4467404191b218242cf820b0082233c28082d48083087c10b801100c61414020810900dd03ee05a83ec81c7082c0ab88da81b71ebc3d98f7681af0ffc46840af800604f405740a58bbe072a02bc2c30821004e00882970006004c06b836b014a03b2009c0d706d6228402b80130716169c06d83d70811036e1038bfb01dd035e06b8329014b000c052836b1142004c02b85f9113220f417780db111d029600980570bf222e405280db87ae169c20440a5814a22c431b8697107e229c19a8159030a22ba06bc01300ae14b430080fb034e050206ac6b10de218dc370869702b2058c06b83870a4a061c0da83a901b5015e02b80110231015e08e80d500ae0dac07140d58e8e1db4008838b17f6035208ec011023a02be20485a7015d047623e8012823314040a140fb8c0e02947a940e3802222842d380111142181c2248ab480af004402b842f01c60e8415c897480af00443038f5300ae169c45083a112f5038e303838b0866169c58f8a0d1609036675d85851d1902b607183a101c60e7c4a440a581b203ea02bc42b14f1004e1f6800300ae004c0a340578026224a012c0570e9e04aa009c297004a004c10580a51142004c10587e50b4e032c5fd815a814b0e848124025907a0dac41f40138026235c0098025014a02b40e682b2815b))) (q (q (ReplayFast.packedGroup 6 0x3dc07880b704f6020408281231e5e015c7af4007800a14ac0158225005218c42b7862b014a003c04585090276177c20785e5019a05ac028819f16d201bc3ab8453000d01be01480050b86031c13d85d908ba10a420a4051a10e063422c83490912170c040400f83360144075800e8077001409c82a3114900ae112802b08f6034c060800500760c64123845d10b9015e042838e807714ac2358029000a01bc318856f027617fc015847b01a20304069801104f60c5c02b8759007a09e415b82c100761e82015c0c10a56421c788873900fa0bec008801b0caa00a42ff8631027601c401540858576286a040c0050bb209ec1da4029802200a2039d087005501864488005111a167444f889d07620c241878061044e215c11a85c500e501fe24b889c80f7253444840738b8e39b2007c459001e0dea038c56f00e20b6c2428531033a06fc7af4071801a26fc2f1880e807f0014457803f00062342031c0df1f3d017648480438b5a2432020c00502a100fe4318369112d00ee101838e8073198c2cf82c8803b00743c7403385c60a42015c19f033604143924029800a26ca00bc8ff09e62432005c8f11115001600b8003000a235c014800b000a00ac01f880c80570d644964029802e02d4005c00511ae00cc014800b044a001425285f70aaa0b843ca802b120e187c44e87c70f96212c48981e9092a231418f80d4806700a4005800511f20894002802b00c6241a015c00505c2038a014c00b000a00a435f892c8053005c002892d001608940058005012223e401d83cd1e9a13bc3ca81e1120d009e83980e900a609f2005c00b0052005c35c8027000a24aa005c00b000a24b2013c027000a2472014c00506b1009e00280270b5a2b42013c00b000a009c1cf83030b5a2fc2013c5ad14ad008627e853b0fdd002e002800b11ad005e00288d68017002c122880c8017008400b8f4d0a0e00ec27780050766071400583cd0efa247200bc80d076209a403983b2801717ec2fe8aae800b005c002800b11bd005e0018017000a002c452401780560014278801717f600ac002800b10de083c445839f0072039a00cc39f026d005e0888005800a030c013861d0056005c19380190d7e205200cc033004e006401481cd04523d3c09680030186022404681e71052148426a40338c5a187408c4017800a006400b802b021202e47d680c50052203402e8243004717140384017800a00ac3cc40058c3a00147a4850b0d7e17fc015805d002e010c0118033008213bc1f3817109561c5438786bd0e3601ec469807f112e108444f407f852a236203dc59f0612059481489e30ad618fc097909f02ed00ce35f802b0c3a3d24285801709de010401983e709561c5435e8519010a0a54523403387ce12ac38a870f0d7a1c6c28c80330b0215cc4424033841e035c21089fc804700ac30e80050d7e3d24285805d002e010c27785ff119e23d401d80230b3e0c240b29029012e278c2b2856b0c7e3e64019846b0e11008e011807f00f61264479407f93f62aac558864b1036108203dc8fb11820c7c051807e802f0c9c0438f4f002e086c0e64043800a1afc015861d00ba010c04d8f4909de01ec469886907ce15cc07984ab01661c3c4e6871b084101ee30e862b1e922fec35f809b0a1613bc113817100f614ac814842d0b821d64040838880f70f9c08587150d7a20444e8881d1389010e30e8f490a1600ac4304041892a124c4814023841e0832004c3e90191001600480231e9e001447b81130c3a3d2427784c912410016020800900463d3c0e680030416187405d805d0b3e3d2403d84ef119e001408984c907ce245c11c853910460274329842301ea0812011c0230012010c448861d1e9213bc46788d907ce0a543a186e9128a234a021c02b10ae18747a484ef005621841f38497067e0cf43ff8582804701045fd80090056008c46a88dd10ba03bc07f88ce804700240208f4d09de00ec011889b01b623dc1f38042804700ac7a684ef0076008c04c88a31e9a13bc07f8894820f15e42e682ae8133083c04c88ff11960f9c1cc8f1a813302641cc88c101ff0f9c3a086fd0de6107a011c865053a03fc4e589d30fce008a07fc86110b60e6424b4009808200ac07f83271e9e002401883270c3a18b400b40ff80821874015805d02522fec316889111aa17e446888d9117e15cc18f827311a503ce307861113dd03b63aa85b90ac1036e1cc88c2813317e404c81c5076e0bb41c140d7966e2812053cc2704a21c52043c327010e03b41a580a706be08041b080cf0291021e19380868083010448f85b31241010606d802b00820c9c20b83270c3a021e0e68f4f0246035a020c0870c5a18740208f4881b7021c30e8f4909de036c43b8891119e0e7c24b40db8c3a3d2431688d5008313bc01588d101b62364308853b0e7615cc1ff871b0d6e0102077c4fd119d03b607f801786c20d7c2d88016818f176c1c240a38c1e18445cc40998bf21df2043c80d048a0172040c8a10422271a039c0f3024d01c6038851f05d23522038c259049e09746a9406181da2154107887080bb20342c6802b801600ac3ec802b0022187402e87f900e63d24277850b00c21a0c099867d0992026202ec07300e2004430e8f490a1613bc35f805c80e7277c2db802a80e3277c2ff802b018e02e401380190116) (ReplayFast.packedGroup 6 0x18e02b804d1255015e02680571e9a22ec1d885c50c61015e318836900ae016e2c4805c80af0da418e80090ae60f6c026802910da015c2c087450da60d0c05a839f009a222202bc0090ae60f6c19e82ae80a7114c2424019885a0062026c5ad001100c6206840f006201da00cc067097d00261bb80570012014c014801900b617f4026806d1211013605a804c80b702d45284019873e006409b8bde80330e7c2fe801900da2ef2029c05700523d340298019164a0da44fa405380a627145fd886d0b4e27da029cf4d00a6285459585a717f62cb2029c36900ad013600483bb00ad00260048f490bc6149c1128057066e04c409a85df08a60112021c5ff101215b40b240418c621624026400991f6089402b80291e920104112884d0742002409b88eb01522212020c05706ee2ef44db849309e60e52004c3a1001100a601480411e92179408983490c62010c2c4803b06d221a2021c0291262169c49740298c6200a42c4804280530ddc02980291e92179408983490bc6018c25f83db00b60cfc1a08f1b120d018e2d68b9c80a7044c0318f490bca014a031c0430fc200a402081131e92178c2fe831d00c601bc3b288f70b5a2e9c2b98273174101be03180430fc21212031c0430fc2044c7a485e314ee08942f2834901f1010e02e81131e9201042f2834906d200ea014c06f0052089425280411e921794089834906d201743f080f880533d242f281130692010c014405b8b5a2aea021c05b06ee018c3f0804280c7018c020405b8b5a01bc02084a500c61f84491808f00b501be7a485e50226014e1a4803a809302c41d84041808201cc7a688b680833d242f281130692181431883771e9a16240248a6d14ea272453983ff008201ec53540419e9217941a485e303621d94020404982263d242f183771e9a01240d88765116622dc45788b5020222aa024cf490bbe3d34024806f0bb6014a037cf4d00922c04581837715fa2bcc08088f7044a014e038896e809318c42c48f490bca044c1a486050bbe0ddc7a6806f115e045431885891e9218147a6804912f22be411280531165012608a804912ee2bdc11280531639012627983ff092617f42b9804907ce275c128833b0d3501be08a85db127625e44b8806f07fe01ee27983e7014d01ce7a685ad117501c67a485e502260d2401d8f4d022a22b2037ca73022a25da036c4f70bad01a646385b31191018e1b4805c80c3004401d405d90d216cc4354057800600ea029c3e30429014600281ec809717f40a94029805216b4451403b82ce00a60308029112a224c44e889f0076225c024cc27132a0a02014c061112600a444d889d001e227c452860f0ae60a04285862d0e76225c35b83ff01221f842c3888d046a215a014c43d00522272020c89b0053224c00788a5113e0404014403b913a22541f482810e861ba401d826d128a226201dc00f0d7e2292007c623001d00a63168896801f003c01440398c92043c08640278016009c00088d5123e0da443286b9005716b44914027804e000444d40278002000c46a400f800a02ba005c005000f22e400285b3116d0006002800f000222f4284813b115e22b445b83ff00da0f9c45a4001801e001c00088530a1218c409d862b108a13bc4218605109a0ffc42583e70fe614fc42340018002002c284813b004e23ac47188e1031623a2013c00b0c56177c294806b001618ac2ef863109de04ec28480070022032c013831d005601a444488ff121a08dc108892a8057002c0088007019604ec31884ef0a1200ac2d688fb01ca0782015c8f3092e241a013c63109de04ec03f8894801700a40018029007602d400788a5111624b4221893680030004005800f00522fec08f400b800210f4005862b17f6177c3188007000a15a424182e500960c1401c8276801718c409d8509087a0174150843d0fea0e14005853f004e0ffc2d6808f1d89009e47d83e31d99002e481891511ea062c4894001801e00044458509027621f443d888514621c5435e828111050006008800f0002002c049800f05b224b2000c007087a00ac0138011012604ec097800101ca012444a8341119e16b40204049800e004409d812f0126000431884ef0a120e8c08a81a1112d010631586050c6213bc09d85090056004402086b911fd01060208897113e0f8c1ff83e10fe5010618e83e305a100ae1d1800f00820124437802b02761ba443085fb0d610126105836900921424318813b0c56015c277849b03422252024c00f0052000c4524041812610f4020800f000e17ec024886f02762182024c04900a203a46274051987e014c661404984be313c0248c2a8083024c1d1843d001e001c0af86b105da1ba4015825f04a60104028804900a63542028cdaf04c634d2020c45d0d1a36ca015c86f0a1204ec4318a3110c1003e31180290006001c00280130081001e2aa8179044a00a4284802b0c6215bc2b1840f000e0b3c00280cf029a02fc007851700a1015e008889680a321e446887b311b20ffc1588ed31cc206cc2a180628097001403d400f844a00a4002862b0bca3cbc03d8225005218ac2f28f2f0c6215bc09d852b001e01cc13e400f844a00a42848005000e033c0a6802b081e18c42b182ff05ce00cc02580fd0c8e0362003c0050056089401486310c5617942b7852b014a003c0458007017a)) (q (ReplayFast.packedGroup 5 0x1624256401d806a0edc00780290c56178c010830d061e00743c287390106121200ec00f00520c3c31585e3004200744b98484803b003c014880d016a0054001801d004a00f201ac00f0052005401083b120360c3c16d40278d7200a200ac52f009e009c00a83b0804f003c01a80490012000c01084ef090a00641d98007038a009c01d806900ae007c1cc86ce806b00a4003800f000a14bc01080030092015c2a4803b0072003c0048629137e0ec405a85e704de190c02c8034809f003c027852f004201242f48007005213042a481bd0e720172027c00f0a5e0084024805b0eb2001c2a48029037a013c02ec0570ca5016e007802100521ae4029405990e6084445a4035831200d202bc53f0a722412028c3e309fa2512024c62d001d00060078225002200840008049016a032c03a845702d901362d688fa8093004401d8001016a01d410888890b5a2212021c44f02b900062c4800080831624007403f937e003a009c5290025008e43e8883110a21cc24c861901f5006601f81be802b00fc1454013807e18fa003c8d3002a001c0098043005200340044015802600242838903002a001c48889150202244a00ac015000f089400340158086004c00a861b137e00a200ac013002a143c0044015807e001c00a81bf11c9005600980090a0e001c29788e5005206f402c801900d6244c62385f90006001400a85ad162a291c5e98b41063a082200cc0070bd204942a48f110156194a00ac00514de27fc450807914fd004e00a8005015e0044028400791a60014011800700260062003c0070029008e00880071592004c56040078012001c28584ef11ea010424b8912800f00240118507000e01740068043822e2452011c903002200ec488800909de24542d6891917f6008c43f4041802201041d0803a808302b423f89ad17f616b44d8403f8bfe003e007801480530174003c011007600141b4800680470e7c2fe85d68043142c004401986d62c4a00bc3bf08be1012004c0030076002402b8f490bc6005c09a81450909005e026800906ee005c026800900ae0cdc0148019044a04bc0104019809a002402b8377003100860478de88033017c2a4808f1d91002602b83371e92178c31883771e9a162402d80090042053c25f80190f8a1c7c024802280430024031805b041e18c42c48057066e00a47a485df0bc6089409a8043008204bc1138ddd083234da004c06300b6083c318858900ae0cdc00480291e92177c2f183771e9a00841128135008604bc1138de080430da401f88b30202008445581451159016e02d863080c7019c31840578c62018c02b80679e9a162445a836910cd) (q (ReplayFast.packedGroup 4 0x4c28740098052002c00b803f0011002e01480090082001c005801507fe0064018803280330b14713400980320022007c029001e00662d68006801f003c004400180020152007c7e1001d005e30d800e802b0004468400d80022102004c00111b9001e00088d88007000402488cf07ce005419f81068003003c00b80290002000c004800d1256003c001802900120004006801711fe003c0088003000e00a40048001001a005c06e806109de0f9c25887150d7a207405a8888802f003c0148001000e018400484ef002e01941f3801d020e0e8442440178006013200ac3e70921001e0078003076607740e2817900c2002427780210032008c28784c5000e00941b885390e621ccc39a86f50b5a1c0438886ff0cb6012c021800f001213bc0018945002a106c5c585bd088a11040708037012a046c00b40258766077401185a71241008e001802711fe0ecc0ee8021003207140138923000e003c00484ef06e21cc4388805111dd00861d981dd038a009c034806107320084015891e8043003c03085fd001213bc3be401d801e002427783e706ae1cc407640158ab206dc20f4003800602d40144003801e002400e84b307b6005400180210092001401486b90076032c02989a700d20c7c0038023008e007a00ec00f003a005401083b30052) (ReplayFast.packedGroup 2 0x28011001e000401d801f09de000c0034001801e00240a680cf01a2030c0f88649080600040cc81030a5e143a000c009029600bc0a680d10506002c00d802d053e07c4324840300021534006400b801e00240a5802f029a034459d801b017a027c05085a1008a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31470 : (runProg 6 (evenMask 217) (s31470,get4 s31470 0) p31470).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3981 := (m.poolC true [11, 21] [2] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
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
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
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
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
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
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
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
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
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
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 51] [57] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h32 h36 h46 h52 h54 h55 h63 h64 h76 h94 h95 h100 h104 h109 h114 h115 h117 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u40 := (R u104 Z2030 104)
  have u119 := (R u55 Z2825 55)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s31470 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4319 u32 32),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z849 65),Z5201,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1776,Z5906,Z1776,Z1776⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7196,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4777 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1025,Z5333,Z1025,Z1025⟩,⟨(R u104 Z2072 104),Z6192,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z3415,Z7585,Z3415,Z3415⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4866 u12 12) u76 76),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1217,(R Z5467 u114 114),Z1217,Z1217⟩,⟨(R u36 Z2256 36),Z6518,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3656⟩,⟨⟨Z658,Z4968,Z658,Z658⟩,⟨Z1461,(R (R Z5641 u32 32) u114 114),Z1461,Z1461⟩,⟨(R Z2585 u54 54),Z6887,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4603 u115 115),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z904,(R Z5230 u115 115),Z904,Z904⟩,⟨Z1871,Z6004,Z1871,Z1871⟩,⟨(R (R Z3069 u115 115) u127 127),(R (R Z7263 u52 52) u95 95),(R (R Z3069 u115 115) u127 127),(R (R Z3069 u115 115) u127 127)⟩⟩,⟨⟨Z295,(R (R (R Z4795 u12 12) u76 76) u117 117),Z295,Z295⟩,⟨Z1079,Z5366,Z1079,Z1079⟩,⟨(R u121 Z2119 121),Z6270,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3488,Z7637,Z3488,Z3488⟩⟩,⟨⟨Z476,(R (R (R Z4885 u12 12) u76 76) u117 117),Z476,Z476⟩,⟨(R u57 Z1248 57),Z5491,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6632,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3733⟩,⟨⟨Z705,Z5009,Z705,Z705⟩,⟨(R u62 Z1519 62),(R Z5765 u109 109),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u126 Z2818 126),Z6925,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z3984 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4738 u12 12) u32 32) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z964,Z5283,Z964,Z964⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6060,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u63 (R u55 Z3228 55) 63),(R Z7334 u95 95),(R u63 (R u55 Z3228 55) 63),(R u63 (R u55 Z3228 55) 63)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4816 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1118,(R (R Z5391 u109 109) u114 114),Z1118,Z1118⟩,⟨Z2187,Z6356,Z2187,Z2187⟩,⟨Z3531,(R (R Z7785 u52 52) u95 95),Z3531,Z3531⟩⟩,⟨⟨Z519,Z4921,Z519,Z519⟩,⟨(R u28 Z1302 28),(R (R Z5561 u109 109) u115 115),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u63 Z2415 63),Z6761,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3780⟩,⟨⟨(R u71 Z749 71),Z5054,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1677 1),(R Z5804 u114 114),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2917,Z7031,Z2917,Z2917⟩,(R (R (R Z4020 u12 12) u76 76) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4758 u12 12) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z997,(R Z5305 u115 115),Z997,Z997⟩,⟨(R u7 Z1992 7),Z6128,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3352,(R Z7472 u52 52),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4849 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u55 (R u7 Z1148 7) 55),(R Z5418 u32 32),(R u55 (R u7 Z1148 7) 55),(R u55 (R u7 Z1148 7) 55)⟩,⟨Z2233,Z6440,Z2233,Z2233⟩,Z3596⟩,⟨⟨Z620,(R Z4946 u114 114),Z620,Z620⟩,⟨(R (R Z1390 u92 92) u95 95),(R (R Z5613 u32 32) u117 117),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6833,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3837⟩,⟨⟨(R Z805 u76 76),(R Z5125 u32 32),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1720,(R (R Z5839 u114 114) u117 117),Z1720,Z1720⟩,⟨(R u121 Z2955 121),Z7091,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4360,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z856 65),Z5205,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1813 u100 100),Z5956,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u57 Z3020 57),Z7209,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4781 u12 12) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1046,Z5337,Z1046,Z1046⟩,⟨(R u104 (R Z2079 u100 100) 104),Z6212,(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,⟨Z3427,(R Z7601 u95 95),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4871 u12 12) u76 76) u115 115),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1223,(R Z5475 u114 114),Z1223,Z1223⟩,⟨Z2274,(R Z6576 u95 95),Z2274,Z2274⟩,Z3672⟩,⟨⟨Z679,Z4972,Z679,Z679⟩,⟨(R Z1471 u61 61),(R (R Z5648 u32 32) u117 117),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2710,(R Z6892 u95 95),Z2710,Z2710⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4634 u109 109) u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z913 u114 114),(R (R Z5239 u32 32) u109 109),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1888,Z6020,Z1888,Z1888⟩,⟨Z3105,Z7287,Z3105,Z3105⟩⟩,⟨⟨(R u7 Z302 7),(R (R (R Z4800 u12 12) u32 32) u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1088,Z5371,Z1088,Z1088⟩,⟨Z2151,Z6296,Z2151,Z2151⟩,⟨Z3498,Z7674,Z3498,Z3498⟩⟩,⟨⟨Z486,(R (R (R (R Z4890 u12 12) u76 76) u114 114) u117 117),Z486,Z486⟩,⟨(R u121 Z1268 121),(R Z5496 u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u126 Z2388 126),Z6660,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3739⟩,⟨⟨(R u7 Z714 7),(R Z5025 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u63 Z1568 63),(R (R Z5779 u115 115) u117 117),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u55 Z2828 55),Z6939,(R u55 Z2828 55),(R u55 Z2828 55)⟩,(R (R Z3992 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4744 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z969 u115 115),(R (R Z5288 u109 109) u117 117),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u104 Z1952 104),Z6080,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7375 u52 52),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4822 u12 12) u76 76) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1126 u94 94),(R Z5395 u109 109),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2198,Z6376,Z2198,Z2198⟩,⟨Z3547,Z7812,Z3547,Z3547⟩⟩,⟨⟨(R Z541 u76 76),(R Z4929 u109 109),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5573 u114 114) u117 117),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6793,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3789⟩,⟨⟨Z773,Z5073,Z773,Z773⟩,⟨(R u65 Z1692 65),(R Z5820 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2939 57),Z7050,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R (R Z4026 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4763 u12 12) u76 76) u115 115),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1003,Z5313,Z1003,Z1003⟩,⟨(R u55 (R u7 Z1997 7) 55),Z6142,(R u55 (R u7 Z1997 7) 55),(R u55 (R u7 Z1997 7) 55)⟩,⟨Z3372,Z7495,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4853 u12 12) u76 76) u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1167 71),(R Z5434 u32 32),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2239,Z6464,Z2239,Z2239⟩,Z3610⟩,⟨⟨Z626,Z4950,Z626,Z626⟩,⟨(R u28 Z1396 28),(R Z5623 u32 32),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u104 Z2491 104),(R Z6861 u52 52),(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3854⟩,⟨⟨Z811,(R Z5149 u109 109),Z811,Z811⟩,⟨Z1729,(R Z5844 u115 115),Z1729,Z1729⟩,⟨(R u121 Z2959 121),Z7148,(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4406 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z882,Z5215,Z882,Z882⟩,⟨(R Z1817 u115 115),Z5968,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7223,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z247,(R (R (R Z4786 u12 12) u32 32) u76 76),Z247,Z247⟩,⟨Z1054,(R (R Z5344 u32 32) u109 109),Z1054,Z1054⟩,⟨Z2083,Z6240,Z2083,Z2083⟩,⟨Z3445,Z7606,Z3445,Z3445⟩⟩,⟨⟨Z436,(R (R (R Z4876 u12 12) u76 76) u109 109),Z436,Z436⟩,⟨Z1228,(R Z5481 u109 109),Z1228,Z1228⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z6586 u95 95),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3708⟩,⟨⟨Z691,Z4977,Z691,Z691⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z5720 u115 115),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R (R Z2717 u100 100) u115 115),Z6897,(R (R Z2717 u100 100) u115 115),(R (R Z2717 u100 100) u115 115)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4696 u115 115) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z917,(R Z5260 u109 109),Z917,Z917⟩,⟨Z1897,Z6032,Z1897,Z1897⟩,⟨(R (R Z3123 u92 92) u128 128),(R Z7298 u95 95),(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4805 u12 12) u76 76) u109 109),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1102 u54 54),(R Z5377 u115 115),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R Z2162 u46 46),(R Z6316 u95 95),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3505,(R Z7699 u95 95),Z3505,Z3505⟩⟩,⟨⟨(R Z490 u76 76),(R (R (R Z4895 u12 12) u76 76) u115 115),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u121 Z1277 121),(R Z5512 u32 32),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2394 126),Z6713,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3759⟩,⟨⟨(R u7 Z722 7),(R Z5033 u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R (R Z5790 u109 109) u114 114),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128)⟩,⟨(R u63 (R u55 Z2833 55) 63),Z6965,(R u63 (R u55 Z2833 55) 63),(R u63 (R u55 Z2833 55) 63)⟩,(R (R (R Z3998 u12 12) u32 32) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4748 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z973,(R Z5293 u115 115),Z973,Z973⟩,⟨(R u104 Z1961 104),Z6102,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z3321,(R Z7386 u52 52),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4829 u12 12) u32 32) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1132 7),(R (R Z5403 u114 114) u115 115),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2212,Z6404,Z2212,Z2212⟩,⟨Z3568,(R Z7828 u52 52),Z3568,Z3568⟩⟩,⟨⟨Z599,(R Z4933 u117 117),Z599,Z599⟩,⟨(R u28 Z1346 28),(R Z5581 u117 117),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R Z2452 u127 127),(R Z6804 u52 52),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3808⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R Z5083 u115 115),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R u65 Z1700 65),(R (R Z5826 u109 109) u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2947 57),Z7061,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R (R Z4034 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z4768 u12 12) u76 76),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1012,Z5320,Z1012,Z1012⟩,⟨(R u71 Z2016 71),Z6154,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3378,(R Z7533 u95 95),Z3378,Z3378⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4857 u12 12) u76 76),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1205,(R (R Z5439 u32 32) u117 117),Z1205,Z1205⟩,⟨Z2243,Z6472,Z2243,Z2243⟩,Z3627⟩,⟨⟨(R Z647 u109 109),Z4957,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R (R u28 (R Z1415 u12 12) 28) u32 32),(R (R (R Z5628 u32 32) u109 109) u117 117),(R (R u28 (R Z1415 u12 12) 28) u32 32),(R (R u28 (R Z1415 u12 12) 28) u32 32)⟩,⟨(R Z2503 u128 128),Z6871,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3861⟩,⟨⟨(R u1 Z825 1),(R (R Z5168 u109 109) u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1760 u100 100),(R (R Z5855 u114 114) u115 115),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2963 121),(R Z7156 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4176 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4455 u32 32) u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z892,Z5220,Z892,Z892⟩,⟨(R u36 Z1833 36),Z5984,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u57 Z3034 57),Z7242,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z270,(R (R (R Z4791 u12 12) u76 76) u109 109),Z270,Z270⟩,⟨(R Z1074 u117 117),(R (R Z5348 u32 32) u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u57 Z2095 57),Z6252,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3469,(R Z7621 u52 52),Z3469,Z3469⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R Z4880 u12 12) u76 76) u109 109),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1233,(R Z5485 u109 109),Z1233,Z1233⟩,⟨Z2310,Z6604,Z2310,Z2310⟩,Z3715⟩,⟨⟨(R Z701 u94 94),(R Z4984 u32 32),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u62 Z1507 62),(R Z5756 u115 115),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2738,Z6911,Z2738,Z2738⟩,(R (R Z3980 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4724,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z940,(R Z5273 u117 117),Z940,Z940⟩,⟨(R (R Z1922 u109 109) u117 117),Z6048,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u126 Z3197 126),Z7320,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4809 u12 12) u76 76) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1108,(R Z5386 u117 117),Z1108,Z1108⟩,⟨Z2180,Z6334,Z2180,Z2180⟩,⟨Z3521,(R Z7776 u95 95),Z3521,Z3521⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4901 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u28 Z1290 28),(R Z5518 u32 32),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u63 Z2404 63),Z6742,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3763⟩,⟨⟨(R u71 Z736 71),(R (R Z5043 u114 114) u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1659,(R Z5797 u115 115),Z1659,Z1659⟩,⟨(R u63 (R u55 Z2842 55) 63),Z7010,(R u63 (R u55 Z2842 55) 63),(R u63 (R u55 Z2842 55) 63)⟩,(R (R Z4012 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4753 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 Z981 28),(R (R Z5299 u114 114) u117 117),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u104 Z1966 104),Z6116,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z3331,Z7417,Z3331,Z3331⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R (R Z4833 u12 12) u32 32) u76 76) u115 115),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1141 7),(R Z5409 u115 115),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2222,Z6424,Z2222,Z2222⟩,Z3585⟩,⟨⟨Z609,Z4938,Z609,Z609⟩,⟨Z1358,(R Z5601 u32 32),Z1358,Z1358⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z6816 u52 52),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3829⟩,⟨⟨Z798,(R Z5102 u32 32),Z798,Z798⟩,⟨Z1706,(R (R Z5832 u109 109) u117 117),Z1706,Z1706⟩,⟨(R u121 Z2951 121),Z7075,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4044 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4773 u12 12) u76 76),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1020 u92 92),Z5324,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u104 Z2059 104),Z6176,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z3386,Z7554,Z3386,Z3386⟩⟩,⟨⟨Z387,(R (R (R Z4862 u12 12) u76 76) u114 114),Z387,Z387⟩,⟨Z1210,(R Z5459 u115 115),Z1210,Z1210⟩,⟨Z2248,(R Z6500 u95 95),Z2248,Z2248⟩,Z3649⟩,⟨⟨Z652,(R Z4961 u115 115),Z652,Z652⟩,⟨Z1450,(R (R Z5634 u32 32) u117 117),Z1450,Z1450⟩,⟨(R u57 Z2521 57),(R Z6881 u52 52),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3868⟩,⟨⟨(R u65 Z840 65),Z5194,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,Z5874,Z1765,Z1765⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7174,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4244⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4334,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z851 65),(R Z5202 u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1777,Z5910,Z1777,Z1777⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7200 u52 52),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4778 u12 12) u76 76) u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1027,(R Z5334 u114 114),Z1027,Z1027⟩,⟨(R u104 Z2076 104),(R Z6200 u95 95),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3418,(R Z7586 u52 52),Z3418,Z3418⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4868 u12 12) u76 76) u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1219,(R Z5468 u115 115),Z1219,Z1219⟩,⟨(R u36 Z2259 36),Z6520,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3658⟩,⟨⟨Z663,Z4969,Z663,Z663⟩,⟨Z1464,(R (R (R Z5643 u32 32) u115 115) u117 117),Z1464,Z1464⟩,⟨(R (R Z2586 u52 52) u54 54),Z6888,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4608 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z907,(R Z5231 u117 117),Z907,Z907⟩,⟨Z1876,Z6005,Z1876,Z1876⟩,⟨Z3071,(R Z7270 u52 52),Z3071,Z3071⟩⟩,⟨⟨Z296,(R (R Z4796 u12 12) u76 76),Z296,Z296⟩,⟨Z1081,(R Z5367 u114 114),Z1081,Z1081⟩,⟨(R u121 Z2123 121),Z6272,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3489,(R Z7654 u95 95),Z3489,Z3489⟩⟩,⟨⟨Z483,(R (R Z4886 u12 12) u76 76),Z483,Z483⟩,⟨(R u57 Z1253 57),Z5492,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6640,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3735⟩,⟨⟨(R u7 Z707 7),(R Z5015 u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u62 Z1520 62),(R Z5770 u117 117),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R Z2821 u114 114) u117 117),Z6926,(R (R Z2821 u114 114) u117 117),(R (R Z2821 u114 114) u117 117)⟩,(R (R Z3986 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4741 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z966 u115 115),(R Z5285 u109 109),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6068 u95 95),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u63 (R u55 Z3229 55) 63),Z7337,(R u63 (R u55 Z3229 55) 63),(R u63 (R u55 Z3229 55) 63)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4819 u12 12) u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1121,(R (R Z5392 u109 109) u115 115),Z1121,Z1121⟩,⟨Z2188,Z6357,Z2188,Z2188⟩,⟨Z3534,(R (R Z7792 u52 52) u95 95),Z3534,Z3534⟩⟩,⟨⟨Z535,Z4923,Z535,Z535⟩,⟨Z1313,(R (R Z5562 u109 109) u117 117),Z1313,Z1313⟩,⟨(R u63 Z2418 63),(R Z6762 u52 52),(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3782⟩,⟨⟨(R Z754 u95 95),(R Z5065 u109 109),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u1 Z1678 1),(R Z5812 u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u104 Z2920 104),(R Z7032 u52 52),(R u104 Z2920 104),(R u104 Z2920 104)⟩,(R (R Z4022 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4759 u12 12) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z999,(R Z5307 u117 117),Z999,Z999⟩,⟨(R u55 (R u7 Z1993 7) 55),(R Z6134 u95 95),(R u55 (R u7 Z1993 7) 55),(R u55 (R u7 Z1993 7) 55)⟩,⟨Z3353,Z7483,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4850 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u55 (R u7 Z1149 7) 55),(R Z5426 u115 115),(R u55 (R u7 Z1149 7) 55),(R u55 (R u7 Z1149 7) 55)⟩,⟨Z2236,(R Z6444 u52 52),Z2236,Z2236⟩,Z3606⟩,⟨⟨Z621,(R Z4947 u115 115),Z621,Z621⟩,⟨(R Z1391 u92 92),(R Z5614 u32 32),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u104 Z2485 104),(R Z6837 u52 52),(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3839⟩,⟨⟨(R Z806 u76 76),Z5138,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u36 Z1723 36),(R Z5840 u114 114),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u121 Z2956 121),Z7101,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4392 u109 109),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z864,Z5206,Z864,Z864⟩,⟨(R (R Z1814 u100 100) u115 115),Z5958,(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R u57 Z3021 57),(R Z7218 u95 95),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4782 u12 12) u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1047,(R Z5341 u32 32),Z1047,Z1047⟩,⟨(R u104 Z2080 104),Z6224,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z3428,(R Z7602 u95 95),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4872 u12 12) u76 76) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1224,(R Z5477 u117 117),Z1224,Z1224⟩,⟨Z2280,(R Z6577 u95 95),Z2280,Z2280⟩,Z3675⟩,⟨⟨Z680,(R Z4973 u114 114),Z680,Z680⟩,⟨(R Z1472 u61 61),(R Z5712 u115 115),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R (R Z2713 u100 100) u114 114) u115 115),Z6893,(R (R (R Z2713 u100 100) u114 114) u115 115),(R (R (R Z2713 u100 100) u114 114) u115 115)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4636 u109 109) u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z914 u114 114),(R (R Z5242 u32 32) u115 115),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1893,(R Z6021 u52 52),Z1893,Z1893⟩,⟨(R (R Z3119 u92 92) u128 128),(R Z7288 u52 52),(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4802 u12 12) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1093,Z5373,Z1093,Z1093⟩,⟨(R Z2157 u46 46),Z6300,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3500,Z7675,Z3500,Z3500⟩⟩,⟨⟨(R Z487 u76 76),(R (R (R Z4891 u12 12) u76 76) u114 114),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u121 Z1270 121),(R (R Z5499 u115 115) u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u126 Z2390 126),Z6664,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3754⟩,⟨⟨(R u7 Z716 7),(R Z5029 u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u63 Z1569 63),(R Z5780 u115 115),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u55 Z2829 55),Z6940,(R u55 Z2829 55),(R u55 Z2829 55)⟩,(R (R Z3994 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4745 u12 12) u76 76) u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z970,(R Z5289 u109 109),Z970,Z970⟩,⟨(R u104 Z1953 104),Z6086,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z3317,Z7377,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4823 u12 12) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1127 u94 94),(R Z5397 u114 114),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2204,Z6380,Z2204,Z2204⟩,⟨Z3548,(R Z7813 u52 52),Z3548,Z3548⟩⟩,⟨⟨(R Z543 u76 76),Z4930,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R Z1339 u94 94),(R Z5574 u114 114),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2449 u109 109),Z6795,(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3803⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z5078,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R u65 Z1694 65),(R (R (R Z5823 u109 109) u114 114) u115 115),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2940 57),Z7055,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R (R Z4027 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4764 u12 12) u76 76) u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1006,Z5317,Z1006,Z1006⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6144,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3373,Z7498,Z3373,Z3373⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R (R Z4854 u12 12) u76 76) u115 115),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z5435 u32 32) u109 109),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨Z2240,Z6468,Z2240,Z2240⟩,Z3611⟩,⟨⟨Z628,Z4952,Z628,Z628⟩,⟨(R u28 Z1398 28),(R (R Z5625 u32 32) u109 109),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2493,Z6863,Z2493,Z2493⟩,Z3858⟩,⟨⟨(R u1 Z814 1),(R Z5151 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1743,(R Z5847 u117 117),Z1743,Z1743⟩,⟨(R u121 Z2960 121),Z7149,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4154⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4408 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z885,(R Z5216 u114 114),Z885,Z885⟩,⟨(R u36 Z1820 36),Z5972,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7224,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z267,(R (R Z4788 u12 12) u76 76),Z267,Z267⟩,⟨Z1070,(R Z5345 u32 32),Z1070,Z1070⟩,⟨(R u57 Z2086 57),Z6244,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3446,(R Z7610 u52 52),Z3446,Z3446⟩⟩,⟨⟨Z440,(R (R (R (R Z4877 u12 12) u76 76) u109 109) u114 114),Z440,Z440⟩,⟨Z1229,(R (R Z5482 u109 109) u114 114),Z1229,Z1229⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z6588 u95 95),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3710⟩,⟨⟨Z693,(R Z4980 u32 32),Z693,Z693⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z5725 u109 109),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R (R Z2718 u100 100) u114 114),Z6898,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,(R (R Z3974 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4700 u115 115),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z922,(R Z5264 u117 117),Z922,Z922⟩,⟨Z1898,Z6036,Z1898,Z1898⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7300,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4806 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1103,(R Z5378 u117 117),Z1103,Z1103⟩,⟨Z2173,Z6320,Z2173,Z2173⟩,⟨Z3506,(R Z7728 u52 52),Z3506,Z3506⟩⟩,⟨⟨Z491,(R (R (R Z4896 u12 12) u76 76) u115 115),Z491,Z491⟩,⟨(R u121 Z1279 121),(R (R Z5513 u32 32) u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2401,Z6725,Z2401,Z2401⟩,Z3760⟩,⟨⟨(R u7 Z723 7),(R Z5038 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R (R Z5791 u109 109) u115 115),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128)⟩,⟨(R u63 (R u55 Z2836 55) 63),(R Z6969 u52 52),(R u63 (R u55 Z2836 55) 63),(R u63 (R u55 Z2836 55) 63)⟩,(R (R (R Z3999 u12 12) u32 32) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4749 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u28 Z975 28),(R Z5294 u117 117),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u104 Z1962 104),Z6104,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z3322,Z7392,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R (R Z4830 u12 12) u32 32) u76 76) u109 109),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1135 7),(R (R Z5404 u114 114) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2214,Z6408,Z2214,Z2214⟩,⟨Z3570,(R Z7830 u52 52),Z3570,Z3570⟩⟩,⟨⟨Z602,Z4934,Z602,Z602⟩,⟨(R u28 Z1347 28),(R Z5598 u32 32),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6807,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3823⟩,⟨⟨Z787,Z5085,Z787,Z787⟩,⟨(R u65 Z1701 65),(R (R (R Z5828 u109 109) u115 115) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7062,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R (R (R Z4036 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4769 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1015,(R Z5321 u114 114),Z1015,Z1015⟩,⟨(R u71 Z2018 71),Z6158,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3382,Z7540,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4859 u12 12) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1206 u32 32),Z5454,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u36 Z2244 36),Z6480,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3644⟩,⟨⟨(R Z649 u109 109),(R Z4958 u109 109),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R (R u28 (R Z1419 u12 12) 28) u32 32),(R (R Z5629 u32 32) u109 109),(R (R u28 (R Z1419 u12 12) 28) u32 32),(R (R u28 (R Z1419 u12 12) 28) u32 32)⟩,⟨(R u57 Z2509 57),(R Z6872 u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3862⟩,⟨⟨(R u1 Z827 1),Z5175,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1761 u100 100) u114 114),(R (R Z5857 u114 114) u117 117),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u121 Z2964 121),Z7167,(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4180⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4528,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z895,(R Z5222 u32 32),Z895,Z895⟩,⟨(R (R (R u36 Z1839 36) u40 40) u52 52),Z5988,(R (R (R u36 Z1839 36) u40 40) u52 52),(R (R (R u36 Z1839 36) u40 40) u52 52)⟩,⟨(R u121 Z3047 121),(R Z7259 u95 95),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z289,(R (R Z4792 u12 12) u76 76),Z289,Z289⟩,⟨(R Z1075 u117 117),Z5363,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u57 Z2100 57),(R Z6260 u95 95),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3470,Z7627,Z3470,Z3470⟩⟩,⟨⟨(R Z464 u12 12),(R (R (R Z4881 u12 12) u76 76) u109 109),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1235,(R Z5486 u109 109),Z1235,Z1235⟩,⟨Z2313,Z6614,Z2313,Z2313⟩,Z3716⟩,⟨⟨(R Z702 u94 94),(R (R Z4985 u32 32) u114 114),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u62 Z1509 62),(R Z5757 u117 117),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6919,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z3981 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4734 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z942,Z5274,Z942,Z942⟩,⟨(R (R Z1923 u109 109) u117 117),Z6052,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u126 Z3198 126),Z7326,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4810 u12 12) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1109,Z5387,Z1109,Z1109⟩,⟨Z2183,Z6340,Z2183,Z2183⟩,⟨Z3522,(R (R Z7780 u52 52) u95 95),Z3522,Z3522⟩⟩,⟨⟨(R Z515 u12 12),Z4906,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u28 Z1291 28),(R Z5538 u117 117),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u63 Z2407 63),Z6745,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3775⟩,⟨⟨(R u71 Z740 71),(R Z5044 u114 114),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1663 1),Z5799,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2878,(R Z7014 u52 52),Z2878,Z2878⟩,(R (R Z4014 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4754 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z982,(R Z5300 u114 114),Z982,Z982⟩,⟨Z1975,Z6118,Z1975,Z1975⟩,⟨Z3335,Z7428,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R (R Z4834 u12 12) u32 32) u76 76) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1143 7),(R Z5410 u115 115),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2223,Z6426,Z2223,Z2223⟩,Z3589⟩,⟨⟨Z611,Z4942,Z611,Z611⟩,⟨Z1381,(R (R Z5604 u32 32) u117 117),Z1381,Z1381⟩,⟨(R (R Z2477 u46 46) u64 64),Z6823,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3830⟩,⟨⟨Z799,(R Z5111 u117 117),Z799,Z799⟩,⟨Z1712,(R (R Z5833 u109 109) u117 117),Z1712,Z1712⟩,⟨(R u121 Z2952 121),Z7076,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4069 u32 32)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4774 u12 12) u76 76),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1021 u92 92),Z5325,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u104 Z2064 104),Z6180,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z3388,Z7572,Z3388,Z3388⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4863 u12 12) u76 76) u115 115),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1212,(R Z5460 u117 117),Z1212,Z1212⟩,⟨(R u36 Z2250 36),Z6504,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3651⟩,⟨⟨Z653,(R Z4962 u117 117),Z653,Z653⟩,⟨Z1455,(R Z5636 u32 32),Z1455,Z1455⟩,⟨Z2570,Z6884,Z2570,Z2570⟩,Z3873⟩,⟨⟨(R u65 Z843 65),Z5198,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1768 36),Z5878,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7175,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4248⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4352 u115 115),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z853 65),(R Z5203 u115 115),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1791,(R Z5918 u95 95),Z1791,Z1791⟩,⟨Z3018,Z7202,Z3018,Z3018⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4779 u12 12) u76 76) u115 115),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1032,(R Z5335 u115 115),Z1032,Z1032⟩,⟨(R u104 (R Z2077 u100 100) 104),Z6204,(R u104 (R Z2077 u100 100) 104),(R u104 (R Z2077 u100 100) 104)⟩,⟨Z3422,(R Z7598 u95 95),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4869 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1221,(R Z5469 u117 117),Z1221,Z1221⟩,⟨Z2269,Z6524,Z2269,Z2269⟩,Z3663⟩,⟨⟨(R Z675 u46 46),Z4970,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R Z1469 u61 61),(R (R Z5644 u32 32) u115 115),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u55 Z2632 55),Z6889,(R u55 Z2632 55),(R u55 Z2632 55)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4630 u109 109) u115 115),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z911,Z5232,Z911,Z911⟩,⟨Z1879,Z6008,Z1879,Z1879⟩,⟨(R u28 Z3081 28),Z7275,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨Z297,(R (R Z4797 u12 12) u76 76),Z297,Z297⟩,⟨Z1082,(R Z5369 u117 117),Z1082,Z1082⟩,⟨Z2136,Z6284,Z2136,Z2136⟩,⟨Z3491,Z7661,Z3491,Z3491⟩⟩,⟨⟨Z484,(R (R Z4887 u12 12) u76 76),Z484,Z484⟩,⟨(R u57 Z1254 57),(R (R Z5494 u114 114) u115 115),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2321 u61 61),Z6644,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3737⟩,⟨⟨(R u7 Z710 7),(R Z5017 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1565,(R (R Z5774 u114 114) u115 115),Z1565,Z1565⟩,⟨(R u55 Z2826 55),Z6934,(R u55 Z2826 55),(R u55 Z2826 55)⟩,(R (R Z3988 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4742 u12 12) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z967 u115 115),(R (R Z5286 u109 109) u114 114),(R Z967 u115 115),(R Z967 u115 115)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6072,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u63 Z3230 63),Z7347,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4820 u12 12) u76 76) u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1123 u94 94),(R (R Z5393 u109 109) u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2189,Z6360,Z2189,Z2189⟩,⟨Z3545,Z7800,Z3545,Z3545⟩⟩,⟨⟨Z538,(R Z4924 u32 32),Z538,Z538⟩,⟨Z1322,(R Z5568 u117 117),Z1322,Z1322⟩,⟨Z2423,Z6773,Z2423,Z2423⟩,Z3783⟩,⟨⟨Z758,(R Z5068 u115 115),Z758,Z758⟩,⟨Z1680,(R (R Z5818 u109 109) u115 115),Z1680,Z1680⟩,⟨(R u104 Z2923 104),Z7037,(R u104 Z2923 104),(R u104 Z2923 104)⟩,(R (R Z4024 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4761 u12 12) u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1000,(R Z5308 u117 117),Z1000,Z1000⟩,⟨(R u7 Z1995 7),(R Z6136 u95 95),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3355,Z7490,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4851 u12 12) u76 76) u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1158 71),(R Z5427 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2237,Z6452,Z2237,Z2237⟩,Z3608⟩,⟨⟨Z623,(R Z4948 u117 117),Z623,Z623⟩,⟨(R (R Z1392 u92 92) u95 95),(R Z5618 u32 32),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨Z2487,(R Z6850 u95 95),Z2487,Z2487⟩,Z3840⟩,⟨⟨Z808,(R Z5140 u109 109),Z808,Z808⟩,⟨(R u36 Z1724 36),(R Z5841 u114 114),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u121 Z2957 121),Z7112,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4404 u115 115),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z877,(R Z5209 u32 32),Z877,Z877⟩,⟨(R (R Z1815 u100 100) u115 115),Z5960,(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R u57 Z3022 57),Z7219,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4784 u12 12) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1049,(R Z5342 u32 32),Z1049,Z1049⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z6228 u52 52),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨Z3441,(R (R Z7603 u52 52) u95 95),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4873 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1225,Z5478,Z1225,Z1225⟩,⟨(R Z2289 u100 100),(R Z6578 u95 95),(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3677⟩,⟨⟨Z683,(R Z4975 u117 117),Z683,Z683⟩,⟨Z1490,(R Z5717 u109 109),Z1490,Z1490⟩,⟨(R (R (R Z2715 u100 100) u114 114) u115 115),Z6894,(R (R (R Z2715 u100 100) u114 114) u115 115),(R (R (R Z2715 u100 100) u114 114) u115 115)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4644 u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z915 u114 114),(R (R Z5243 u32 32) u117 117),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1894,(R Z6024 u52 52),Z1894,Z1894⟩,⟨(R (R Z3120 u92 92) u128 128),Z7294,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4803 u12 12) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1098 u54 54),(R Z5374 u109 109),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R Z2159 u46 46),Z6304,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3501,(R Z7676 u52 52),Z3501,Z3501⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4892 u12 12) u76 76) u114 114),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u121 Z1271 121),(R Z5500 u115 115),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u126 Z2391 126),(R Z6668 u52 52),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3756⟩,⟨⟨(R u7 Z719 7),(R (R Z5031 u109 109) u115 115),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1574 u32 32),(R Z5784 u117 117),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u63 (R u55 Z2830 55) 63),Z6953,(R u63 (R u55 Z2830 55) 63),(R u63 (R u55 Z2830 55) 63)⟩,(R (R Z3996 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4746 u12 12) u76 76) u115 115),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z971,(R Z5290 u109 109),Z971,Z971⟩,⟨(R u104 Z1954 104),Z6092,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z3318,Z7384,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4827 u12 12) u32 32) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1128 u94 94),(R Z5399 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2207,Z6392,Z2207,Z2207⟩,⟨Z3550,(R Z7815 u52 52),Z3550,Z3550⟩⟩,⟨⟨(R Z544 u76 76),(R Z4931 u114 114),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z5577 u115 115) u117 117),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6800,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3805⟩,⟨⟨(R Z780 u12 12),Z5079,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1695 65),(R (R (R Z5824 u109 109) u114 114) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2945 57),Z7056,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R (R Z4030 u12 12) u76 76) u115 115)⟩⟩,⟨⟨⟨Z141,(R (R Z4765 u12 12) u76 76),Z141,Z141⟩,⟨Z1008,Z5318,Z1008,Z1008⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6146,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z3375,(R Z7499 u52 52),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4855 u12 12) u76 76) u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1182,(R Z5436 u32 32),Z1182,Z1182⟩,⟨Z2241,Z6469,Z2241,Z2241⟩,Z3613⟩,⟨⟨Z631,(R Z4953 u32 32),Z631,Z631⟩,⟨(R u28 Z1403 28),(R (R (R Z5626 u32 32) u109 109) u114 114),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u104 Z2495 104),Z6866,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3859⟩,⟨⟨(R u1 Z817 1),(R Z5157 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1756,(R Z5848 u117 117),Z1756,Z1756⟩,⟨(R u121 Z2961 121),Z7154,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4170 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4412,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z888,(R Z5217 u115 115),Z888,Z888⟩,⟨(R u36 Z1822 36),Z5976,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u57 Z3032 57),(R Z7225 u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z268,(R (R Z4789 u12 12) u76 76),Z268,Z268⟩,⟨(R Z1072 u117 117),(R (R Z5346 u32 32) u114 114),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u57 Z2089 57),Z6245,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3447,Z7615,Z3447,Z3447⟩⟩,⟨⟨Z459,(R (R (R (R Z4878 u12 12) u76 76) u109 109) u115 115),Z459,Z459⟩,⟨Z1231,(R (R Z5483 u109 109) u115 115),Z1231,Z1231⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z6592 u95 95),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3712⟩,⟨⟨Z696,(R Z4981 u32 32),Z696,Z696⟩,⟨(R Z1498 u94 94),(R (R Z5739 u114 114) u117 117),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u55 Z2731 55),(R Z6899 u52 52),(R u55 Z2731 55),(R u55 Z2731 55)⟩,(R (R Z3976 u12 12) u76 76)⟩⟩,⟨⟨⟨Z35,(R Z4712 u117 117),Z35,Z35⟩,⟨Z926,Z5266,Z926,Z926⟩,⟨(R Z1919 u109 109),Z6040,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u62 Z3190 62),Z7301,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4807 u12 12) u76 76) u114 114),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1105,Z5379,Z1105,Z1105⟩,⟨Z2175,Z6324,Z2175,Z2175⟩,⟨Z3517,(R Z7770 u95 95),Z3517,Z3517⟩⟩,⟨⟨(R Z492 u76 76),(R (R (R Z4898 u12 12) u76 76) u117 117),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u121 Z1280 121),(R (R Z5516 u32 32) u115 115),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2402,(R Z6729 u52 52),Z2402,Z2402⟩,Z3761⟩,⟨⟨(R u7 Z725 7),Z5039,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R Z5792 u109 109) u117 117),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨(R u55 Z2837 55),Z6976,(R u55 Z2837 55),(R u55 Z2837 55)⟩,(R (R Z4006 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4751 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z976,Z5296,Z976,Z976⟩,⟨(R u104 Z1963 104),Z6108,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z3325,(R Z7393 u52 52),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4831 u12 12) u32 32) u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1137 7),(R Z5405 u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2219,(R Z6416 u95 95),Z2219,Z2219⟩,⟨Z3581,(R Z7849 u52 52),Z3581,Z3581⟩⟩,⟨⟨Z605,Z4935,Z605,Z605⟩,⟨(R u28 Z1349 28),(R Z5599 u32 32),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2454,Z6812,Z2454,Z2454⟩,Z3827⟩,⟨⟨Z788,(R Z5089 u32 32),Z788,Z788⟩,⟨(R u65 Z1703 65),(R (R Z5829 u109 109) u115 115),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2949 121),Z7070,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4038 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4770 u12 12) u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1017 u92 92),(R Z5322 u115 115),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u71 Z2021 71),Z6160,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3384,Z7546,Z3384,Z3384⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R (R Z4860 u12 12) u76 76) u109 109),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R Z1207 u32 32),(R Z5456 u109 109),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2245,Z6484,Z2245,Z2245⟩,Z3645⟩,⟨⟨(R Z650 u109 109),Z4959,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1447,(R (R Z5630 u32 32) u109 109),Z1447,Z1447⟩,⟨(R u57 Z2512 57),Z6878,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3863⟩,⟨⟨(R u1 Z828 1),(R (R Z5178 u114 114) u115 115),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R Z5858 u114 114) u117 117),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2965,(R Z7168 u52 52),Z2965,Z2965⟩,(R Z4224 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4592 u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z901,Z5228,Z901,Z901⟩,⟨(R (R u36 Z1842 36) u52 52),(R Z5996 u95 95),(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨(R u121 Z3048 121),(R Z7261 u95 95),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z293,(R (R (R Z4793 u12 12) u76 76) u114 114),Z293,Z293⟩,⟨Z1076,Z5364,Z1076,Z1076⟩,⟨(R u121 Z2112 121),Z6264,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3471,(R Z7628 u52 52),Z3471,Z3471⟩⟩,⟨⟨Z472,(R (R (R Z4883 u12 12) u76 76) u114 114),Z472,Z472⟩,⟨(R u57 Z1239 57),(R Z5488 u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6616,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3718⟩,⟨⟨(R Z703 u94 94),(R (R Z4987 u32 32) u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u62 Z1510 62),Z5758,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2812 126),Z6920,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R (R Z3982 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4735 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z943,(R Z5277 u109 109),Z943,Z943⟩,⟨Z1924,Z6056,Z1924,Z1924⟩,⟨(R u126 Z3207 126),Z7329,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4811 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1114,Z5388,Z1114,Z1114⟩,⟨Z2185,(R Z6344 u52 52),Z2185,Z2185⟩,⟨Z3524,(R Z7783 u95 95),Z3524,Z3524⟩⟩,⟨⟨(R Z517 u12 12),(R Z4917 u117 117),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u28 Z1299 28),(R Z5545 u114 114),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u63 Z2409 63),Z6757,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3776⟩,⟨⟨(R u71 Z742 71),(R (R Z5047 u115 115) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1666 1),(R (R Z5802 u114 114) u115 115),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),Z7016,(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩,(R (R Z4016 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4755 u12 12) u32 32) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 Z984 28),(R Z5301 u114 114),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1977,Z6120,Z1977,Z1977⟩,⟨Z3341,(R Z7455 u95 95),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4835 u12 12) u32 32) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u55 (R u7 Z1145 7) 55),(R Z5413 u117 117),(R u55 (R u7 Z1145 7) 55),(R u55 (R u7 Z1145 7) 55)⟩,⟨Z2224,Z6428,Z2224,Z2224⟩,Z3594⟩,⟨⟨Z615,(R Z4944 u109 109),Z615,Z615⟩,⟨(R (R Z1388 u92 92) u95 95),(R Z5606 u32 32),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z6827 u52 52),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,Z3831⟩,⟨⟨Z800,(R (R Z5119 u32 32) u109 109),Z800,Z800⟩,⟨(R u36 Z1715 36),(R Z5835 u109 109),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R u121 Z2953 121),Z7087,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4088⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z4775 u12 12) u76 76),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1022 u92 92),Z5330,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u104 Z2070 104),Z6184,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z3412,(R Z7576 u52 52),Z3412,Z3412⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4864 u12 12) u76 76) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1213,Z5464,Z1213,Z1213⟩,⟨(R u36 Z2253 36),Z6508,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3653⟩,⟨⟨Z654,Z4963,Z654,Z654⟩,⟨Z1458,(R (R (R Z5639 u32 32) u114 114) u117 117),Z1458,Z1458⟩,⟨(R (R Z2581 u52 52) u54 54),Z6885,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3874⟩,⟨⟨(R u65 Z845 65),Z5199,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1771 36),Z5894,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7182,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4274⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4356 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z854 65),(R Z5204 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1802,Z5942,Z1802,Z1802⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7206 u95 95),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4780 u12 12) u76 76) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1044,(R Z5336 u117 117),Z1044,Z1044⟩,⟨(R u104 (R Z2078 u100 100) 104),Z6208,(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,⟨Z3425,(R Z7599 u95 95),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4870 u12 12) u76 76) u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1222,Z5470,Z1222,Z1222⟩,⟨Z2271,(R Z6572 u95 95),Z2271,Z2271⟩,Z3668⟩,⟨⟨(R Z677 u46 46),(R Z4971 u109 109),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R Z1470 u61 61),(R (R Z5647 u32 32) u117 117),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R Z2637 u52 52),Z6890,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4632 u109 109) u115 115),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z912 u114 114),(R Z5236 u32 32),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1885,Z6016,Z1885,Z1885⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7276 u52 52),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z298,(R (R Z4799 u12 12) u76 76),Z298,Z298⟩,⟨Z1084,Z5370,Z1084,Z1084⟩,⟨Z2145,(R Z6288 u52 52),Z2145,Z2145⟩,⟨Z3495,Z7667,Z3495,Z3495⟩⟩,⟨⟨Z485,(R (R (R (R Z4889 u12 12) u76 76) u114 114) u115 115),Z485,Z485⟩,⟨(R u121 Z1265 121),(R (R Z5495 u114 114) u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u126 Z2386 126),(R Z6648 u52 52),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3738⟩,⟨⟨(R u7 Z713 7),Z5018,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u63 Z1566 63),(R Z5776 u114 114),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u63 (R u55 Z2827 55) 63),(R Z6937 u95 95),(R u63 (R u55 Z2827 55) 63),(R u63 (R u55 Z2827 55) 63)⟩,(R (R Z3990 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4743 u12 12) u76 76) u109 109),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z968 u115 115),(R (R Z5287 u109 109) u115 115),(R Z968 u115 115),(R Z968 u115 115)⟩,⟨(R u104 Z1951 104),Z6076,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u63 (R u55 Z3231 55) 63),(R Z7364 u95 95),(R u63 (R u55 Z3231 55) 63),(R u63 (R u55 Z3231 55) 63)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4821 u12 12) u76 76) u115 115),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1124 u94 94),(R Z5394 u109 109),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2196,(R Z6368 u95 95),Z2196,Z2196⟩,⟨Z3546,(R Z7801 u52 52),Z3546,Z3546⟩⟩,⟨⟨(R Z540 u76 76),Z4927,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z5572 u114 114) u115 115),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2432,Z6787,Z2432,Z2432⟩,Z3784⟩,⟨⟨Z762,(R Z5069 u117 117),Z762,Z762⟩,⟨(R u65 Z1689 65),(R (R Z5819 u109 109) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2926 u119 119) u128 128),Z7047,(R (R Z2926 u119 119) u128 128),(R (R Z2926 u119 119) u128 128)⟩,(R (R (R Z4025 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4762 u12 12) u76 76) u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1002,Z5310,Z1002,Z1002⟩,⟨(R u55 (R u7 Z1996 7) 55),Z6138,(R u55 (R u7 Z1996 7) 55),(R u55 (R u7 Z1996 7) 55)⟩,⟨Z3357,(R Z7492 u95 95),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4852 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1161 71),(R Z5432 u32 32),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2238,(R Z6460 u95 95),Z2238,Z2238⟩,Z3609⟩,⟨⟨Z625,Z4949,Z625,Z625⟩,⟨(R Z1393 u95 95),(R (R Z5621 u32 32) u117 117),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u104 Z2489 104),(R (R Z6854 u52 52) u95 95),(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3841⟩,⟨⟨(R Z809 u76 76),(R Z5142 u114 114),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u36 Z1726 36),(R (R Z5843 u115 115) u117 117),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u121 Z2958 121),(R Z7139 u95 95),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4405 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z879,(R Z5214 u109 109),Z879,Z879⟩,⟨(R (R Z1816 u100 100) u115 115),Z5964,(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7221,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4785 u12 12) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1051,(R Z5343 u32 32),Z1051,Z1051⟩,⟨(R u104 (R Z2082 u100 100) 104),Z6236,(R u104 (R Z2082 u100 100) 104),(R u104 (R Z2082 u100 100) 104)⟩,⟨Z3443,Z7605,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4874 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1226,Z5479,Z1226,Z1226⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z6580 u95 95),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3707⟩,⟨⟨Z689,Z4976,Z689,Z689⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z5719 u114 114),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R (R (R Z2716 u100 100) u114 114) u115 115),Z6895,(R (R (R Z2716 u100 100) u114 114) u115 115),(R (R (R Z2716 u100 100) u114 114) u115 115)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4660 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z916 u114 114),Z5258,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1895,Z6030,Z1895,Z1895⟩,⟨(R Z3121 u92 92),Z7295,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4804 u12 12) u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1101 u54 54),(R Z5376 u114 114),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R Z2161 u46 46),Z6308,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3503,(R Z7683 u52 52),Z3503,Z3503⟩⟩,⟨⟨(R Z489 u76 76),(R (R (R (R Z4894 u12 12) u76 76) u115 115) u117 117),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u121 Z1274 121),(R Z5503 u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u126 Z2393 126),(R Z6704 u52 52),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3758⟩,⟨⟨(R u7 Z720 7),(R (R Z5032 u109 109) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1653 u92 92) u94 94) u95 95),Z5786,(R (R (R Z1653 u92 92) u94 94) u95 95),(R (R (R Z1653 u92 92) u94 94) u95 95)⟩,⟨(R u55 Z2832 55),(R Z6957 u52 52),(R u55 Z2832 55),(R u55 Z2832 55)⟩,(R (R (R Z3997 u12 12) u32 32) u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4747 u12 12) u76 76) u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u28 Z972 28),(R Z5292 u114 114),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1959,(R Z6093 u52 52),Z1959,Z1959⟩,⟨Z3319,Z7385,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4828 u12 12) u32 32) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1129,Z5401,Z1129,Z1129⟩,⟨Z2210,(R Z6396 u52 52),Z2210,Z2210⟩,⟨Z3566,Z7827,Z3566,Z3566⟩⟩,⟨⟨Z545,(R Z4932 u115 115),Z545,Z545⟩,⟨Z1341,(R Z5578 u115 115),Z1341,Z1341⟩,⟨(R (R Z2451 u109 109) u127 127),Z6803,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3806⟩,⟨⟨(R Z782 u32 32),(R Z5080 u109 109),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u65 Z1698 65),(R (R Z5825 u109 109) u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2946 57),(R Z7059 u95 95),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R (R Z4032 u12 12) u76 76) u115 115)⟩⟩,⟨⟨⟨(R u36 Z157 36),(R (R Z4766 u12 12) u76 76),(R u36 Z157 36),(R u36 Z157 36)⟩,⟨Z1009,(R Z5319 u109 109),Z1009,Z1009⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6148,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z3376,Z7506,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4856 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1203 u32 32),(R (R Z5438 u32 32) u115 115),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2242,Z6470,Z2242,Z2242⟩,Z3620⟩,⟨⟨Z646,Z4956,Z646,Z646⟩,⟨(R u28 Z1409 28),(R (R (R Z5627 u32 32) u109 109) u115 115),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u104 Z2498 104),(R Z6867 u52 52),(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3860⟩,⟨⟨(R u1 Z823 1),(R Z5160 u115 115),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1759 u100 100) u114 114),(R (R Z5854 u114 114) u115 115),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u121 Z2962 121),Z7155,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4172 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4453 u32 32) u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z891,(R Z5218 u117 117),Z891,Z891⟩,⟨(R u36 Z1827 36),Z5980,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u57 Z3033 57),Z7232,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z269,(R (R Z4790 u12 12) u76 76),Z269,Z269⟩,⟨(R Z1073 u117 117),(R (R Z5347 u32 32) u115 115),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u57 Z2091 57),Z6248,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3458,Z7620,Z3458,Z3458⟩⟩,⟨⟨(R Z461 u12 12),(R (R (R (R Z4879 u12 12) u76 76) u109 109) u117 117),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1232,(R (R Z5484 u109 109) u117 117),Z1232,Z1232⟩,⟨Z2306,(R (R Z6596 u52 52) u95 95),Z2306,Z2306⟩,Z3713⟩,⟨⟨(R Z699 u94 94),(R (R Z4983 u32 32) u109 109),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1499 u95 95),(R Z5753 u109 109),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u55 Z2735 55),Z6901,(R u55 Z2735 55),(R u55 Z2735 55)⟩,(R (R Z3978 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4716 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z938,(R Z5272 u115 115),Z938,Z938⟩,⟨(R (R Z1921 u109 109) u117 117),Z6044,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),Z7314,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4808 u12 12) u76 76) u115 115),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1106,Z5383,Z1106,Z1106⟩,⟨Z2177,Z6328,Z2177,Z2177⟩,⟨Z3519,(R (R Z7774 u52 52) u95 95),Z3519,Z3519⟩⟩,⟨⟨Z493,(R (R (R Z4899 u12 12) u76 76) u117 117),Z493,Z493⟩,⟨Z1288,(R (R Z5517 u32 32) u117 117),Z1288,Z1288⟩,⟨Z2403,Z6734,Z2403,Z2403⟩,Z3762⟩,⟨⟨(R u71 Z733 71),(R (R Z5042 u114 114) u115 115),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z5793 u109 109),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u63 (R u55 Z2839 55) 63),(R Z7003 u95 95),(R u63 (R u55 Z2839 55) 63),(R u63 (R u55 Z2839 55) 63)⟩,(R (R Z4010 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4752 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u28 Z978 28),(R (R Z5298 u114 114) u115 115),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u104 Z1965 104),Z6112,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z3326,Z7405,Z3326,Z3326⟩⟩,⟨⟨Z334,(R (R (R (R Z4832 u12 12) u32 32) u76 76) u114 114),Z334,Z334⟩,⟨(R u55 (R u7 Z1139 7) 55),(R Z5406 u114 114),(R u55 (R u7 Z1139 7) 55),(R u55 (R u7 Z1139 7) 55)⟩,⟨Z2220,Z6420,Z2220,Z2220⟩,Z3583⟩,⟨⟨Z606,Z4937,Z606,Z606⟩,⟨(R u28 Z1350 28),(R (R Z5600 u32 32) u109 109),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2461,Z6815,Z2461,Z2461⟩,Z3828⟩,⟨⟨Z794,Z5091,Z794,Z794⟩,⟨(R u65 Z1704 65),(R (R Z5830 u109 109) u115 115),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2950 121),(R Z7073 u95 95),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4042 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R (R Z4771 u12 12) u32 32) u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1018 u92 92),(R Z5323 u117 117),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u104 Z2058 104),Z6172,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z3385,Z7549,Z3385,Z3385⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4861 u12 12) u76 76),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1209,(R Z5458 u114 114),Z1209,Z1209⟩,⟨(R u36 Z2247 36),(R Z6488 u52 52),(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3647⟩,⟨⟨(R Z651 u109 109),(R Z4960 u114 114),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1449,(R (R Z5632 u32 32) u114 114),Z1449,Z1449⟩,⟨(R u57 Z2518 57),(R Z6879 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3866⟩,⟨⟨(R u1 Z830 1),(R (R Z5183 u115 115) u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5860 u114 114),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7173,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4240 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4596,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z902,(R Z5229 u114 114),Z902,Z902⟩,⟨(R (R (R u36 Z1844 36) u40 40) u52 52),Z6000,(R (R (R u36 Z1844 36) u40 40) u52 52),(R (R (R u36 Z1844 36) u40 40) u52 52)⟩,⟨(R u121 Z3060 121),(R Z7262 u95 95),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z294,(R (R (R Z4794 u12 12) u76 76) u115 115),Z294,Z294⟩,⟨Z1077,(R Z5365 u109 109),Z1077,Z1077⟩,⟨(R u121 Z2117 121),Z6268,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3472,(R Z7630 u52 52),Z3472,Z3472⟩⟩,⟨⟨Z473,(R (R (R Z4884 u12 12) u76 76) u115 115),Z473,Z473⟩,⟨(R u57 Z1242 57),(R Z5490 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6620,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3722⟩,⟨⟨(R Z704 u94 94),(R Z5008 u117 117),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u62 Z1518 62),(R (R Z5764 u109 109) u117 117),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u126 Z2813 126),(R Z6923 u95 95),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R Z3983 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4736 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z948,(R Z5281 u117 117),Z948,Z948⟩,⟨Z1931,Z6057,Z1931,Z1931⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z7330 u52 52),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4813 u12 12) u32 32) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1115,(R Z5390 u109 109),Z1115,Z1115⟩,⟨Z2186,Z6352,Z2186,Z2186⟩,⟨Z3527,(R Z7784 u95 95),Z3527,Z3527⟩⟩,⟨⟨(R Z518 u12 12),Z4918,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u28 Z1300 28),(R Z5547 u117 117),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u63 Z2413 63),Z6758,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3778⟩,⟨⟨(R u71 Z746 71),(R Z5052 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1672 1),(R (R Z5803 u114 114) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u104 Z2916 104),Z7024,(R u104 Z2916 104),(R u104 Z2916 104)⟩,(R (R (R Z4018 u12 12) u76 76) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4757 u12 12) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 Z987 28),(R Z5304 u115 115),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1990 7),Z6124,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3351,Z7468,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4836 u12 12) u32 32) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1146 7),Z5415,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2226,Z6436,Z2226,Z2226⟩,Z3595⟩,⟨⟨Z618,Z4945,Z618,Z618⟩,⟨(R (R Z1389 u92 92) u95 95),(R (R Z5611 u32 32) u114 114),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R (R Z2479 u40 40) u64 64),Z6832,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,Z3833⟩,⟨⟨Z804,(R Z5120 u32 32),Z804,Z804⟩,⟨Z1717,(R (R Z5838 u114 114) u115 115),Z1717,Z1717⟩,⟨(R u121 Z2954 121),Z7089,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4092 u109 109)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R (R Z4776 u12 12) u76 76) u109 109),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1023,(R Z5332 u109 109),Z1023,Z1023⟩,⟨(R u104 Z2071 104),Z6188,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3413,Z7582,Z3413,Z3413⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4865 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1215,(R Z5465 u109 109),Z1215,Z1215⟩,⟨Z2254,Z6512,Z2254,Z2254⟩,Z3654⟩,⟨⟨Z657,(R Z4966 u32 32),Z657,Z657⟩,⟨Z1459,(R (R Z5640 u32 32) u114 114),Z1459,Z1459⟩,⟨(R (R Z2582 u52 52) u54 54),Z6886,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3875⟩,⟨⟨(R u65 Z847 65),(R Z5200 u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1773 36),Z5898,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7185,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4306⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31470 ok31470)
