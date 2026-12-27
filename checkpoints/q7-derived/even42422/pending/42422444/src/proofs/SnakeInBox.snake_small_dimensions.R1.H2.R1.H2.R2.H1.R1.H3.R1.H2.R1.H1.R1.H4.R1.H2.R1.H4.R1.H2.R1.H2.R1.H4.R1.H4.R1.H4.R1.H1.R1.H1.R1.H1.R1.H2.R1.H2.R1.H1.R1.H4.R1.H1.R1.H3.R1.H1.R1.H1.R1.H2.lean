import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s12094 : Store4 := (node (node (node (node (node (lf 155653) (lf 125907571875973) (lf 1117002668079775816) (lf 747674509863337996)) (node (lf 1187979) (lf 1712209) (lf 1008900880974168108) (lf 127555160834136)) (node (lf 8117414155484147122316) (lf 15571148966) (lf 8486511182484352008250) (lf 8117414155484147122316)) (node (lf 8707709976289488486564) (lf 966718) (lf 125351037190228) (lf 8707709976289488486564))) (node (node (lf 4630814725) (lf 48933166964745) (lf 900805692213329948) (lf 936830091722801172)) (node (lf 2214731789) (lf 5906276420) (lf 5637668916) (lf 114355115524166)) (node (lf 2885984291) (lf 136904835915977) (lf 125351037141056) (lf 2885984291)) (node (lf 16040583343) (lf 3277079) (lf 1035951066711900256) (lf 16040583343))) (node (node (lf 9740205138888510980100) (lf 1663051) (lf 85769021030428) (lf 765696604954247194)) (node (lf 1220629) (lf 1843359) (lf 123151745499188) (lf 1220629)) (node (lf 10847144907794593103878) (lf 16040902862) (lf 8486421118188385828936) (lf 10847144907794593103878)) (node (lf 2039993) (lf 3293511) (lf 792727002032717832) (lf 2039993))) (node (node (lf 81000834017446539126980612) (lf 8707854109071898132620) (lf 1008900880973856812) (lf 936849888569327652)) (node (lf 50031738724379) (lf 57181383442500) (lf 102260621705274) (lf 50031738724379)) (node (lf 102815948431523) (lf 8121139304) (lf 9150611991234194735176) (lf 102815948431523)) (node (lf 4362592303) (lf 136347495333895) (lf 6272559594774731063308) (lf 4362592303)))) (node (node (node (lf 548883) (lf 125357748953220) (lf 123154362794074) (lf 855760900920426508)) (node (lf 1695889) (lf 6510223433) (lf 1008900881645305900) (lf 114361557975110)) (node (lf 4228128799) (lf 7047274597) (lf 9150620990736868098106) (lf 4228128799)) (node (lf 1433647) (lf 3252619) (lf 1117018059967332436) (lf 1433647))) (node (node (lf 10000375941) (lf 57730333745221) (lf 837755296893321244) (lf 8560226080294565445652)) (node (lf 5436088337) (lf 66526963769429) (lf 136347495432244) (lf 1071984262045827160)) (node (lf 11476983971) (lf 60480320979018) (lf 123151745499200) (lf 11476983971)) (node (lf 11879694480) (lf 3277083) (lf 1117019159479009382) (lf 11879694480))) (node (node (lf 221195) (lf 13826089098) (lf 9150485866255372320796) (lf 1044919782925189146)) (node (lf 1252017190627065862) (lf 15101305041) (lf 1026943867054456884) (lf 1252017190627065862)) (node (lf 1035923583015338118) (lf 7449944145) (lf 1008916274136907848) (lf 1035923583015338118)) (node (lf 32438948806682) (lf 3252619) (lf 96766150770696) (lf 32438948806682))) (node (node (lf 112710479093893) (lf 5436465227) (lf 9150422824656682041388) (lf 1044928579018211370)) (node (lf 86871888846986) (lf 128108474179749) (lf 900822185693216826) (lf 86871888846986)) (node (lf 1417261) (lf 17181909224) (lf 1117004865827668044) (lf 1417261)) (node (lf 105015844126878) (lf 1116994970222804999) (lf 7231790286609372577804) (lf 105015844126878)))) (node (node (node (lf 1335431) (lf 12027736546106338197510) (lf 123154362876000) (lf 693635712381304852)) (node (lf 1302663) (lf 123709085556937) (lf 1116987273641803820) (lf 1044949475108126800)) (node (lf 1319071) (lf 7047274569) (lf 1026930672914726976) (lf 1319071)) (node (lf 11879702699) (lf 3260681) (lf 1035951066443415642) (lf 11879702699))) (node (node (lf 13221798021) (lf 57730333745161) (lf 8412553052910864777244) (lf 101166075904022)) (node (lf 11879456905) (lf 745498) (lf 1035937872303685684) (lf 11879456905)) (node (lf 6778429477) (lf 15906676909) (lf 1026943867054456896) (lf 6778429477)) (node (lf 3557179412) (lf 3309863) (lf 666607516339306504) (lf 3557179412))) (node (node (lf 1269899) (lf 44535388872717) (lf 9150593952646429409308) (lf 1044936279357980704)) (node (lf 12416458901) (lf 141302345375905) (lf 125351439925300) (lf 12416458901)) (node (lf 7046733833) (lf 7382827088) (lf 1008916274136957000) (lf 7046733833)) (node (lf 855787295844155546) (lf 1116978478555529244) (lf 936849886690279432) (lf 855787295844155546))) (node (node (lf 7526974222789667537028) (lf 7449731147) (lf 7527172396562072010796) (lf 130854233178222)) (node (lf 18143888236565) (lf 129757741613220) (lf 9150485882748046737466) (lf 18143888236565)) (node (lf 24741830492172) (lf 2105581) (lf 8486511192379956658252) (lf 24741830492172)) (node (lf 532512) (lf 112159514787904) (lf 666609716570521612) (lf 532512)))) (node (node (node (lf 1409359877) (lf 40136939708425) (lf 1117019160754192486) (lf 7674593213570546450452)) (node (lf 1695919) (lf 941365585509941392) (lf 1026922976333217844) (lf 936856480001867844)) (node (lf 10625756950164884652048) (lf 991337) (lf 112155823800384) (lf 10625756950164884652048)) (node (lf 11745452199) (lf 3162383) (lf 1117018059967332442) (lf 11745452199))) (node (node (lf 581639) (lf 128107132035209) (lf 85767544635420) (lf 127555697704982)) (node (lf 14027202705) (lf 15101305037) (lf 1008918473160097844) (lf 14027202705)) (node (lf 94569074278532) (lf 7449960551) (lf 1117019159478976576) (lf 94569074278532)) (node (lf 12752191654) (lf 3162439) (lf 7453178234893030866952) (lf 12752191654))) (node (node (lf 24740957888517) (lf 114912724033677) (lf 94562295382060) (lf 96768029671460)) (node (lf 12349341844) (lf 6778806307) (lf 136347495776308) (lf 12349341844)) (node (lf 90067113590792198824411146) (lf 811059) (lf 1117002666804461640) (lf 90067113590792198824411146)) (node (lf 12685107357) (lf 900814492802809900) (lf 666609712141336588) (lf 12685107357))) (node (node (lf 385041) (lf 16040730831) (lf 8265060173910305767468) (lf 11811881030)) (node (lf 17594132414484) (lf 57731273252903) (lf 1026922976333430842) (lf 17594132414484)) (node (lf 95119232770189) (lf 1810621) (lf 9150611993433217990732) (lf 95119232770189)) (node (lf 46734412161093) (lf 126452897726528) (lf 6272586616372495335436) (lf 46734412161093))))) (node (node (node (node (lf 548869) (lf 125907840311429) (lf 1008918475777507404) (lf 765688908372852748)) (node (lf 1187975) (lf 5436448841) (lf 94565114265644) (lf 107764488126532)) (node (lf 8117414157133615890572) (lf 130857454854310) (lf 1008908578226700346) (lf 8117414157133615890572)) (node (lf 8707709976289488486540) (lf 901182) (lf 136347495645268) (lf 8707709976289488486540))) (node (node (lf 9463472261) (lf 57729259986953) (lf 85767544537116) (lf 81369766608916)) (node (lf 5435957261) (lf 5906276372) (lf 6040322100) (lf 1044949469739221062)) (node (lf 2886000675) (lf 136904835899593) (lf 126450682986560) (lf 2886000675)) (node (lf 11879694508) (lf 3326231) (lf 1117015860944126048) (lf 11879694508))) (node (node (lf 900799099506311300) (lf 58829174317131) (lf 1116978477548437532) (lf 96767358730266)) (node (lf 46732801187861) (lf 15034073246) (lf 126450683035700) (lf 46732801187861)) (node (lf 11745419427) (lf 16040902830) (lf 918844282260521032) (lf 11745419427)) (node (lf 34638576050203) (lf 3342663) (lf 882802293115224072) (lf 34638576050203))) (node (node (lf 81000834017453136398098442) (lf 8707854107422429315212) (lf 1116987273641361452) (lf 96768163889190)) (node (lf 85231410240267290920763402) (lf 57181383442468) (lf 102261695447098) (lf 85231410240267290920763402)) (node (lf 102816082649251) (lf 8121139288) (lf 1035937872572366920) (lf 102816082649251)) (node (lf 4362592287) (lf 136348502523956) (lf 792714907673067532) (lf 4362592287)))) (node (node (node (lf 1106053) (lf 12027628456416746422278) (lf 7114276875) (lf 7674728317161321299980)) (node (lf 1302667) (lf 101553310987325458780586000) (lf 1026915280154820652) (lf 12348751942)) (node (lf 2080595991) (lf 8121032807) (lf 1116994970223198266) (lf 2080595991)) (node (lf 3154468903) (lf 3318163) (lf 1117019159478976596) (lf 3154468903))) (node (node (lf 13221601413) (lf 48933166948361) (lf 7379535384781250838556) (lf 1044916484390453268)) (node (lf 9731940489) (lf 66526426865737) (lf 918844280247222324) (lf 9731940489)) (node (lf 1351717) (lf 60480320978986) (lf 125351037190208) (lf 1351717)) (node (lf 11879678096) (lf 3178785) (lf 5460866824533992112136) (lf 11879678096))) (node (node (lf 352267) (lf 44535388921925) (lf 9150503880653881835548) (lf 909811793030365210)) (node (lf 152833659912198) (lf 17248821457) (lf 1035951066443415604) (lf 152833659912198)) (node (lf 2617548809) (lf 7382827088) (lf 1035937872303784008) (lf 2617548809)) (node (lf 105015911211163) (lf 3187075) (lf 1044931879700856840) (lf 105015911211163))) (node (node (lf 112711552835717) (lf 5436465223) (lf 900814488306450476) (lf 12349472838)) (node (lf 837756402579759242) (lf 129757943210180) (lf 8265042167208377647162) (lf 837756402579759242)) (node (lf 24741897609229) (lf 140754200363192) (lf 1026932871938129996) (lf 24741897609229)) (node (lf 532542) (lf 1116994971498381370) (lf 666609715362562060) (lf 532542)))) (node (node (node (lf 1335435) (lf 1646665) (lf 1117018059967332359) (lf 8559982885914686996500)) (node (lf 1433735) (lf 114912724066449) (lf 102258876825652) (lf 1071971072872398928)) (node (lf 1564831) (lf 8121032805) (lf 1035937872303685696) (lf 1564831)) (node (lf 11879702695) (lf 3178765) (lf 123152416637018) (lf 11879702695))) (node (node (lf 73735) (lf 128107132035269) (lf 9150422815860589019164) (lf 11811880982)) (node (lf 14026940553) (lf 6107512858) (lf 109958276907060) (lf 14026940553)) (node (lf 55528894341157) (lf 15906480301) (lf 123152416636992) (lf 55528894341157)) (node (lf 29140413874196) (lf 3195179) (lf 7674512142180183867400) (lf 29140413874196))) (node (node (lf 1400971) (lf 43985633099844) (lf 9150611967044938924060) (lf 882793493800976416)) (node (lf 12416360585) (lf 1153045214430625952) (lf 1117018059967332404) (lf 12416360585)) (node (lf 6979616776) (lf 852048) (lf 1026930672914874440) (lf 6979616776)) (node (lf 103366643761306) (lf 1116978478823964700) (lf 101164197281800) (lf 103366643761306))) (node (node (lf 7527046280383705464964) (lf 7449731143) (lf 8486403088396713525292) (lf 107763951255620)) (node (lf 18143888236557) (lf 1062977070777794724) (lf 8265060181606887161914) (lf 18143888236557)) (node (lf 3020193804) (lf 2105533) (lf 1008918473831350348) (lf 3020193804)) (node (lf 4765294659) (lf 9060384832) (lf 8559955859918876213260) (lf 4765294659)))) (node (node (node (lf 4630585349) (lf 48933703852103) (lf 136347495776263) (lf 96766956077076)) (node (lf 7600842271574581133446) (lf 1008921229322158224) (lf 1116994970222805044) (lf 107758045675588)) (node (lf 15100813469) (lf 860233) (lf 1117004865827602496) (lf 15100813469)) (node (lf 12819226795) (lf 3244303) (lf 126450951569498) (lf 12819226795))) (node (node (lf 1122439) (lf 127557309112516) (lf 85767947288604) (lf 720660608680460314)) (node (lf 1543675923) (lf 15101304989) (lf 1117004865827602484) (lf 1543675923)) (node (lf 125355869642914) (lf 909419) (lf 136347495776320) (lf 125355869642914)) (node (lf 1556664) (lf 3211591) (lf 693629115311538184) (lf 1556664))) (node (node (lf 42334217805837) (lf 130306155323533) (lf 900814488306352172) (lf 936845490522816548)) (node (lf 12349341832) (lf 7181492323) (lf 900822184887844922) (lf 12349341832)) (node (lf 90068884478223274941366282) (lf 991351) (lf 8412724213885960978504) (lf 90068884478223274941366282)) (node (lf 12684992669) (lf 94567060553772) (lf 5903624713299868942348) (lf 12684992669))) (node (node (lf 647185) (lf 1695947) (lf 9150503889449974857772) (lf 127555160834118)) (node (lf 15944663597068) (lf 61029808136231) (lf 1116994970223018042) (lf 15944663597068)) (node (lf 103915728511141) (lf 140753327849660) (lf 9150621000632472748108) (lf 103915728511141)) (node (lf 55531042054213) (lf 9329000512) (lf 693631314334793740) (lf 55531042054213))))) (node (node (node (node (lf 155659) (lf 125358017413317) (lf 1117004867103031372) (lf 96766419206156)) (node (lf 1302673) (lf 6510223437) (lf 1116987273641672748) (lf 936856486981271620)) (node (lf 2214846491) (lf 15973802150) (lf 9150593969139103825978) (lf 2214846491)) (node (lf 8707709974640019669132) (lf 17249018081) (lf 123152416637012) (lf 8707709974640019669132))) (node (node (lf 11074084997) (lf 48933703852101) (lf 1008892084880834588) (lf 1044916484390305812)) (node (lf 2214731785) (lf 5704810516) (lf 123151745286196) (lf 127550328864838)) (node (lf 11208532131) (lf 136355080077512) (lf 7114227776) (lf 11208532131)) (node (lf 97318457409680) (lf 3195163) (lf 1035953265735155812) (lf 97318457409680))) (node (node (lf 1138699) (lf 58829979623499) (lf 8412616103305648078876) (lf 101165405241370)) (node (lf 10470203524) (lf 1843297) (lf 7114276916) (lf 10470203524)) (node (lf 15503515811) (lf 16040706222) (lf 9150503904843137646664) (lf 15503515811)) (node (lf 34088820293674) (lf 3244369) (lf 96766150623240) (lf 34088820293674))) (node (node (lf 81000834017453136196747268) (lf 8707854109071898083468) (lf 7379535393577343860780) (lf 96768164036646)) (node (lf 85232590831888008332066826) (lf 55531914428452) (lf 1116994970222854202) (lf 85232590831888008332066826)) (node (lf 6862972516324592599178) (lf 8121024600) (lf 1117002666804592712) (lf 6862972516324592599178)) (node (lf 12819325103) (lf 136347495333899) (lf 828743704692031500) (lf 12819325103)))) (node (node (node (lf 1138821) (lf 98531217785703672605851654) (lf 136348502523994) (lf 1044912086343794700)) (node (lf 1433739) (lf 114912858317001) (lf 9150611975841031946284) (lf 127555697705030)) (node (lf 4228112411) (lf 7047274569) (lf 109956800512064) (lf 4228112411)) (node (lf 4228243499) (lf 3178761) (lf 136347495776340) (lf 4228243499))) (node (node (lf 11074183301) (lf 57730333810761) (lf 837755298235498524) (lf 84668301131798)) (node (lf 10805715085) (lf 66526963769417) (lf 109957203165236) (lf 10805715085)) (node (lf 3557138469) (lf 60480320782378) (lf 7114276928) (lf 3557138469)) (node (lf 3959857203) (lf 3211553) (lf 792710509358055432) (lf 3959857203))) (node (node (lf 614411) (lf 44535388921869) (lf 1116978477548601372) (lf 1044919782925336602)) (node (lf 152834129715206) (lf 15101206689) (lf 123152416636980) (lf 152834129715206)) (node (lf 7046750245) (lf 901224) (lf 109958277005384) (lf 7046750245)) (node (lf 104466222637226) (lf 3219847) (lf 882806691161735176) (lf 104466222637226))) (node (node (lf 112711552966797) (lf 7449747535) (lf 94565114052652) (lf 114361558761552)) (node (lf 102265185853578) (lf 129757943210148) (lf 8412616119798322495546) (lf 102265185853578)) (node (lf 3020242980) (lf 17181909176) (lf 112157300310092) (lf 3020242980)) (node (lf 4362584096) (lf 109960223064128) (lf 7453151215494289850380) (lf 4362584096)))) (node (node (node (lf 89069703970948) (lf 48933166964805) (lf 1117018059967332363) (lf 720657310145576980)) (node (lf 1695879) (lf 123709085556881) (lf 900822184887795764) (lf 1071984267011932264)) (node (lf 1318945) (lf 7047258185) (lf 109958276907072) (lf 1318945)) (node (lf 12819243183) (lf 3195149) (lf 1117015860944044122) (lf 12819243183))) (node (node (lf 188423) (lf 114912455598217) (lf 900805692213428252) (lf 127555160834070)) (node (lf 11879587985) (lf 6107512858) (lf 1117002666804314164) (lf 11879587985)) (node (lf 125905692565667) (lf 130307430383788) (lf 1117015860944044096) (lf 125905692565667)) (node (lf 3557064724) (lf 3260715) (lf 666607517547266056) (lf 3557064724))) (node (node (lf 1663115) (lf 114912724082885) (lf 9150620974244193681436) (lf 87966836375584)) (node (lf 12416458889) (lf 6913040483) (lf 126450951569460) (lf 12416458889)) (node (lf 1400875) (lf 974947) (lf 1035937872303833160) (lf 1400875)) (node (lf 104466155389082) (lf 837764097751072812) (lf 8781505937789120135176) (lf 104466155389082))) (node (node (lf 7527046286980775231620) (lf 14027448523) (lf 900814490588217388) (lf 107763951403076)) (node (lf 15944730714125) (lf 1892455) (lf 9150503897146556252218) (lf 15944730714125)) (node (lf 97318390292645) (lf 1941725) (lf 9150593979034708475980) (lf 97318390292645)) (node (lf 5033746499) (lf 9328820288) (lf 8781316788803793485836) (lf 5033746499)))) (node (node (node (lf 1409392645) (lf 44535120453641) (lf 136348502524010) (lf 1044931880506163220)) (node (lf 1187857) (lf 1008921229187940496) (lf 109955995140148) (lf 936856480538820676)) (node (lf 15100813457) (lf 136904835916005) (lf 6040485952) (lf 15100813457)) (node (lf 12819226791) (lf 3211543) (lf 136347495776346) (lf 12819226791))) (node (node (lf 1368199) (lf 114362699776136) (lf 1008892084880932892) (lf 738675007189975066)) (node (lf 1812111379) (lf 14832738461) (lf 7114227764) (lf 1812111379)) (node (lf 125355399856260) (lf 909415) (lf 918844280784126024) (lf 125355399856260)) (node (lf 1507494) (lf 3227975) (lf 720650713075810312) (lf 1507494))) (node (node (lf 80999653353768227677749252) (lf 8707854109071898132676) (lf 94563637559340) (lf 96768029818916)) (node (lf 101165808386184) (lf 1876069) (lf 918836583665762362) (lf 101165808386184)) (node (lf 90068884532267569981440010) (lf 974951) (lf 1008916274808094792) (lf 90068884532267569981440010)) (node (lf 1564735) (lf 9328656436) (lf 6051198665889813790732) (lf 1564735))) (node (node (lf 647215) (lf 16040714443) (lf 94565114216492) (lf 114361021169744)) (node (lf 8117414157133615939732) (lf 15973810407) (lf 1116994970223067194) (lf 8117414157133615939732)) (node (lf 130304007577765) (lf 966766) (lf 1117004865827848268) (lf 130304007577765)) (node (lf 55531042086981) (lf 136348502523968) (lf 720652912099065868) (lf 55531042086981))))) (node (node (node (node (lf 548875) (lf 112163609419908) (lf 136348502523988) (lf 101164465717260)) (node (lf 1433745) (lf 5436448785) (lf 8412724198492798189612) (lf 107764488273988)) (node (lf 2214846487) (lf 1908841) (lf 9150611983537613340730) (lf 2214846487)) (node (lf 8707709976289488437388) (lf 17249009888) (lf 1117015860944044116) (lf 8707709976289488437388))) (node (node (lf 13221568645) (lf 44535120437257) (lf 1116978477548339228) (lf 936830092259754004)) (node (lf 5435957257) (lf 53332287332425) (lf 7114063924) (lf 8560226109981379395658)) (node (lf 11476967587) (lf 61030076604459) (lf 136347495596096) (lf 11476967587)) (node (lf 97318457409680) (lf 3244315) (lf 1117018059967381604) (lf 97318457409680))) (node (node (lf 106507) (lf 113263389532298) (lf 8486403079600620503068) (lf 855768597501820954)) (node (lf 1252017190627065862) (lf 53332287299617) (lf 136347495645236) (lf 1252017190627065862)) (node (lf 15503581351) (lf 131407076245678) (lf 109957203263560) (lf 15503581351)) (node (lf 34088820293658) (lf 3285391) (lf 936845488643768328) (lf 34088820293658))) (node (node (lf 112711552868493) (lf 1695823) (lf 8264979109117012951084) (lf 91265371258918)) (node (lf 102815008792731) (lf 57181383196708) (lf 7527172404258653405242) (lf 102815008792731)) (node (lf 783720904639398026) (lf 141303956185273) (lf 1008918473160163404) (lf 783720904639398026)) (node (lf 12819325087) (lf 102263910039610) (lf 7010429357724455305228) (lf 12819325087)))) (node (node (node (lf 1335429) (lf 12027736546106405347334) (lf 136348770959450) (lf 81369766215700)) (node (lf 1695883) (lf 123709085573325) (lf 9150620983040286703660) (lf 114361558040656)) (node (lf 4228112407) (lf 860263) (lf 1008916274136809536) (lf 4228112407)) (node (lf 7449468971) (lf 3227913) (lf 1026943867054456922) (lf 7449468971))) (node (node (lf 13221666949) (lf 48933703852041) (lf 8264979100320919928860) (lf 87966836064278)) (node (lf 11879456909) (lf 745546) (lf 1008916274136809524) (lf 11879456909)) (node (lf 6778363941) (lf 15906676941) (lf 136347495645248) (lf 6778363941)) (node (lf 3557179428) (lf 3244321) (lf 630578720528236552) (lf 3557179428))) (node (node (lf 1155211) (lf 42336231399437) (lf 1116978477548650524) (lf 101165807894560)) (node (lf 10805747849) (lf 123709890896033) (lf 1117015860944044084) (lf 10805747849)) (node (lf 7046750217) (lf 901200) (lf 1117002666804412488) (lf 7046750217)) (node (lf 104466222637210) (lf 85771235622940) (lf 101164197134344) (lf 104466222637210))) (node (node (lf 6346382602072256233604) (lf 5302214727) (lf 1116987273641459756) (lf 12349472856)) (node (lf 1286173) (lf 127558718357668) (lf 8486403096093294919738) (lf 1286173)) (node (lf 3020242956) (lf 16712007864) (lf 1117004865827717196) (lf 3020242956)) (node (lf 4362584096) (lf 109960491499584) (lf 7674512144379207122956) (lf 4362584096)))) (node (node (node (lf 872488965) (lf 57729259987013) (lf 1117018061242564708) (lf 7674584206371291693076)) (node (lf 1433759) (lf 1008921229322191048) (lf 1008908577555300404) (lf 1044939574134489150)) (node (lf 53330676293661) (lf 860261) (lf 1117002666804314176) (lf 53330676293661)) (node (lf 16040468655) (lf 3244301) (lf 125351439925338) (lf 16040468655))) (node (node (lf 319495) (lf 128106595131529) (lf 918820090991345692) (lf 12348751894)) (node (lf 14027071633) (lf 6107512858) (lf 112156226453556) (lf 14027071633)) (node (lf 125905692565637) (lf 1957999) (lf 1117018059967332416) (lf 125905692565637)) (node (lf 12819308711) (lf 3350935) (lf 74772696449032) (lf 12819308711))) (node (node (lf 1155085) (lf 130306155323589) (lf 1116978477548781596) (lf 1044923081460072480)) (node (lf 10738630792) (lf 7181475939) (lf 1117019159478976564) (lf 10738630792)) (node (lf 58827831877675) (lf 974899) (lf 109958277054536) (lf 58827831877675)) (node (lf 12685107373) (lf 94567060209708) (lf 7674728314962298044424) (lf 12685107373))) (node (node (lf 253969) (lf 1712335) (lf 9150485875051465343020) (lf 114361021104198)) (node (lf 18143888187405) (lf 61029942616135) (lf 1008908577555513402) (lf 18143888187405)) (node (lf 103915728511147) (lf 1941693) (lf 1026932872340865100) (lf 103915728511147)) (node (lf 1613893) (lf 9328869440) (lf 76971719704588) (lf 1613893)))) (node (node (node (lf 2483134469) (lf 57730333745223) (lf 9150359765465805717532) (lf 7674728321559367811092)) (node (lf 1140957193) (lf 48933972254741) (lf 112155286831156) (lf 1044946171204288582)) (node (lf 1008894837821505680) (lf 128108608659657) (lf 123151745450048) (lf 1008894837821505680)) (node (lf 16040452263) (lf 3227927) (lf 9150612004428334268512) (lf 16040452263))) (node (node (lf 1122313) (lf 127557309112456) (lf 1026906483658850332) (lf 747682206444732442)) (node (lf 1812127763) (lf 1843407) (lf 136347495596084) (lf 1812127763)) (node (lf 125355869642884) (lf 7449960551) (lf 8265060189303468556360) (lf 125355869642884)) (node (lf 1556646) (lf 3260743) (lf 792723703497785352) (lf 1556646))) (node (node (lf 81000833945388945089052676) (lf 8117504253868195217548) (lf 94564040212524) (lf 1044931881579905060)) (node (lf 1269787) (lf 57731139018789) (lf 102260219052090) (lf 1269787)) (node (lf 102816082665643) (lf 2039929) (lf 9150593976835685220424) (lf 102816082665643)) (node (lf 4362592315) (lf 109960491499572) (lf 6124985642184786214924) (lf 4362592315))) (node (node (lf 81605370723245044590002182) (lf 1958095) (lf 1116987273641623596) (lf 1044949474571255888)) (node (lf 8117414157133615939724) (lf 130857454854310) (lf 8412724206189379584058) (lf 8117414157133615939724)) (node (lf 103915728511117) (lf 7919747134) (lf 123151745499220) (lf 103915728511117)) (node (lf 125907840344261) (lf 918844284475113544) (lf 738667310608580620) (lf 125907840344261))))))
set_option maxRecDepth 524288 in
private def p12094 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x5ae0ec80e8812308743474083845e1a22008c21301261cc4041816b0122087410c8221034e004412b834705a5095e04986ea834f002c164869c8023020c04883a90106024411082230d0216c40418091044200f40088665072e052c32e40918b621cc4041816b0426069c12b822b045e1a64048868884af084c34586a1044e024434d41a7810600f412b8667034e053c3524257810608c40d3872f0cf5069e0418093034e1bac1d541a78b62020c0088397007a1cbc331814b0cb105ae0b582cb0e5e19dc117867882d7087411082cb012b1cbc33e40838076020c04a81658e5e171204ac09501a300ec39785c8812b00ec10d872f0b8d024600580d105a5002e00582b9040d020e109809501060a6439885b10122059401d80930dd617220b2c2cb0592024c01d81650dd617120b2c093010600ec10a816506f60ccc0b541658076024c041816503b605ae0d385c282cb002c06240918122024c04181a90076172c2e2821f0b9102462d882570e62002c358809103b20312048c5b104ae1cc435880930dd600441cb8259012a024c01d800b002203140ed8165068a02442d685bf02d61702048c093012207a401d83d507b60f5c0ef833b0ba916ce1ab81b08b6316cc01d85b10b6a188411786228b6b16d439c45b38b66088c110862b0b66084c313872b0432087430f86190e5a185a30cc03d02961862313c5b30442087431385b580760b3406b45b3807616d4109872b0b6516d601d80d7059a16ce2da821b0b6500161df83bd07420e6c00283cc8e770bc4192439785d20e5a39cc2130e551cb6174872c8e6f0d6c1be473582620f22399c33106f5006e0f9801a8e63025404882c28e5f024c04181a88e5b002c008813c8e570254041829a80070e441df821d00051ab60eb81ce831707643564037831600da394c0ab00851c9e16b82e08e4b0b5c194472386720b6c194472184020052015c02b00e91c7e09583c888330c3c20c471d863e0baa38dc28306951c66144834a8e2f0a44169471581820a92389c0c102011c4616b82e28e1f0aa4151470d862e0b8a0c1c183011a02040d4470b853609822fec1df0d8103d607a85fc8333066409481488e13064c382470782ae0712382c1250291196e053865a8e07044404d470185ae0b9237fc24d049617a21c6c38d0415038e08580bf01c51bf601880148df709cc17b80388d9b041c36680cc8df30cac0d5c1dd02aa07320d1c35506f9021e0d5808703451bde18c831709a50b4613f82d08deb0cf4379c30f06990b5616a82e28de30cec1bf46ef870a0da2376c3190d891ace17682eb0062081a33ac33b065919ce1ad83628797075c1bd40fb818603ea1e3c1dd03d907260d681c8875b013c056809a872f00b409e40b7816e0e5a00dc01b043200e41c6c38d00810eae1d48679045619ca1d4c219044219d2038c02300e10e1e199826280bb01741c38118804f02c401386b2871f06543754251802e089c128804100bf0e3c02f439983d207640e94397859a047a163c19502260e4a145c2c705150e1e1ca83ac84230b1c08c407f80fe0eaa086c0bf020a0e5c1cf83cc817b02f40864061808e0182086c18d0219056602581588193041c064420d808e0e62020c0330081038e02480e280cb011c032415b8096056a072c04901c900e601c820c80bb011c02e420b8072082a107c0390421050601c820e806f00dc0a040cb806a032a066c0350199017e023805e80c7011c031407f879601fa063c0bf006a031a14ec053053901d6027807480e7013c0394149807a05220b2c05302c9059e029816680e3013c03840438076010a074c05101d1070e197837a82bb0e1c1bd410d809604340e180e302ba0f1c1d440af815e0612375c0b903511ba60c881a88dcf049409e46e581621b52371c0b103510e4e05c8277013501861c980608dc3065c0d4408981120ee604c81a8871b0ee41c646df80a6064404d424780aa091a001c0330082000c105424980aa092236ec03d0326026a1ccc01700c1032601980c880ff0e6403f43c3810a025c0d443a7873e0e9a1dbc3b7078502be05781a887270e4c03f438f871e0e5a0acc1c302b11b6e0a886c48db3077c0f546d78182035a1e3c3c707691b560c981a884f3065c13c46d3835a06c20e3c1ad038d09e613c83448da309e404d406f815601ba0d0c1a106891b3e0928138879306b40d7438f87920e3a1e6c03501910e2601a8388872b0f341ca43b3879a0eca1c9c39907960e4a037c04f004601ba1cdc39b00fd0ef61e483bc8d9b1b3403f439f87920e7a366c39f07920e6a365c07f0d960e32063c10b018d1ae618f813c874b0f341d243b987960ee21d8c19503d10eae1d5811881d70144075438980fe0e6c1c4839f01910e2e02a86b8827f0e2c1d8413b8276003c09f46cb87960e62364c03d033a04940a44235804e08d2363c35d06fd0976140825c81db014407646c586b60d82361c0e101f11b061ad8380853b06640b34297852e022414e46bf824e074a35ec1cf03a6014c093819b02cd1aee1df83a1878e0e8235cc27b04911ade15c82608d6b11bc0eb84e48d6700ec11b8042868f02d40d442d1832e0d1a167c2d1059e0dea358c2cb05920dea357c277053602141614235807602cc11a80428d5b0af41bd42b7848a0aba138c2b704e20df2355c2450569) (ReplayFast.packedGroup 6 0x7641e6858282cf0a7c0da40bd817a003c0b38531017a003c0b381d90992170c24384590399059e05e81670a66122426681d906a9059e0dc80bd03b2059c204c12f081106e605e81b9036611820dcc2bd025e0cec12f419b833606e212fc25f0e49102618b8710853b037c07e420386420da205ec00f03b202f4101829d08120adc268848b080611660aa8411825a05b2204c3a90aed0a762cb829d0ad50d9e099816c8407076410183668807072c0e94367817a0d9c2b68285062e0d4a05ec0bd001e0764101859706760d341ebc3070b890ea619d81a383460ea205ec0bd03b2080e15880df0382080a05ec0bd08be06cc24140bd817a07641b384c506ab04cc16cc16d02aa170c0e640bd87ae02f4236845903670c5c0988710817b076415e80ef079a129c09982b101be0c5c171835506b20b641c081b3017a05c21ebc52d06cf0cec1b343cd85ae0cec1d4c5b507050d9e18b834c84bf09040b9805702da1c0419381f704be0d3a0b8c13302e10c2e0e0836c84bf0a0412f429385ae0caa146c28d05250bbe0fd82a0858707f41504231826208c2132c28506a5058e183831d0646058a12ec24104b9057639082ea801f05742e2800e83a303c40db81cc82bb07440ae416386a60d34144812882bb003c191831d02ba058c06f81c103b2080e0e980f10379058e158859b0aae0cf41eb415d82c6003c0ae81d103b20b0c2a641d1860e067e19d834c82cf11e430b848082bb05740b1800f0ae6067c244858503b2059c0aa816d02de04ac02b82ed05de0dd40fb87150201059e0b381d0833f0c1c1918353050615720aec1d9065e058c2a6800f02c6067c0c5833b02b9067e208819f060e0c742d081e7867a0d320cfc2bd065e0bac0ff82030cce09920b1c0df00a2003c0ec8163033e0c2c204865903ce1642185c6ab080619642b881e7863a079c161c37103820daa0f3c31d06860bb43598721024a0c020b1c00f03ce0cec0b141e781be067e158859282c7062c2e2815d863a0d9c04380990ce102b60ee86c0801f05740078163015a12dc26084c7050a0c2c261831f06020bf40cf8345063e09fc17e40ad82c602b426c815d056e12ea056c15d02c6079c05683a90979079e0ec84cd0c2e12e20b1c15d02c6079c2b785950b3a0a76142825386760d3a0f3c25303b20ac406f82b7039e079c0e980f10cb20b0c2bd425383b208a615880df0922073c0ee838106ae1862103c3370e6d072e06f82b082cf0774331416383b20d6c1c081dd039a049e07881be815b0d6c19d837c80e7076430b400f82ba08a41e681d904a614f407881cb0d7a059c0078163040e049c1778375060e19dc03980c105460a7415386170a8901ce07e8101015a01ca0e5c1cb037d14f60e980df056215bc2ac81f9054e0a82129c5750abe168c0fc8252879b160c2c682b70ad108a60ae81d9045219cc15482ab079a14fc30b855084531b142a3853d0ce608a42a4454d8d7a0bb22a3c5670a7b19cc156853d0a8e0adc2a645678ace15242bf85850ce609142eb4363835e0d5c1b1426583b20cbc17686bf002901a615e832f00d2080c13246778b3a156419d871885870b0c13f83048ceb147c156850c8ccf013c02a8081011e1c2a332c051039d004e028801302cd094e129859484cb0994131466383d614ca129c57504a6157a32cc2db067e1be436345b583ba0cac15881550b6918ae18e836e8c4f189c1584253848a0a0c129462781be073a311c0990d25188618e85908c3304b40d74617848a19d40aa81cd03ba171a185c33d06160d2a2ebc22d04a50eae19783aa8bab0c2c362418b865e062a0aec1d9065e0af40ae45cb860e0d322e3c33b06520d541bf4259818609620b8c1b302e2015c38945c583820dba2e1c1dd03d5066e07881cc82cf074c0e7819b02cd170608b81f08b7f07940e64127824e059a2dac0df03a116ce0998710878f04541e34361836a06c41ab82a505be0d822d8c11503e116b619f84d688170aa4203c0c305450fb606182a487530d6c1d443e383ce0732132c24904ea0992005c00b07d90f6e39d82f28393037c0e443d785120c6c1a542938526026a1bdc38506f50f5606186d2879b0aa4155855c875707fc38e43a985520d8a1cbc5b306c10d1e06181b486870c74175434183be141a093c12705e10c4e189836485ab0cf436342cb86261b12164c0350d990ace15382a908910a7615382a90ac9096608b80f884af0a241a9405d81420172001c0a700050946051825082b306340ac423186120b5205bc111016d083604f820c845f0e141b6402380461ca2026c22f00920134159840a845f01340258674834f04c43864165804a1b3a01bc123006d00b601680c481eb07f43804011802203d431d4129867a0cec2b140ab86360c642b04071815601c2078c129053902661a080990685034615e8102812b1aec107400b82ca002c110821d034e0252008c0f701e217ea005c73102ca034410a821b0076069c2eb80110426002c1178231070a0b4c01d8093068e171a118c03b0182035c08d83d1080e030c1f1422f82ca034410f86c4834f00440d382cd0e61089e08380bb079905960b2872f044e19e4118867b007a198c0a5872d0cb1089e12b8165044e0b3439c4227844e08bc1158698844f1a6c11386a084af069c0084165807605920d3c03b0dad)) (q (ReplayFast.packedGroup 6 0x3400185ab02960e3c04385dd0bce05f40bd82cf053608cc2f485d903e6043c04a40378bd6006c03d85f504e600340fa803700720eec1d981a9010e06440b485e10246063a01bc0030715006e2f585ef04d6000c2d5821d014e0ee40068033003617840d481950bce0b1c1c6804a8037021439786de801b083c2f54009801a0bd4004400d801a000c2d5803d0531003604780030b5602140a781510bbe177436e812504ce01dc37e85e9003617aa004c0030b56053c0a885df0e121772001c0090bc6000c37085f4801302c42f14003800617cc00482f70bd5002600485ef0bd609cc00185f3046a17a410b81f300720f0409f800d0bbe02cc00185f3006e05342f085e30bba06440ba400d812e06642f187090019025e19b8003012e0c0a006c0030be600242f782350bba17ac13985e9042e07cc01c83bb076602cc04780850bc2178c09086dd032609d42f681a502d2063a004c0030471001e13581070436003400380088007000c2f1400d8436096a001c3a70bb600340cb80030be9065e10585ef074e176c04281970bd60a2c2f64003804e17a41d385db001a17ac10585ef0be2089413680a7074e176c2ec8107051607cc00185ed04f60e620cbc27d032e0d1212dc107000508e61a485f284471784084804a80f709e42f140778bb200fc16885eb044601ec03b823904b6050401e82f90bbd0b4616885aa84b7021404e80a70bde023c2f1825b0bea026c2f58275072607d42f6439384461bea17dc2fb0e5e178a17dc2fb010a178c0cb839285f701542f6826f0bd50b462f1819305310b1e2f3810f0bb1096e0cb86d0831f063c12d420f841e09de36a85de841f0bd417d82d10be9082e0598277074e176c01d80850bc6003404d86dd058e065c2ef85e70bea042410785d88007000c1054399810a06241cc40a7814e02a41cd4299829e177a12ac25505310e6e2ed83a70b55025e37285e2810b021404b81a90bc505d60ba81a4812b02540664399868a178a107c2350bd217ac1078239877e0e84066400d801a0154040808f0bda17cc02182390bde0a2c2f54345807602c404d404b809606341cd428b8732178c0548269004e1bfc2f8828b068a0f121d3c0d50bc90e6610d85f0871b0ef40a0438b8b5608842f8420f85f607cc139820e81c7031c1d380e286830d0429b43878552129415480c308790dee2938443018612a21b3c04b06cd0da608380cc805300a4062402f805e0312030c24f00c100261c480030012082a17fc0c30361023e18c808e8023004417f4367831a0e221a2c3bd01f9023e04783d70831098e197866703fe098a047c307011e0bf208cc0f30231023e047808d0689032e05d80ca86bb09ac0a04209806208221adc359035d0106052804080eb00a403a435586620bb219fc1d90399068613f81a085ff17c430880f30c290bbe096812f09a50b7e00b80408093012c02485f88273009409e813906620baa108c0a904210b0e18e82ec8517086c145429580620a3207ec26f03ea082a064c1d9039d00d603680fc800b0cc414a4003806a0012000c003043a0e84064800900020e32156c5bb0c7a052c31f429f83be0dfa131c04f00aa098a045c1d900a2014c045808d0732199214ac13505d9055e0ab816c851f014402981d2851b015400a425f80620baa11dc23b09d60aac27b423b855208ea12dc32702b5094e0de81bb033a0522124c1df03d908ee15684e88453149c0ef84fa83f70df41c1835d0a12077c29c41e583ca145c29382a70a69079633a82ab0552143a0b3c2bb06f503f615e838681a3077c16a407385060d4a009c1fb00260b2c00781a30921004e165800f00e607ec114816703b2004c15d80fd083a1364099816d02e6055402b83e3039a07740f281ed022a034207ec00f05760e141b4830701f9059e253853b02660e141b4830702ce0b9a114c00f034616320fdc2cb05ae003c204822903470e1418540fd86a607c4140811505a503c61c586b681a302f40fd40738ce60344078807301fa0b0c2be40fd81a203c403981a301fa06e6140825283470b0c177854481fb0b0c23d82a103ee08ec18381a280e70344078858d0ad201cc2c140f1801e0aec0ec833506f50346068800f057606e407e853b0b3a0a8c06081cb01e103f616b80fd0453069c23140fd8372003c15d833b01f907ee16982bf06e2092435b41b988fe10242c641b382360b4a068c1b3001e0e140ec82bb06f6046c169825b01a2030415141b3836611f4043813b025e19720d9c00f070a0da418381a3036611720d1c12f0e2103f612f82a105be0d32078c1d9039e0f1c07e40bd852a0a3c04d400f8346003c07880bd0b3e07641ad858f03720e02078c0f10346003c0ec8673055216041ad83810806077409341b983ba189a0d1c2cb01e303c405e800f0b4e07641d4859882e30b5c07ac33b065503c605e81d901ea124424281a3066e0cfc158848f01be074c078830481eb02f40ec80f509b208a42ce40f5817a06e40ec865901ea05c42b784bb0af6068c20185b3066e03c418382fe82e3076405e81b9002605c406f80e70562131c20681330b661c0418381f703f615641b38155039a0794146823a82e302f40ec81d301e205c207ac2b701ea04cc263417185ae07640e9815506560cdc0e781dd057a0e041ab8171060a16b20dcc0bd0b1a) (ReplayFast.packedGroup 6 0x5c22a837906ee024c179830708ae0ce4391825d0695024e0fb81ff05660a8202ac0110052017402381d700aa14141ea858680ab00a402e804703ae024c04b804703ae0154070805d0126030c00881db036a04ac098811906ee0a940fb82f080ab011c049825900a9025e1ea84fc8127015408b802900ba075c12484fa80ab01540eb81db0a3a138421d83d5008d015601481db02d20ac402e86b501c2110a023c05d03b600a40eb849b084e048c2634017805201740eb8017008e12a400884cf022e07bc24d81df0951005e014805d02d2005c35a8047024614ba00bc017002200a402e804703ae1b4c2e08504802f004401481db00ba011c0eb80c30b0e045c1248016808f00a400881db06e6011c1858450808f0dcc0eb81db00520154049820308660f4c1e880470e6a114a049c1db0052017422480718636095a02ec3730615015618584268053017402a80290da5015602e81d7002201540ed842f00520ddc27b8071060e0e5a038c1b507da0d8409581f705e613fa02ac07103b6075c014809305520152049c1db03ae0a8c02a407183ae00a438784de80bb00440eb805d00e2125c2e0849280e3004402e807102461302038c05d00e205d425140718246017600881db084a19cc15484228053004402e80290ce601c415485fd094101c62fe84a480bb01c4008805d06be024c1f983f5012e079402385d50a45025e02e835f03b6053a049c1db00ba00441c3867280e3017400881db00e20e1c189814c80e30174165852080cb0c7c1764047863e011a02ec5fd0051011e1bb80050e421c72014c67303ae076c0148011008e13dc02ac5c10859011e154842f0186125a014c4290926030c26f40178936005c219401180521b64008403f8676115a014c373061600a201bc3eb011e1b12014c1d706f20dcc01482d30dda13f42858037056e13d201bc281016613c418d8352805304540f88010803f0cec1a5401b800a0572008c1db0052004421d801f0a39004601481db0022048c21c401180520dcc185801b0022076c01b803f0556048c221403f83b6048c21a40378522076c091803e80530dcc18581d70022006c0b486b509c2137c15584db0522011a00fc3d50945006e1bc837305a604540ed81690616007c056801a803f1ad4221852f06f61b0a00dc01b06f20dcc16980d505820afc08e81d7003e076c07583770052026c01b80f100d606fc0a18014806f076c0eb8247006e147426f84a10872146429280e1048a16e436d83c8806f00dc01f83d509c2011e26e82b709c500fe21d8441056e10da01bc4a3093e0adc025402987ba0f3c1f383d507e9006e1b981d70582007c1bc82d3023a0afc1bb801d075a026c00d826107ee0fc415b83fa8023076c1b9830b002219cc01b837b0545007e01e809303d206fa008c01106f20dcc2d882d2803b06ec0ce81bc802f030c27d401183ae076c16080eb002e191400e817703ae076c16080eb02fe011c00b8641017205ec0b480290c5a17ec31e801f02420b1431d82bf0762041c02e80a10c8e0334008818d073a034c16483b3072a16ec156815b041a1b7412180550c9500a60ed80b6803b075c0ed82c101d6190c00bc017003a181c166801d03b60dcc03280da803b0b0400b801d03ae05a401485f7018e0e741d9860502ee05ec30185ff0242052c0ac86010c12064c0f44029859a007401f80d703b600a200ec017003a0e840638096803b005c038801c812f17dc0bf863280e30ed40608017059a0b040ed837301ae01c403281d702d218140bb860302b20ec4304407180e218140bb817b0c0604842ff40718182035c0ed837300cb01c40598022803b0074069800102fe186a00ec5af02fe172200bc2cd058a076c1bc837302d205f403280f3020a029c02e83af003a005c1cf80c70c1e034c2db4065859a18bc063839d07420e941ca839100ca034c2de8049005e194c10c865480cb18bc08580bf00ae037c0088615012e039400e865300ca093c157417d8c6e031c1cf83af014e193a0bac117049105ae0cf804a829f19cc1bd414d887e030c2904119893213e427f84310816141a053c105014d001e054800680270b740094049813e0b7a023c047009103e639b81fa81670ae438b40a781420462025c0b3099a029c02584d9097a0aa41b240a781f2012e05984cd0096134405384b305120c541a9404b829e012c2598323029a135404c833d061e1aa2025c0b3099a0a240a884d5061a012a0a8c31d0b89053e0a780a783820dbc053830703ce13520a7c0b3099a12cc15384bc829b0704053413f83320732091c0e10561043e060829c81f30c6426c40b383461bb426c40b186660f2a053c32106dd027606180f8812f0b4c11a80d6812b0cec19e85a8810b016c0b9407b83ba06ea03bc1310071012e19e835080730d6c17140378616149a01ac16b0399006e02a827b0e05003601e800c80130cc4178400383ee090401a4001800217ac13582730bde0bec2fa40018bb2002404e80030b56178c05c80b50bde176c00085ea801b049437e40098bc609dc00485f300360ee42f580030b5600dc2f680770bd208642f580090be60ee400d80370bda01dc2f481f300f617d4139800d000616ac0198039077a0e3c02581a90bce176c0c880a5044501de1198254809717ac004801b00f617d413985f30772))) (q (q (ReplayFast.packedGroup 6 0x5c000405981460192002c331000a018c00a404583b201e405f802e807b04b40da402f8a2200bc2ad803d0b8607c408b84450192072c2a9403d8db213b2017c6ed03461582000c03d0992012c0008317005d00060b5800109960c6c18b84af07561322000c4a500b6034416a800103ba012c02c804480b7012c2308409099200f637684cf02d60c6c06284ae805f12e416b833b00571c941a5824b05c1000604880010dda03142824001800200ac282823b06c6125a015c09102a200ac18d84ea800313ac18d8497025602440008501025a119c06586ed0a09000624b8001012213ac096846700a202c42794001892e04ac21780930a0a02442758001058614041888091058600ae280803d0a050006019842f018602442758331065e000423384f3005e01d414b8082800310bc019809109d60cc4197846709e60a5c02d81f905060004015861e812700cc11d8407092d024627f8017092d01ee2a184e708e2034c255407783ae1962034c3270095018e12f82ec80070cec001405f857a076c036806900ed00ce01981c10a3e01ec0f5405982aa018a021c12d079100ce3768586803300cc362801880670c6400cc019015a036c00c86f702da0f240248155015607ac0f88173036a077407b81cd03b20c5c22940198276036c021801900b2021c02f82c5042600e425483e107ca00ca02fc01708c5016609d80db010e010c00c82c50426123420a84130a6e00ce0b681eb069a0d4c0c6826d050207c40a981730cb6042405280590065006609d80db0086084c024805f091a134c2cf81f102a605cc0da8265022e006202fc0db05ce00e40248463099e07c40a9817306a6045c12840498952005c29b401980320122020c6ed012500ce01986cb00810126024809f00bd000e16b80028103026434a4069820205540e4406385b60242028c06303b602040288069019e01da034c06303b6020402880cf00c6076c040805100aa01a400a8161078603b2031c11b00c60af41314063819e018a049c4d7013602ec22a858b01e2039428482ff0b5202541ab80dd01260dfa078c48f013611542c584d7025a0d1a04dc0e50a1203c40ee81d9013503f612285c681e307ac29c40eb83da045405b40e58db214e206ec32b06b206c2052c0a500fd036e06d82ef0262118a06dc2ef091903660e081ba81ab0c7437740d3825a055a006c00d0585033e09b813500290336183836e8147028c38e40cb863a0d52039c31b00e5031e18e836a818b0c8c2e240bf857a070a021c08700860c9432f40bd88ae030c2c640bb8b16030c22a40b9826204bc22d40038e4e000c19440b78da6043c0e340a3846e028a05ac15502e102c619e871a814f02c405340b3818a0372058c1990286006a057c5790b3209142d340ad862e1232055c3170a0d01f603e86b681230ce4195405380a61a2c04885d281070a0c0fc805b0c15014e02985d10436173a029c2210105013e029804f0305018e02a806300ed01e615e807881530cec02540a78332029a014c2ed06ea00a2005c3310015029e0a481930301028e0038300813704fc0df4097828a0c02049c1dd02aa0112046c1db010301b415e80fe80ef076c03b401b815e0602005c00b003501f600580bc802b002c00a40798162004a03bc33300da0612037c15502dd018e05a86e880bb02e436e403d86720d32005c03d037e07740f5800a80ab076c0368333030d002e398800b00aa0ff41c2820300b9015602a805d8dea0fe202ac03d040e0c12021c317015500ee0088186800f049401280070086020401d4035806a03b2022c1d70399001e092800702920234012803b80760052003c125004a1ae4003402986e20b4a003c007024a04e2003c125007608dc003808f0e420152003c6e50c6a001c11a8213004a049401d80290c521a8c06583a3076e03f414686a680530494012803b00520524046805c8053084c17a8029008a0e8c1db835c808b001c01281250076031c09e80cb00de184a014c2fd028e0bd4022800704260094092803b0cae189409e81ff00c601bc32480290216031c1d183b7017600ec13f81a102220eb403e80a30c1901be028872080c7014c3904045800e084c0838063008a066417a8077044e0e8c1cf83b7075e01e4352821101de03dc306817900dd01e617a835c80ef18941358078808b01dc371821300c601dc38282f50152041c08a8007004a00ec06c81b70c3a02ec11383a3076e011403ec35d0cd21a5c34f826906cd01de11a81890326024a031c23504261a8c0038629044e0e8c1db80fd0d4e009401d8045824a0a32003c03b024a0a5404b8077046a084c012805d011a1c1417a80070d461a9c1378078800f018c022805101a6025c03b80a9000e1a32031c08d0e0a0bd40278051012e01dc11a821300fa01e4351806302d2059203cc141077e0e841b4406380f2183434f8649049a03cc0868062800f041c1358007071202fc3264093812619ea04bc0d30c71024e33f80070d0101de06780d30ca10176390813c80ab0094373402d805a00bc1784035806a0752023c37506e206ca014c27d048d005e18b80768023076c014805d00aa113402e81db0052015400b8455008e00441188452802301740eb81db0052015421980470e3e01740ed802900aa113c008844b056e115a008c05d0052076c008805508a2) (ReplayFast.packedGroup 6 0x204fc37500e20af404886d9017501e615b801080e3022c056801106760d341a7807905020c1c17581f7054201c404f401386e201d400940b780ea025c2e181d9039a01d4093403383fa00ca056c01f00ea026c0ec8069015902d603a800e8117006403ac0010396004419d8075003607640e98155052501d60458075002102ae187804080c7006c098800300c5003610d800c814b086400640a384420032050c22b0019027e116800c813b087c0064095842a0032049c31b001901e637a80408007000c00040618152004405780b1053e077c1ab87068007000c008404b802a0102001c2b7017e000c028807b00c2048c057400380360adc05f804b015e048c03d86f700050186008804b86760ac41c180df03ba1ab2011c0f503561bc2010c02300750046000801101560084025800f0db2024a010c0ab0562037c01081dd03be1ab4049404b8156004405185c10169004602580ab0022025401081df0126018405e803c804307ac05540118156012c008809303ae05a401081eb00c307740e580c880430294055809f016a01e417f83ed06ae00840f581dd03c607840e780df056a03ec04e827101420182008c0ab03be035405a80110576092408a80b70095035605581df01c2071c025405b8dda016a00dc6ed003500e6376803881a31bb4177403f8dda00fa018c6ed006101263768048817b1bb405e40cf8dda0dea065c6ed0451031e3768404818b1bb427240c38dda11ea05fc6ed097502ee376851a81731bb420f40b58dda115a058c6ed095102be376849a815b1bb425f40ab8dda14ea052c6ed0b19028e37685a2813f1bb420d409b8dda11fa04bc6ed08dd0256376849081271bb428540918dda13d2046c6ed08d1021637684fa81071bb41f440818dda110a03fc6ed086501f6376846280f71bb421340798dda16341a3845680271bb4009818b003500be19e802e80e3016411f406d83f2003201ac319062e006e29b84d30032000401a8453003601ea01ac07900da006401a807102360232036c07d001e07b408a807f00da023203fc5a70af20adc000407d83ba0d04064806d81be0ac4000403580fe0004199806d0a6e039c06f841703d6077415a80350482057c03e40718af2000406481dd00e101fe2bc85a701be1aac000407181fa169a00dc0ef00e2141c19985a706761624061834701ba04ac0aa801a80f707ac07780710a0e077435680af01be0ad203cc34103d501c6000853703be114c07081c709a5006e0eb85bf0035017e1e486d30256017a000c0790002068c038852880e701cc0064079800207ac0ee80d880d304b416c40018dda0002019c35b05c900062638001002e1662000c0330002167419d83310b960bb2019c001081e033a000c48500d200040f5852e800307742ce833b0002076424280330ade07340aa832d02de09341a740338066166403d81ff001a0c6c03c40698b3a01a427e407b8066166419782eb060e01e60cf859c80d3034c2634033862e000401980030b390026141800c80031bb4000844f00f2160c03480c307da0d1c2cc803d03ee04ac00484848003068c000407980021bb40d184c680e3128c00b852b018a01c2000c6ed000201e406c844e80f300042e1843a80031bb403c80010b82128a03cc091002e171403c852902c614aa038c071001901e618385c103ce18842c74033898e00cc2424069802e131a031c6ed01b5016e19d858c80a7014c00640398676142a017c33b0b49003601c81a3001a00bc031805b001a01e202dc05b001a00bc256849d00d212540eb82b101be074c05a804a80d3077c157838107060d5c03481c480b7003403c84ad093a00bc01c82b1038207ac2e0813b017218c40ef80e2801b016c03d854b096200342398043025a0d1c277800f088d003601c81c100b601ec2aa800d00fe020427781d7014e06f2040c05b0246111c0288541056e158a03fc13500720704129807b82a200e202dc2f502521bca022c083001d0036006807b093a01fc1b880390666011421085c100b5003603d84ab001a0cc4025802f06760c5c015400d80fe01ec1ef83710072012c19a833b0de60034258407f80f6127436c849480f7005c017807b0a2a0fbc1bb837106ea1ccc23580390676034c26d86f3001a144a03dc37506ee00e400b802f06e21ccc19786d903e207ac08a81dd01021bd403f854107fe01ec006c00d018d020601c837706e20dd439983d908ea11940cd8659001a11ca03fc37706ea04b4208808502e606d40aa805701820734081842a80570b5c01540398dda12d403c80390802159403ac33b00ea0d3201cc477025a00e42248517079207ac0b684f103ba055419f4039807201e600b802e807300e403c847706620f6c0fb83ed0a9d00e6095803880f3024c01cc3470a9d007e01c8079003e148a006c31d060207441bb800d068501e619e86ed0a4e070417a830f00f21484376852701020c8c28681a300fd01e619e8309069900e63768526806704cc01c401f80f2025428680d500660a2418d801f0a4902563768527018a01e200ac0150e3901fe38c8032809b013403f4093825a12d2042c12d010902462ca85c10a5d020e0ec816680f3128400b852080eb0c1c002405f8182017a02dc1a300b500c60d881ad036a04b4234401584020c7c04b8014804b00c4012823c80c7)) (q (ReplayFast.packedGroup 5 0xc00d80010375000e0018005000e1abc0044007810e19bc006866a800700740de801506e60dc4008800b001e000c37180070041002e38280a6800700541b88373009e00640de8003011201740294003800600541b881bd06e6004400580a7002e081400c800500760154033806b023e02ca000c199033a1b240f480a703a600040744019822606ea001c0190005006e0078010803300642e780a10d05006604a80a30b9900060228000802f18ac000401586da0002009c1c10001003e190800080170ba410440098002002400883210c46002c330800f0002002400883230642004c017869280270004004801106420262008c36f0001002e0088691000200241918009004a002c09e4011819a0002007c1310151002e09281bc80131a24347809d0146174404a86910d0a009c3364005845e0002001c5d30d0e029434540018012000400180810162033c01e83d5012e001406240018006002400080130022002c19d82ff06ae0df2005c07f007e005a004c001003e1b640424001800a0002001c0110012003c05b800300f2002c05f80910186076c0ef80ea8017002c00d833b006a00aa005c33b0012003c0018015018e030c2e5800a802b0cec0cf8015002f077c1c14015867602dc07780af0106023400a812b035e0d640f881eb06520d3c08481e104860a14143804c8013003c05b8003012e02ec06280b1079204ac008833b00920cc400a834b0012019407c4015860e0d52007c1690002003c05880430189003e007808b016a076400b8010801f005400181f1022a07ac0ef816900f2032c0488019004607dc0368031025a1bd406081730082015c007871c804704b415280c103d6077c00c803703e204540b9805702060ddc03986f50095006600d80d1006500560b4801500060cd4008837700c202d400bc33b069a0d3c16c8307050207c409581150051005603880138db202ba001c0150026017c0014013802a004c00b86d9012d005e00880d300c1005600980150072005c00c83ab01260d3200bc013007202ac1a6401580a2006c0098017015d004e0098070801f0ddc081400b8662002c35940058022001400d82d7034e000a002c00300ea003c01f85cb0009003e008800f03ae0bfc1ac8022800b075c1478004801f004403a8331003e016c03b8041005a0d340f88093022a016406b4001800201c400780110372011a000c0010022018c00c833b069a023c01e80cf061e01a4049804106ee0052011c3570045018e0088001013602e41a383ed05fe04ac03181f706b20d5c178837700450006058807b00fa07ac0f881dd00020ac406f80f300de075203cc09f00f2) (ReplayFast.packedGroup 0 0x13003206f400a837306e2))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12094 : (runProg 5 (evenMask 217) (s12094,get4 s12094 0) p12094).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h24 h28 h30 h46 h54 h56 h58 h63 h64 h76 h84 h90 h91 h96 h99 h107 h108 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u75 := (R u107 (R u91 (R u76 Z529 76) 91) 107)
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u105 := (R (R (R u107 (R (R Z2239 u75 75) u99 99) 107) u108 108) u123 123)
  have u111 := (R (R (R u107 (R (R Z2240 u75 75) u99 99) 107) u108 108) u123 123)
  have u47 := (R u111 Z2401 111)
  have u122 := (R u121 (R u105 Z2952 105) 121)
  have u125 := (R u121 (R u105 Z2959 105) 121)
  have u113 := (R u121 (R u105 Z2961 105) 121)
  have u89 := (R u121 (R u105 Z2963 105) 121)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u41 := (R u105 Z2083 105)
  have u106 := (R u121 (R u107 (R u105 Z2112 105) 107) 121)
  have u109 := (R u121 (R u107 (R u105 Z2121 105) 107) 121)
  have u97 := (R u121 (R u107 (R u105 Z2123 105) 107) 121)
  have u73 := (R u121 (R u107 (R u105 Z2125 105) 107) 121)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u148 := (R Z3509 u208 208)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s12094 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1754,Z4508,(R Z6967 u108 108)⟩,⟨(R u71 Z318 71),Z2030,(R Z5285 u109 109),(R (R Z7728 u24 24) u108 108)⟩,⟨Z703,(R (R (R Z2663 u99 99) u113 113) u123 123),Z5567,Z703⟩,⟨Z1124,(R (R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64) u191 191),(R (R Z5762 u106 106) u109 109),Z1124⟩⟩,⟨⟨(R u1 Z45 1),Z1827,(R Z4940 u90 90),(R Z7153 u99 99)⟩,⟨(R u7 Z336 7),(R (R (R (R Z2157 u41 41) u46 46) u58 58) u170 170),(R (R (R Z5342 u90 90) u96 96) u106 106),(R (R Z7823 u99 99) u108 108)⟩,⟨(R u1 Z817 1),Z2700,(R (R Z5611 u96 96) u106 106),(R u1 Z817 1)⟩,⟨(R u71 Z1175 71),Z3427,(R Z5843 u117 117),(R u71 Z1175 71)⟩⟩,⟨⟨(R Z163 u12 12),Z1871,(R (R Z4987 u96 96) u117 117),(R Z7339 u108 108)⟩,⟨Z440,(R u111 (R u107 Z2434 107) 111),(R (R Z5390 u90 90) u109 109),Z440⟩,⟨(R Z943 u27 27),(R (R (R Z2872 u117 117) u120 120) u127 127),Z5658,(R Z943 u27 27)⟩,⟨(R u91 (R u76 Z1430 76) 91),Z3649,(R Z6818 u24 24),(R u91 (R u76 Z1430 76) 91)⟩⟩,⟨⟨Z270,Z1974,(R Z5201 u90 90),(R Z7526 u28 28)⟩,⟨Z609,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R Z5513 u96 96) u109 109),Z609⟩,⟨Z1054,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z5696,Z1054⟩,⟨(R u63 Z1562 63),(R Z4305 u90 90),Z6889,(R u63 Z1562 63)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R (R Z1762 u97 97) u106 106),(R Z4622 u109 109),(R Z7005 u108 108)⟩,⟨(R u71 Z322 71),(R u56 Z2047 56),(R Z5294 u117 117),(R (R Z7749 u28 28) u99 99)⟩,⟨(R u7 Z713 7),(R u56 Z2667 56),Z5579,(R u7 Z713 7)⟩,⟨Z1129,Z3322,(R Z5777 u106 106),Z1129⟩⟩,⟨⟨(R u65 Z66 65),Z1832,(R Z4966 u96 96),Z7165⟩,⟨(R u7 Z343 7),Z2254,(R (R Z5350 u90 90) u96 96),(R Z7851 u108 108)⟩,⟨(R u65 Z849 65),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R Z5625 u96 96) u109 109),(R u65 Z849 65)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),Z3446,(R Z5864 u117 117),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z1923 u97 97) u109 109) u117 117),Z5000,(R Z7381 u99 99)⟩,⟨(R (R Z515 u12 12) u43 43),(R u111 Z2482 111),(R Z5397 u90 90),(R (R Z515 u12 12) u43 43)⟩,⟨(R Z966 u84 84),(R u56 Z2884 56),(R Z5665 u106 106),(R Z966 u84 84)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z3854,(R (R Z6835 u24 24) u108 108),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩⟩,⟨⟨Z291,(R u7 Z1981 7),Z5233,(R Z7671 u99 99)⟩,⟨(R (R Z647 u73 73) u109 109),Z2602,(R Z5522 u106 106),(R (R Z647 u73 73) u109 109)⟩,⟨Z1076,(R (R (R Z3118 u108 108) u122 122) u123 123),(R Z5715 u106 106),Z1076⟩,⟨(R (R Z1603 u96 96) u127 127),Z4413,Z6893,(R (R Z1603 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1791 u43 43),(R Z4658 u117 117),(R Z7064 u108 108)⟩,⟨(R u71 Z327 71),Z2067,(R Z5308 u117 117),(R Z7761 u28 28)⟩,⟨(R u111 (R u71 Z740 71) 111),(R u20 Z2676 20),(R Z5592 u96 96),(R u111 (R u71 Z740 71) 111)⟩,⟨(R u71 Z1158 71),Z3355,(R Z5818 u109 109),(R u71 Z1158 71)⟩⟩,⟨⟨(R u65 Z71 65),Z1838,Z4973,(R (R Z7205 u28 28) u75 75)⟩,⟨(R u71 Z366 71),(R (R (R (R (R Z2318 u41 41) u46 46) u47 47) u61 61) u173 173),(R Z5358 u90 90),(R u71 Z366 71)⟩,⟨(R u20 Z879 20),(R u126 Z2816 126),(R Z5632 u96 96),(R u20 Z879 20)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z3505,(R Z6741 u99 99),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z1937,Z5040,(R Z7451 u28 28)⟩,⟨(R u76 Z584 76),Z2500,(R (R Z5404 u90 90) u117 117),(R u76 Z584 76)⟩,⟨(R u20 Z986 20),(R (R (R u56 (R Z2903 u24 24) 56) u64 64) u184 184),(R Z5680 u109 109),(R u20 Z986 20)⟩,⟨(R Z1497 u125 125),Z4114,(R Z6843 u28 28),(R Z1497 u125 125)⟩⟩,⟨⟨Z295,(R u7 Z1993 7),Z5247,(R (R Z7696 u24 24) u28 28)⟩,⟨Z653,(R (R Z2611 u113 113) u122 122),Z5530,Z653⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R u126 Z3201 126),Z5733,(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R (R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64) u160 160),(R Z4428 u96 96),(R Z6897 u108 108),(R (R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1822,Z4704,Z7102⟩,⟨(R u71 Z332 71),(R Z2079 u120 120),(R Z5334 u90 90),(R Z7798 u99 99)⟩,⟨(R Z780 u12 12),(R u56 (R u20 Z2684 20) 56),(R (R Z5598 u96 96) u106 106),(R Z780 u12 12)⟩,⟨(R u71 Z1167 71),Z3382,(R Z5826 u109 109),(R u71 Z1167 71)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1863,(R (R Z4981 u96 96) u106 106),(R (R Z7255 u28 28) u75 75)⟩,⟨(R u71 Z370 71),(R u126 Z2388 126),(R Z5366 u90 90),(R u71 Z370 71)⟩,⟨(R (R Z911 u84 84) u90 90),(R u56 Z2826 56),(R Z5645 u96 96),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R u91 (R Z1389 u89 89) 91) u123 123),Z3642,Z6773,(R (R u91 (R Z1389 u89 89) 91) u123 123)⟩⟩,⟨⟨Z264,Z1963,(R (R Z5195 u90 90) u96 96),(R (R Z7515 u24 24) u99 99)⟩,⟨(R (R u76 (R Z595 u75 75) 76) u108 108),(R u57 Z2516 57),(R (R Z5413 u90 90) u117 117),(R (R u76 (R Z595 u75 75) 76) u108 108)⟩,⟨Z1044,(R u57 Z2946 57),(R Z5685 u109 109),Z1044⟩,⟨(R u126 Z1536 126),Z4208,(R Z6884 u75 75),(R u126 Z1536 126)⟩⟩,⟨⟨(R u7 Z305 7),(R u71 Z2013 71),Z5261,(R (R (R Z7714 u24 24) u99 99) u108 108)⟩,⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z2623,(R Z5545 u106 106),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1108,(R u126 Z3209 126),Z5741,Z1108⟩,⟨Z1723,(R Z4450 u96 96),Z6920,Z1723⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1757,Z4526,(R Z6978 u108 108)⟩,⟨(R u71 Z319 71),(R u56 Z2042 56),(R (R Z5288 u109 109) u117 117),(R (R Z7741 u28 28) u99 99)⟩,⟨Z704,(R (R Z2664 u99 99) u123 123),(R Z5568 u117 117),Z704⟩,⟨Z1126,(R (R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64) u191 191),(R (R Z5766 u106 106) u109 109),Z1126⟩⟩,⟨⟨(R u65 Z62 65),Z1828,(R (R Z4942 u90 90) u106 106),(R (R Z7154 u99 99) u108 108)⟩,⟨(R u7 Z338 7),(R (R (R (R Z2159 u41 41) u46 46) u58 58) u170 170),(R (R (R Z5344 u90 90) u96 96) u109 109),(R Z7825 u99 99)⟩,⟨(R u1 Z823 1),Z2706,(R (R Z5612 u96 96) u106 106),(R u1 Z823 1)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),Z3430,(R Z5848 u117 117),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩⟩,⟨⟨(R Z190 u84 84),Z1874,(R Z4989 u96 96),(R (R Z7349 u24 24) u108 108)⟩,⟨Z459,(R (R u111 (R Z2451 u109 109) 111) u127 127),(R (R Z5392 u90 90) u109 109),Z459⟩,⟨(R u91 Z954 91),(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z5659 u117 117),(R u91 Z954 91)⟩,⟨Z1461,Z3651,(R Z6831 u24 24),Z1461⟩⟩,⟨⟨Z271,Z1975,(R Z5206 u90 90),(R (R Z7581 u24 24) u99 99)⟩,⟨Z620,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R Z5517 u96 96) u117 117),Z620⟩,⟨Z1060,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z5698 u117 117),Z1060⟩,⟨(R u63 Z1563 63),(R Z4306 u90 90),(R Z6890 u24 24),(R u63 Z1563 63)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R Z1787 u43 43),(R (R Z4635 u109 109) u117 117),Z7011⟩,⟨(R u71 Z324 71),Z2052,(R Z5299 u117 117),(R (R (R Z7750 u28 28) u99 99) u108 108)⟩,⟨(R u7 Z716 7),(R u56 Z2671 56),(R Z5582 u117 117),(R u7 Z716 7)⟩,⟨(R u7 Z1141 7),Z3326,(R Z5781 u106 106),(R u7 Z1141 7)⟩⟩,⟨⟨(R u65 Z68 65),Z1833,Z4967,(R Z7168 u108 108)⟩,⟨(R u71 Z361 71),Z2256,(R Z5352 u90 90),(R u71 Z361 71)⟩,⟨Z864,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R Z5626 u96 96) u109 109),Z864⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),Z3469,Z6713,(R (R (R Z1234 u84 84) u96 96) u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1925,Z5010,(R Z7384 u108 108)⟩,⟨(R (R (R Z517 u12 12) u27 27) u43 43),(R u111 Z2488 111),(R Z5398 u90 90),(R (R (R Z517 u12 12) u27 27) u43 43)⟩,⟨(R u20 Z973 20),(R (R (R u56 (R Z2899 u54 54) 56) u64 64) u184 184),(R Z5667 u106 106),(R u20 Z973 20)⟩,⟨Z1487,Z3866,(R Z6837 u24 24),Z1487⟩⟩,⟨⟨Z292,(R u7 Z1984 7),(R Z5235 u96 96),(R (R (R Z7690 u24 24) u28 28) u99 99)⟩,⟨(R Z649 u109 109),(R (R Z2607 u113 113) u122 122),Z5525,(R Z649 u109 109)⟩,⟨Z1082,(R (R Z3119 u122 122) u123 123),(R Z5726 u109 109),Z1082⟩,⟨(R (R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64) u160 160),Z4416,(R Z6894 u99 99),(R (R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1818,Z4685,Z7066⟩,⟨(R u71 Z328 71),Z2069,(R (R Z5327 u90 90) u96 96),(R Z7762 u28 28)⟩,⟨(R u111 (R u71 Z751 71) 111),(R u56 Z2677 56),(R Z5593 u96 96),(R u111 (R u71 Z751 71) 111)⟩,⟨(R u71 Z1161 71),Z3372,(R (R Z5819 u109 109) u117 117),(R u71 Z1161 71)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1856,Z4977,(R (R (R Z7244 u24 24) u75 75) u108 108)⟩,⟨(R u71 Z367 71),(R (R (R (R Z2319 u46 46) u47 47) u61 61) u173 173),(R (R Z5359 u90 90) u117 117),(R u71 Z367 71)⟩,⟨Z882,(R u126 Z2818 126),(R (R Z5634 u96 96) u117 117),Z882⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z3519,Z6743,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z1945 u46 46) u54 54) u166 166),Z5045,(R Z7464 u108 108)⟩,⟨(R u76 Z586 76),(R Z2506 u108 108),(R Z5406 u90 90),(R u76 Z586 76)⟩,⟨(R (R (R (R u20 Z996 20) u24 24) u28 28) u148 148),(R (R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64) u184 184),(R Z5681 u109 109),(R (R (R (R u20 Z996 20) u24 24) u28 28) u148 148)⟩,⟨(R (R Z1498 u89 89) u125 125),Z4116,(R (R Z6844 u28 28) u108 108),(R (R Z1498 u89 89) u125 125)⟩⟩,⟨⟨Z296,(R u7 Z1996 7),Z5253,(R (R Z7705 u24 24) u99 99)⟩,⟨Z654,(R Z2612 u122 122),Z5535,Z654⟩,⟨(R (R (R (R Z1102 u24 24) u30 30) u54 54) u150 150),(R u126 Z3203 126),(R Z5734 u117 117),(R (R (R (R Z1102 u24 24) u30 30) u54 54) u150 150)⟩,⟨(R u1 Z1663 1),(R (R Z4430 u96 96) u106 106),Z6899,(R u1 Z1663 1)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1823,(R Z4713 u117 117),(R (R Z7124 u24 24) u108 108)⟩,⟨(R u71 Z333 71),(R Z2081 u120 120),(R Z5338 u90 90),(R (R Z7799 u99 99) u108 108)⟩,⟨(R u76 Z797 76),(R u56 (R u20 Z2685 20) 56),(R Z5606 u96 96),(R u76 Z797 76)⟩,⟨(R u71 Z1169 71),Z3385,(R (R Z5828 u109 109) u117 117),(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z1865 u99 99) u108 108),(R (R Z4983 u96 96) u109 109),(R Z7303 u108 108)⟩,⟨(R u1 Z389 1),(R u126 Z2390 126),(R Z5371 u90 90),(R u1 Z389 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R u63 (R u56 Z2827 56) 63),(R (R Z5648 u96 96) u117 117),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R u91 (R (R Z1390 u75 75) u89 89) 91) u123 123),Z3644,(R Z6775 u108 108),(R (R u91 (R (R Z1390 u75 75) u89 89) 91) u123 123)⟩⟩,⟨⟨Z267,Z1966,(R Z5196 u90 90),(R Z7517 u24 24)⟩,⟨(R (R u76 (R Z597 u75 75) 76) u108 108),(R u57 Z2518 57),(R Z5509 u96 96),(R (R u76 (R Z597 u75 75) 76) u108 108)⟩,⟨Z1046,(R u63 (R u57 Z3019 57) 63),Z5687,Z1046⟩,⟨(R u126 Z1546 126),(R Z4238 u117 117),Z6886,(R u126 Z1546 126)⟩⟩,⟨⟨(R u7 Z306 7),(R u111 (R u71 Z2018 71) 111),Z5266,(R (R Z7716 u24 24) u99 99)⟩,⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z2632,(R Z5549 u106 106),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1113,(R u126 (R (R Z3210 u122 122) u125 125) 126),Z5745,Z1113⟩,⟨Z1726,(R (R Z4456 u96 96) u117 117),(R Z6928 u108 108),Z1726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z1759 u97 97) u106 106),Z4548,(R (R Z6988 u24 24) u108 108)⟩,⟨(R u71 Z320 71),(R u56 Z2044 56),(R Z5290 u109 109),(R Z7743 u28 28)⟩,⟨(R u7 Z707 7),(R (R (R Z2665 u99 99) u113 113) u123 123),Z5570,(R u7 Z707 7)⟩,⟨Z1127,(R u126 Z3302 126),(R (R Z5770 u106 106) u117 117),Z1127⟩⟩,⟨⟨(R u65 Z64 65),Z1829,(R Z4945 u90 90),(R Z7156 u99 99)⟩,⟨(R u7 Z339 7),(R (R (R (R Z2161 u41 41) u46 46) u58 58) u170 170),(R (R Z5345 u90 90) u96 96),(R (R Z7828 u99 99) u108 108)⟩,⟨(R u65 Z840 65),(R (R Z2718 u84 84) u120 120),(R (R (R Z5613 u96 96) u106 106) u117 117),(R u65 Z840 65)⟩,⟨(R (R Z1231 u84 84) u120 120),Z3443,(R Z5853 u117 117),(R (R Z1231 u84 84) u120 120)⟩⟩,⟨⟨Z194,Z1879,Z4996,(R (R Z7358 u28 28) u108 108)⟩,⟨(R (R (R Z491 u73 73) u90 90) u106 106),Z2454,(R (R (R Z5393 u90 90) u109 109) u117 117),(R (R (R Z491 u73 73) u90 90) u106 106)⟩,⟨(R u91 Z958 91),(R (R (R Z2875 u117 117) u120 120) u127 127),Z5661,(R u91 Z958 91)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z3691,(R (R Z6832 u24 24) u99 99),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩⟩,⟨⟨Z272,Z1976,Z5223,(R (R Z7584 u24 24) u108 108)⟩,⟨Z621,(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z5519 u96 96),Z621⟩,⟨Z1070,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z5703 u117 117),Z1070⟩,⟨(R u91 Z1590 91),(R Z4307 u90 90),(R Z6891 u28 28),(R u91 Z1590 91)⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),Z1788,(R Z4642 u109 109),(R Z7020 u99 99)⟩,⟨(R u71 Z325 71),Z2057,Z5301,(R (R Z7752 u28 28) u99 99)⟩,⟨(R u7 Z719 7),(R u56 Z2672 56),(R (R Z5588 u96 96) u106 106),(R u7 Z719 7)⟩,⟨(R u7 Z1143 7),Z3351,(R (R Z5784 u106 106) u117 117),(R u7 Z1143 7)⟩⟩,⟨⟨(R u65 Z69 65),Z1835,(R Z4969 u106 106),(R (R Z7184 u75 75) u108 108)⟩,⟨(R u71 Z362 71),Z2259,(R (R Z5355 u90 90) u109 109),(R u71 Z362 71)⟩,⟨(R u20 Z875 20),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z5628 u96 96) u109 109) u117 117),(R u20 Z875 20)⟩,⟨(R u57 Z1242 57),Z3470,(R Z6720 u24 24),(R u57 Z1242 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1928,(R Z5019 u106 106),(R Z7393 u108 108)⟩,⟨(R (R (R Z518 u12 12) u27 27) u43 43),(R u111 Z2489 111),(R (R Z5399 u90 90) u117 117),(R (R (R Z518 u12 12) u27 27) u43 43)⟩,⟨(R u20 Z974 20),(R (R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64) u184 184),(R (R Z5668 u106 106) u117 117),(R u20 Z974 20)⟩,⟨(R (R Z1495 u89 89) u125 125),Z3868,(R Z6840 u28 28),(R (R Z1495 u89 89) u125 125)⟩⟩,⟨⟨Z293,(R u7 Z1987 7),(R (R Z5243 u96 96) u117 117),(R (R Z7692 u24 24) u28 28)⟩,⟨(R (R Z651 u73 73) u109 109),(R (R Z2608 u113 113) u122 122),Z5526,(R (R Z651 u73 73) u109 109)⟩,⟨(R (R (R (R Z1098 u24 24) u30 30) u54 54) u150 150),(R (R (R Z3120 u108 108) u122 122) u123 123),(R (R Z5728 u109 109) u117 117),(R (R (R (R Z1098 u24 24) u30 30) u54 54) u150 150)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z4422 u96 96),Z6895,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u97 97),Z1820,Z4687,(R Z7078 u108 108)⟩,⟨(R u71 Z329 71),Z2071,(R Z5328 u90 90),(R Z7768 u28 28)⟩,⟨Z758,(R u56 Z2678 56),(R (R Z5594 u96 96) u117 117),Z758⟩,⟨(R u71 Z1163 71),Z3373,(R Z5821 u109 109),(R u71 Z1163 71)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1857,(R Z4979 u96 96),(R (R Z7246 u24 24) u75 75)⟩,⟨(R u71 Z368 71),(R (R (R (R Z2320 u41 41) u46 46) u61 61) u173 173),(R Z5361 u90 90),(R u71 Z368 71)⟩,⟨Z897,(R (R Z2821 u117 117) u120 120),(R Z5636 u96 96),Z897⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z3522,(R Z6744 u108 108),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z1951,Z5049,(R (R Z7470 u99 99) u108 108)⟩,⟨(R u76 Z589 76),(R u57 Z2509 57),(R (R Z5408 u90 90) u117 117),(R u76 Z589 76)⟩,⟨Z1023,(R u57 Z2939 57),(R Z5682 u109 109),Z1023⟩,⟨(R (R Z1499 u89 89) u125 125),Z4198,Z6855,(R (R Z1499 u89 89) u125 125)⟩⟩,⟨⟨Z298,(R u71 Z2007 71),(R Z5254 u117 117),(R (R Z7708 u24 24) u108 108)⟩,⟨Z657,Z2613,Z5540,Z657⟩,⟨Z1103,(R u126 Z3207 126),Z5736,Z1103⟩,⟨(R u1 Z1672 1),(R (R Z4432 u96 96) u106 106),Z6900,(R u1 Z1672 1)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1825,(R Z4714 u117 117),(R Z7126 u24 24)⟩,⟨Z334,(R Z2082 u120 120),(R (R Z5340 u90 90) u96 96),(R Z7808 u108 108)⟩,⟨(R u76 Z802 76),Z2694,(R (R (R Z5609 u96 96) u106 106) u109 109),(R u76 Z802 76)⟩,⟨(R u71 Z1172 71),Z3424,(R (R Z5833 u109 109) u117 117),(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z1866 u99 99) u108 108),(R Z4984 u96 96),(R Z7316 u108 108)⟩,⟨(R u1 Z392 1),(R u126 Z2394 126),(R (R (R Z5378 u90 90) u106 106) u117 117),(R u1 Z392 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R u63 (R u56 Z2830 56) 63),(R Z5653 u106 106),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R u91 (R (R Z1391 u75 75) u89 89) 91) u123 123),Z3645,(R Z6789 u108 108),(R (R u91 (R (R Z1391 u75 75) u89 89) 91) u123 123)⟩⟩,⟨⟨Z268,Z1971,(R (R Z5198 u90 90) u106 106),(R (R Z7518 u24 24) u108 108)⟩,⟨(R (R u76 Z598 76) u108 108),Z2560,(R Z5510 u96 96),(R (R u76 Z598 76) u108 108)⟩,⟨Z1049,(R u63 (R u57 Z3029 57) 63),(R Z5689 u117 117),Z1049⟩,⟨Z1553,(R (R Z4264 u90 90) u96 96),Z6887,Z1553⟩⟩,⟨⟨(R u7 Z316 7),(R u71 Z2019 71),(R (R Z5273 u106 106) u117 117),(R (R Z7723 u24 24) u108 108)⟩,⟨Z701,(R (R (R Z2660 u99 99) u113 113) u123 123),(R Z5564 u109 109),Z701⟩,⟨Z1115,(R (R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64) u191 191),(R Z5748 u117 117),Z1115⟩,⟨Z1729,(R Z4462 u96 96),(R Z6942 u108 108),Z1729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z1760 u97 97) u106 106),(R Z4582 u106 106),(R (R Z6997 u28 28) u108 108)⟩,⟨(R u71 Z321 71),(R u56 Z2046 56),Z5292,(R (R Z7744 u28 28) u108 108)⟩,⟨(R u7 Z710 7),Z2666,Z5575,(R u7 Z710 7)⟩,⟨Z1128,(R (R (R Z3315 u96 96) u120 120) u127 127),(R Z5772 u106 106),Z1128⟩⟩,⟨⟨(R u65 Z65 65),Z1831,(R Z4950 u90 90),(R Z7163 u108 108)⟩,⟨(R u7 Z341 7),Z2253,(R (R (R Z5348 u90 90) u96 96) u117 117),Z7835⟩,⟨(R u65 Z843 65),Z2735,(R (R Z5615 u96 96) u106 106),(R u65 Z843 65)⟩,⟨(R (R Z1232 u96 96) u120 120),Z3445,(R Z5858 u117 117),(R (R Z1232 u96 96) u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z1921 u109 109) u117 117),Z4997,(R Z7366 u108 108)⟩,⟨(R (R Z514 u12 12) u27 27),Z2472,(R (R Z5395 u90 90) u109 109),(R (R Z514 u12 12) u27 27)⟩,⟨(R u91 Z961 91),(R (R Z2876 u120 120) u127 127),(R (R Z5664 u106 106) u109 109),(R u91 Z961 91)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z3823,(R Z6834 u24 24),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩⟩,⟨⟨Z289,Z1977,Z5228,(R (R Z7614 u99 99) u108 108)⟩,⟨Z628,(R (R (R Z2586 u54 54) u58 58) u178 178),Z5521,Z628⟩,⟨(R Z1072 u117 117),Z3115,(R Z5710 u106 106),(R Z1072 u117 117)⟩,⟨(R u91 Z1591 91),(R Z4372 u96 96),Z6892,(R u91 Z1591 91)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1790 u43 43),(R Z4644 u109 109),(R (R Z7049 u75 75) u108 108)⟩,⟨(R u71 Z326 71),Z2058,Z5305,(R (R Z7759 u28 28) u108 108)⟩,⟨(R u7 Z722 7),(R u56 (R u20 Z2673 20) 56),(R Z5591 u96 96),(R u7 Z722 7)⟩,⟨(R u7 Z1145 7),Z3353,(R Z5817 u109 109),(R u7 Z1145 7)⟩⟩,⟨⟨(R u65 Z70 65),Z1836,Z4972,(R (R Z7198 u75 75) u108 108)⟩,⟨(R u71 Z363 71),(R (R (R (R (R Z2316 u41 41) u46 46) u47 47) u61 61) u173 173),(R Z5356 u90 90),(R u71 Z363 71)⟩,⟨(R u20 Z877 20),(R u126 Z2815 126),(R (R Z5630 u96 96) u109 109),(R u20 Z877 20)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z3471,(R Z6727 u108 108),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z1931,(R Z5034 u109 109),(R (R Z7449 u28 28) u108 108)⟩,⟨(R u76 Z583 76),Z2495,(R Z5401 u90 90),(R u76 Z583 76)⟩,⟨(R u20 Z980 20),(R (R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64) u184 184),(R Z5670 u106 106),(R u20 Z980 20)⟩,⟨(R (R Z1496 u89 89) u125 125),(R Z4072 u96 96),(R (R Z6841 u28 28) u99 99),(R (R Z1496 u89 89) u125 125)⟩⟩,⟨⟨Z294,(R u7 Z1990 7),(R Z5245 u96 96),(R (R (R Z7693 u24 24) u28 28) u108 108)⟩,⟨Z652,(R (R Z2610 u113 113) u122 122),Z5527,Z652⟩,⟨(R (R (R (R Z1100 u24 24) u30 30) u54 54) u150 150),(R (R (R Z3121 u108 108) u122 122) u123 123),(R Z5730 u109 109),(R (R (R (R Z1100 u24 24) u30 30) u54 54) u150 150)⟩,⟨(R (R (R (R Z1630 u24 24) u30 30) u64 64) u160 160),(R Z4424 u96 96),Z6896,(R (R (R (R Z1630 u24 24) u30 30) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1821,Z4688,Z7090⟩,⟨(R u71 Z330 71),(R Z2077 u120 120),(R Z5333 u90 90),(R Z7780 u99 99)⟩,⟨Z774,(R u56 (R u20 Z2679 20) 56),(R Z5596 u96 96),Z774⟩,⟨(R u71 Z1165 71),Z3375,(R (R Z5824 u109 109) u117 117),(R u71 Z1165 71)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1860,(R Z4980 u96 96),(R (R (R Z7253 u28 28) u75 75) u108 108)⟩,⟨(R u71 Z369 71),(R (R (R (R Z2321 u41 41) u47 47) u61 61) u173 173),(R (R Z5365 u90 90) u109 109),(R u71 Z369 71)⟩,⟨Z909,Z2825,(R Z5641 u96 96),Z909⟩,⟨(R u91 Z1372 91),Z3613,(R (R Z6760 u75 75) u108 108),(R u91 Z1372 91)⟩⟩,⟨⟨Z247,Z1962,(R Z5052 u117 117),(R Z7472 u99 99)⟩,⟨(R (R u76 (R Z594 u75 75) 76) u108 108),(R u57 Z2512 57),(R Z5410 u90 90),(R (R u76 (R Z594 u75 75) 76) u108 108)⟩,⟨Z1032,(R u57 Z2941 57),(R (R Z5683 u109 109) u117 117),Z1032⟩,⟨(R u126 Z1535 126),(R Z4202 u96 96),Z6858,(R u126 Z1535 126)⟩⟩,⟨⟨(R u7 Z304 7),(R u111 (R u71 Z2012 71) 111),Z5256,(R (R Z7713 u24 24) u99 99)⟩,⟨Z663,Z2619,(R Z5544 u106 106),Z663⟩,⟨Z1104,(R u126 Z3208 126),(R Z5739 u117 117),Z1104⟩,⟨Z1712,(R (R Z4440 u96 96) u109 109),(R (R Z6913 u75 75) u108 108),Z1712⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1826,Z4935,Z7147⟩,⟨(R u7 Z335 7),Z2151,(R (R Z5341 u90 90) u96 96),(R Z7821 u99 99)⟩,⟨(R Z808 u96 96),Z2695,(R (R Z5610 u96 96) u106 106),(R Z808 u96 96)⟩,⟨(R u71 Z1174 71),Z3425,Z5841,(R u71 Z1174 71)⟩⟩,⟨⟨Z141,(R (R Z1869 u99 99) u108 108),(R Z4985 u96 96),(R Z7328 u108 108)⟩,⟨(R u1 Z398 1),(R u111 (R u107 Z2432 107) 111),(R (R Z5380 u90 90) u106 106),(R u1 Z398 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R u63 Z2836 63),Z5656,(R (R Z916 u84 84) u90 90)⟩,⟨(R (R u91 (R (R Z1393 u75 75) u89 89) 91) u123 123),Z3647,(R Z6795 u24 24),(R (R u91 (R (R Z1393 u75 75) u89 89) 91) u123 123)⟩⟩,⟨⟨Z269,Z1972,(R (R Z5200 u90 90) u109 109),(R Z7520 u24 24)⟩,⟨Z599,Z2576,(R (R Z5511 u96 96) u106 106),Z599⟩,⟨Z1051,Z3071,Z5691,Z1051⟩,⟨(R u63 Z1557 63),(R Z4268 u90 90),Z6888,(R u63 Z1557 63)⟩⟩,⟨⟨(R u7 Z317 7),(R u111 (R u71 Z2023 71) 111),(R Z5275 u106 106),(R Z7725 u24 24)⟩,⟨Z702,(R (R Z2661 u113 113) u123 123),Z5566,Z702⟩,⟨Z1116,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R Z5761 u106 106) u109 109),Z1116⟩,⟨Z1750,Z4472,(R Z6955 u108 108),Z1750⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12094 ok12094)
