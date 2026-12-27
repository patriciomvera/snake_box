import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s25128 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1008911876090232843) (lf 155653) (lf 155653)) (node (lf 130303739125901) (lf 1144014369366655030) (lf 130303739125901) (lf 130303739125901)) (node (lf 9003002018649834291348) (lf 936831191234035720) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3162383)) (node (node (lf 80999653353768227677749252) (lf 10469212184) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105015777091763) (lf 9371900858127027437632) (lf 105015777091763) (lf 105015777091763)) (node (lf 15101305041) (lf 7453151215494289850380) (lf 15101305041) (lf 15101305041)) (lf 3522875)) (node (node (lf 954848892909928580) (lf 8412535038512355262492) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1597507) (lf 9150621005030519259220) (lf 1597507) (lf 1597507)) (node (lf 1941613) (lf 6493992586751244533782) (lf 1941613) (lf 1941613)) (lf 3482023)) (node (node (lf 11208532131) (lf 109962706092076) (lf 11208532131) (lf 11208532131)) (node (lf 12175328513094792527882) (lf 1103478676869480486) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16712130791) (lf 855785095410728998) (lf 16712130791) (lf 16712130791)) (lf 954848888546885643))) (node (node (node (lf 1335431) (lf 1144024265575612488) (lf 1335431) (lf 1335431)) (node (lf 7449485359) (lf 1116998268757737530) (lf 7449485359) (lf 7449485359)) (node (lf 136354476007624) (lf 891803990382395400) (lf 136354476007624) (lf 136354476007624)) (lf 3424537)) (node (node (lf 1433745) (lf 1144014369366392856) (lf 1433745) (lf 1433745)) (node (lf 9076653868811560468630) (lf 8412670170690432434248) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 55531981545509) (lf 891813890684928012) (lf 55531981545509) (lf 55531981545509)) (lf 3227975)) (node (node (lf 85231410240267290920763402) (lf 8412616103305648078876) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 46734143692867) (lf 134700240912392) (lf 46734143692867) (lf 46734143692867)) (node (lf 17114718383) (lf 118759605059606) (lf 17114718383) (lf 17114718383)) (lf 3416479)) (node (node (lf 125355869642914) (lf 8412670155297269645356) (lf 125355869642914) (lf 125355869642914)) (node (lf 16040730831) (lf 1103490772168654896) (lf 16040730831) (lf 16040730831)) (node (lf 1007723) (lf 828759099868315690) (lf 1007723) (lf 1007723)) (lf 1026915279751708679))) (node (node (node (lf 2483200005) (lf 116557292945492) (lf 2483200005) (lf 2483200005)) (node (lf 16040583343) (lf 116554004594746) (lf 16040583343) (lf 16040583343)) (node (lf 6241820701) (lf 114361557975048) (lf 6241820701) (lf 6241820701)) (lf 3309863)) (node (node (lf 11879456909) (lf 13422362648) (lf 11879456909) (lf 11879456909)) (node (lf 105565801250972) (lf 1117002666804592712) (lf 105565801250972) (lf 105565801250972)) (node (lf 61029808136231) (lf 972867689397911572) (lf 61029808136231) (lf 61029808136231)) (lf 3391829)) (node (node (lf 103914386186389) (lf 1144000075715493916) (lf 103914386186389) (lf 103914386186389)) (node (lf 56630687883331) (lf 1103472078054785036) (lf 56630687883331) (lf 56630687883331)) (node (lf 1007699) (lf 7305676349792728727578) (lf 1007699) (lf 1007699)) (lf 85771235328024)) (node (node (lf 3288653861) (lf 12214288438) (lf 3288653861) (lf 3288653861)) (node (lf 15101206729) (lf 1103512763743715396) (lf 15101206729) (lf 15101206729)) (node (lf 14093884496544902398014) (lf 891817192172601406) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 1008906381149601846))) (node (node (node (lf 1368199) (lf 123152416636939) (lf 1368199) (lf 1368199)) (node (lf 450611) (lf 109964048269376) (lf 450611) (lf 450611)) (node (lf 140202833862863) (lf 118761215098888) (lf 140202833862863) (lf 140202833862863)) (lf 3309873)) (node (node (lf 12013756563) (lf 1144030862041055256) (lf 12013756563) (lf 12013756563)) (node (lf 139650863194286) (lf 15033253984) (lf 139650863194286) (lf 139650863194286)) (node (lf 1892581) (lf 909828289731313684) (lf 1892581) (lf 1892581)) (lf 3457381)) (node (node (lf 6375858207) (lf 9150404810258172526636) (lf 6375858207) (lf 6375858207)) (node (lf 44535120437257) (lf 1103490770423824406) (lf 44535120437257) (lf 44535120437257)) (node (lf 1108019663920054450) (lf 891813892295540772) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 126452897726488)) (node (node (lf 1417261) (lf 9150485880549023481910) (lf 1417261) (lf 1417261)) (node (lf 1531274456545771588) (lf 675621309442588680) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 3318163) (lf 972885284402790462) (lf 3318163) (lf 3318163)) (lf 9328836666)))) (node (node (node (node (lf 286731) (lf 1116998269764829248) (lf 286731) (lf 286731)) (node (lf 103915460010125) (lf 1026920777712959542) (lf 103915460010125) (lf 103915460010125)) (node (lf 65426780905495) (lf 101165404733448) (lf 65426780905495) (lf 65426780905495)) (lf 3293455)) (node (node (lf 6346382602072256233604) (lf 85769020735512) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 101717107859607) (lf 1035933474525855808) (lf 101717107859607) (lf 101717107859607)) (node (lf 6913040483) (lf 8781316788803793485836) (lf 6913040483) (lf 6913040483)) (lf 3350935)) (node (node (lf 47830836387863) (lf 1026906483658801180) (lf 47830836387863) (lf 47830836387863)) (node (lf 5033746499) (lf 1026943867054456918) (lf 5033746499) (lf 5033746499)) (node (lf 1941733) (lf 828753600967917590) (lf 1941733) (lf 1941733)) (lf 3252619)) (node (node (lf 11476983971) (lf 8486403088396713525292) (lf 11476983971) (lf 11476983971)) (node (lf 5436465223) (lf 1103490771497566246) (lf 5436465223) (lf 5436465223)) (node (lf 16577781943) (lf 936849888703545382) (lf 16577781943) (lf 16577781943)) (lf 1026906486007955484))) (node (node (node (lf 1597579) (lf 15033491552) (lf 1597579) (lf 1597579)) (node (lf 4228243495) (lf 1026930672914726970) (lf 4228243495) (lf 4228243495)) (node (lf 14967005387) (lf 101166478606344) (lf 14967005387) (lf 14967005387)) (lf 3195163)) (node (node (lf 1433735) (lf 116553870163992) (lf 1433735) (lf 1433735)) (node (lf 136352328261814) (lf 1026930672914841672) (lf 136352328261814) (lf 136352328261814)) (node (lf 1603336999258325028) (lf 5682272796012252938260) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3457353)) (node (node (lf 10537361555) (lf 123155772080156) (lf 10537361555) (lf 10537361555)) (node (lf 125908377182403) (lf 134701314785288) (lf 125908377182403) (lf 125908377182403)) (node (lf 16040960177) (lf 7305793441184017317910) (lf 16040960177) (lf 16040960177)) (lf 3539325)) (node (node (lf 125355869642884) (lf 1035922479141011500) (lf 125355869642884) (lf 125355869642884)) (node (lf 14966972615) (lf 134702926594110) (lf 14966972615) (lf 14966972615)) (node (lf 208915397443676) (lf 882806693846089776) (lf 208915397443676) (lf 208915397443676)) (lf 1144008871808172043))) (node (node (node (lf 11074117765) (lf 1117009264881107028) (lf 11074117765) (lf 11074117765)) (node (lf 4362477613) (lf 1117009263874179130) (lf 4362477613) (lf 4362477613)) (node (lf 15101305045) (lf 891817184522125320) (lf 15101305045) (lf 15101305045)) (lf 3457321)) (node (node (lf 14027202705) (lf 14227767320) (lf 14027202705) (lf 14027202705)) (node (lf 69823350956087) (lf 125358553464916) (lf 69823350956087) (lf 69823350956087)) (node (lf 13208400242012120989734) (lf 7674593213570546450452) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3359063)) (node (node (lf 12684861589) (lf 1026906484061798428) (lf 12684861589) (lf 12684861589)) (node (lf 98531217821735768226848774) (lf 1103489670241091596) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 679987) (lf 828753601907441700) (lf 679987) (lf 679987)) (lf 3892510731)) (node (node (lf 162730942447652) (lf 1116992771199549494) (lf 162730942447652) (lf 162730942447652)) (node (lf 1728595) (lf 1103512763877933126) (lf 1728595) (lf 1728595)) (node (lf 140203773386943) (lf 936856486981271620) (lf 140203773386943) (lf 140203773386943)) (lf 1144014369970962486))) (node (node (node (lf 4899151881) (lf 1035953267681312868) (lf 4899151881) (lf 4899151881)) (node (lf 12282388627) (lf 9150485886046581620800) (lf 12282388627) (lf 12282388627)) (node (lf 1585320401457348688) (lf 130856380121096) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3473717)) (node (node (lf 5704425491) (lf 1035951066443415576) (lf 5704425491) (lf 5704425491)) (node (lf 175926223028272) (lf 136354743648356) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892553) (lf 1071957876316946452) (lf 1892553) (lf 1892553)) (lf 3408231)) (node (node (lf 15101075601) (lf 94563771826220) (lf 15101075601) (lf 15101075601)) (node (lf 119310502125765) (lf 134702523695130) (lf 119310502125765) (lf 119310502125765)) (node (lf 2023543) (lf 999900283352629284) (lf 2023543) (lf 2023543)) (lf 774704900767711243)) (node (node (lf 26941055082509) (lf 123157516910646) (lf 26941055082509) (lf 26941055082509)) (node (lf 1531274456545656852) (lf 101165002031112) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 3547567) (lf 972891881875308612) (lf 3547567) (lf 3547567)) (lf 126452897726522)))) (node (node (node (node (lf 548899) (lf 13422878792) (lf 548899) (lf 548899)) (node (lf 8707655931444491223180) (lf 9372062982216054931510) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123709622493385) (lf 792723697592205320) (lf 123709622493385) (lf 123709622493385)) (lf 3227925)) (node (node (lf 774704907278172292) (lf 954857684640038936) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 135802505322663) (lf 116561655005256) (lf 135802505322663) (lf 135802505322663)) (node (lf 6913024067) (lf 6272586616372495335436) (lf 6913024067) (lf 6913024067)) (lf 3506497)) (node (node (lf 84023517546408279781031942) (lf 7379562406379015110684) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 14161584323) (lf 136347495776342) (lf 14161584323) (lf 14161584323)) (node (lf 69826438324327) (lf 8191102048734865047574) (lf 69826438324327) (lf 69826438324327)) (lf 3449251)) (node (node (lf 15235113123) (lf 11543429164) (lf 15235113123) (lf 15235113123)) (node (lf 6375989323) (lf 1103503965637296166) (lf 6375989323) (lf 6375989323)) (node (lf 25233924214) (lf 972881984257245222) (lf 25233924214) (lf 25233924214)) (lf 864785690750451723))) (node (node (node (lf 7158066364012550996100) (lf 15435874315) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879702695) (lf 14227767354) (lf 11879702695) (lf 11879702695)) (node (lf 122060556353738) (lf 101166881308680) (lf 122060556353738) (lf 122060556353738)) (lf 3375389)) (node (node (lf 1187857) (lf 900825483422728216) (lf 1187857) (lf 1187857)) (node (lf 34638576050203) (lf 8412724213885960978504) (lf 34638576050203) (lf 34638576050203)) (node (lf 125909316706469) (lf 972859992816402452) (lf 125909316706469) (lf 125909316706469)) (lf 3260747)) (node (node (lf 1279072873654468628) (lf 136349911810076) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 954873085387358340) (lf 134703328296968) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1941681) (lf 972891878788300822) (lf 1941681) (lf 1941681)) (lf 3441023)) (node (node (lf 6912598055) (lf 1026915280154820652) (lf 6912598055) (lf 6912598055)) (node (lf 53331750412361) (lf 16443441336) (lf 53331750412361) (lf 53331750412361)) (node (lf 1941725) (lf 1071957878195994672) (lf 1941725) (lf 1941725)) (lf 864791193073483830))) (node (node (node (lf 13221798021) (lf 125351037157387) (lf 13221798021) (lf 13221798021)) (node (lf 11879702701) (lf 136347495612474) (lf 11879702701) (lf 11879702701)) (node (lf 53332690001999) (lf 118760409694216) (lf 53332690001999) (lf 53332690001999)) (lf 3309867)) (node (node (lf 1812127763) (lf 868376) (lf 1812127763) (lf 1812127763)) (node (lf 96114251527134608856825886) (lf 139652204838996) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 16040911015) (lf 828755799856988180) (lf 16040911015) (lf 16040911015)) (lf 3342687)) (node (node (lf 103914386137229) (lf 819749694074175532) (lf 103914386137229) (lf 103914386137229)) (node (lf 8486430125394151096454) (lf 118757188919316) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2007251) (lf 828755800930730020) (lf 2007251) (lf 2007251)) (lf 196619)) (node (node (lf 58827831877675) (lf 8412580088802280210486) (lf 58827831877675) (lf 58827831877675)) (node (lf 14295916739) (lf 134706148081774) (lf 14295916739) (lf 14295916739)) (node (lf 140203706269886) (lf 118760544862278) (lf 140203706269886) (lf 140203706269886)) (lf 1105978))) (node (node (node (lf 221195) (lf 1117019160485757030) (lf 221195) (lf 221195)) (node (lf 169328146415636) (lf 123158187999296) (lf 169328146415636) (lf 169328146415636)) (node (lf 123710025212121) (lf 6051198665889813790732) (lf 123710025212121) (lf 123710025212121)) (lf 3408183)) (node (node (lf 5704491029) (lf 136347495776280) (lf 5704491029) (lf 5704491029)) (node (lf 106115691389105) (lf 16643981418) (lf 106115691389105) (lf 106115691389105)) (node (lf 16711983305) (lf 972885281584218132) (lf 16711983305) (lf 16711983305)) (lf 3391851)) (node (node (lf 123158188490896) (lf 1116987273641410604) (lf 123158188490896) (lf 123158188490896)) (node (lf 14564270279) (lf 134702523777060) (lf 14564270279) (lf 14564270279)) (node (lf 8121147447) (lf 8191246171619522560036) (lf 8121147447) (lf 8121147447)) (lf 85770967138332)) (node (node (lf 11068262641749675245580) (lf 954863182332723254) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 121510599237829) (lf 118757188075528) (lf 121510599237829) (lf 121510599237829)) (node (lf 3260681) (lf 972891882009526342) (lf 3260681) (lf 3260681)) (lf 136347495383051)))) (node (node (node (node (lf 1204357) (lf 1008916276754251848) (lf 1204357) (lf 1204357)) (node (lf 1433647) (lf 105558888153146) (lf 1433647) (lf 1433647)) (node (lf 1117015867454554312) (lf 999889283538255880) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3277079)) (node (node (lf 647199) (lf 864791188308672536) (lf 647199) (lf 647199)) (node (lf 9076653869361651925158) (lf 126457259802696) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15369789603) (lf 7453250294686092181516) (lf 15369789603) (lf 15369789603)) (lf 3195205)) (node (node (lf 13745439023113) (lf 8486367050803601473564) (lf 13745439023113) (lf 13745439023113)) (node (lf 15235342531) (lf 9371981942711529554020) (lf 15235342531) (lf 15235342531)) (node (lf 13503516619794991923246) (lf 972874286601994262) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3187075)) (node (node (lf 6778363941) (lf 11543593004) (lf 6778363941) (lf 6778363941)) (node (lf 7449862223) (lf 1103489672254357546) (lf 7449862223) (lf 7449862223)) (node (lf 16712130745) (lf 972886382303821862) (lf 16712130745) (lf 16712130745)) (lf 11543863340))) (node (node (node (lf 4630585349) (lf 16644104312) (lf 4630585349) (lf 4630585349)) (node (lf 12819226795) (lf 15435874362) (lf 12819226795) (lf 12819226795)) (node (lf 122059885199514) (lf 118759067353096) (lf 122059885199514) (lf 122059885199514)) (lf 3522845)) (node (node (lf 3288473609) (lf 1026926274868150296) (lf 3288473609) (lf 3288473609)) (node (lf 11585104749883086422042) (lf 9150611991234194735176) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 9003074083391570215076) (lf 6493992585651732906004) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3211601)) (node (node (lf 10537361557) (lf 954848890023739420) (lf 10537361557) (lf 10537361557)) (node (lf 1026937276696404100) (lf 14496522248) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 974947) (lf 6272640667264605274138) (lf 974947) (lf 974947)) (lf 9060401163)) (node (node (lf 1035923583015338118) (lf 1116987273641803820) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1513262256791076880) (lf 1103490773510832196) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 2089087) (lf 7674737344151785357360) (lf 2089087) (lf 2089087)) (lf 954863182198259723))) (node (node (node (lf 188423) (lf 1026943869403299936) (lf 188423) (lf 188423)) (node (lf 11879686289) (lf 1117019159478976570) (lf 11879686289) (lf 11879686289)) (node (lf 12913288357932668928030) (lf 936857579513495560) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3440941)) (node (node (lf 14161191059) (lf 1026937269984591896) (lf 14161191059) (lf 14161191059)) (node (lf 140200686117039) (lf 16643981398) (lf 140200686117039) (lf 140200686117039)) (node (lf 131407143526599) (lf 972874286467776532) (lf 131407143526599) (lf 131407143526599)) (lf 3514795)) (node (node (lf 4228112411) (lf 7822239236948668891180) (lf 4228112411) (lf 4228112411)) (node (lf 1646665) (lf 1103478675795738646) (lf 1646665) (lf 1646665)) (node (lf 2023603) (lf 7674638258362913259556) (lf 2023603) (lf 2023603)) (lf 9060401176)) (node (node (lf 783720904639398026) (lf 109963377180726) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1744981) (lf 792710503452475400) (lf 1744981) (lf 1744981)) (node (lf 3195139) (lf 118761215950928) (lf 3195139) (lf 3195139)) (lf 116553870163979))) (node (node (node (lf 1269899) (lf 136348770959466) (lf 1269899) (lf 1269899)) (node (lf 65424633159703) (lf 136352327729216) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101321433) (lf 828743704692031500) (lf 15101321433) (lf 15101321433)) (lf 3391803)) (node (node (lf 85771907383428) (lf 8412490002516081475612) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953559225) (lf 9150593983432754987092) (lf 12953559225) (lf 12953559225)) (node (lf 61030076604459) (lf 972891878654083092) (lf 61030076604459) (lf 61030076604459)) (lf 3244399)) (node (node (lf 2885984291) (lf 8412580083304722071596) (lf 2885984291) (lf 2885984291)) (node (lf 14564335817) (lf 1103490771363348516) (lf 14564335817) (lf 14564335817)) (node (lf 7986798679) (lf 828755801064947750) (lf 7986798679) (lf 7986798679)) (lf 10470088732)) (node (node (lf 103915728511147) (lf 1008906378532274230) (lf 103915728511147) (lf 103915728511147)) (node (lf 9003002018649834406084) (lf 792716001010696200) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3244301) (lf 900825487650652224))))) (node (node (node (node (node (lf 286725) (lf 1026926277217255488) (lf 286725) (lf 286725)) (node (lf 103915728511141) (lf 8412724203990356328502) (lf 103915728511141) (lf 103915728511141)) (node (lf 52232641470535) (lf 118757322309640) (lf 52232641470535) (lf 52232641470535)) (lf 3211535)) (node (node (lf 9887580933094851559428) (lf 85767678558232) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 101717107957927) (lf 1026926274868330560) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101272273) (lf 7674512144379207122956) (lf 15101272273) (lf 15101272273)) (lf 3211583)) (node (node (lf 116558702747780) (lf 900805692213379100) (lf 116558702747780) (lf 116558702747780)) (node (lf 4765294659) (lf 9371981933915436531796) (lf 4765294659) (lf 4765294659)) (node (lf 7315742821) (lf 828752501456273430) (lf 7315742821) (lf 7315742821)) (lf 3359091)) (node (node (lf 11476967587) (lf 7822320301741961707564) (lf 11476967587) (lf 11476967587)) (node (lf 113263322349706) (lf 134702523793446) (lf 113263322349706) (lf 113263322349706)) (node (lf 16712130743) (lf 882806693175001126) (lf 16712130743) (lf 16712130743)) (lf 954848892238331932))) (node (node (node (lf 1597575) (lf 14228217940) (lf 1597575) (lf 1597575)) (node (lf 3154468903) (lf 13422362682) (lf 3154468903) (lf 3154468903)) (node (lf 1117015867454554312) (lf 936839987327189000) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3490073)) (node (node (lf 1695889) (lf 105557411708952) (lf 1695889) (lf 1695889)) (node (lf 136902151184567) (lf 8486457146985404858440) (lf 136902151184567) (lf 136902151184567)) (node (lf 59930162274341) (lf 936849886958714892) (lf 59930162274341) (lf 59930162274341)) (lf 3260743)) (node (node (lf 10404098780955983101962) (lf 9150485866255372320796) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 55531042054213) (lf 82471626653704) (lf 55531042054213) (lf 55531042054213)) (node (lf 140203773452495) (lf 999900282413105174) (lf 140203773452495) (lf 140203773452495)) (lf 3441021)) (node (node (lf 1026915284114751620) (lf 9150539918246993887276) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893198023) (lf 1103496269726875696) (lf 13893198023) (lf 13893198023)) (node (lf 1007675) (lf 972874287944171562) (lf 1007675) (lf 1007675)) (lf 1026915282100977708))) (node (node (node (lf 4630683653) (lf 116557561380948) (lf 4630683653) (lf 4630683653)) (node (lf 8781505959783715651750) (lf 1026937269984591930) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1843421) (lf 14497021960) (lf 1843421) (lf 1843421)) (lf 3375401)) (node (node (lf 14026940557) (lf 1026930672914726936) (lf 14026940557) (lf 14026940557)) (node (lf 1564735) (lf 9372062992111659581512) (lf 1564735) (lf 1564735)) (node (lf 13208400242012121219142) (lf 6494001592850987663380) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3424597)) (node (node (lf 103914386186381) (lf 8412724189696705167388) (lf 103914386186381) (lf 103914386186381)) (node (lf 56630687948871) (lf 1103475376589717516) (lf 56630687948871) (lf 56630687948871)) (node (lf 1007667) (lf 7453250302382673575962) (lf 1007667) (lf 1007667)) (lf 94560952975371)) (node (node (lf 2617548809) (lf 954863182198292534) (lf 2617548809) (lf 2617548809)) (node (lf 14027399313) (lf 1103496271203270726) (lf 14027399313) (lf 14027399313)) (node (lf 140204310388959) (lf 936853188446388286) (lf 140204310388959) (lf 140204310388959)) (lf 1026920779659116598))) (node (node (node (lf 1630343) (lf 1117015861950873696) (lf 1630343) (lf 1630343)) (node (lf 483379) (lf 900825484362317888) (lf 483379) (lf 483379)) (node (lf 17114587343) (lf 999913472794427400) (lf 17114587343) (lf 17114587343)) (lf 3375413)) (node (node (lf 14161240211) (lf 125351037157400) (lf 14161240211) (lf 14161240211)) (node (lf 1144019871287656622) (lf 136354475212896) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 16711999717) (lf 936849887495585812) (lf 16711999717) (lf 16711999717)) (lf 3506533)) (node (node (lf 12953297041) (lf 864785690750566444) (lf 12953297041) (lf 12953297041)) (node (lf 1477220814650114056) (lf 1103496267982045206) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 2040053) (lf 909828290805055524) (lf 2040053) (lf 2040053)) (lf 136348502523928)) (node (node (lf 26941055131685) (lf 9371846809433940754486) (lf 26941055131685) (lf 26941055131685)) (node (lf 1531274456545771540) (lf 738671705165299720) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 3350935) (lf 972886383914434622) (lf 3350935) (lf 3350935)) (lf 123154362794042)))) (node (node (node (node (lf 548875) (lf 1116998270033264704) (lf 548875) (lf 548875)) (node (lf 130303739076749) (lf 9371972910223507357750) (lf 130303739076749) (lf 130303739076749)) (node (lf 12618104422856248672326) (lf 891797393312530440) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3326223)) (node (node (lf 702640716170477700) (lf 1116978477548142616) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 135802102669479) (lf 9371981922920320254016) (lf 135802102669479) (lf 135802102669479)) (node (lf 7181475939) (lf 6051207673089068548108) (lf 7181475939) (lf 7181475939)) (lf 3375425)) (node (node (lf 47832447000599) (lf 1035913683047759900) (lf 47832447000599) (lf 47832447000599)) (node (lf 6644359235) (lf 1144037459110920278) (lf 6644359235) (lf 6644359235)) (node (lf 1941677) (lf 7305658333195195957270) (lf 1941677) (lf 1941677)) (lf 3375481)) (node (node (lf 12013854883) (lf 900814490588217388) (lf 12013854883) (lf 12013854883)) (node (lf 6376005711) (lf 1103492970520854566) (lf 6376005711) (lf 6376005711)) (node (lf 1144050661371723958) (lf 118759605190694) (lf 1144050661371723958) (lf 1144050661371723958)) (lf 1035913685262712860))) (node (node (node (lf 1335443) (lf 15033171979) (lf 1335443) (lf 1335443)) (node (lf 7449468967) (lf 1035937872303685690) (lf 7449468967) (lf 7449468967)) (node (lf 14967005339) (lf 882798990016725000) (lf 14967005339) (lf 14967005339)) (lf 3277083)) (node (node (lf 1695879) (lf 126450682773528) (lf 1695879) (lf 1695879)) (node (lf 16644513974) (lf 1035937872303800392) (lf 16644513974) (lf 16644513974)) (node (lf 13134568224772871192612) (lf 6124994653782087483412) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3490121)) (node (node (lf 85772310036618) (lf 125354795368476) (lf 85772310036618) (lf 85772310036618)) (node (lf 125908377215173) (lf 134701985955848) (lf 125908377215173) (lf 125908377215173)) (node (lf 1958097) (lf 7674728322658879438870) (lf 1958097) (lf 1958097)) (lf 3359103)) (node (node (lf 3691307043) (lf 1116987273641639980) (lf 3691307043) (lf 3691307043)) (node (lf 16040714439) (lf 134703329247300) (lf 16040714439) (lf 16040714439)) (node (lf 2007277) (lf 891813893100847152) (lf 2007277) (lf 2007277)) (lf 100064618299446))) (node (node (node (lf 13221601413) (lf 1144030862645379156) (lf 13221601413) (lf 13221601413)) (node (lf 3288702993) (lf 1144030862041055290) (lf 3288702993) (lf 3288702993)) (node (lf 15101304989) (lf 118760006991880) (lf 15101304989) (lf 15101304989)) (lf 3162411)) (node (node (lf 1204243) (lf 15033171992) (lf 1204243) (lf 1204243)) (node (lf 34638576148527) (lf 126458065109076) (lf 34638576148527) (lf 34638576148527)) (node (lf 15504007367) (lf 972868788909555732) (lf 15504007367) (lf 15504007367)) (lf 3408215)) (node (node (lf 14832345237) (lf 9371972895929856196636) (lf 14832345237) (lf 14832345237)) (node (lf 98531217821735768159698950) (lf 1103496267310956556) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13651140118577370775602) (lf 7305658340891777351716) (lf 13651140118577370775602) (lf 13651140118577370775602)) (lf 105557411430411)) (node (node (lf 162730271342600) (lf 1144014369366425654) (lf 162730271342600) (lf 162730271342600)) (node (lf 5839167571) (lf 134704671621200) (lf 5839167571) (lf 5839167571)) (node (lf 140204243271902) (lf 118760410644548) (lf 140204243271902) (lf 140204243271902)) (lf 105562176487482))) (node (node (node (lf 79791760533807327459983364) (lf 1117018060974129252) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 100067571941522) (lf 9371846814931498893376) (lf 100067571941522) (lf 100067571941522)) (node (lf 193520556818524) (lf 1071978764487606280) (lf 193520556818524) (lf 193520556818524)) (lf 3506485)) (node (node (lf 1946361877) (lf 1035953265466703896) (lf 1946361877) (lf 1946361877)) (node (lf 21475369022) (lf 139653278580836) (lf 21475369022) (lf 21475369022)) (node (lf 16711999689) (lf 972881983049285652) (lf 16711999689) (lf 16711999689)) (lf 3424615)) (node (node (lf 12886179984) (lf 1026915279751823404) (lf 12886179984) (lf 12886179984)) (node (lf 13490512069) (lf 1103473179177041956) (lf 13490512069) (lf 13490512069)) (node (lf 8523817079) (lf 1071957877390688292) (lf 8523817079) (lf 8523817079)) (lf 819740903148535836)) (node (node (lf 59926672416805) (lf 125356540198966) (lf 59926672416805) (lf 59926672416805)) (node (lf 119311307530437) (lf 882786895388639240) (lf 119311307530437) (lf 119311307530437)) (node (lf 3178761) (lf 8191291225207982391364) (lf 3178761) (lf 3178761)) (lf 9060565050)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13422911560) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8707709976289488486540) (lf 900825483422728250) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 136904298930389) (lf 101166075904008) (lf 136904298930389) (lf 136904298930389)) (lf 3162391)) (node (node (lf 253969) (lf 1026915279751708696) (lf 253969) (lf 253969)) (node (lf 135802505322647) (lf 13422477384) (lf 135802505322647) (lf 135802505322647)) (node (lf 6913024035) (lf 972867688861040652) (lf 6913024035) (lf 6913024035)) (lf 3522881)) (node (node (lf 10134634630) (lf 105563585773596) (lf 10134634630) (lf 10134634630)) (node (lf 15235326147) (lf 1144050653250650198) (lf 15235326147) (lf 15235326147)) (node (lf 61030076833871) (lf 6494019608349008805910) (lf 61030076833871) (lf 61030076833871)) (lf 3473785)) (node (node (lf 1351717) (lf 123156845821996) (lf 1351717) (lf 1351717)) (node (lf 7449731147) (lf 1103512761730449446) (lf 7449731147) (lf 7449731147)) (node (lf 25233924214) (lf 7305793449980110340134) (lf 25233924214) (lf 25233924214)) (lf 900814492534374444))) (node (node (node (lf 872488965) (lf 1106026) (lf 872488965) (lf 872488965)) (node (lf 12819243183) (lf 704570) (lf 12819243183) (lf 12819243183)) (node (lf 122060556353690) (lf 882802288551657480) (lf 122060556353690) (lf 122060556353690)) (lf 3391773)) (node (node (lf 1140957193) (lf 12885426200) (lf 1140957193) (lf 1140957193)) (node (lf 11585104751532957909034) (lf 8486511190180933402696) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15906676933) (lf 828747003763834900) (lf 15906676933) (lf 15906676933)) (lf 3293515)) (node (node (lf 1279072873654468620) (lf 139648446742556) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1026930679425286276) (lf 134703462531080) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1712305) (lf 999917874599149590) (lf 1712305) (lf 1712305)) (lf 3506559)) (node (node (lf 6912663591) (lf 9150611975841031946284) (lf 6912663591) (lf 6912663591)) (node (lf 53331750363153) (lf 134705074077790) (lf 53331750363153) (lf 53331750363153)) (node (lf 1941693) (lf 972881984928333872) (lf 1941693) (lf 1941693)) (lf 900819990092513334))) (node (node (node (lf 882795696851353733) (lf 126452897726550) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 12953460911) (lf 139646433148986) (lf 12953460911) (lf 12953460911)) (node (lf 69825498701911) (lf 999906875724562440) (lf 69825498701911) (lf 69825498701911)) (lf 3326251)) (node (node (lf 10134659219) (lf 16643981336) (lf 10134659219) (lf 10134659219)) (node (lf 96114251522628260181950494) (lf 15301640278) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 16577781959) (lf 972870987932844052) (lf 16577781959) (lf 16577781959)) (lf 3408225)) (node (node (lf 121506572181645) (lf 7084369473998944649260) (lf 121506572181645) (lf 121506572181645)) (node (lf 1035937878814244998) (lf 1103472078725873686) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2007219) (lf 972870989006585892) (lf 2007219) (lf 2007219)) (lf 116557292929048)) (node (node (lf 90067113590792198824411146) (lf 8486367065097252634678) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14295916691) (lf 666609712007053320) (lf 14295916691) (lf 14295916691)) (node (lf 1148553160883421374) (lf 999907981276201030) (lf 1148553160883421374) (lf 1148553160883421374)) (lf 475147))) (node (node (node (lf 352267) (lf 1144040758250029158) (lf 352267) (lf 352267)) (node (lf 20669825044) (lf 125357211287616) (lf 20669825044) (lf 20669825044)) (node (lf 123710025212113) (lf 6124985642184786214924) (lf 123710025212113) (lf 123710025212113)) (lf 3424567)) (node (node (lf 5704425477) (lf 1144050653250650136) (lf 5704425477) (lf 5704425477)) (node (lf 12953575609) (lf 17046683754) (lf 12953575609) (lf 12953575609)) (node (lf 2040009) (lf 7674737328758622568468) (lf 2040009) (lf 2040009)) (lf 3457387)) (node (node (lf 15033958544) (lf 7379562415175108132908) (lf 15033958544) (lf 15033958544)) (node (lf 119311039013061) (lf 101166076616740) (lf 119311039013061) (lf 119311039013061)) (node (lf 8523800679) (lf 972888581192892452) (lf 8523800679) (lf 8523800679)) (lf 85765799510027)) (node (node (lf 11068532859376786292772) (lf 8412670160794827784246) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 121510599237781) (lf 999880487445102600) (lf 121510599237781) (lf 121510599237781)) (node (lf 3326217) (lf 8191291226307494019142) (lf 3326217) (lf 3326217)) (lf 136348770959418)))) (node (node (node (node (lf 1335429) (lf 1026930675263766600) (lf 1335429) (lf 1335429)) (node (lf 3288719403) (lf 1026926274868150330) (lf 3288719403) (lf 3288719403)) (node (lf 123159866671304) (lf 792724797103849480) (lf 123159866671304) (lf 123159866671304)) (lf 3293463)) (node (node (lf 81605370723245044590002182) (lf 12214255640) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 9076653869361651925142) (lf 13422641224) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15504007331) (lf 972870987395973132) (lf 15504007331) (lf 15504007331)) (lf 3227973)) (node (node (lf 153933305790484) (lf 864776897476165660) (lf 153933305790484) (lf 153933305790484)) (node (lf 14161633475) (lf 1117018059967381604) (lf 14161633475) (lf 14161633475)) (node (lf 13503584176538181550126) (lf 8191147084731138834454) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3219847)) (node (node (lf 827429) (lf 136350985551916) (lf 827429) (lf 827429)) (node (lf 14027448523) (lf 134704671309866) (lf 14027448523) (lf 14027448523)) (node (lf 16711884985) (lf 8191246172719034187814) (lf 16711884985) (lf 16711884985)) (lf 954857688062918700))) (node (node (node (lf 1409392645) (lf 16643981323) (lf 1409392645) (lf 1409392645)) (node (lf 16040452267) (lf 868410) (lf 16040452267) (lf 16040452267)) (node (lf 1810525) (lf 104465953177608) (lf 1810525) (lf 1810525)) (lf 3211559)) (node (node (lf 5435957257) (lf 1035933474257109016) (lf 5435957257) (lf 5435957257)) (node (lf 12953559213) (lf 1035937872572366920) (lf 12953559213) (lf 12953559213)) (node (lf 1892455) (lf 828752501322055700) (lf 1892455) (lf 1892455)) (lf 3244369)) (node (node (lf 10537361549) (lf 9150539909450900865052) (lf 10537361549) (lf 10537361549)) (node (lf 1630279) (lf 134705073340424) (lf 1630279) (lf 1630279)) (node (lf 974931) (lf 828753601236353050) (lf 974931) (lf 974931)) (lf 136348502523915)) (node (node (lf 1035927981061849222) (lf 9372062976718496792620) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12396644407632502259728) (lf 1103492972534120516) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 69826438225983) (lf 972886382974910512) (lf 69826438225983) (lf 69826438225983)) (lf 954863185889493046))) (node (node (node (lf 319495) (lf 1026943867054456843) (lf 319495) (lf 319495)) (node (lf 12953460881) (lf 1144040757645852730) (lf 12953460881) (lf 12953460881)) (node (lf 12913288357382309134366) (lf 118760543928328) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3457325)) (node (node (lf 10403111059) (lf 1035944469373550616) (lf 10403111059) (lf 10403111059)) (node (lf 140200551833775) (lf 17046683734) (lf 140200551833775) (lf 140200551833775)) (node (lf 135805726941383) (lf 855785094202769428) (lf 135805726941383) (lf 135805726941383)) (lf 3375461)) (node (node (lf 6375596059) (lf 819749695953223724) (lf 6375596059) (lf 6375596059)) (node (lf 44535120453701) (lf 134702523662358) (lf 44535120453701) (lf 44535120453701)) (node (lf 1859795) (lf 972874287541518372) (lf 1859795) (lf 1859795)) (lf 123151744958475)) (node (node (lf 95669055742090) (lf 900819986804178998) (lf 95669055742090) (lf 95669055742090)) (node (lf 51132995624981) (lf 891789696731021320) (lf 51132995624981) (lf 51132995624981)) (node (lf 3227907) (lf 999913478834339920) (lf 3227907) (lf 3227907)) (lf 116557561364538))) (node (node (node (lf 1400971) (lf 1144050653854679160) (lf 1400971) (lf 1400971)) (node (lf 11437512784544503578662) (lf 139650862661696) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101321425) (lf 7010429357724455305228) (lf 15101321425) (lf 15101321425)) (lf 3440955)) (node (node (lf 954848892909928580) (lf 9150359765465805717532) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953559217) (lf 8486529211176512684116) (lf 12953559217) (lf 12953559217)) (node (lf 109412288176133265261609002) (lf 8191291198819703324692) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3285391)) (node (node (lf 2886000675) (lf 8486367059599694495788) (lf 2886000675) (lf 2886000675)) (node (lf 972891882211819716) (lf 1103496268921569316) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 7986798647) (lf 828759099599880230) (lf 7986798647) (lf 7986798647)) (lf 10469212171)) (node (node (lf 97318390292621) (lf 1026920777310191670) (lf 97318390292621) (lf 97318390292621)) (node (lf 9003002018649834406036) (lf 101165136265224) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3260685) (lf 12885426187))))) (node (node (node (node (node (lf 548869) (lf 1035933476472012864) (lf 548869) (lf 548869)) (node (lf 97318390243469) (lf 8486511180285328752694) (lf 97318390243469) (lf 97318390243469)) (node (lf 47834326425623) (lf 999881586956746760) (lf 47834326425623) (lf 47834326425623)) (lf 3244303)) (node (node (lf 9887652990688889487364) (lf 1026906483658555416) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 105015777091751) (lf 1026926275271098432) (lf 105015777091751) (lf 105015777091751)) (node (lf 1013431976714764496) (lf 972858892767887372) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3277119)) (node (node (lf 1237015) (lf 10469457948) (lf 1237015) (lf 1237015)) (node (lf 5033730115) (lf 1117009263874359380) (lf 5033730115) (lf 5033730115)) (node (lf 7315742765) (lf 7674584207470803320854) (lf 7315742765) (lf 7315742765)) (lf 3391859)) (node (node (lf 12013838499) (lf 900814489246040108) (lf 12013838499) (lf 12013838499)) (node (lf 1695823) (lf 1103486373450989606) (lf 1695823) (lf 1695823)) (node (lf 17114783975) (lf 891813892429758502) (lf 17114783975) (lf 17114783975)) (lf 85770967367708))) (node (node (node (lf 1204363) (lf 1106006) (lf 1204363) (lf 1204363)) (node (lf 4228243499) (lf 954873077803057210) (lf 4228243499) (lf 4228243499)) (node (lf 14967087315) (lf 118758396182536) (lf 14967087315) (lf 14967087315)) (lf 3522841)) (node (node (lf 1433739) (lf 109955995090968) (lf 1433739) (lf 1433739)) (node (lf 12886417590) (lf 9150539933640156676168) (lf 12886417590) (lf 12886417590)) (node (lf 1603340847750594628) (lf 1071957875780075532) (lf 1603340847750594628) (lf 1603340847750594628)) (lf 3293511)) (node (node (lf 10404224882845128286218) (lf 116558702215196) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 11953868501719538221060) (lf 134700509380616) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1144045712428351662) (lf 1071957876451164182) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3473789)) (node (node (lf 125355399856260) (lf 1008900880974135340) (lf 125355399856260) (lf 125355399856260)) (node (lf 14966972619) (lf 134704671359024) (lf 14966972619) (lf 14966972619)) (node (lf 1007725) (lf 1071957877793341482) (lf 1007725) (lf 1007725)) (lf 1035922481355735084))) (node (node (node (lf 4630814725) (lf 1026937272333533268) (lf 4630814725) (lf 4630814725)) (node (lf 1450033) (lf 1035944469373550650) (lf 1450033) (lf 1450033)) (node (lf 1810645) (lf 122058139484168) (lf 1810645) (lf 1810645)) (lf 3408169)) (node (node (lf 1450129) (lf 109958276907032) (lf 1450129) (lf 1450129)) (node (lf 35738356244535) (lf 14227783764) (lf 35738356244535) (lf 35738356244535)) (node (lf 13208400242012121219110) (lf 828753600833699860) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3490133)) (node (node (lf 121506572230797) (lf 9150593952646429409308) (lf 121506572230797) (lf 121506572230797)) (node (lf 98530627489893313900199942) (lf 1103478675124649996) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811091) (lf 8781415875692177211418) (lf 811091) (lf 811091)) (lf 100064618266648)) (node (node (lf 3288653833) (lf 1026920777309962294) (lf 3288653833) (lf 3288653833)) (node (lf 15101206673) (lf 134704671539270) (lf 15101206673) (lf 15101206673)) (node (lf 140204310388927) (lf 118760007991358) (lf 140204310388927) (lf 140204310388927)) (lf 1035927978913873974))) (node (node (node (lf 1677795333) (lf 1144037459715145824) (lf 1677795333) (lf 1677795333)) (node (lf 3959873587) (lf 8412616123096857378880) (lf 3959873587) (lf 3959873587)) (node (lf 139653010940110) (lf 1071971067906097160) (lf 139653010940110) (lf 139653010940110)) (lf 3391797)) (node (node (lf 7748434236364146507923) (lf 7114244120) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 139650796011694) (lf 126459138850916) (lf 139650796011694) (lf 139650796011694)) (node (lf 15504023753) (lf 118759605043220) (lf 15504023753) (lf 15504023753)) (lf 3539301)) (node (node (lf 15100780689) (lf 900814488306401324) (lf 15100780689) (lf 15100780689)) (node (lf 1477224663142154248) (lf 134704671146006) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 2007269) (lf 936849888569327652) (lf 2007269) (lf 2007269)) (lf 139647037456408)) (node (node (lf 26941055131661) (lf 116560447045686) (lf 26941055131661) (lf 26941055131661)) (node (lf 1531270608053633044) (lf 747678904554258440) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3449251) (lf 972886384317087812) (lf 3449251) (lf 3449251)) (lf 125353386082362)))) (node (node (node (node (lf 286739) (lf 1144019867529101376) (lf 286739) (lf 286739)) (node (lf 6936768500368374268044) (lf 9371981917422762115126) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12618104422856248672278) (lf 118757590777864) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3178773)) (node (node (lf 774698310208405636) (lf 864785690750451736) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 100617327796375) (lf 1116998268758081600) (lf 100617327796375) (lf 100617327796375)) (node (lf 6778806339) (lf 6272568601973985820684) (lf 6778806339) (lf 6778806339)) (lf 3408193)) (node (node (lf 84022336846697872777953286) (lf 85769020981276) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 13356277955) (lf 1035953265466703958) (lf 13356277955) (lf 13356277955)) (node (lf 15906676909) (lf 7674593214670058078230) (lf 15906676909) (lf 15906676909)) (lf 3408249)) (node (node (lf 15235080355) (lf 9150485875051465343020) (lf 15235080355) (lf 15235080355)) (node (lf 7449747535) (lf 1103496269055787046) (lf 7449747535) (lf 7449747535)) (node (lf 2039929) (lf 999900283486847014) (lf 2039929) (lf 2039929)) (lf 1144000075715018763))) (node (node (node (lf 1597587) (lf 15301640203) (lf 1597587) (lf 1597587)) (node (lf 7449600047) (lf 1117002666804314170) (lf 7449600047) (lf 7449600047)) (node (lf 14966939803) (lf 891806189405683720) (lf 14966939803) (lf 14966939803)) (lf 3293467)) (node (node (lf 1695919) (lf 7114014744) (lf 1695919) (lf 1695919)) (node (lf 136352328261814) (lf 109958277021768) (lf 136352328261814) (lf 136352328261814)) (node (lf 1603340847750348836) (lf 6272568606372032331796) (lf 1603340847750348836) (lf 1603340847750348836)) (lf 3162443)) (node (node (lf 1286173) (lf 126454307012636) (lf 1286173) (lf 1286173)) (node (lf 125908377182341) (lf 16443179016) (lf 125908377182341) (lf 125908377182341)) (node (lf 1958065) (lf 7674737329858134196246) (lf 1958065) (lf 1958065)) (lf 3383707)) (node (node (lf 6912532515) (lf 8412724198492798189612) (lf 6912532515) (lf 6912532515)) (node (lf 16040845519) (lf 134703463465030) (lf 16040845519) (lf 16040845519)) (node (lf 2007261) (lf 936849889374634032) (lf 2007261) (lf 2007261)) (lf 100059450884107))) (node (node (node (lf 11074183301) (lf 1144030862041055243) (lf 11074183301) (lf 11074183301)) (node (lf 11215908654132681342992) (lf 125351037157434) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14832803997) (lf 909834881834975240) (lf 14832803997) (lf 14832803997)) (lf 3195179)) (node (node (lf 1543675923) (lf 15301640216) (lf 1543675923) (lf 1543675923)) (node (lf 69823216705591) (lf 14227947604) (lf 69823216705591) (lf 69823216705591)) (node (lf 15504007335) (lf 8191102047635353419796) (lf 15504007335) (lf 15504007335)) (lf 3277151)) (node (node (lf 12684861581) (lf 1116978477548781596) (lf 12684861581) (lf 12684861581)) (node (lf 127007486189767) (lf 1103472078591655956) (lf 127007486189767) (lf 127007486189767)) (node (lf 2023669) (lf 972868789983297572) (lf 2023669) (lf 2023669)) (lf 109960223064088)) (node (node (lf 162730942431240) (lf 7379562420672666271798) (lf 162730942431240) (lf 162730942431240)) (node (lf 5839151123) (lf 118761215451216) (lf 5839151123) (lf 5839151123)) (node (lf 140204243271870) (lf 909835988728627270) (lf 140204243271870) (lf 140204243271870)) (lf 105557411708939))) (node (node (node (lf 1138699) (lf 1117018059967332363) (lf 1138699) (lf 1138699)) (node (lf 20669939748) (lf 116561118134336) (lf 20669939748) (lf 20669939748)) (node (lf 193520556818512) (lf 5534689831825006821388) (lf 193520556818512) (lf 193520556818512)) (lf 3522869)) (node (node (lf 46731190542357) (lf 1144039658134208536) (lf 46731190542357) (lf 46731190542357)) (node (lf 21475369008) (lf 136354877866086) (lf 21475369008) (lf 21475369008)) (node (lf 2040037) (lf 7305793440084505690132) (lf 2040037) (lf 2040037)) (lf 3457383)) (node (node (lf 15033663632) (lf 1035922479140782124) (lf 15033663632) (lf 15033663632)) (node (lf 119311039013063) (lf 1103475378200330276) (lf 119311039013063) (lf 119311039013063)) (node (lf 8121147495) (lf 972881984123027492) (lf 8121147495) (lf 8121147495)) (lf 819740897712504843)) (node (node (lf 59926672416781) (lf 12214681654) (lf 59926672416781) (lf 59926672416781)) (node (lf 119311307530389) (lf 891794094777597960) (lf 119311307530389) (lf 119311307530389)) (node (lf 3211529) (lf 999917877686157380) (lf 3211529) (lf 3211529)) (lf 7114014731)))) (node (node (node (node (lf 1106053) (lf 954873081225707592) (lf 1106053) (lf 1106053)) (node (lf 8707709974640019669132) (lf 12885426234) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 136903762026697) (lf 882795691481792520) (lf 136903762026697) (lf 136903762026697)) (lf 3211543)) (node (node (lf 647185) (lf 1035922479140667416) (lf 647185) (lf 647185)) (node (lf 135801968320663) (lf 123158724870216) (lf 135801968320663) (lf 135801968320663)) (node (lf 15504023779) (lf 828753600296828940) (lf 15504023779) (lf 15504023779)) (lf 3547567)) (node (node (lf 100065692762246) (lf 864776896133988380) (lf 100065692762246) (lf 100065692762246)) (node (lf 13624729795) (lf 8486529217773582450784) (lf 13624729795) (lf 13624729795)) (node (lf 61030076833839) (lf 972870988067061782) (lf 61030076833839) (lf 61030076833839)) (lf 3506553)) (node (node (lf 303139) (lf 125355869110316) (lf 303139) (lf 303139)) (node (lf 6375989319) (lf 1103478677137915946) (lf 6375989319) (lf 6375989319)) (node (lf 3080313) (lf 972885282792177702) (lf 3080313) (lf 3080313)) (lf 11543830572))) (node (node (node (lf 1409359877) (lf 868363) (lf 1409359877) (lf 1409359877)) (node (lf 16040468655) (lf 15033172026) (lf 16040468655) (lf 16040468655)) (node (lf 122060556288154) (lf 891809487940616200) (lf 122060556288154) (lf 122060556288154)) (lf 3440925)) (node (node (lf 3288473613) (lf 105558888153112) (lf 3288473613) (lf 3288473613)) (node (lf 11585104751532957909018) (lf 9150593976835685220424) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15906676901) (lf 6125057704176870785044) (lf 15906676901) (lf 15906676901)) (lf 3342667)) (node (node (lf 10478164980977407000588) (lf 8412670146501176623132) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8412670170696942895236) (lf 134704133701640) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 130857723101360) (lf 8781650060673777647638) (lf 130857723101360) (lf 130857723101360)) (lf 3539327)) (node (node (lf 88859811120685952352403462) (lf 9371972904725949218860) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12396644407632502259728) (lf 134706147819630) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1810621) (lf 7305793455477668479024) (lf 1810621) (lf 1810621)) (lf 12214919222))) (node (node (node (lf 1105927) (lf 136348502523990) (lf 1105927) (lf 1105927)) (node (lf 106114751766673) (lf 125351439925306) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332690001951) (lf 1071964470836232200) (lf 53332690001951) (lf 53332690001951)) (lf 3375405)) (node (node (lf 10403094675) (lf 17046683672) (lf 10403094675) (lf 10403094675)) (node (lf 106115691372719) (lf 15435874390) (lf 106115691372719) (lf 106115691372719)) (node (lf 16577781927) (lf 828759098391920660) (lf 16577781927) (lf 16577781927)) (lf 3440993)) (node (node (lf 8117414155484147122316) (lf 7379517379178834346028) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1035941177416278150) (lf 1103473178237517846) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2023651) (lf 828759099465662500) (lf 2023651) (lf 2023651)) (lf 116553869885451)) (node (node (lf 90068884478223274941366282) (lf 9150449851752004452406) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728707) (lf 738667307118723080) (lf 1728707) (lf 1728707)) (node (lf 3162371) (lf 1071965575314260038) (lf 3162371) (lf 3162371)) (lf 1138746))) (node (node (node (lf 614411) (lf 136348502524010) (lf 614411) (lf 614411)) (node (lf 1499191) (lf 126456722931776) (lf 1499191) (lf 1499191)) (node (lf 15101321437) (lf 6272559594774731063308) (lf 15101321437) (lf 15101321437)) (lf 3522871)) (node (node (lf 83418980732527781374738436) (lf 94568469331996) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953575601) (lf 139654620758136) (lf 12953575601) (lf 12953575601)) (node (lf 136354878750920) (lf 972886381095862292) (lf 136354878750920) (lf 136354878750920)) (lf 3539307)) (node (node (lf 1335331) (lf 105564659515436) (lf 1335331) (lf 1335331)) (node (lf 14027399365) (lf 1103486373316771876) (lf 14027399365) (lf 14027399365)) (node (lf 8523800663) (lf 972891879727824932) (lf 8523800663) (lf 8523800663)) (lf 864776894657298443)) (node (node (lf 11068532857727317475340) (lf 9150539923744552026166) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 119311307415701) (lf 738672804676943880) (lf 119311307415701) (lf 119311307415701)) (node (lf 3178765) (lf 999917877820375110) (lf 3178765) (lf 3178765)) (lf 139647037456442)))) (node (node (node (node (lf 1597573) (lf 1035937874518523976) (lf 1597573) (lf 1597573)) (node (lf 3288719399) (lf 1035933474257109050) (lf 3288719399) (lf 3288719399)) (node (lf 136354476007636) (lf 101166210138120) (lf 136354476007636) (lf 136354476007636)) (lf 3326231)) (node (node (lf 1187979) (lf 100061329932312) (lf 1187979) (lf 1187979)) (node (lf 9076626847213796245654) (lf 136352864600136) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1035953273856082082) (lf 828759097855049740) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3342661)) (node (node (lf 153933305774088) (lf 109961632350236) (lf 153933305774088) (lf 153933305774088)) (node (lf 15235375299) (lf 1144039658134257764) (lf 15235375299) (lf 15235375299)) (node (lf 17114718439) (lf 891813891356016662) (lf 17114718439) (lf 17114718439)) (lf 3375485)) (node (node (lf 6778363941) (lf 139649520484396) (lf 6778363941) (lf 6778363941)) (node (lf 14027448519) (lf 134702523875376) (lf 14027448519) (lf 14027448519)) (node (lf 1121531563521802424) (lf 972891879862042662) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 954857684640038923))) (node (node (node (lf 2483134469) (lf 17046757502) (lf 2483134469) (lf 2483134469)) (node (lf 12819226791) (lf 16643981370) (lf 12819226791) (lf 12819226791)) (node (lf 6510321749) (lf 107764488110088) (lf 6510321749) (lf 6510321749)) (lf 3227943)) (node (node (lf 5436219409) (lf 105560230330392) (lf 5436219409) (lf 5436219409)) (node (lf 12953559197) (lf 9150620998433449492552) (lf 12953559197) (lf 12953559197)) (node (lf 61029808365639) (lf 7305649324896429572116) (lf 61029808365639) (lf 61029808365639)) (lf 3342673)) (node (node (lf 12684861595) (lf 1026906483659030556) (lf 12684861595) (lf 12684861595)) (node (lf 56629748359235) (lf 1103463281961631756) (lf 56629748359235) (lf 56629748359235)) (node (lf 974899) (lf 6494019610548032061466) (lf 974899) (lf 974899)) (lf 85770966892568)) (node (node (lf 1035927981531652230) (lf 864791188308705334) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14027448521) (lf 1103496271069052996) (lf 14027448521) (lf 14027448521)) (node (lf 14093884496544902529118) (lf 972891880533131312) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 100064618528822))) (node (node (node (lf 581639) (lf 1035951068658057312) (lf 581639) (lf 581639)) (node (lf 864788446912544912) (lf 136347495776314) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101321423) (lf 999907975236206600) (lf 15101321423) (lf 15101321423)) (lf 3522861)) (node (node (lf 12013723795) (lf 116555346771992) (lf 12013723795) (lf 12013723795)) (node (lf 105565935550638) (lf 125359358771296) (lf 105565935550638) (lf 105565935550638)) (node (lf 131407143297191) (lf 882806691967041556) (lf 131407143297191) (lf 131407143297191)) (lf 3391845)) (node (node (lf 4228112407) (lf 8412535047308448284716) (lf 4228112407) (lf 4228112407)) (node (lf 40136939708425) (lf 1103486372377247766) (lf 40136939708425) (lf 40136939708425)) (node (lf 1859763) (lf 855785095276511268) (lf 1859763) (lf 1859763)) (lf 125353386082328)) (node (node (lf 94569476931722) (lf 8412616117599299239990) (lf 94569476931722) (lf 94569476931722)) (node (lf 46734814781461) (lf 936825693675814920) (lf 46734814781461) (lf 46734814781461)) (node (lf 3260675) (lf 122060287705182) (lf 3260675) (lf 3260675)) (lf 9060401210))) (node (node (node (lf 1663115) (lf 774704900767711256) (lf 1663115) (lf 1663115)) (node (lf 11437512784544503578646) (lf 8412670166292385923136) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123709890961617) (lf 7231790286609372577804) (lf 123709890961617) (lf 123709890961617)) (lf 3473723)) (node (node (lf 116558702747794) (lf 100066027552796) (lf 116558702747794) (lf 116558702747794)) (node (lf 12953526449) (lf 1026937270387376212) (lf 12953526449) (lf 12953526449)) (node (lf 109412288167125515646877738) (lf 999917874464931860) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3309935)) (node (node (lf 3422871587) (lf 864785693569187884) (lf 3422871587) (lf 3422871587)) (node (lf 1486230763019452426) (lf 134704671260708) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 7986667575) (lf 7305703377987562766374) (lf 7986667575) (lf 7986667575)) (lf 10470121500)) (node (node (lf 130304007577771) (lf 1035927976699150390) (lf 130304007577771) (lf 130304007577771)) (node (lf 9002984002601856041108) (lf 882787994900283400) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3293453) (lf 954868683179196480))))) (node (node (node (node (node (lf 155659) (lf 105562176831552) (lf 155659) (lf 155659)) (node (lf 130304007577741) (lf 8486529194683838267446) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232641372183) (lf 765696601867108360) (lf 52232641372183) (lf 52232641372183)) (lf 3260687)) (node (node (lf 95118293082253) (lf 1035913683047514136) (lf 95118293082253) (lf 95118293082253)) (node (lf 105015777091735) (lf 9371972915721065496640) (lf 105015777091735) (lf 105015777091735)) (node (lf 1859683) (lf 8191020978444014092300) (lf 1859683) (lf 1859683)) (lf 3309887)) (node (node (lf 47830433718291) (lf 85767678803996) (lf 47830433718291) (lf 47830433718291)) (node (lf 6644342851) (lf 9372062998708729348180) (lf 6644342851) (lf 6644342851)) (node (lf 7315693613) (lf 972867689532129302) (lf 7315693613) (lf 7315693613)) (lf 3539315)) (node (node (lf 15235063971) (lf 8412616112101741101100) (lf 15235063971) (lf 15235063971)) (node (lf 5436465227) (lf 1103489671985922086) (lf 5436465227) (lf 5436465227)) (node (lf 17114783927) (lf 909828290939273254) (lf 17114783927) (lf 17114783927)) (lf 1008892084880637963))) (node (node (node (lf 1335435) (lf 704523) (lf 1335435) (lf 1335435)) (node (lf 7449468971) (lf 109956934729786) (lf 7449468971) (lf 7449468971)) (node (lf 14967087259) (lf 792726996127137800) (lf 14967087259) (lf 14967087259)) (lf 3162395)) (node (node (lf 1695883) (lf 475160) (lf 1695883) (lf 1695883)) (node (lf 136352328261814) (lf 1008916274136924232) (lf 136352328261814) (lf 136352328261814)) (node (lf 1603340847750594596) (lf 972886380558991372) (lf 1603340847750594596) (lf 1603340847750594596)) (lf 3342663)) (node (node (lf 10404224882845061103626) (lf 10469687324) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 11953940559313576148996) (lf 134701180551176) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1958125) (lf 972881983183503382) (lf 1958125) (lf 1958125)) (lf 3506557)) (node (node (lf 1026915284114751620) (lf 1026915279752052780) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16040714443) (lf 1103503966308384816) (lf 16040714443) (lf 16040714443)) (node (lf 893021) (lf 855785096081817648) (lf 893021) (lf 893021)) (lf 1116987274916986924))) (node (node (node (lf 10000375941) (lf 1035944471588290644) (lf 10000375941) (lf 10000375941)) (node (lf 3288719405) (lf 116555346772026) (lf 3288719405) (lf 3288719405)) (node (lf 1810589) (lf 130854232637448) (lf 1810589) (lf 1810589)) (lf 3424553)) (node (node (lf 1712273) (lf 1117002666804314136) (lf 1712273) (lf 1712273)) (node (lf 69823350956091) (lf 123159530176596) (lf 69823350956091) (lf 69823350956091)) (node (lf 13208400238163494748198) (lf 7305658332095684329492) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3539285)) (node (node (lf 10537312397) (lf 8486529180390187106332) (lf 10537312397) (lf 10537312397)) (node (lf 98531217785703672605851654) (lf 134702523580428) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811059) (lf 936849887898239002) (lf 811059) (lf 811059)) (lf 9060171800)) (node (node (lf 3288637449) (lf 1035927976698921014) (lf 3288637449) (lf 3288637449)) (node (lf 1008921229322158224) (lf 118760544362566) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 140204310257855) (lf 891820490707484740) (lf 140204310257855) (lf 140204310257855)) (lf 1116992772206690358))) (node (node (node (lf 1677860873) (lf 1144037459110920203) (lf 1677860873) (lf 1677860873)) (node (lf 12282388643) (lf 900825485704495168) (lf 12282388643) (lf 12282388643)) (node (lf 1843297) (lf 122060286967816) (lf 1843297) (lf 1843297)) (lf 3424565)) (node (node (lf 1220629) (lf 139646433148952) (lf 1220629) (lf 1220629)) (node (lf 1581121) (lf 15301689444) (lf 1581121) (lf 1581121)) (node (lf 2040039) (lf 999900282278887444) (lf 2040039) (lf 2040039)) (lf 3359079)) (node (node (lf 15101075613) (lf 11543199788) (lf 15101075613) (lf 15101075613)) (node (lf 114912455614661) (lf 1103503964563554326) (lf 114912455614661) (lf 114912455614661)) (node (lf 2007253) (lf 118759605174308) (lf 2007253) (lf 2007253)) (lf 774704906874748956)) (node (node (lf 24741897609229) (lf 12214517814) (lf 24741897609229) (lf 24741897609229)) (node (lf 12544200348022960848916) (lf 792714901499052040) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3514795) (lf 8191246189211708604484) (lf 3514795) (lf 3514795)) (lf 125351036928011)))) (node (node (node (node (lf 548883) (lf 1144019866924613643) (lf 548883) (lf 548883)) (node (lf 8707709976289488486564) (lf 1116992771199942710) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12618104419007622332438) (lf 765702099425329160) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3195157)) (node (node (lf 774704907479523466) (lf 11543085080) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 105015642742935) (lf 9372062987713613070400) (lf 105015642742935) (lf 105015642742935)) (node (lf 7181492323) (lf 6493929530858903093260) (lf 7181492323) (lf 7181492323)) (lf 3440961)) (node (node (lf 84023517438318590189256710) (lf 1116978477548388380) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 13624713411) (lf 1144039658134208598) (lf 13624713411) (lf 13624713411)) (node (lf 1957999) (lf 972868789043773462) (lf 1957999) (lf 1957999)) (lf 3424633)) (node (node (lf 12013887651) (lf 116559775957036) (lf 12013887651) (lf 12013887651)) (node (lf 5302214727) (lf 134704671277094) (lf 5302214727) (lf 5302214727)) (node (lf 25233924214) (lf 1071957877524906022) (lf 25233924214) (lf 25233924214)) (lf 94561892663307))) (node (node (node (lf 1597603) (lf 15436144742) (lf 1597603) (lf 1597603)) (node (lf 11879702699) (lf 1144024264971190330) (lf 11879702699) (lf 11879702699)) (node (lf 14161633435) (lf 118758664650760) (lf 14161633435) (lf 14161633435)) (lf 3326235)) (node (node (lf 927837190414745734) (lf 139646432919576) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 16644571321) (lf 1117002666804428872) (lf 16644571321) (lf 16644571321)) (node (lf 15369789637) (lf 828744804740546580) (lf 15369789637) (lf 15369789637)) (lf 3195211)) (node (node (lf 15944730714125) (lf 10469851164) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026937276696404162) (lf 134702925594632) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1941713) (lf 8191246163922941165590) (lf 1941713) (lf 1941713)) (lf 3408255)) (node (node (lf 3691372583) (lf 8486529189186280128556) (lf 3691372583) (lf 3691372583)) (node (lf 1712209) (lf 134704134553680) (lf 1712209) (lf 1712209)) (node (lf 2007229) (lf 118759605272624) (lf 2007229) (lf 2007229)) (lf 100064886734902))) (node (node (node (lf 13221666949) (lf 123154362794070) (lf 13221666949) (lf 13221666949)) (node (lf 106114751783085) (lf 7114244154) (lf 106114751783085) (lf 106114751783085)) (node (lf 1826911) (lf 936856480001851400) (lf 1826911) (lf 1826911)) (lf 3260715)) (node (node (lf 1812111379) (lf 15435874328) (lf 1812111379) (lf 1812111379)) (node (lf 96111964126363120197550110) (lf 136353669906516) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 16040911047) (lf 6494019607249497178132) (lf 16040911047) (lf 16040911047)) (lf 3318163)) (node (node (lf 14832345229) (lf 9372062967922403770396) (lf 14832345229) (lf 14832345229)) (node (lf 927851487757353094) (lf 134702523645972) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2007267) (lf 8191102056431446442020) (lf 2007267) (lf 2007267)) (lf 1105944)) (node (node (lf 1400875) (lf 7822284278442500816950) (lf 1400875) (lf 1400875)) (node (lf 1745107) (lf 134705074339934) (lf 1745107) (lf 1745107)) (node (lf 140204243140798) (lf 936857586492899398) (lf 140204243140798) (lf 140204243140798)) (lf 109960223064122))) (node (node (node (lf 106507) (lf 1144039658738401380) (lf 106507) (lf 106507)) (node (lf 20669939732) (lf 12885606464) (lf 20669939732) (lf 20669939732)) (node (lf 193520556802128) (lf 5682263784414951669772) (lf 193520556802128) (lf 193520556802128)) (lf 3359031)) (node (node (lf 5704458261) (lf 1144040757645852696) (lf 5704458261) (lf 5704458261)) (node (lf 12953575613) (lf 139653412798566) (lf 12953575613) (lf 12953575613)) (node (lf 1876169) (lf 7674728321559367811092) (lf 1876169) (lf 1876169)) (lf 3359083)) (node (node (lf 15033958556) (lf 94565114003500) (lf 15033958556) (lf 15033958556)) (node (lf 14027399367) (lf 1103478676735262756) (lf 14027399367) (lf 14027399367)) (node (lf 8121147479) (lf 972886382169604132) (lf 8121147479) (lf 8121147479)) (lf 819740903416971292)) (node (node (lf 59926403915789) (lf 136351656640566) (lf 59926403915789) (lf 59926403915789)) (node (lf 117112149942421) (lf 936830091722391560) (lf 117112149942421) (lf 117112149942421)) (node (lf 3227913) (lf 1071975471724216388) (lf 3227913) (lf 3227913)) (lf 136348502523962)))) (node (node (node (node (lf 1138821) (lf 109960223178824) (lf 1138821) (lf 1138821)) (node (lf 8707709976289488437388) (lf 954868679756480570) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 136904298930377) (lf 118758261948424) (lf 136904298930377) (lf 136904298930377)) (lf 3227927)) (node (node (lf 385055) (lf 100059450884120) (lf 385055) (lf 385055)) (node (lf 7010591510958326464662) (lf 125357748158536) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15369789635) (lf 828755799320117260) (lf 15369789635) (lf 15369789635)) (lf 3178821)) (node (node (lf 12215050374) (lf 8412580074508629049372) (lf 12215050374) (lf 12215050374)) (node (lf 14161600707) (lf 9372063005305799114848) (lf 14161600707) (lf 14161600707)) (node (lf 69826438291535) (lf 828759098526138390) (lf 69826438291535) (lf 69826438291535)) (lf 3539321)) (node (node (lf 368677) (lf 126455380754476) (lf 368677) (lf 368677)) (node (lf 7449731143) (lf 134702523826218) (lf 7449731143) (lf 7449731143)) (node (lf 16712130777) (lf 7674737338654227218470) (lf 16712130777) (lf 16712130777)) (lf 11543085067))) (node (node (node (lf 2483101701) (lf 1138794) (lf 2483101701) (lf 2483101701)) (node (lf 11745452199) (lf 15301640250) (lf 11745452199) (lf 11745452199)) (node (lf 120960373571738) (lf 936845484885409800) (lf 120960373571738) (lf 120960373571738)) (lf 3490077)) (node (node (lf 5435957261) (lf 1008911876090232856) (lf 5435957261) (lf 5435957261)) (node (lf 11585104751532957843482) (lf 1026930673317609544) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15369543845) (lf 6272631656766815633428) (lf 15369543845) (lf 15369543845)) (lf 3178833)) (node (node (lf 1279072873654419468) (lf 8486457122796149047324) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1026937276495052932) (lf 16443441160) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1007735) (lf 972867689800564762) (lf 1007735) (lf 1007735)) (lf 9059893259)) (node (node (lf 819750800901554310) (lf 9150620983040286703660) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1513254010252492816) (lf 134704671473726) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 134156258083004) (lf 972885283463266352) (lf 134156258083004) (lf 134156258083004)) (lf 954863185621057590))) (node (node (node (lf 73735) (lf 139647037456470) (lf 73735) (lf 73735)) (node (lf 12953460909) (lf 1144039658134208570) (lf 12953460909) (lf 12953460909)) (node (lf 69825364418639) (lf 909835981346619400) (lf 69825364418639) (lf 69825364418639)) (lf 3391789)) (node (node (lf 12013707411) (lf 116554004594712) (lf 12013707411) (lf 12013707411)) (node (lf 140200686117047) (lf 868438) (lf 140200686117047) (lf 140200686117047)) (node (lf 15503777959) (lf 7305703368091958116372) (lf 15503777959) (lf 15503777959)) (lf 3490145)) (node (node (lf 2080595991) (lf 100067101294636) (lf 2080595991) (lf 2080595991)) (node (lf 1035941177349128326) (lf 747680009770287126) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2023635) (lf 7305703376888051138596) (lf 2023635) (lf 2023635)) (lf 116557561364504)) (node (node (lf 90068884532267569981440010) (lf 9371810780636921724982) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1728659) (lf 765688905285599240) (lf 1728659) (lf 1728659)) (node (lf 3187075) (lf 1071967774337515594) (lf 3187075) (lf 3187075)) (lf 116557292929082))) (node (node (node (lf 1155211) (lf 136347495776267) (lf 1155211) (lf 1155211)) (node (lf 34638307581975) (lf 12885770304) (lf 34638307581975) (lf 34638307581975)) (node (lf 123710025179345) (lf 6493920523659648335884) (lf 123710025179345) (lf 123710025179345)) (lf 3359035)) (node (node (lf 117108525670533) (lf 7822194192156302082076) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115557171377) (lf 1117009263874195540) (lf 106115557171377) (lf 106115557171377)) (node (lf 61030211084387) (lf 8191246162823429537812) (lf 61030211084387) (lf 61030211084387)) (lf 3162479)) (node (node (lf 2617548835) (lf 864785692227010604) (lf 2617548835) (lf 2617548835)) (node (lf 14564270277) (lf 1103489671851704356) (lf 14564270277) (lf 14564270277)) (node (lf 8523800631) (lf 1071975469576732708) (lf 8523800631) (lf 8523800631)) (lf 900805696441352220)) (node (node (lf 97318390292645) (lf 9371900852629469298742) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510330671253) (lf 747680004065902600) (lf 121510330671253) (lf 121510330671253)) (node (lf 3195149) (lf 999917878491463760) (lf 3195149) (lf 3195149)) (lf 139646432919563)))) (node (node (node (node (lf 1204359) (lf 1117002667811340360) (lf 1204359) (lf 1204359)) (node (lf 4228259887) (lf 105560230330426) (lf 4228259887) (lf 4228259887)) (node (lf 136354006204616) (lf 882796790993436680) (lf 136354006204616) (lf 136354006204616)) (lf 3408153)) (node (node (lf 1187975) (lf 1008906378532012056) (lf 1187975) (lf 1187975)) (node (lf 9076653869361651826838) (lf 139651399532616) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1876069) (lf 972874285930905612) (lf 1876069) (lf 1876069)) (lf 3162439)) (node (node (lf 1269787) (lf 8265042150715703230492) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 134700106678280) (lf 1613893) (lf 1613893)) (node (lf 17114718415) (lf 936849887629803542) (lf 17114718415) (lf 17114718415)) (lf 3391869)) (node (node (lf 94569074278532) (lf 8265096202707324796972) (lf 94569074278532) (lf 94569074278532)) (node (lf 14966989007) (lf 1103486374122078256) (lf 14966989007) (lf 14966989007)) (node (lf 1040507) (lf 999917875672891430) (lf 1040507) (lf 1040507)) (lf 94567060389932))) (node (node (node (lf 4630618117) (lf 17046790270) (lf 4630618117) (lf 4630618117)) (node (lf 16040452263) (lf 17046683706) (lf 16040452263) (lf 16040452263)) (node (lf 6510321693) (lf 108863999754248) (lf 6510321693) (lf 6510321693)) (lf 3260711)) (node (node (lf 1187981) (lf 1144019866924613656) (lf 1187981) (lf 1187981)) (node (lf 12684992669) (lf 9371981927318366765128) (lf 12684992669) (lf 12684992669)) (node (lf 56631493189671) (lf 7674584206371291693076) (lf 56631493189671) (lf 56631493189671)) (lf 3375445)) (node (node (lf 86322065875085) (lf 1116978477548617756) (lf 86322065875085) (lf 86322065875085)) (node (lf 56630687899719) (lf 666609718919331852) (lf 56630687899719) (lf 56630687899719)) (node (lf 1007715) (lf 828755800259641370) (lf 1007715) (lf 1007715)) (lf 85763786211339)) (node (node (lf 8486322024707295297670) (lf 900819985864540214) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15101206735) (lf 134704671522884) (lf 15101206735) (lf 15101206735)) (node (lf 14093884496544902529086) (lf 999917876343980080) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 100064886964278))) (node (node (node (lf 1237127) (lf 123154362876000) (lf 1237127) (lf 1237127)) (node (lf 1466419) (lf 1144050653250650170) (lf 1466419) (lf 1466419)) (node (lf 17114603743) (lf 1071965570347876360) (lf 17114603743) (lf 17114603743)) (lf 3211569)) (node (node (lf 14161207443) (lf 1117009263874179096) (lf 14161207443) (lf 14161207443)) (node (lf 139650863194294) (lf 126458870415456) (lf 139650863194294) (lf 139650863194294)) (node (lf 9076870067985174806694) (lf 891813891221798932) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424613)) (node (node (lf 6375596055) (lf 8486322023603420708908) (lf 6375596055) (lf 6375596055)) (node (lf 44535120453641) (lf 1103489670912180246) (lf 44535120453641) (lf 44535120453641)) (node (lf 1728691) (lf 882806693040783396) (lf 1728691) (lf 1728691)) (lf 125351036649483)) (node (node (lf 95668988559498) (lf 8486403093894271664182) (lf 95668988559498) (lf 95668988559498)) (node (lf 51132995510293) (lf 118756651139080) (lf 51132995510293) (lf 51132995510293)) (node (lf 3293443) (lf 1071978769453793374) (lf 3293443) (lf 3293443)) (lf 5771837451))) (node (node (node (lf 1155085) (lf 85765799510040) (lf 1155085) (lf 1155085)) (node (lf 11437512780695877238806) (lf 954868681233039424) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101305049) (lf 7305577262904345001996) (lf 15101305049) (lf 15101305049)) (lf 3506491)) (node (node (lf 116558232961156) (lf 819740899860201500) (lf 116558232961156) (lf 116558232961156)) (node (lf 869299194305118384) (lf 9150611997831264501844) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 109412288176132714901618730) (lf 6272631657866327261206) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3342703)) (node (node (lf 6644097059) (lf 9150449846254446313516) (lf 6644097059) (lf 6644097059)) (node (lf 12175328513094792527882) (lf 1103503965503078436) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 17114800375) (lf 972874287675736102) (lf 17114800375) (lf 17114800375)) (lf 954848891969896476)) (node (node (lf 95119232770189) (lf 1116992771199778870) (lf 95119232770189) (lf 95119232770189)) (node (lf 9003002017000365523092) (lf 891795194289242120) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3326221) (lf 105562176667712))))))
set_option maxRecDepth 524288 in
private def p25128 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b9a344c6890dfd1b4634486d08d7b1a2435e469d8d121a72367c6cf0df91b3637d86cc8bb31c6c2ec46998e361a622d4c7290b511c8e39385a88e3f1c7c2d447078e4a16a2381c7230b51152e383854a8bbb1c0c2a540138bba004a2edc5db002517662ec80128bab175400942cf8562056411282ce9e5f08e40ef4e9981a2016474c4ef3873a3bca2e0c59f0b81390603d8e40812301dc04841b780c206da1c1c07d070506fe03081be837701840dd41b980c206e20dec0610379077e03d81de83b301ec0ec41db80f6076a0eec07b03b90fee2b383fa86a3018c1a8408980ee0222047c077011d12e62b284b88803159c20043fd8ace0ff21fcc56707f10ffe2b383fe8b3b158c2ce412b80f204aa1a9c06306a50d5603183549c3f0c5470f4df980c237e2796c2411d6d196e380865a9e570aec107408b80ee02fc0454f298d6e0ee2793c47902d93c9623c816e86af018c1ab4f238b361082790c47908c93c7e71784648d0f1b3c3434f1d8b6a0bfa35ac6890d69189e38c86269e3701e47894f1983023c5e11f8f1180c23c4278ac02f066d383e03d8e0e8c0f0e7c29a409b8c0e026a789c0c9073e02ba089c0af004a044a788c4d103713c3e0398eb09e1b1a7c2f545e380ae01d42f186009e1704b40b54ef380c20dbc779438186120e02357c71b0d5d3c2606280ae9e0f09640574f05818a05b2781c05106653a7e04d8e9f021d3c0651d8a3f0a2228e277fc061046202ba77ec36107693bee0ac807101a209dc7584ef980660212304c09b0c123bde36786fd0a3518061c380570612180277ac0570c030d7c1a345d78136175c3004ef389ae0d52778c483078d182e305809a870313e41c04eef8bde1aea776c60101351c1639087050a95294e0858a529dd70c341fa83309dd3013407c46858df61a12749c01301363a4c2ec46518d9e194274bc07b1d2d045602f81148d371c2434d4ee78306084a772c0d31dc7017c08946a78d121a9a770c377083d3b7e75e8edd9cf23a3a754cea90135180e301809a9d2b0ac404d8e9502413b6e17e82ae91bb01ec46e4ed98182097274ec1811d393b5e2c682aa9dab015c059808100d63b4e2f785f883a70ac40e94ed180e6074a733c24905d9191e73386468cf31c8433c4e7b84c639ea767c26304de19b434a87171d793b362cd82ae9d971af434485fe9d9308cc170434f80c60e74186834e9d8f194436785fc9d8b1c3c34748dd831208dc0ef4889911203ac07789389113237407888888bbf194400986cf0bbd3b0e2c88ec18b521c34390871e9d7f19a4324c7010c9138f671e846a9d7b15ac2c845e58bca11aa387c7110e1d3aee304809a8d831c843604eb984c609ba2e0c57508a61702747c26304d939f605f8e8e8e571cb43958e7c9d6f0e84057464b8e32192a75ac17b098206d231ec7090c793ace14381168bdf1c242f7411780be045a758c05901363a7c08846778e5a19da757c0c7090605ca756c26d1d5739e42c8408d80ee02322fbc71b0bed38462a585a91c221c0a326c71b0c993aa630087190be9178e353809b0bc6182a302c60501353a9e181809b068e1814350c7090d413a96184840706953a8e03e8ea1873602ba330c6610135185e38486169d3f185c38486048cc3181c714810c8bc317843304e8f80ee051c74746138e32184a74ec23d00c20a140db462b8df618aa74dc07701153a660ab810c8c531c6c3144e978306077a34fc7190d3d3a563148e938e36180a31fc23305ea0b8230cc6190df618fa307c71b0c1d06a603d81a88c83178432046f18e421bc2748c6410136178430441a98472076a0d0c1a1003606a2747c04701113a3605082e49d170fd407f4e079c0e163a744c063061a0d4a743c01d005e067a38ec71d0b5138262b58e088ceb14742e645e98bd219d2731ce630ced3a160c5818d0ac13a0e0d98d0e8bcf0f8c36285930bce1c52740c43f08d539fe2b6858e9cfb15ac7344e7b84de39e638686658e4219922f2c6d50bca1c3c2c74e778e1e179434782e88baf175c35b83b69ceb15e419f840a9ce7160c2b182a30b3939c636b85e70d220baa737ce21006139b60c18049034539ae2bb85c08d171a2c337c72d0cdd39a62cf85c08ccf199c1758e678bca1a3a732c72b1cc71cb43314e2384de16a471186669cc3042c13e4e5f84c239760d9827a9cb718d4361c7110d8539662bf85cc981330ec61482b11811395e335811d0c47179c3114e5580d2300a729c0c504b939462f2867304f9393e35f86c98e5a1b22723ce470ac1393631a8e4b8e22199a129c25b04a602ba724c5270b6d391e015802d093939162be810b0819390e15e85b69c8308dc0ec4e3f88d238f638787110da938ee1e583e09c73006401683309c6f013c19c4e358576259a719c0f900560692718c2bb0b6d38be051816c9c5b018c1a74e2b8d4638a637d86188997132c26985609c4f029c05580309c4b16a436f8e238e221c8a710c185030e158270fc06307460d3a70ec59b0845386e06980fa9c33158c2bf859c9c2f12042db4e1582da11d42db4e138b520ba438f87210d193846396871c9c1f08ec0ed4e0d8b22129c705c70d0dbb1c8436e4e098b2216fc703c70b1c0b1cb43954e038ade164a700c5710b2537fe1e883d3006137f629e826c9bf7168c13282c5056537e60c48237037d) (q (ReplayFast.packedGroup 6 0x10d23c1c505106d1d063a082bd0edf01dc012801700f21d5c07f844702a91d063a0875780fa01e422290468e831d043ed87af0ede1eec131826f0cd61b142208fef0f7d1d063a080eb01e21d5a3a0c74101de1e0a3edc7db0fc211043be47db804a005c07c904300f601e43ab87db04ca09bc331866f108615f40858ca904f91f86827826104de19ac3628fef0fc132a665682b1195139862be8e60a09f01f403c904f086e0f24132904ca0a319ac36283e2a09f0274221816ca09b0f8c825c26f209319b43635047879e10da822c017004e067a821c025022941062858212a07f005c01381a4a07b168c37b50398ae240e281dc6790ce139467288730a07309f42f4c5930bd21c5a81bc2631c453b4e019806b1da61c0281acea504f93f2e7e58702a0673f6c1f05031846e06240dc41ef846240b20c8c6650dee07bc139418f831e06442b0502f80e6086c75d502d830206e2815c0c505fa0972814c4c10691409e0688e9e9ab302e405d8d58a04b03040fd808ca04715cc2df502199c60d8466e501f87560d5280ec23305ea0b72395c72b0e15406e7058590a033122c25550179d82380280ac2a50b39404e06380bf1905404601980829d8f0794763500f809a03fa763c0811d8e3b42806c15701a20482777ceef076d1c8e36b8722a01701ec11c80aea01303340688c6ea00f142c0464e9f80b23a7a802c051200712dc0d2500180a200c27ffc5890ac13ff606d81149fc70e8c7f14ffb84720b727fcc207018202327fbce4b0d1d3fd60a585b69fe706cc6c04ff18912129a7f7c3cb07c51b9e37386da9fdb11242db4feb88920fe27f4c0d5025503f6081801901f93f9e1e783f89fcb104c7ec4fe3862a0d427f0c54709553f7e28485b69fbb158c19cc2bf0a1616da197c32f003a0ce27edc6c50e453f6622283cf07f53f5e2818faa9fab0f3c1ff42b7858e0ada27ec7070de613f232ac6ef0ca93f4e7e68fd18cf6392c75c4fcf8a9209ba7e6c07100e63ec27e5c6c307c53f2611c82e09f8f126424b8030826710fc0994fc5879e10c2783c2511e0d3f0e290851f1f793f0629080ae9f7f3b141754fbd82ca02ba7ddc0f102693ee616182ea9f6f19dc3184fb58b5214dc2c942b98b4601c4039871d04c619dc15c4fb384ae14d27d8c26305713ebe0c181d89f5701d40398faa826701c403781329f5b0e7c1e280ae9f57122c27e4fa980ee02fc0574fa78032067a7d2c30d06d238b27d1c04b1d350b4e15882d29f4301340d24e2b80b2101c38d8e2b02213e7e2b281a49e1b00e41ae83471e1a01aa7cecdbb1b6f0d746db4f9b82ba09dc0864f99816e00fc0424f978256038c2184f95809602327c9c2f502e53e4629485b689b70e7c23244d989b2136c2b0449d893a15827c5c0c51f153e3e22685b69f1b161c2e5431986320c5c2b04e9580e6089474a4f8b808e08427c4c2fb0b6d3e1e1ce83509f0b147c2e54f83846603147c14dd7818a05aa6e6c38d0712375c6e684cf06d60d427c1c2f504b93e0601580f89eff0bdc2db4f7d84ea045a7bac03306c23dd27bdc5f30d7a0eea7bcc5310b6d3dde02f80ae9eeb38cc0354f73844e18127b8c0ad078d3dbe2418e1c9edb0ac40ac81209ed70afc28582149e2708cc7894f6986060d127b3cee3005a38b27b2c3a906a9184630885f89ec70c341d48e2c9ec3098c1594f5f9d1e398c1594eeb809e3baa7aec4cf06ad3d6e30c81b49eb3043c71480129eaf14bc2db4f5582a216da104c20b041216da0a9c0c302a63a6a7a9c02f06653d462b185b69e9f101c0884f3f9e7e0b727a6c30d06ad3d2e010819e9e9317241724f4780923a6a7a2ce21034d3d0e1d5830d06a13d062ee86629e7f09042e54f3d86060d1a79dc2f3054908460a38e9a841b08442d9820c9e7305340444f378b9209041714f35817e0232799c24105b93cc625b83349dfb0d641e34efb8092030c74d4ef98186023277ac30d06693bb60a6814f0b6d0c4618983110ac13b560248ed4811701240454ed58416023275ac27b1d4b19bc3314e6b818e0f1a719c5ed0bee020a704c7030e5b392c747472986b23c8a393c5b7096a082c0d0429f808e051c0454297852e156414f45e3871e178a0e9c07303a51c9605d8efc870301d41c0472184523bea38fc05d1d691c6e1c88ea48e3301bc76a4711809a38ca384c3891de91c060378ef88dff01340cf46fd8b3e382237dc59f1cd501ae02b806a89ff168427f44fd8b4213f227dc5a109f504860388120810b01bc04241d580e60752091c0710245049e0388126868f01741a3408180de02021bfc07506fd0d1602e8344869701741a5434980ba0d22092c071024906d602d81b482230164088410f80b2043a086c05902190df603a837c810701bc04141d780e6075a2dec59f0b790ace2d182b28573168c15c42b78b460ada15ac5a3056916fe2cf85be8dd71c4437546738e2219ca310c7110c411b7e38886de8def1c8438f46578e42195a319c7210c65176e38485da8c231c2430846d98e323bb22eac7190ba91ab638c86f68d2b1c6435646938d2a1a4a340c6950d0119b634a866c8cbb1a5432e46398d2a18e2312c6950c491b5e36c86d68d8b1b6436246ab8db21aaa31bc6d90c6d1bce38086f28ddb1c0437646a98e021aa2370c7010dc1177639685dc8ddf1cb437746e78e5a) (ReplayFast.packedGroup 6 0x32fe67790ff1992425465f4cc980c2070c66451018b2a1c5436b846ca1ff018466484b7038632fa87ecdcf21f70d746e44f31804600547984151a1364272044c151011143e625b9094a1ef008c00a8fdf0665436e86d836107620d6442980630842379403180611b32008c00a90f5866612dc879c1c31add3f7e2b28fdea1b7018c1d890e318b543661f58418a18f018c030805f0aae156c2af84df05421f121d8c35b06be0d641d890d918a1427e055802307050ece184837c87630d6442983b108320eca813c157204d0ece011801506b20ec419a84b709c20d7c42990db182e427c0308c2521be0ecc2e490c7108e21c42ca90f18e2a1b5c69443b380c230942e6852d038230e21d8c35921d20d7c1d883b30152018402f80210ace438c86d8c03184a427c2dc8fd9088a16dc83e8c0d00e2055c878851d0b92077c6258c2f0e420ac419f87e8a1e30184612805518d2431c1158608a1bf0184612805f1806161c2e185850b8e431c86f8c4aa1df1c34876c66504d920be412833f105d43ae0cd8e8e9cf739ec2ca50e980460054873c4b30665438e1ac90d990a61082308c0830c2203d2858c7391d3d428e8708c3e90a7214c86450998cce3ae26fbc6c10da634a621e846a90a742642cd87332132018c00a802110a6105427384ed21421d740d2819b1ac134761b08d2890a7214c3998df709e6018c01180150e9a0d7c1b084ed066a371a429c73310a613ac0558061183a3114855909108c9214e399874d0046005442990d91879214e6fb806306b630fa40cc06310320d7c1b08cec9033018c5f6835b17d51cce871805f2132166c2cb806110a60a7412f855f052e0b0c8488df7015610542328d1d1032205c3e788210b821cbc39986790dae0ad4740811f0eee11342194d1da1620d7c6224853a132166c6fb90e310a6428c1af836100c6017c68e8dc702320fd466f50a3a132438c20a859b0ac6018c02f801500421ecc40b810b09da347422290e5057a16dc27385270a62069485150e5813e05b2429d0990b36018460e909921c6105442987b321ca205a429d0990b36018c42990e509ce1f1419f8c3ea1cb042c84c859b00be2fea871d05f213143861af83611b8d437e13b87c4a1bb019474950cf86be374a860c1a5217f14342db509989da432484c8061002a008486081a5219e070c0e282fd1ab5426686e809f18ce42fc0b98e7300c2309402f8c03002a008484c81a5182e070461c82f1189609dc0cd87c2a1bb37dc03080150042436c85f909f2192437461284ed034a305c0e08c3905e214b472c50dd9ce6018c030835f1b3201a427390aaa1b7018c633835f1be9436627683349e1b0c0c78650d78336200a86ac06300c230846becd4b038e35f284cc4e309e24262869c1c1038630e2868ccad04d9431e0318c690982316a84fc0ab08c937de86490c7213e018400a80211bee309427681a5219f353417e81c71afd43360308015004206943ae819b1a9942f642381b30f6d424e05590bc9bef427c00a80211bee31842998c390382424c60b4df7a18e427c6fb81c505fa36f26fbd09f1bed432e29981c51a3137de7278015004213c40d28533038a070c6ad4dbf9bee367c0e285331b7d1a6634c8324a15742ac3a248538f7a06cc2738852a193027c0b950c7a13e4302862c4f3102d430e42981b30f7942fe05590bea18302ac6ee90bf8b3a42f62bf8464a17706d430c8110a173007c00a80fea16f046468f50b5813e05cc15e816c9c8b10f472250b381de2102858c0631ba542be16486fb05d21a4c39a50ad8cca09ba84fc59b213d42ae0d98760a15307dc12e473d8efe1cf23d1c19703361e8a853c7d701de1d1a852c4470b6d427e27980ab013e13b41e3909ea147207484e84c12136311a84fc09f213e05ca850c7610e9a0cfc3ac509f988201846c48015004207140e18dad1aca095c0d1509d80c230746bd81c71a91426e0e281c31aa942663d981b31039425e0e28daaa12b005401081a4a12713b40d2509180c2017c16b82969c9f02ac04f83c69c8b0f2c8478e4f1c89423e0778fee8be317c4351835f068a0014035508d81fe03e422683f8a1170eac1a8508989ae40b2763c0a302e504862c385cc80073a140db40018562079400181210002003476340038c5a18ac32885fb03a6000c0404ec784363b1a843c05902be3aea842c31d0ac1420e11181b4a1030174260807509f205ec840865383aa194c3448518a103092c3edc7db0a3141fe7df8594a0fb05047f4507b874e0c741c150798dde198a442d079110a03bc49a507981d603c446c473d8e7a03c43a9477f81d603bc3bf411380be044a83bc0610372009c05750758a3a41ce2c285caa0e30c8c837c48b0949413629d853d209941b62c382d70b9d0f762a283dd095541ae0258090a0d335e46c384f91b1d419e22080ed1fdd419616186758b0a19d2831c07d00f2111c21a50618216348a391c72308d5417e279841aa0bb15bc761505b8b5219b482b505980ee009400b807901fe055282bc19d1d1d415628782c30b991ebe22187aea0a703c4827ceab04dd411e28785cca08701dc00b807b004e069410a5041894e32b6370866899530aec03b807b04ae4102421c26101d609ba41bc26104dd1f861c986088fb71b3c75d47bf8cca3a3a3ddc48b094d1ebe03e807908be))) (q (ReplayFast.packedGroup 6 0xd6c62043f390be1ca4044c6d50c4a217c236806300be0154233808907e611f43cf8bff17da120c66b815f18b20a7c1c58bdb00de02dc2988c35043a30ca3cfc47d07e6017c3cf8beb17fa057c2418cd71856313a3cfc48306060d6c1ca847d07e601543cf881902be101c66b829f17ba14c461b884f0d4e0d2c260852718c9213e037821d016a182a23ec01f002a11f4224844b01f61e7a40cc05f17fa0d6c600479f90322fba1f9c01f002a159c07f8b1e81131b54312885f08da018c030805f1652308460e8bf717ca307c203835b184611f442785b322220fcc0448eab0f3e379c60d484f80c22ca47ab46d590be0d640318061109e331c1b086d51b0a365c37fc4831e451b5642f86d5090602ac36a809f1df91b566768cc706c2213c312885f00c633cc36a86fe99af42042db46ffa10216dc23f8cd687e7166c00f8015004203fc15786ff07e638c2676ccc706c2213c03185310a5e36e2042c1e90109331e427862510be018c6e38ced17721ca4840847f0b6e018c0308d930a6207146da4cbf8e2616525f0c4070eb1213e1af835d0c4a217c236835900be213c7458be10b36107c1f980690eb2101c8808d2a97c30d7c312885f06b202ac04f80631de243f2427ccf919dd18961ac8023002a0ccc427862506b2138403490a08c4b217c663859b06b20054011833107ea213c236805f17c2101c3ac8855023a189438b8594909f213c0318cbf17d93de609d8e9a909f213c42f4def8cda09ca663ccc706b2217c67cc4831c9d33d65f48cdf06be338a663c85f198e213c6714cc7998e217c1af884f17d1331e42f8063109e337a42fc85f06b2008c00f8015198e112c2248331020233d2663d0df198d33d60318bf119ea0d746784cc790be33e46638cd7813e052c0b64cc7803e0054225844901f5217e030802110be331c67c8cd71bde30e46308c2506b6314488681c1182d37be0318c5a99af335c6f74db9838a36e26f7c06317e600846f88dbb06c2379488681c11add335e010835d06be37a48868def1ae9331e663835910be3de41ae8cd72172071466c50b986b20d7487b90e299af43dc03090e31995331e031806119ae331c5c490e299af217c7bc835900c6439c66b90b91f39439e0e28f78a1bf0d647274f7997e242047458f569e530be42db485f90be14cc67cc06317e233d41af8cf890bf420442f4ded80c631366218dd106be376242fc35900c63de462a8b370a661b541af835d1bd11b565e1847386c22ee2236c35910be11b436a8f2921be0d7c1ae90e7189a37b42398de8a1cf217c36a8f2921be42048735111803e005415f80f8a21f141c0ce8273221732b425650e786b20d7487b8f5721cd43de62a8bbea1cf0d741af8359004600545e58de921ce16da86fc85f0daa3ca487b806306b237c41b090df1bc943de23686d508f643da881c245038a435287bc0631be9438e8408f569e531b5442f80631e52316c1ac8c6106b6437c628472b8e563af286fcc4d217343dc840c01f002a052407c4f2988da1b5423d8c668113027c00a80889bcf02a401081e103b2379c5ea81e317ad379e0f281e9181d315601180150ace159419a4c4d804600541fb83308dab11b442f86d5189a11dc23e8c4516763b342978cc8989b1b5442f8de7189a318c1ad884f18a5313623c846c98671b647944c2b871242e461582230a4e427c2988c55189a420461950b98152008428581d89d17007c00a8e8a9d5702a404f801f002a09746648e8b8ace03fa6f5c58f0e1a199475c87dc9bcf1b54031846d08f2317236ac46d00c61b541b0835d090611e46f946d590be1b542364db79d563ae265ec4831bd5213e1fa90b88dab007c00a8e8b00c61b541af84791bcd1b5624184791bd511b68718cbd10be11b41af910b1b6d11b665e846d10a6218c055805f18ce300c36a910310ba213c232840921be163c03180610e1a1b7442c851d09bd440e19f884e8dab0d64055809f18a20d6c36a4db786ba0d7c0308de91b2a14cc0e28db6997b438c0318c5b197a0d64055809f00c637941b09102997b32f442f510b80c2008488750f38a7a09ba67dc70d0cca20da65ec3590046005419883f517e6018c0108c5b221a43ca5f9c06300c2366242fc35900c60184011801510be331c5f68bf319e632f440c4cbf80c2331c1ac8023002a32f619984b7038632f25f9c85f00c62fb40308cc70a66071466b485f90be0d645f98e4f06ba0d7c65f4bf390be0d7c5f9847b08f233e25f9ccfd090633ea42fcbf306b2217c429842117e105f60bf817d0bb9436e2c785dd0e15217e23c8bf090b30c7c24384af10b2217c28184a488db119c2364cc9803e00542db82bd01f11b561e38c608c43122c28184a688db332486d885308da1b543878621023a16543b146ab8d561c5217bc5310b6e0bdc1575101803e00547ab80f9057a0aba664d0e321b644046645107832609ca882c6af0c7537be03081c31b393326882835d1992436c42980610042442c43891071bde443e884910d896e3e826f7cde90a5637ba885c061004213847d09109a212070c0e38d9d0a6635fa884cd4d1aea07142998d5aa20f0d64055809f00c213041e38d9ca20b436c03180611be2366429981c51b75440e1e38df0a1ff19941394cc9a1b60d64055809f00c633241e38cf29993436c1ac835d1c9e) (q (ReplayFast.packedGroup 6 0xb4e11282d28bc702ec2f14085818a3e4a01ec03d0109315621e908e98a7140c8384c4f8186401a624c397205130de05b8082986b08cc7844beb816e3dd20e9c22503a50e061c783808e3f089c38f471b80ba1c6a38cc0330e31062e0c58bea90bb014442e4819870e2062619c503203130b606d8ee298470b2437d4c1f887a3fba380c0b30e010fce26683f282a7011c0a942018402307c611808c98570e0c1e7830f07fd308e00d801d03b202b41c14c1f8142028c0ec802f0705306e1d6823b015d302e1d48fa4980306740fa482d882212123cbc181036d1956284882d0a16140403780730f2e067441a81f50caa3eaa5fec4130b392fde16b812097eb06642838ff097e708c40de4bef805600640d24bed817e3ce25f5c28303752f860c081ba97bb0bf429448f38186023a432c17b2105218e026810090bf11241fd485d83ee12dc0c181a290b301a4479482f879e10ca3e0c56b0f812066182837c8f3f133c845473983123902390cd7d038a1c82399c2e11f1a0b72394c50b04b914a6062816b02e6097419cc44b06710fce2aa854f0ab63a141d8c23103710bde03880d102ae3a4a0a8ce3102d502260a8808907e60bdc02f835f1a6201848658d0e85ef017c601415180be02240a883f306b2008c00a82f70e5214a45908cf907621ce470e452986b202ac04f8023002a0d7429483c70f3e0ec2394c2f7216914a602f8c5516bd0bde24180890e52017c1f983b105ee43e45fa42f780be0224394835902a20fcc1d88c550a52166c17b8bf900c207045fb472987e602241d8835f00be43e4682805f00c2070c68643b180be20641ae835f1a5502261f983b10e661ca41ae835f011211e442c8cbc81130ec41f98729011204641ac882e90b30224394811917c20fca394c733076205441f98729090611e442e835b10b2314a42ec47918c621662038824905f10845f088528f83381c2de479f86621ce619983f1096616da399c3f306b2008c00a833309c220ba355c19f0971183e2b385630831171e28d82f10f3d0ec61ac85c707e60ec41af835d0c1e37a4294806121ee054405486ab1b7a14c42db902b04064422355c061038a3672307c5c707e60ec4044811908f61d6420383f306be01846df45c786b202ac04f83c707e60ec41af835d1bd201846ce808901ce0d647ec8f31038635d21d8c35907e6171c630835b076231422e3c5c707e60d64055809f078e11ec5f08c668b8f0fcc04480e706b2027c2e38c5106b631843078173090211ec2008c67080e42ca307c0e71c9e12042008b1e8b8f0d641d8c08901ce1aaa13cc13d08690546044815104f20ec408c8c42876309e402f8d2084f302240a883f306b2017c13c8bfb06be33e485b4279811205441f98359013e04644128407188a11e40b98733084105460a883590112017c5fd80cd0e7237b462083f307120d6c61e827902be101c1d88c3110be18543078b2d013e008c00a833106660f641f884b3096e3e2460980411e1603d21d8c05f17f6018460e821d017a42c213cc15107e61ce4620835b187a37b40308c1d00c6017c62284790762214c43182790f820a5c161872b10ca17242e38c47053a13042ae84df10b909e64298863188a017c5fd8061183a018c13b827918761cac2c788650e1a17242e386dd188e130442e885909bd217e0a883f30e7231041ad8c3d1bda022402f8bfb019a018460e80631f3630ec4278c4508f20ec442988630e5621942e485c7188e130442e84df0aba216414e86e10f821c4c13c858e8e7305441ac80ab013e0f1c2418c4282a30fcc1af806300c2054487e8d89038643e46b2415187e60d7403081510e72360a0a8c53321f20542427c15f080e043a39cc533038a36a21f9c3590156027c03183f30e72213c42f90e11de2373a42fc0630e720fcc0308d85002a00840e190031ac1213e0318dd10e73217c39c83f28d57008c00a86aa8e73213c1ac8023002a0ccc25b873897b7057c086485f87e6022442f8bdb02321d3a5edc06300be3474696485f8a5e217a58fc1670e79217e86f848100c62c7c794885e963f0d642b38f6f1789217e427806300c2217c7ce81c51b31217e24190c8909f0bf42998ecd06b2018c011801517e643d46f283611be11ce6881806321aa1c860e18d568dab00547a543f380c6022461f83f300c6316c02f8bff019a0d64055809f0e721b541e38c588dab4324031805f17fe0bcc624815d00c2308417e8c35043a09dc36a80bd109e3ac4390806f181604ec5ed484f80c60e1c84f8c568f3f16e4171473980c6316c02f8bff0b36033436a8167055d1b5603080631842017c5ff809f1e4e05ac0b68c5d05fa0bcc241815f186a312462c821d017a09dc1c587391d610fce03183f318b51aae7ec83308c4b027c0b5452980460054224833087e7018c3128c5907e6017c5ff8c3f16661d3c085810908fe11e462e859b0d5616dc285838b00c2018c610879f0daa08741158c350a52317a36ac85f00c2018c61080a900aa0084302863d0daa213a42fc0a900c60084039884f83b230b23cfc09f00c6005405b808d17b51b560bd822306b206d425d850909e91aae17c82ae8c4b0fcc031848318b511f62ad83fe87e7018c1f98c3e88db163c355836287e7018c1ac8f2318b502261ac80ab013e02241e386d50c4a018c1f98c3f187a) (ReplayFast.packedGroup 6 0x47660e88d2a9f4f00ac7d351d7857a475628485652149474e00d802f21014746066810ea39f095c10b41d589f2075272ec2631cb9473615e8fdea3973b8c14e5157889a455a8e4cc431b5e07146c551c7847a06e28e2c535238709042924a1194be0b14508515f858e0baa3dfc7bf22bd46be20c91ae9a4f111c1eb81291a4e389e8b684369a4f111c72a8433070604a47134667858e199a3dfc7bf0d1933ae6938cea8fc707443f151a18b1246dc2b049d5a34227528e0c2c7137d45fe0cb917ea137065c6954c319862304c84d8d48a34b065c8d251bf832e07228dec1971d1d46ee14e91b981be15828dbc267236d464e03080a92325469e05080a30a4930c68d38c30a36f09a401851b5873e0f1a8d9c23f037146c62268a21857e3f7a09fc44d079e10dc09f8fd893ab288416689d4a35f0abc8d6cd8b1ace46ae0e18c42a3530f1c29a4a5994ba144452c51a7838e070460e51a5947e465457a4d27a34a349a457c2c5115d469608c8c4a986335ec84d8c30a34709ac1884a17809e03fa4e7ca17059a273a8d0c2c9058e2722339c6730e61467e2c19196a33b112c7a8519b81ae03642b0519981de37da8cbc2690531395622384308fc73a3c1638e548fbb1f8c22987dc8ccf199c747519584c6381a8c9c05f05c20a5a8c8c56f15b5463e16386fca31b112c2db518b810e084a12ac2bf010e0954109518987aa0e0a885d10b04d944de0ce91369aef02243c94d739aa635cc27c8d76a30f12142308fbca30b1abc35c518386462a727e1cfc30b95460622683faa26b10f45644e3d9c7a380a865c5032195434689a84a6997f32fc2534c33a1a230ca8bfc06918251eee28187ba8caf195c346517d8a0e140c4dc43b59d960ed28bdc0bd076d382e0ce8fb4997f1b8465f47bb8b1e382c3dd4ec585d63b1470151798a42058c0574eab84c23aaa70ec7031c461b0c70e4e6582323462611cc231cca42128bbc48b09f543560cd90d49fef3fdc13751758cca187a8b9c1b3098945c672c83ad197942c6820826c95cf42c4573504b81de412a8b7c44f058632f28aad155086d438e07790e2a2db0e941c146978e261bb426245d58baa1a5c193516b889e173a8b4c50512ad459e3158012a2cb2b34282898e9e6b3cd40aa514f803600bc1984fff8aca12547ff4fb59f6a19b48a7826ca2c72b84282899290230224408516184c215c413d515f84920ba28aec0890e99456e7718296a2b30e941d390dea2af10841fc5155874a11928a9c09d02e545460aa80bf02e53ed638b8fb4a29f150c29e8ec2a29b08bc0ec514b861e0e0a8a4ce6504dd451e1e485491df945162848f50a287065c1364efd9dfa0ffa8a0ce21033d44fe0cb9084a27b1a3417646398c7204da89dc4531d0144e60f48272a26f3af4876ce0d0e1a151c87651358a7a4342899c0e72263365c2ca46398c6a18e472585a90a8609ba897ccad1fe144b60ce899c8937162424d8560a257030429a512980d20472893c04f0665420e2849082a24b15ac2b68aeea1fb123c87e51038a06440a891c931087e2b8a890cadd087e24aa88fc0e71fb1447622283cf2237014402683fe8d5714243554fb38a163eca73bce770b2141be281901b20dd44660db84dea22f03bc1f1511586460f82347c6df0d1d444e28885730b7944260778e2aa20714144bc43e9a0960fa2880c4530b7943f619f85930e261bb426150f9891215b470650f784c215ec2ee4d1d891e144468e50f5833601a45f150f38d26399a877ccf9183d41461e59051106d439e0ce8f759eea3802871d04b211d437e2bf85caa1ab0984865d0cb0cd209b2865c48b0dc2129a85cc57b1d85420e3559082a16f0674842c26104d90c6e18d9084a16706742cf8def9bde16a2841d083070542c628190b08d5700bc00e86aaa10702b4051908295cf2b9c2838998a16314144ca50a18aae10ca841c25d1a611aae18e830f0d55420625c84ef066141c60788e2aa09b02243d950379252249421f8ac6925310f422089289c57413471549199b6a2462814c1c105d140862818ae8a033140c4955007870634c61cd8d30a007066c7f84fdb87360e0a7e7c66b0cda1b142d4854107cd3eae7e783e69bef114c6fb8c1e9f373f6c1f4472388a61c8a7c9c31507460e0a7c6c5030ded38962d0848b0a0638942534f7584c243ba7b7cfb71f993d2e6cb859299df33bc33d4f3985763d42798c0d501f133ce1628cf29e5302244104f238112207a3fcc0890ff13c2e1648cf29dfb039c1374ef184c209c2755c0ef04dd3a561578b709cab398c7b04e4f8b4640da720ce650b7d38ae2c9870d18cb19943608c649c3b15241f14e07a1de16526f6c6f70e061c3472590f30b21379e7ed83e69b7f40845f44db98cc609b26dac1b304fd36a60858e549b2f43fc3864d93817a175a6bec2ed1d8a1642682c3cb1a09355e00e81a49a630e9c29a4d2d84aa085a695cfb11cc63a3a68ec33f098513fe247851109fd343626f84eb1c593416078856f0bcd33ee67d8e0099f31b1c336883699e73efc7004cdb99b633a42dd8ce699df1c3c75e477781121dda676d04904e5335e0448814998f02840ef802b025532f62bf85ce89fb168428184fc98cb3f3c1f144fd891613f2631c59f0ad63b0a62fcec10b29000610f800098b3056474a45f1817617c262bc15f1c55)))) (q (q (ReplayFast.packedGroup 6 0x3772228c76701561194414806300c2017c39d859f0eca15ac75e870b1c0a1e1422985c118ce37d46cf8d3319fa114411484051a9603340ae8119021a05f47ad47858eca1cec2b587671fb221043ac80ef1bd51d9639d8767015611943b28855011243123b2c82900be114c4298c671a6633f408c87628e771d9c42b8829013e1d940b9873b10f6380c38686c118aa3f64425473b8112208442b882910a60a8c90d84eb0e751d9e00f80150ece03fa3bcc43d1c551dae4248d8c8ecf02ac23283cf088a10cc00f8015027203e23b0c2630fb91cee229887300c2017c39d8e828d0b0b1420141b183624322228c06100be367c13b8d32836306c4055845108ca207a168c679080506c6055845108ca0b4441481b10d0a1d9c2c4858d00c6018402f801f002a03fc20e8d9f1a66319c6fa8cfd0232352c3b047678b1a162c3b384e919ad1d9e2b490f10b251a1642b884b087a38f22f4c19b0f11114616881b1105211442e185e90ad2161c34247458b4616843f546858b261c5436b868508d20ebc3da8f751f6602240cb879309de1e8a342c43f0ef117a62a682bd088e16dc2b485930e1a155c84f8437023e1f4433c8fb10a1620cc0e8879488a306c42ab8d350aae027c00f8015025610cc2d885b5088a3a6c2b4858708a2342c3b590530f6d11461308f75209e064c0cb91cf0f3603c43b3430b80c631742608c6a85a306c4168830b0b0e15a422885e90d0a1d143b58d0b240d1a16085874e8bd31ef43ac8785097f09849034451889e155c69a440384c60ad2185c825061620a2168c82905a22094185c45310790b460d885690b0a161c16887bd04c2430c2f4827e85a3161c2c285b9089e20a40d8856908aa114420187c504c2380c81c870d0e161994337827f05a20f2c40f884685a30b9c25f82290d92022402f840f0bba0c2c1a386a30d0a0b4474791bd038607043d2825717f112fe02f8b22880706c42b484030b261c2c33784bf04c236d225fc5690b0e164c38586c9081e0cfc38686650f66342c3e18569097d1f0e030805f16ae177424484ef0f8512fe02f84bf0bba2c8e59181c304d9342e2c382630f55100e2c38585089e018c030805f0796100c685881f2179352e26087c09093017c13b8d22836306c46a58d4f0b0e1f1c42a884900be007c00a876301fe107408580ef196135c6414921d01561194424801f002a1d8c07f841d01de33f26a7c8290362352c43d921d01561194424843d10aa018c030805f1a9e367c6998df51ae21cbc360908f0ec535c62b48e690b7a09dc26087c70b1221c26a7c1b1083a352e2ab809f212605b469ad09f1ca93066044834290d71d942298758836306c4849881f8aae111484f84308e77018c0308453080e21cc0d98d988687205c2298820836302ac030805f10aa21ac0d88d09243211942c387c702161d8a0d8c86b0ec6022440f805f002a00840d88bfb1a6a070c3e38d030366069427288708363215439d88290156018c02a810b020e04243e38589212221c4232921d035a06c462283431ba521ae044881f10aa1cec41480ab00c6015400a8021243e13a4277887110d606940cd8d4b036606b40d887c70b0e1d8c232921d020e04246b883431831352e055806300c2352c2038d4f08ca161c1554e43889a390a1a1c3410686019c86e521f855634d641480ab00c6018402f85890b0e21c4232921d1a22301469784c1038a34d42968d1aa43b21ec2298854a4371ef422987c8a433018c0308d85080e363290bc5a304c617728a3c6650b46098c2ee86f70876451a90acc1d098230fa909c37707fd484613282c504f511f623e84b8a2ef13748d945f1871217c2169c15905a544f62819176807b02d401e4fe7888a3f9a3f0c0750fc1198602c86609feb0af47fa4dcd870e373289cc361007201aa813c071204d07b689c81918b4a07b40c8913ca2731bdc381868d1c9644e4176504ba11e098c8254e39809e38e407d520f8afe172c1208cbca41b107c5d84eb7818e3ada905c16923fd4826131920781d6413a7e0c51f1f81481629085d0a40711847c25201846a3c228ffc2d9015d3fde7fb915ea3fb339462181191a41093e10b8215049e077a696c0871a5947ee03c807d086d0e461c883b2800302d400051f98c5217b244bc2c7112d47de548843d152947562268fde8dd71bac547c2bf23a928465088a8e9b4712646d151f1842a085c12881de9c830b1c7208e8e83e707440f94fbf9d7a0b1c7df51a588f614d2375c4e10dd646924bfc06906c51bae8eb897f0dd541e60e891bd20f213ea4bfd1d712fe3af438b869312ce457c4ba46eba3e21baa8fac26323d525fe4bf8ebd23e743cc38b51f194f228f48f7c2c70f7f065c3df4e098b4638228d2d1a513390f4619483d107fd40a62828a3a9ec3064c74749b78a0a29da4bfcebd0e1a285439ac66523791cc60e78f608dd725c44bf89b713720b1c2b9848f0a2216fc39787310e6a199437586931d1e40a426251d3959e10f45714da38a12474a64fd1df0a69326e64d8da3193e079c6ad51ed8a1214d264dd1ed03c607a464d51ed992607946a951eb858e0ad2698c5091a6247828f4c0a102e5479e21e8a6ca3cb0274052825ca3c71a4c17651e18d560e0a8efc0ad23bd0ace0e882b2a3bf028c12e4c37807e30da8eec18303b9476e05080ad2351) (q (ReplayFast.packedGroup 6 0x3bc49d44c985921322419c5ad0aa247ea417c19b1dbd20a62bd9172904b3afc8df4087810e085a410c567057e3e3a40fc29d23763b8a40ac19d0a711fd600d8f528fdf066c29c47eb875a48023f4c05700b201745ff47e58ad6141c89b47dd8ace11142db47d78b6216d410947d1a036314a3e3c04f07f11f165458a1d059a274a3e1c23b03bd1ed62bd81b324211e961ce83548f37031c24247958336065c4ae478b806e01aa3c4c1c51a1d1e160de81b905163a12087c0d1021d1dfe7108fa08313062478845f78bee40421b3c333005a03e21a7c367069d1dc6019806a8ed73b0c2b8856f13b51d9600c8764856b099415a47678a023b0a258c07300e232420d3c4b1034d1d9601683328ec700bc01691a28d3b1a742ff4761831208dc0db431587460c541ab43f387e607bc25c475d861e45b23acc05900b609fa3a9c50b1e551d1e221845f08651cee11f81bc8e6f03bc85645398e6e14e48684737a1da16422eec0f1088238aa2dec387076d069e02881a6863b156c2198437063a45b222bc457013513262bb8e510df5128603c80c71d41101609d812b003e3ea21e6ce8503750d0e26b8f4c8657048c8fc806a86170e3c1848344860f0bbc2db41b182be3d3a0bfc445105d01560d984c88047209418581b1004601544298e19089e0f3202ac829065601540858023080902ae6c582771b890156011832b04ea017c1558d2080470cac185834300aa042c0d88853089e173c16188290afa0224130827d0ce2199433c86c118aa008c40a8445079e10cc08f84030f9d008e20a88370362214c22785cf0efe429c22382c30156008c201811f070610d202ac1b110a6113c2e782c3105211542be82750112015439b874d04c210543a9843d079616f43a385a30e7604b415e84471ea214042f480e901e605fc13690330a02384425084f10eb905fe2d183cb04c215f4331866b0cde19dc2ee86c504f6100c71d817f02460c1c8b345e98bd23ae239dc7530e7a43ba2f4d049183d16f605482dc86870d0c3a745178a1638c2272c2c322d50d0e195841d2192042c13a834300c2017c155840b97f6070c6844343821643942268567057a16dc13a805f002a00841558d03096a0692195c09f02e60d0c227830b06561ed44298829080a06c4030805f05ae0a8412f855f0112102c3e787ef1c0615bc903870d0ee21b042238c550a2e1f5a205c829080a06c4030805f05ae0a842a98839013e380c25e870d01ce03bc3328fd9216a05b474784470336065c2db88450a1a1e6a202c76308161d1a195c343089e214c20e8421088a13943b1856f1c061d1c3868263080a1994136832b03361d72272c343089e214c20e83cf088a108418581b109ca1eac28bc56700c2017c16b87ef0542380c2b7825f0e1a481c36e86650ee20af42db85011dfa0c7c19587e5033612b2272c343089e214c20e84211072098c22285671c0615bc90384050e1a0cac3328e8f0bd20af42db850b0f450f3604f83cc897b15bc6db445189e61fe2205c2630b4615bc7018db70e1a039c33286c11fb23a3c3a98193087a0f2c82e8e3b0e0a1404251831f090e12e43ae44058b1a36dc20e80e71fa90f360b982f30b9d0d0e18587b5013e41b40b9430b861612f40d88451068620942de88291c061c5436b870b1c0a1c34332856f0b1a018c030805f083a108415583cd08a617043e082c30a1e0a84863855d09be1fa47408db71d1e1e2c073819b089a21a419583fe879b1fd44398e8f03361394437430b897a06c42288343104a16f4414858d0156119421082ab107a380c38586c91c0a1c34332856f00c6018402f859f08a617043e082c30a1e08b428b82a104be1014260830b1a5e102c1bc815d079a37cc05d873b023209ba39dc7370cc112f61a188250e7616f2202c06300c2017c6cd8d11097a10142ee473b868609d476b45bd9052380c3858e050156119439d85bd10791cee41480ab08ca20f4701870b1c0a0224031806100be114c2e08dd31b1a0b0c6a582970f8a13a43d945bd80c2114c3b585c086871144414834310aa214c2de8c19003e005420a80fe8b7b0d0c3ac834310aa214c22888290b7a03bc3c488408b7b0d0c42a885708a202ac23281b100c216f404488170e76331427590c28e770d0c228859b10a916f6429859b013e018402f8297053a05b43b082c30abe111c3ee8433023e3f4415a43438b7a1cec228882900be1d9408580890ece214c2298343082a212c077859b195d1d9e39d8765021602ac232882900be48743b38d228ecb16f439d8451015611940d88829013e018402f8795243a35c421087c7219205b422687650f0a30146888d2305fa071468d478580c2017c08c8c4505e60a842af92128ecb21ec2ba806300c2017c67b8ccd0eca0bcc3c282a08f2b02ac232882910a6486c864809f00c2017c151829d02da157c69a45bd88a220a400f801501fe16f490e8789882a30622dec73b01ce02ac23281b11052018c030805f10a621ec2ba87650ece1f1c3f78eb90cc638142e085bd0586143c150855d09be21c488988748f0b018c030855d0fde3ae43318e050b7a143c26084df10e11d9e13a82aa8ecb017c3b290610f8d1d9643d806100be0a5c14e82c304be45242e0473b8eca20a2228c0ab08ca20a43b384510e751d963b1886b10a51cee02f91fd10d6) (ReplayFast.packedGroup 6 0xd4c691c3711909346e27c8c749a230b8c2dc851a97b30e341168604843b31ec0ae8c6d02b208725c3c99d18ed22be144811686930d240b08c7b170e08cc59e852886930d7c67e839700ba089c039809b0c1638a43538d11069213046398bf304ea2f646368407001e06c21a4c073044e0e5c688805d19fa3aec320860b0d4e0d7c1a48c6d17b222bc6394d1180ba33f430586a706be12ec1a48c6d1dc6045c13480df172e3ffc5f78c709a170d6c7534d018c82219267ec0bb17a533de1ad8f68999b02e462e4c9186da1e92647c0b917a5322e5088c7a98d7135c0dc4c5d8a6631da629c36d1c3d0d262038348983314cc6414c1184ea06da5ffc0c518ed2f6611881ef037a2e5c6384bcb818a3dda5e4c4bb1792320c11b8c75046231dc11f8c8900b2086481786cf0a3602b42dc85bb190e11ec2324bc9846e31d4039823118ee08fc6448059043202f41c6860b0c061a2431485190a3613e42dd8c81190e10b46379009001b0ac4093400982ba016413b80070c0a3ac431e800d0369001e003800921752f0606e91b89777320418a8c7e97670bc479b4bad86be320c23b8c84975301cc11286049733404c1c48387071a31fc6408c89099e0c525cbc1c318f20a246394311862240025c9c52d191108766168c6e8313086410d821d044231d4639818919112e2e0e38bd2970f0bc463c4b69822a31b252dc6bb076d295e17e8c788d5b0d7c5e9400b933a31cc0c080bd0d5a1adc37c86a10d9e0e5c02e835f0776002c25d9031205a31d411e902f18f6057463681bb08ab0a2463c400b86be0e5c38486010692002c640845511ee321a329c2270ca52756117825d03ee27546398c7103862f4a508c28518f1275681884e7055e31e24cec1c517a523de8b6842d005a31bc0ac815718f631b414781148017002c11080bd071201742eb48af9efa1c7a303c0af1f82181c7c24897912e31441af8de8912f0d6c1ae8c609123141c4ce47c58f8a296c1628a0c90fb282c54382c514ad21ce43989d1059a286a439c2c9058e2712437c7c505920b1c4e344dd842a22bc45f4215912e2282108c9d5142107560ea81e703c6323a0eacc8b03ca3402080c10101d603bc47b4101912203c443e407784ae01dc42a4097875645dc26e802f06ad01de2b18257055e08440fd807703aa025c2b1856704ae040460c8b971dc62d6c10a878b883a2ec210ac53302322ebc05d8215176109664398bca842b015c23c8bb3071609642f5821484b32ecc0af80cd00e6184c36c91d1109e0894111822724322eb45d48bb5075630d2080c147020109462b18567083908562b285670f1644e41ac832f1755084628585af03aa158c2b38257055e070c5c1821509d24832102cbc306ba2ffa0eac5650ac608141088b69075e09441ac83610a5a075427a4251840a095c4378b690422159481f809704b2094412b81e10176158c2b38ed30e0217fc157900f18321af408c83b716b60e147bb4b6984ae158c1578baf1d5e2ec2437c563055e2d1a325c30508e50406023810088e716f427c86b90d5e0dfa0eac35903c207dc5fc8bbd17322f041af822717722f6426b8f930bea2e1c5dd864b02f60752108c2570219081612b8205021b158c74a40978ac6095c15780971822006412c810d016608445a3410d803e00947838097182215945f78b71006e096412b81e1005a00641c285650ace03f47c58173025a2d1c23383bf01022ebc2ff86bd07760d641b083351755025e00f802504b20944057810d08e6304412b8563055e15945f78b710a662ebc05d80cb005a0064015856704a2314c19a8096821b036c00f80251e0e0e1412b8563055e2da46088bb10a662ebc05d8057019616b42a685af04b20944086817288e7304412b8563055e30645d88533175e02ec02b80cb003e00942d6854d0b5e0964128811916b6036c7bb8b69070a3b1c086c16b08f204b47e1815503f62e5c1708c591751025e1c285650ac6091429684f510de025c2f5878b038644e41af8b8709ae2ee204bc5630aca13d41c286130d2a1ab40e18b93012e0e8c26b8b8b10322e1a04bc4bb0a9e153488c8275021a025c0af815d0a361cac5e4835f08e52f262b2856303362ae25c9c4bb17822e4c78684d7179121be25d886f09ae070c5aa4c53982200dc1c28359184f3bbc0354c198ac60abc5a74c1184ae2152607c563054e2cb2602cecb076d085681881ef04292ffe1978bbc908b211420f8bbe96930cbc5a44845809621125fcc5650ace0cba5ecc70116912f5e05d878b22722dda007c00f068924de44380ef126d225e44b889881c303840954a8185924702525c9f714960b14540482388822b2a3bec77d0882208a5eac07700f63daa5b0c41110bd2d7e0f381e519712d5e2be810b20691cb61318ff68cb314140f9872d0cb12c8e75f8e8e943b28745918bd503c62f62591c1e503ce304257cc443086d28765eb8c0f03d2309a4e9c19b1b2e3af24d6c02f005a09aa4a2c50b1ea124ee22691cc91e3140c86a487b8b4e1fba434c56510d121d62b18567083d21ce1af8bc490df21bc5b08b5f01763c32438c0bb01722e8a437cb630a662d62435c19b032e26b2434c2050341151e2a3826c90af3c540d248558ac60abc59648538a2223c240ac5071029212605d9138908f25140788af8908b15942b38ef4907b))) (q (q (ReplayFast.packedGroup 6 0x6c6071817d933a31ca093c0e318e60d3463f806718da01646458235045e322463a84c100e63a4443240e381c608dc63a8073191608c463b8c8f00ce31b402c823d18f6057430586b5047e32240038c8701cb0034637834d18fe10b41c08c8081c7003463780e3005a006400f802500562cf40db81b9099a468204dc01f004a02c467e80af073e320a003c02b000e31cc072823d1822001c63980e5047a019c636815f069a31fc2038c8b0196026c758807307a5026e015809a81cb001c639802b18f603940938c8f18ee08c404dc09b097606e2093cc7b069a31fc065806718da03940d88617000e31cc0af840700b2322c7588ba918ea08dc04a40e5800e31cc22a8c77191e09d40338c6d02be00ac0dd8bc9036d001e0338c6d000e09dc0be8c7a800f267463b834d18fe039464484c1024e019c636815f080e322c065809b000e3ac20bec99d18ee0d3463f80e519121304093844f04ea31e417882e321be0ab2093c34d18fe019c63680cb045e08cc63a8c7b04ee13640d840e5933a31dc0338c6d02be0d3463f84071916032c11a81d7012a3ac413a83b0812b00ac0398458801b00340728c89003e009411a81d71e120394644806718da055c038834d18fe01646458385074e0eb41d0860b1902321c64186a70612101c3568344801b31dc647806718da055c645807100b205f430586d1001a31cc093827718f609d404a80e519123d2464382e5069a31fc0338c6d080e055c2dc845a82fb019c636800d18e6049c13b8c7b04ea31dc04a80e519120d3463f83951e92321a093cc77012a0d3463f801f004a049c63b817d18f6323c0728c8900ce31b40ab8071069a31fc64580cb1d62101c6438c85059f0eb42e48f2082fb0254647802b02fa0b3c22c417d869a31fc00f8025024f0e141c486b0812b0394644800d18e6019c63681570196090411d8c7b18ea0ac404a812681cb0034639806718da03941ab8c77191e05f45e982770c5a31ea1abc0e5069a31fc0068c7300ce31b40ab80cb045e08cc63a8c7b056209dc38f86cd0c7503961a68c7f001a31cc260806718da03941ab8c8f013631dc1d8c27718f6193c63c4357801a31cc5c3806718da0034639817d18f209dc63d834d18fe0e5c0ab8c8b00e2016475d86cf01ca13042e3417d869a31fc1cb806718da055c645807100b2182c3538ebb0c82003463984c1019619840bbc1b500220d1c0348bd281cb0d3463f8397001a31cc2608067023e31b40ab807100b2322c0658b3f04ea09a407283c901363aec30586611d6219043538409133a06d4008817702fa0d1c32180690399026e1a68c7f00ce31b4065801f004a02c467e80af19060e7c1cd8c8718ae3202006c02b001a026c64783b118ed026e006809b0056194411b823d18ea31ec1ab82ce8ca300346a7409b869a31fc00f8025072e0e246448c83047e3ada006c02b001a08f450881b6801b026c63d84d1191200341a68c7f072e0b3c1e9c8dd18e90b3e1a68c7f00ce31b403881570196322c7588c85080e321c02c8ebb0d0e180c3148f6d059e04b41738f24801b0d3463f8c89072e019c636815700e2016464580cb04ea115463b8c8f0ec2180c63a862900190d360338c6d069a0f4c6398c7904ee31ec5e982750c5a267463b864f85e20b72316c2330c33071463b43d389ae0f4a064c06718da007c0128f13019231ec77f827718e50f4e0168d2e869b019c6368059191600b430c838507520e8c1ce8c871902320c0af807519fa182c35e834d06a60d642de434d8c320ea4643806718da0e140af839d190633f464583a3190201d464280591d76190425d834d17a631e426b859b18e6108420f8865038611fc1e98c75038a31c41ff885d18ed18660168d231c59136630c886488ab08c40158c1086af09d40dd40958c5a1a1c328817b04ee074c12482ce80cf02540338c89047e31cc11a8b8680cf115404a80db18de01c406f80dd19162cf426c8c77046222bc0338357099631fa1abcc7300b60e5c3018cfd1831019e457809509b231dc1188c7300b6036c637823318f608bc63a82b108aa01c4645864f0c060d5c63f84c117a6019c4554357812a02b40168356915f036c637809509b231dc1198c7b045e31d4158845501961b36314812689b3267463988af18f1115604a80ad01b631bc00f802502b231ec61a823d17a631dc0e28c72813733f46418ccd17a5025604a8c7b1d6631e204ac0db18de056404a862b019600ac0ef800d18e9025604a81d701b631bc0ac845518e6016c03880df01ba322c59e809b0d9a0e241c38c7f1902136418a46cd812a036c637815900e2322c22a8c7300b6075c04d8025003e0e14358d013015d075e00f8025016233f405783a11905025606d8c6f02b2032c00f8025005632240eb80b119fa02bc641839d073e0e6c63f8c87190216ec04a86b1070211660ef8c74812b33f4641839f190e025431586cd0246116409684671c5d193e1cb83931775075e64480db18de056422a8c7300b601c464580cb0056077c63a817b0562193c0eb84f9190235c46a5809a9ae300b41c283828c9f032c3278d4b8c56049a22ac4551a95353e01581b89a9700ac0db4c8b9a96086401581b71a96353c644822d1915353e6a5821900563c426a5cc73044631d410c802b03bd34d60b08117050e31ea699c02f1a5f) (ReplayFast.packedGroup 6 0x25615d8094823703ac08d9175106d062618c835282fb139c2104171833605c4139417b84c63ab20bbc53b0a6e11047e54171995a12a200ec02d003a03e2094c07d074a02ba093c5b305fd04461ff841c81cb155c2af829a81c7095c17f40c998ce31a42dd8c4a8137225c1b08c5a8133098439b870d1c05025628587dc80cb15742aa829880170e2c0b086d88013085426e82c9059a228a002c38b016e048c317862b0d6a17ec1be80050105001e003800b018a062463b400780162e6404a8c73000e31e41428f3a800f002c5ff800717a6071c0e2800918e206046394009801602845e981c5036e31ca003cc7b012a31cc003807118de01d4640807318ea2cf48188c79099a1624141842f0ac1001e0048c6d02ba002c05880a117a6015c30286a1013602640038c7718fa071c6389089205a31fc25d80648137404c00540078016027c04e8007167a026463b8c7905060a2c04d8b8b18e1026e0c0831081330314005409580162f4c062861880230d6470f400d899e407a005c09502fa02546478bd300ae004410c823f046e08f46448c7518f601cc04c8c83071a026c63f81c718e20604005800d0976146c28c85bb09f2321c640900511ee342c63e400d812a004411f8099048a003463c8c850b3647b427a409b801a02646418011046e31d411f8c89015a02546478bd30686135c63e8fe301363202006c0951a4631fc0648c7d17a6025463c8011047e322411e8359038e31c404c8c83071a02b402b833b06060dec0718be105120a2c636800d0d420d142038c870b9a3c82071cbd300ae001c25d87091dc61a840068c6c813302641bc8c8481932f4c0e38c710302401204ccc790dfe3212008c061012a323c5e98057167a00446418ea3190201d404c8c7f071e0c240e3852b18e231e4644902d1d3a1e5c14482830516088425d84cd18f631b42b0815d0c0a1a841a3871b06b20d746438c8518fa2eb42cd90d8813300446418061073a02bc01484d706de3e1a008c09517a62cf40088c7f0712026425d84d109aa13346448221038e31c463c800b1d3a1e5c144851b18f60a0c63685bb0ac2057464385e30852320204cc09517a640b40e38c70812b31dc064809518e608c4008c4d70021025662e8c8318ee03240318127012a0e341c38c89190208d403e80ae812b31dc5c98c77012a038c63a822318ba320c67e8bd300ae026403986050c7a219413a81270192018c0038111190201f4057823301ca31ea088cc77012a038c63a822318ba320c67e8bd300ae044404cc12701c631d40bd8c7918ee032403180950132087411982f1015e14b412e807d1912078464084f90ca5049e0718c7504462f4c63c8c5d190633f463b80c9012a015c1c283a907460eac6438c811912044469a815f18d9044627c80730fb5038e5e98c79038631c463b82fd01c503262998c7f012a2f4c6418cfd06be0e240648c810c021a8452d40e584ee2da2064c0c900fa3bfc6398c7f17a6070c63880e504ae1b5412940e597a614b46448c83038631c42988b3d01c631d41a48c8701ca16dc1018e8722d903965e981c318e2038c63a8349190e3214238817281c708bc85440c998fe02545e980c90a5a14cc6448c8301c632041d28c870692275463a40e397a60d7c67e86010d421aec2de40c984ae295c8ef40959832295c59e8095045e14a204accfd0a5a322404a8c73098231fc25d8d231fc632045e98c7501363a2463e409b87260d843254095983212ec8188c750a5a3224113823120ee025463f8bd3070a33f41a48c87074a32041848bd303de31c401b8231037205d45f98057167a2e5c6368c7905ee1e142158c6e812b08c400840679d0a06e2032c38906b63cf2008cd3318d5003667e823d046e08fc63d8c75191205740398bd880133b8c003c34d18fe00346378007072a0e3c0eb8c86800f002464480e318e6001c643801f004a1fac5c3400980ca001c643801f001a31bc0d88c771e36320c008806718da038c639809b19160d3463f84c1001231ec0128f0905ea1ab45e983a523be31240e18c810d4a31c436781f71a361462032c01101c631cc1a68c7f00ce31b464580c900ca32242608009012a31ea064c0ad0022038c6398007190e0d3463f806718da032c0498cfd191e320c63b80c9046a08bc0888c8918ea186c2608d0080cb00440718c7300ce31b464580cb048208ec63d8c7502ba09dc787401181c631cc0038c87069a31fc0088cfd191e026c6418c77015a032411a822f191231d42608865220a0392008c06718da32140718c73000e321c0068c6f003e0094008815d18f611e45e98065038a31dc78482f51d8d019623c80a1015a3c8416c812902e100460718c7300ca31ec008809584662e1a008c35700ce31b40718c73002231e413a806518f6001c64380591916182c34481b3133a31dc5d982f11a223222008c06518f632140038c8700220b3c6444065869a31fc0338c6d01c631cc02c8c8b019609dc09380950c0619840bb834101c631cc0338c6d00b2032c0d685d900ca2f4a0bbc06718da322c065866100b2181431e86a101c631cc1a6817718fd004609380e318e6001c643800d18de0d3463f806718da0164645801f09820d5c30286a10c7a26740da8c7700223c6c1a386ad19050d5e0038c87001a31bc03a81d7885a3202093c12718ee)) (q (ReplayFast.packedGroup 6 0x2a412e8089002a00840d1881b0332356a36ac09f02d635dc054825d002a008436a874f17da076464d474f8896016c8a282ae8e8b13cc8ae4593a2ba13cc157805a89270984871440b80c2071c0e08c2488130afc286919c8127024c03540ab880e30fa02dc74f0926017c00f801501560f6407f91fd21923abc02d425f995e337c2038ce680b7017c00a801f07b203fc8fe847900c203bc02d8cc481571144030805f0b2602ac4208e030e2e1a4c17582c3052e1edc7ba810b081502ae2c980ab0926114402f874523fa039c67d805f23fa039c030801f0f663ae413787ab04be10223d9c06100be19b433287170d1a380c17587bd05860a5a3a2c4110045164e3a2883881571d1441c84510b26124c054809f00c2017c0b984110f6609d417180ab1a411ece04f805f092605cc20891fd01ce11448c987c90e5a1eaa2c9c06100be212c2b585931e161c5c3db86931f720a5a249c7451e46022422887f90f66380438b86931eea0bb40c9824509251fe602f8061052e0b0c0448ec5102d1ec61fa8a168e8b0184044874500c6005401084e709da20740d2881b0926066c29687b08e8b1d148c98e19082e43223a2c451015213cc3a282e30ff2139c3fe82c91e511ff604480611fe620723fcc4f320991f2e2c0859c8e8b008c2bf8e1908f206d2341c4170045124e0308c3088a31fe422884e910091146228806300c2124c34187450f6335846a484c11ad51d163fc84ef21ad1a5e1e085348d07005401086830ff1124e249805f08a201843a282c3052e1ec4287856d0ff213bc40181b31cfe122434b47458a1e124c2b6845100c2017c40487b1052e20342e487cb100e1d14131848f0ffe008c3fc8493078220b43fe83cb21b520b6224882c901b124c37e880c90131fe422881b309de14b484a909c89271fe42798808892312442494a11838e3092228c451055d27566aa859b1ab526867e7826f0a8615246f3499d889a100249bcea504fd244603c80ae9207240c65180bd1939240e05a80b71b5923de32e81f28d0713bc0d2462988921002169c15905a60ac434186290249194e2e786530909012602481a48e670f1429a46b98e6617421c8c59f0b46297a115c3a70705036e03d8c1a80b7339c02d837119c9016e6718cdf17d2339402d81c519a9016e05d838b06b20edc02d86bb0d721adc35086af11ee101c6578ee3004a036c659807102b61b6410c822b179633a41d3839119c123de1ac8f6906ee337246fca9915960c8c57244a98912066c25448dd9dc60a82458cacf088224c2457cb5f000d22ae221845d08692296039821b0c0910ae75f81cc884f10ac7f4842707f5228e8be89b30a0a2c6a44bc19b111744bc875487d803a30aa439c2bf1261219622f907490c7028c0b544df842a137a1a2c34505d5217e332879a8d0b1a1481d87b490bb2a04517483d8b9e1b5c2278e808fb7244407588b08f371b4c34682eb09ca11aa3cbc90301d622923b8c1b9206208c410647538f3605aa38fc71f01d620f238fc8df01e2222a38dce0520451c262ae829c8e0b0384723812a8dff098c368c19b21951b3e13190ca8d9b177448246b58b6a16cc18e84b88d6329b42ee89128d5b33bc8fa46a581e203ac454422985760aba112c229044a35e2347ccc704191a2e83d843084e34124138468990e621f2343c12b086d194e0638f2c8ca310f488a45758aea44020f9c50503e5193e1c6917a8c3300ac30c464b857a34b22ecc4411f7500060ac800087670e3c1d9439d86da0e722a7c54f0bb107fe1c48cf6834f07fc7364187830e069a321c0b30ee1190612b87528c07142c301463d888a3f12258c06f096118ee0618fa284d309a48dd424f8576093a317c509210118b62c08d0c8c370e146e646198032349a30bc507180118267458cc88c070aec8e7449b84ce126a1ffc30d062e0ffa1cec39d0439180605f8fa28bf702fc7bc4319809a39ba14ac0f901fa013c7f3410f82ae043a146c02d022a0a3414a83188667012c18783328b7708ec7d7416182c216ec304409b912e026c6f245e3a146373a2ecc5550aba06222eac23d03790b3e16782168b8f142c4104265858a0992249c489092617522a5c57b1cb9151e1b8879e8a7714745fb451b88c63e1227cc50b04ae0b3c8e744dd97ea1a3c73340558afa0cfc02a426584ca398226cc4131dc6034c06f885e820f04240838e9289ab159485f44cf8d9e1462266c5671fd911c616d81208137026c6f84461a23a3d12071c2bb01c5116e36e86c1094e169c7f744599b4a32940f28db088ab140c283897c885f3e5c21a44098b0e472a1e9c41d0782107a1d8c3f51c6d08762418e6a83ab08740ea8c8c87473e9c43143a1818a05ca1c9c9ad06310e060d9810b04fd046e085811a86fb098c138435784e632b4310434d871a364a14ec29b053a08f40334349847a06fa11bc2370b9d0d16345827a8687066c18843418b46099438243118e0e16a4370866d06210cee283819d0dba1994188c547094d0bde349915e85e303bc4d042cf834206942858ee6853312242bc854a8517098c88542838b0a118429185ca846f0bfc3f585cc843b01fc0ea8cff03d2344a10ac3191c5907de050816a83df24dc07880eb11b5075e05f808e836f16142e741b59e7e173a0d8c23d05b906b616282cd14d50556026804902a9) (ReplayFast.packedGroup 6 0x39ea1efc3df0bce20242f380a9152e12f454e46ef83a244f225ec5c7084212f4377876b0d1a1c347018e7f155619d416182eb14c51dae33290568ddf289c0ce856f223e3d2a25ec98512ca447c25e45e787be179c491887b1241179e2f38275152e02a42b383390dde26344038aaf216e09845ab46ef8bce09d454b80a90ace0ce470087fd0e1a1c2c33c866f0dde439c4b946ef84ca37ec4c281d11559179e54b80a90ace0ce440985e708be1c722f3c955137e20340ce8edc87bf1bbc0b780a90b8e0f7c2f3876b0a0e25cc4c68cf312c91dae5328ab919e628a22f3c3df0152171c02f85e70b521bdc336870d1c0242dc4c645e780be405c55c43df8152171c2f383df130e141455b45e781521ffc2e3805f0dee1c343b585870bce29a44018ab48bcf380c2f347ff80be29944ee8ab10b0e1ffa377c91d0152159c19c8a9707be2a5c054856706721bbc40b85e7155d205e02f905b00be41744c6476b80be1dac4f046ef80be28b482e8a268db71b6c377913c902302a4490843f01122ac2406c9e11c06276a404c91d087e2a52403ca2d14d20b144f04805952e276486a8a9a893b345c68181c717f509ae3b1826b0939200e02f87ff8dee1e6a3fec9bf21ce25923fccc2d22a11fae4d6821489bf156c2af84de8f9f05a43c447c988c61742254c67509e9036e65684a8802b005406d47bd802a244218cc015063108de00a8236825300540944607802a181a3dbc01523411ece00a8fc68f5700548ff47a3802a482a3c9c0151d6d128600a84a08f1300547e04777802a1faa3a7c0151f851d3600a91b68e8b00548bc470f802a3c2236fc01520151b5600a8f068d0700547d44625802a3ef2304c0151f59094e00a8252815f00540574031802a00c2237c0151bfd097e676908e83e700548c340a995222a5c0f9843b080202a451141f39446097c0f98a9708de189420080a888df15fc28d856308be41d414c812b07ae1c1214cc45f0e8e462421a41f384be288c0f98aa1088e3f744c184e708de2a8a0f9ca2303e6059c8fb860883e7288c12f8683088e07cc14c843d1fba017c27383df13021c0c36f8bf515310a662738aa707960a620f9cfdd00be29945588987087a2adc28285a90cba09240cb81f28d0700542bf845f0f5e3f0a2f3ce0b1309097e54886d504be0f7454b8a9d0802017c38185e70e1e0b5c33a86828e7b23cc895808e8dab005412f816723ee0af42238a970daa161c5fb851b20b245e236aca9d0802179a341ce7f1531097e12f8a9d0bba2472200c50315350f76220891c84bf288c12f8a970d0647dc20083dc8d07288c12f8a97088e142c15f85b7065e10642008bbe84bf288c22f87af20ea2a5c36a83390e3a2b9c3418a9d15262a6c2b7825e8e3b00542c38fc28dab00543d7845f0a9a3f0a341c68300be1c7433b8a61153607446fd89d88d07017c4c68989217225521eec9810a0e017c38190331f361b7c0ce83dc880347dc02f809f1526098c200905c8ca703ac84c4625888210f448f46099526412c46045e780be1daa27cc19b0912098487b8db88533098c02f8ab3154e43ac336829888df43ac6568bf48803128c703423983be1f0c11c85cc87bf141c281898a81ff03fc310425f84c641bc1ef904e81ff23dc37240a980be1c0c72590ea813f2a948c18ab8811315fc2228413002a117c3d7865300c7117c2e54061952203c448e405f8b46288a02dce7108dd008e09c816a80430bd4294401f97823b8a00ac05b09f2018c151801522ba13ac855808909e2433200ac02300b6005400f80a909f2158c02d802300421124031808905f216dc200809f21d1008600a805b003e03fc04480230042017c030408980c6166c27c406380c613e43a2825f0045018e044802309f2104c3418062804313e40108015034a13c4408406380c61d32192c3030649017e02d805f05fa47f22c9c5370a82179a27cc09f1e4613e4044809f00b6164c40b8e030e1a199401187cf08923a3c8de819b0f26206c2f8c2bb09a9164e66b808900b6205c701870d0d82419c3bb8167004513e604f915c88a30704594440b9c5217c204fc02300b6102c15d82570a16133404f84510c12018658f8060813f016c27782bb013e00542258e9b09f1102e221859280c30184205862517ca07045f346258386071c66145938b26189400a801f01f200840cf805b09de14c43d186d50e7a2d347bf8cba8dab016c2b38f888c4b005400f859301f200840cf84ef0f46102c39e84111fb1164e0b3805a88a3016c15d801500423e7c860440b80c232d45f181c5197110266618be7038632e2076c0ed1955097e02d801500be47f400f80a8811b0ce4046406399ae022440b805b013e018c02f801f002a03fc01191fd01de059c793825e8153059c07c405b80b63b3405441a3888a3f52054c1a3015109767328cd88153016c054825d10aa305c2058bdd18710976204805b015207140e1825d021a2f72204c0a900c22e3c6a68529081635fa0d1c021034600540d2805b09e20aba0d1c0230152068c20480770a511026204885503460ce431244098346164c02d801f0042114408c86d504ba33647748fa108120aba36ac1a300c2007c20581c51a9a2e3c665850b22224634774445180c2017c3c48d1883471b540d1425d80c2356c0e18d7e834711446bb8249013e))))) (q (q (q (ReplayFast.packedGroup 6 0x332c08c8d0e9313262461249a99ac20d7c6b249899b2a0d846ce497b85b2181a269c97b184908562698214930f3e740e2897b9b2a0d746cc4977814205b24adc0350066001a2f1c5e312b643ec620496f880e37524b4cf65203e437a4add0e106b630f2172c0ad05c925668678dda92a7359462081c31b11191632281cc8e0f1c1c3708323094a151481940f7865a03dc0d143df94de298468e8a748533161c221845f00c610bc1d3838307be0a624a8c56f21f905de0bb8ec2923308fc2e649178a0627aa48acacd087a2b821f3c54507cd242e2828c5e9053123c2888828916b142c821408797aa1b5404380ae88fb16d42d9847c912b27a42b048878dda131a406c5a11f1909961e78e2702fd026604c89ed01322344132809914510996443880d0ae2163c385866f0e1a199404c8265227e25ba443c5710b1e1c3433280991d56221c8d88acc910f15c42c7870d0cca3aac04c85c707022bf2406c5710b1e1c343328099101a44fc4be480d813215c42c7870d0cca203454291b11d5629fa406c5710b1e1c343edc6650703066c842409981320e0444d44bf85da122e075848b04e50e061c0809922d212fa3dad1f30b2912fe3da84bf0b2a1c5c3498e6712b2295c4a844bf897e1ed42ca87170d261c3433287db1d1e399c4a847db8b2a1c2c386819709de13844af895112aa15b42478069228e256c18f833f08d91ed64a985950e1a19948de89bc897f12fc2ca870d0e2e1b7434987950c42399c4ae44bf855a27421c0c099070223f450b8e7b1381122e0e3811c87030e0404c880d2362261c88489e4870302644f582ad8916140c0cd8cbe84cb15c48428e770382458204cc2650132262415685710b1e1c2c337870d09c219941c087db114e1ed425f47db910e1ed443f438184c215c44218381021633cc483438184fa09fc16281b312150ab62b8858f0e161c4c376870d0cca13843378837116a1f6c1568915117615140d9833f098d0ab6130884302162462132c099055a203427784e10ae2163c385866f0e261bb43868665070244fc48b889512da09944d44917891e06cc3da84c712ca0cfc4b4488d97e61cec29a43818ae2163c385866f0e1a1994130913f12ee22341c0897a901b159419c42ad922e0264277858d09c21424156880d1ace46ac6c58bf3037a1cec8ed480d813213bc406498989de026248bc1931ee922e60e28da6813302644c485710b1e0984385866f13ba09f41628a36813315c42c7870d0cca02644c48917117126262b88a62813315c42c7870d0dba199404c8a5b131102662b88a631172171c04c4a638b1e1c3436e8a5b8336188204cc0991505295e0778e7a922f210c48b4a2f83ee1a0a515c441110124562d089151175026604c8a7c922b123c87b48b5916a210c48a44bf897e233a514c4bf125d289e18b83f88c3300b430c410780b2041a239c38708e50d36110834c897f15c425f400582b600124b7c2c512dd285e075889a902f142c266481390260e0c7f4881693d3157c070874693c30c8c46449dd93d62b4c08588cc93b700b41c14823904624b24e6c92f08822b324dfc56f0ae227ea437c5710ada281a3e2c86f0f89247e48f8ac891ef15b447b498ba26a2b724c4d13f12f1261e4f4843d13c9261615582fe92e723f421f89e8924724cc2208ad0924329b42208912923f110449541618732058222ac45522062a12488c9e5088223f247bc56f0ae227f2345c4430d1520b6416820e8d17155434548f3817e084a478c8131fb123764c08505153523162a083e09187065c7ba487d8a0a24ba42fc5a30b4225ba345c55b08be1a2c0314495a062125242ec58711b9212e16d8521024111be194846e89cb139456f429d8aaa15742ad85651dca0a72420c0a11f4512560dc8231041d11be24a832d08dd20e60508e9a905b3d1c10944e5887a2b2a175ce8109ca0baa40ec4430b6d206e5868b15183e2bea3fec5a30ff903960728066902f05fc1d28813879e1114408c68701aa10da406c58d0841202616d83bc8f6f159c1e7856088df159c23787b6877b0ef41e180ae900f0f541eb8383025610d2024c20f0092084a200c401152d1f1e3e383fa900b2b9c37b4461879e1182401d06d075a2fda3ffc4411a0911862b384608ffb168452a4271879603c413883e28e6b1d342b043dd87ba2a42368c2b51539179e746816c87bf00b409542b5835a288c4178a96835b022454f40ff859a381433b86fb089e0ad408f817e815302a44e680a9035a284a054c85d058a2a044f140898152159c1ef857f011203fc15182d720da2fdc8b886750a4e14b43b58f1d079e1c1421b811b90fa45b207fc11b01fe1004402418f831e077208dc0a9152e171c4c089d9227e098433486630dc219bc5fa88f10ff903fe4ee88c31242046c554408987be022436884e70bce03fc4b284dd1455179e509819b0d9e299a07fc7350332092407f8abb04c6179a39ac6ff13151b460448a651452261c12482ed0e6a1a32044c3df0112139c51182630bce1b4455d45e7880212a6244819b2161022605485c707be15fc5328811145224840448ab1118603ac2f34089815202241efca9d09520f7c54b80a9012a2764873898089530f7c16b84a88ffb23145568abb20ca39823b5c5671c850f7e1ef88c08bcf217c75c43df953a0f7c51184bd81d6) (q (ReplayFast.packedGroup 6 0x13bc284803100aa16342ba91250b1e1c4c376870d0cca0c7c5798a3f15b62bbc54f8e8f091e0cfc26381c308d90f7e892858f0e2e1a4c3858e050e261bb4277803107be0f84284803100aa163425f8575899a0a76157829c87bf1b341ef86ad22be28d478085748d9b29dc8af8a3a897f44941f08329063e13bc01884be8d5b457c51944bf8892163c38986ed0d52099408f84bf12fe1ab45198a391a3a288a25fc58f0e2e1a4c38a86230e1a199436686ad121a12fc45646cd917a287c904891a8d6310847f3464d985a12622c4c9b712e912661578498890f1b0446243e187c2121c02a858700621ac42ca87150e2e1b5c3498299124a0bac563448787c2015424382991251121e2c4850d0d9a1654386870b0d8219342b783cb1c760c7c25c8487242d1936838892687c344941f085910e2a1b5c3268ac515a22b1c89d89248c9b44941f085910e161c3436090370b12143432683cb1c760c7c25c8487242e1b32326c5dd124d0f862c4873d224a143401883e109721ad4243811f0c9a1ac451886ad15a119362c7870b0d621b3435687090b6b0f2c90b43e18e7a16d401883e10c9a24844918fbf1461193618f91250b1e1c3436080310d622ad47df8ad087c344941f08921139a208c49184410a22463c48243e1863e163c38686c10cf20f8471d86b107921524326870908fa047c8f5473d8b12368c28684950b1a00c427782af083e46b2384c5dd12810d8e5208a25148a0cfc39083628c9b41c448345898b1a193481b841d0b12317c32fc0fd0b4222245a8464d8a1200c42b282c1103916262d39165221241c444044df815a0b8224cc55b0e1100c62778030847723c47ec8fe7061e204a018c055093208ec01844998b161264018825b02d9126601882fb0aca142440e447d95f21d74219423b8a5a2fda0c7d14f142d00c6270803080a7162439c81db1c1e063c05684de806300c449d803100aa014c28682bb041e085c23e8bf7100608ec341447d88fa14340ee447d8a1a15945084053806201542c6805308fa0b5c83688031e3a046c24c906d100605a423c884b20ee277223ec47d0a12077223ec0310a1234c452c864c853b299c14e847c8c9b23c4793863c80a7014c69880310b1a126621088f083bb25dc7178e6b139d02d68de8ab280a700c417c8509099900c601880b500aa16342118da300a61baa05ac031016a143415d81dd041d093e8cb915a83bb368c0bcc97703bd02d6284858d006201542118da303ba014c173873d01fa326c08080071982334c66c8179043602d4126865f0c9a39ec7684031932e142412785650972126401882bb041e38c43e184810a6900c612784b90932077407e8031003202444b94053909606e44ee4031849e015425c855d093200c442582d703722172018c0fd0972125c24c873d00a600c43be878318c620fa127c24f132f0af42b8424f8a12453c4cb82bb049e083a4cbd06b1c72453c0ee89738b1a107c64d810119b22fc40e38cc0922303ac46a48f5920a03ac453423785ae161c11b405580aa475c04c458b8b1a1baa2b8c5090aca463202ac0550ae2279402a8da311ea138404c8257037616342c548f580aa15c4461898e8ae301542b889111c5603c447e45718ae209842c8870d0cca413c07884e100aa368c0dd80990b1a44fc47a82570b15015627780550132255e2c6864104ae1d842c5c2ab186113de2c8870d0cca44fc8a189730a863b0a02ac0990a12015427b85950e1a162c47a843f207a38d43ee458b8b16264a27bc0550b16165473c8ade80ab23742ca870d0cca270438986ed09c2265c4ab856d0366264402a833f098e13dc4cc49c1a27e46f44e04adf832e44fc4b98fb495a7123c7a0458b8b160264284856508923e222c5c4e10b1a0aac2c587c99ace310c0e38dae8b1702642c682ab0a1215943e48c31079a162c0de873b05b214d423b85d0957700744094ab980be2ce45e3835f179902a653e80a9067e1f1255bcdc11b860d7c61d4ab5946238ec51948c5918a1bda420ce3b1321093e127884103bd1cf604791a70e7925fe53a8a6f14c222cc19f897e956740a44b34ab1888610ca557c53119352ab6295809a90fb21f447a47c98ab612e41f58ee08caf094c7c887c883e3195c0f846db8db618820aac1551e692aae21e898e810f142c043451d8a3a13a48d44aa985b20ef47d943d188920f42076c1b3021603b2553ce5b20cd2a96408916d1fd210ca253c33f094d2a8657b8b01067e2a9204fc9c3013d2a562d986b5097201e43d94a83874e172a48cc5871dc60a6a0dfc1bf069224624edc9db02552a062d185a114b929fe70781a90b9929ae0d18fd906ee108252fc8af196d22464488aea898b12242624a59a34e1cca525d02115e1287605681be83ab075408c8a1c939f149429a46e794d63782261ca5914bd129e24484c30dce129a4e1ca7f15022bfa3ccca4b139e0b1c16489c28f071e0c3cc4a8186462ba253fc323159d164e28388cc82ef164c0bb4a7d95b6279c1648a6e94d7312c1ae8de294d345542194a678a1212e2532c323158d298e25b84f494b7226c0d988ce94af2f8c0e08be4945311341974a178a12126425c49e993d23072508c4491c6127a66c2835f1b1127764ee90d3182e07146ad49dd9afe28446a649d1982e35d41af8d6e84bb27440e2825c93a3) (ReplayFast.packedGroup 6 0x22e461d4783989a2a723bec0cd17b501ae4ad806a8ebb2af4561851115811d660cd819712f11d3e6d98d91038a312a3a2c051009647c2141c49f05051cf62e381a081b7036c87547358fd638b2395c19d04c630ca1cac395230a2062389c7f520091a7e05082dc872b0e1c392400f8c261a7c2038395001e213a0aac20902a91c2e23c812b15611c266698c2f0232345237ccec71cd51bc63b08bf304191b360508f708313026c2cc81888d6b329c6b781e91b751ac62ea873b1cb103b64ec891d15222a640768a9287ff0ffc1a9439787320e5c6e946ad9eca407c2e5468b92b231121efc3df1abd19d62c382d7049d195e2238a688a33155c28c464d9b0a0e546c6464b9f923b2410946238586038a30cc7a506aa407c64f4609a38e46cc72c45db91e620b2196c5870aca12bc19645c58a1215947c443179eca0c541a983170861164e2c18bfc8b17065c1384589879e159c88e9140865b0cb41f583290e6915d67268136824710fc091456b934603c447d45418a0e42ca11bc2bb046d03962c1856301ca0a5a003c007115e07a466743ff803a0ffa29cc02b04ce2462291d19f22b5129e0ce84a68a33156c2af881e894b1a0c1094499894a150424c86e289f72aac4c944ad84ce00ac2c38e85090d12663628650891b0c8c53643db82522a0a13ec0bd0172310212ac4630a4641ca0d7c3db178906ae0178d5680870bac2c6849f008603dc25e903f04ae0d8c16c81ab0b0a171455484f48357142c12b860704aa060c11c404385d6163429c825701ee0d8c0c982c309f615ac75e86fd0e561c3438583990dba1994337862113da126413091611de243e470684ad0eb209f40d781ab0086033424685190df220d42ed4539893e12f60d080f689170aac07143bd89d232a44bb8e2f077a14947d942eb855a064c29c85031eea27b2156c031055a24ac51b84bd11990ab63f782ad0aea03dc281848b15e6161c56b82eb1c050ab624582ad0aea16244998a3f04c646442c545898b0e16222c5c911209d122e2c58ebd0e2e1a4c07b85930916457c453448b9d7a1c54311870d0cca15ac2458d7c8b27285476780eb1165162e07b858a855b0ab44978acd0ffe2b5a251c0f104e6128c7d5458b9d7a1c5c349891322be24122c4c567079e1a2c44a457581ee02622b8c8fd01e227920bbc0f102ed14f651588c88a77278446045379bda14dc2a1904e87f7174409391a486cf0fec3e3836707f1097e077825e84cb1114132411b874a046a0b0c22d02c111ce18284728323169c0c8448785ae2172138c44104e10086119802087b70d745df40f7890e03dc1ed880317ee0af422387450eae41621edc031090e03dc2c683db0a16095c654864b06c60b643c486071552161427a43db890e0f6c07b87410a37058c3c443db890e03dc1ed87410a76161428d84f68a7700c457387ef090e23dc01880f7088e0f6c161874105a2047c24a846309ef058c3d54495a142172a168c5910e1a0b4451b43db8e8216341b185cd0a9a0af4223865681ef03dc243860307b6200c425868287b7255c07bc03101ee0a0e57387ee81ef121c018828301ee14ec8908ae70ffa3b0c2d4853d0ada19b48a189ae81ef0a0c01889bf006203dc8908ec309ee125207bca370b22098c386866522860f6c07b4283890e0a6424387410ae20a0c3d186748ae300c443785710aea065c0bd457591f24824449457192d6230c4e244958b4625aa243c487092a13ee51f84e58336465224ac48700622baa243c487092a171c24384950a16059c12b858d016a107425fcb37174a071c5be4495890e00c424a882f11ea274a24ac09509291266281838113d9125648f88851d9e24248388a42890f00c4243849511221fba24ac4870fca20bc4b3448780622bac01889951d7a1c343328031237a28da1f0c5310ed50f7e609835d1ac10f6e47c884312b90d8e15e8984853b21ec4c5427994ca2b720f9c885033a0402089c9ad063503de2c9888e816b0af4852403189c213bc08983df0062163405a85c71b460afc2848495235d02d602a83e10b0e0f7c05a91d50c321d5c07b87b3152a1edc194874c816b16341f0850900aa161c1ef80310aca429405a84b90c9a1ad205ac11307be16341f080550b0e146c8f08595063e1c2c20c85650a12429442581db03e609e42e480b5122a13946b9856d091e065c4b38aab1cf6485c1ed899e816b00c41f080551096044c6d185870a360c7c0f982c3037216342ca87170d260d5420c80b5048a14cc1748ab90b12317a13cc44704f107ce6d183e100aa212c0dc85870a360d54090850f0a5a044c2ca870d0de202d42d3891509ca47dc247895109f628cc0e88aab134902d62ca87130d521c34360866503e6168c62f9165016a21020f9cab3090e0d8a089c4ef07be0f8402a858d0062044c2b8829d1096112c51082af03e6009c8f2846d837230c20f9c329065a161c425856503e61d341f5846c822701541f0858707be00c42b2858d1096480c20f81f3002e00a404e862f022612620f9c44b0e9e18240f943e18b160f7e1f0858d09de12fc02a829907bd12fe210823a88db12bc2b042eb8e2e1a4c38a86d715c229dc175892e87bf0f8427780310b1a0f7c25f846d063e1ac2236d1250b1e2b6c38986ed15e62bbc53d8a9f091e0cfc6be84c7038a11b225fc3df07c2))) (q (ReplayFast.packedGroup 6 0xf6400280331b0a387c60e8d8706c200e44248305010100ce1fa8d83004636241ad803281031a642f64033800a2302011c0d70066008c8da863c8067035c1cd83c700470de46c540059b1600146c480d7090605b40968023192a307401980b3000a362429585331b1e35ec110803d010217f42f0824d05ce3aba01ec1e103ca07a46bc91dd1a9100b607e80f901b20fe2011c023029a053c0028d8917063d5a011c0051b12035c0b680158906362a002c005002a035c0b6847f1b15001600a8005183a008c73e8091198a006408c821480472e0c06b8005002a08240a882071861005600a8d850712017400280d7170604b40a3813b029e331469d80cf183a04646848d8b004605cc016803d022e14642918110807b053c0a680850e4e30c2016cc1d01762e0c01683071f12360462c8d79186212dc0d3402d8096035c0164023800a05340a780d7170616dc0118d83009600b676a8ff91861008e60e846700460e546c34023800a053c5c1814d0b6e307405d8147198a04ec69d80cf025a00546c2838900ba08040aa8d79186231640108d80802b001400a829f1989005660e81191a12362c1b88c2d1706045c28c8e1f1ece0ea421c40059b16020c0028d0900b2325405b80d71706307408c8cc50042360400a816b0742008c0968149029611e469d85b71b1a03440164015807a360c0028d09183a046466283f5009e00540b38102802b020c0028d091706035c01e8d83183a046466280211b02057402c8c95016e05b409681391fea34ec06880151b1a00b61c58c591af208bc0fe81da802b02dc03780d7181636141c48c591af200546c7822d1d524042002c083007a360c64a80b7075e035c5c18ee5022e3b8c6168cc504ea00ac01280cb1a7600ec0ec812f044a361402e89e9046a2a4c6c5802d084211e46c6800502b6361c06a826905263604092822f030909a68cb85cb0c7d00b6771802d0032045c2cb852304d2021425784d9066908d601e8d8306ee362a112cee5198a32546168d3b025e3b8c065803d1b0608941b48d8a844b3d8c70f8d8d000a361a06ac235074e3dda041cd8b007a360c1d78b8301aa3424041835913d20c3406e83530213045c28c84ca810730c401e8d830106361c18788dc8107020c0968c95183a00cc1c3807a81ab00f46c18c1d023233141fa8377065e12dc61840839b16035c01e8d83170630c425b816d02d611fc28b81a080f702dc6028082807b22bc64a8b83007a0354010807a81ab076405b80d5025a301461b40d5970600846c081d9183a015c05b8dd7076e1adc78282fb016e01bc1d78b8304a603546c7822d001611746c640d58eee3e44069c47f10b901ee6c0807900f634ec6bc82b10fa900f660e8c951af600f434d8c1d1af63254069803d8bf21aec380803d0c9e07840f28d490b76363a069cd7b183a015c01f806f0d4230c40e38225198a013406980d51b0a3b9402b8d091b160dc4084834d111504260848a9281ab33141818389068e0c940ff83270af20f6424480fb1dca116c09c8d090dd234ec0ab834d0989034e6628057005a032c06980d51a12362c69d8157069a363c2a38d8506060e241a3832503fe0c9c2bc8491098a116c3744225970604646c58d09044a36141b880dd1dc600b406f84cb06a508961818327093e2fbc77142159dc6342208ec61f023907661c6838b1b1e1ddc6c6419f82fe03f2092cd79044a04920c2c06f03b21f0c0f08d8f010208b47544125856201c409282d30c56115a06bc2150146028434180c5192a35ec45c80d70bf202840518683192a1c0460e40d781ae331405080a30d06325460e8215115a17bc321811901ba342206bc0a101461a0c64a8c1d006608542ac855f115a031c6c4809d1706035c46288f3030a0c6418081a5033e127c25b81e11b063e6434e832691e7031461848c5818a013461840dd81ba3b8a1dac3b5186d22e60f081e903ca35246bc818503b108566c580bf192a08546c280a30142027460e870f1862031c6c48389115a02c4602809d014602843878d7b0e0207840f288b8842b23140518b8306e208547b248c5918a363246ec4b711930ddc78148c58142028c3418c95018a35ec46280a10146031c6c48683192a30741c588ad0162301438048c583c207a40f288b91a91230e7728d0891733ebc6bc48ad9b1622b405188b91f4a360a45cc0c71b1222be1b08c1c915b031c4f445bb8b7635e2445c00d1b1d1ace77b86b289f70674445429d853a13ec45789150fde22b227dc43b206e473427d898a8d9f07447af44fb853a067448a86cf11590a7645684fb11720a7438648b98b2a474a14ec66523a63a3c0c98031053922be8f38a70915b28d421e8a3089f713ec81b857588763f721f3c43f01d615d442142398d8a0f9a0c1c84b100608e453f81830d06180a44acddf12de34922b6c4ef09c215b446e8ec0912336746de81c518c1220625b832e90f7065c4cd485d88861212420c39f015d001e0ea800714bd20fe00d8f80906b01cc7b946fb82c602ba339c19b032e26ca2bbcfb70bb109ee2bb827b0ce61bea417c261036624dc89f4825a27e0924412481f887a03bc3cd87ff8cca1b043ff44a38882128a282c50520f11ffe1378549222d1fbe1248659832e19623f5c5e305f20bf440e81dc8adb164475e856d157d1f9615785e28f67) (q (ReplayFast.packedGroup 6 0xe0018edb001e000c062802302d6000c2b280210dd6117c2e840238a5a000a007c4ef001e000c17d81670a1215942db84cd08fe008c71c871f19c9003e00182f505f615942848167018a138425c83f30aaa14b403284cd1c2a174c02a80fd0e3e336c57a40038006023c018800e811f14242b282f91039003e277800302ce138457685090aca02740078535077e11ec24085f1060e47847cb8c312062023c261875d181221640348852811f36c46b581c7188d003e007823f1861003e00184e1013a02943c984ef019614941d68167075605a42f8808f1c1e30c40dc801b005603e477180ab001e231c0ea898c814b02940538524813b05a404e87cf0a42147c3a090770ce9027628485650a6a0fec240830680071424001853508f6027437582af0ba21ae411e8c30813b1424001873302d5000e01884e101aa147c29080030896189451087f30f4e21e43f7880a8007138406a8521055e000c50b846c8007138406a84ef1e8605ac1e282af01960274290800308f21e0a001c2af09de1d4c2b2841f07d60cb40018c3081ab14243758a5902d502ae106868b19ea234c0ea8069093a02ac4d540d1896e1f92065c47f08ea217205dd12d032e26d2059c67316e1011e0cd804681270a44033409183261b6a046c59f0e45021683f8595058620f438a408383660012040cc47038a36c203ed215188d01ee12b850b0576200c2c3884b03061292035c36b1d11011e0cb88928047112c15640158c4a004622f80630482173a001c1bd0b0a000a007ccbb19aa071c5f440059b16008c1ac8c1d002a003c6c3800506da0da46c480111b05008e0118d89002a0e746c54023801e361c0118d83183a001442485eb0d2a2062011c015061a38b43cf8e891706011c01180dd0211008e00a83a91b1a30741a78d890176363c1c284bb00ae003c6c38075000a34240af806b004635ec11081610fc219846c085b904ea0b92035cc1d0176363c0078d8700ea35e48348227099e421a011cd8f002a0ea46c68c1d017612ec02b800f1b0e01d406b802302c23602011c0ad05ea3e0c39481f903f641d432540159b160054011800f01ae3b8c61680df1e4e10e200ac023002a3314002812d183a00d46c58ee3008e30b406f81171a7601ac23c84831b1a36244f4815b01760caa035c0d702e619d432b404b875a17248e140239a1236140078d87002a33140028c1d006a008c035804b061501ae0118015198a307401a8d09019a003c6c38d8506120e3c02e8075000a0d644f4852b1b1e01ac6c6815f109e3d6430a861d02ea1abc353837f069641a428a8e9f017202cc6bd8c9503f64532035c0d70065008e60e8d09001e361c6c2838f080e36346c5847900d627a419f84db0b7214ac01183b30d66363a035c015198a00d40078d871b0a0e3c002806b1b1202ec6134011909202ec008406b81ae0de4019404b8d461a9c71485f301264742019c47b2369008e299852b01a100462f986bd0b79003e6c580331b1636240118005001e360c60e88490bde02ec02b8011192a362c06b804b1a123b8c6168117003234ec038806b02b605646c68d81074a04a416d8f2080d70e2403e80d70c0a086405783a71b1e20d41108d79204a35ea025c389008e00140078d83183a21242f586130bde02ec02b80d7109e363421681291a76086403881570c09011e00a8cc50196033410a4011801e011c0378015198a00146168d09019a10b46c6815f0022128410c804b1b0a193420380911d3d012e6298d8a8023362c6168d09085a363400a8cc5019a003c6c180051b120044011c0231b0900461ad8389109e101c30e86a71ed1003e6c58015198a00140258c950102361403d8d89002202dc0978d3b183a27a403585eb185a3424007842d1b1901ee6c5839b06e60872025cd8b06ee012c06b8e9b1f2a0c3c19891b1066500f62998c30802300446c5403b87120d6c03d4011802a331401d8005183a004401e408186d2387a008cd89000a30745f58d83016e0d644f48011061a186c80885ff0d7a0ee4233817d1d11011e00a8cc51a7604bc60e80051b062fac6c48d8b00670e6c1bc821c80470dc470f40159b16005404180231dd6360a011c0230102020c00a8c1d008e0e1c0194015983a36140428d8913d20e240238d83017600540118467000a035c7d18c951ef6190a042c4830045020e0118015082203f2023c02308ce001404140159706008c00a8c9501ae011c0464015810a360c09680230272059c69d88c3002a3074059805700de362406c80d507120e1c6c28d8706d6387a06ccc1d016617d480840d582ae001430986270db23a648068219059609d416e8d8081a3363c1108d7a812302cc60e40859b16008c0968005183a2fac040c4831b1100f632180b31c65008e042812d004602041ac8005012232542998c1d1af600f438c4091810a008c0238c4f02a62e0c7aa40238046362a041c8490be61af439240239b1202041ac8023000a035c0418d83009e0da460e8d8501223c9c07d8e1b1b1a032c68484070816213a048cd89183a02ec002812d028e325432185f70bd9020e60e802301fa001409681470105021601180fc81072fac64a40819b16106c011c0231b1500ce70f8d8680470fd46c180231b120f64002803306b20dc46c28303183a00e4040884880670fd46c180231b12) (ReplayFast.packedGroup 6 0x3a243d289890366279a06ac0e31ce62a4c15e8563040e47340fd832f1fb2166406a42079ce600bc0dd844d040e0846276832e840f026c2768533035627720fec4bb15260d4c22382bd0ac647340fd832f224e3f620fdcf57013507de17980e2836f1e944c440e383ee13b407181b7033633946b38fe717de403a0fbc4ed09e62a5c07181fb036e16742ab87cb03ee059c7f581fd01fa08443d28dbe83ef13b42798a9703f61f2c70c8e7303ee27ec5058a03067e114c6e88f651bb907de0fb81fa81c713b410384f3152e1f2c7448e731c3207ec10881fd01c6082451485e68423068410888e322fe269a108c33f1ba108362a0895484130aec4a2420783f6122418f81b702e108061a98355005e28720fdc4ed0b3a155c0fd8201041206dc3e58e191ce6081c0f081a1041a283458c80bb04c2141c5b98e22841b1504572420988760fe414e420783f606dc3e58e191ce6081c4fe8a0d140e28144af819b138e0df43318e050c461702103c2070336359c5f781b719ca0134100859d0aae4232103c20103f606dc3e58fe719f2206a100c7cb040213b40d08207135e066c6b34207840213b40d081971acd08062768201040713cc1974201840207ec3e58e1909e6142c07182571cd64712100c1fb0b8e38ba0fdc59d0aae07ec224816709e613b41b341fd8ac6003c28b41fb82ce03f43e58e73022e07ea0dbc1fd036e1f2c56580ef119d07f60db859d01ce155c3e58e7307fa13cc2768765022a07ee8fe88ce83f317545f982fe836f06dc0fbc7cb1ce606cc0028be117e61f220dbc4ed09e6039c2ce85571ce606dc1fe8765022a47f444d41b79ce6279427684f3065e13b42798e7313b227ac1918dca822339cc273825702222772068cbe106a6095c4c38c0318ce101c62d406583ee0aec2d9882102de07ec20981f90822120c43181fd1c5a06dc15d819301a201920dbc2bb02de218c1148e2d09ea11e424182030b660aec29a84d117de456c0db41fd8b6607e415d882102de00741e881aa83ef0aec2d9882102de07dc00882e083f716cc410823a83f316cc41082bb03ee218c0b781f90eae05fc38784790d0608347ec81df00560a520dbc0990da22adc10881b709e907e63de8405018a1a3a0f5c197134d076e3c480af0b9a08cc29a41d99a32046461c41d58812295c0e381c5196907064b485e2836b098461182c9215e070413d41a781de26820cfc50b034106267478a34830b092403481cd0c8e399a0c1c2611d6a20da0bec507094d05ae8ac838282cb12241c0819b208100b6016888e81b7166c6b0402d8ac6036c19c8449093e104c273856311820d9c1ff85570abe167428b82a503360594299816b0c521c440168ee5053e006c10687711e5e0a820b5c49f0fea1c4c31d820d03ee077a0b2c56313a21c4c0c440db8ac60ce406d415983560d4a06dc8c1093e0cbc4f080fd01b633742cd8cf081b7139c46089e103de036c454887f064611040788155833609cc0b882390cd5054e7098e090b5209140c986810e62083a0a8c53b01d62492027c04f003a03e489384af2335053e8258a34829b2f84378414b8ade1f42019c0c70065021e221847c807f0afc043403b807e00ea098c43f03d207ac31c412f81d610fc098412982f628d2092c29d20e22b1a088cbe11bf21902084c2a3046d040e4d48c1281f71bbc82a82b281bf44cc0d140d988563a3a05bc193055900660cd82490676191200acac7053a097a008c8650f5e117c2218019016e059409c8747086a155c00883db002902de22f80191fd2067a031c0b70769006600c87af08be1c7414c40198032117c031857f0369018e00c80990006117c221846715da037c081806301f6155c2a684310e8e0c5434f901d05ba02b411e816b01b20aa4096813d000a0e5c7ab84c1229630ac4818dcf1942371c4e183b48207037c00c8f3281f7006404c845f0886018c2ab854d08621d1c18a8ffd1ff61a7c80e82dd015a0aa40b580d90672225422c89aa81bf1ebc22f84430b9e17442ab851f0a4210c43a3862513b5037638f82eb1109036609d8a2e80331ebc22f80190f4605a490280ae8033095405180ad0032117c836844302ce10bc1cd83a707b612142e885570e160bcc17a802b06923e9c618401988be110c15d84d501b2059c06e843101be0e9c09585d1005600642fd82f51e5e2fbc10640df82ce110c22f80d901ba276c21840dd87ae04aa06cc45f08861d1c06bc435092a0f5411540d58ec6449a065c2f70b5102ae27686ea814f3a3c518409d81e2268202ac4e11e32368c8d940038006003e24080ca8007138402a85c51fbe0be404e850900aa13bc2e2800302ce17c474390070aca3e9c0958fdf05f212dc27080a706a210bc132800f0fd611e41d1806119c9029e02a800302ce17c428485c51d0e401c7d3812b115502965168ac1131a023e247850480ab15942848055011e385c295853308f6120c27682c10dd60abc35c85d1047a4722047c565067201541e2816a80ab13b428480550a6a0abc277800d09da000c25b81930bc601965498a9d144615bc0bd4055800613b42968fdf04063e0c02a85d10dd6375a02ac479000612dc27784e11fbe080c276845f062e3f9c375809b00be0f742b68a9c800713b40014023985236840e38d508043125c25c400f890211ec1df88071561)))) (q (q (ReplayFast.packedGroup 6 0x1bc09c801102362b1a09cc11900e201bc08d884c825f3dbc09940c980ea01b403880c9025e1dd208dc5771f99046608c811b00e201cc09a81330c6219dc15b87d2826b01d43bd412f9f9a19fc31b812f0e95046e03687fb0fa601c403982c7056e19ec72580750ef6194c08d80030eb5046e875875e823301b43fd4075907601b403a40e381de2b1a03ac0e300ea034403880730232046c15b86790d1a457a08dc07100e6426c3d4411981a21e3c03780730492065c0f88e6681c703443c880e30f99045633c8fcc80eb03442bf807522b2045408c920f14fe1a0c2584119822a01d4068807100e6046408d84291a7e301c72c84b10a423b6403980711a7a158c2738785038a34e208dc11501a201d408c85c922b215fc223831d0852158c03880730ac2046c1408d3e823701cc0388d45135a06c469c862d10620c542608d40823315fc53f41158afe034453f8075023210b48ac857f0ac601bc0398cbd241e0b7464b828106360e0a03ac0d10afe01c403a8073022a29fc6a1411581a2045408cc5630286051432a85b6822b15fc03a806f00e629fc64c40ed9f9a1f4a06acfd301ce3f92036c06d01aa045415e80ec822b0454038806f0ef61d444138aa70bb1045603680d50002104c3aa878101d63f4c3ec40ed8caa467206ac06d01da21dc7eb80d50de903b6001886c81ab1a047e687f080db01b441d80d500ea01cc0768867146a21847e6867d0de613fc7eb883109c6216a076c07500e603b43b987ed087e13f427687e681db03b415c8111887e1dea076c4ed0a022b9c12b84e709e60772036c82b107601b40f080d501da044408a811901fa01cc3d686a5054619d439c8cd08233158c1e787ad17ee0a8c33a84ad1e2d045603680d501da01c403780731f9a19f433f865b0c6e185c09784ed0ebd0446076806f07ce1d247e6867b1c9644fa076c77301c73f34131867b1c96450a06ac563057a1954852406d8caa158c03680b501aa1da415d81090fba1db43c0873f0ee63aac7318fcc81ab01c406a84451e721d0c3c78f6f025d035621f807100de038c09a80d50c69038e07580f10ea903563618e4b00da20dc137854907c61ee4084879c81a3111c7ee40c9901e004440040c38a16095c2ed40c19dce085a052c2a715da020c4f7408ba2360692030c1b9205a285a020c0a515d900ee2d48e230cda098c139819712e1001e5a785b68003139c27680010406000400380411ce600ec08b84f30d9a06f4030808b17de068481f900f04ae03040fb825d00661e4c3a78e590192300c61280d104ee278a060c1a11ce60104460803301a1022e7398007007613cc36681bd0a662772030c0e30356067a01dce73022e13cc0008e730ac601845f08bef034206ac06a900f03f6224404d88c1040e097409681d317be316c01d8c5080c3038c2cc8041000e000473985630222018404d839306a5018614e88c1152e066c6838c17021606b408c820c80030104739823b022e0184045899d09da171c27981470001022e11d808b09661daa045ce7301c6022c2cc80c109d6062c0dd818d0f6d0306739808b0fea04e2045c06104760f844ee406180c208ec25a876a80c31cf411d400781c6001c224856300c2121417c8f5680c3059c0038449023623c2003c1671ce6045c27384f3008239cc00382011d121e9403088c114b62622030c0fd01da07f46d48570800f03f427980411ce6001c0f78823119e07f4551849313bd001e07184f3008239cc00388c101820cfc8a7889b037606cc610888105fa1c82003c0e300c2158c17c8e17009e038c07e806105fa022c0208e73033e1d840a680070202330400181b68183038c2798e730ac623042cc889b0366134c2ea86b1079a1b9c45383c90b460b3427c800311d9022e0718e731df6030c74d801b0376067a030c0e301fa13cc73981d90182026c03082fd011604540eb40c1a29e3e8c0dd80c1110227720ecc4f31ce607648a781bb01c622040cf41d981c603f427980411ce6076410a809b033e0bf41ee8761029a001c105421581c603f47398be101360bf4103420b9306124c4aa41d989e6026c46041b783b206da103c8c100c209745f841d9832e066c178804683ab38244534147808e065c3ca8da9130104e627381ba8003038c739812d05e60bf40a381391ada27746ad8c931a6e1d840008d5283a7082c77641b7834232c4660810b0f2901062738040833f0bf44ee404189e601020c1c19b032e265208ac1d5037606f40a6801b1071035612b81a0809f12d40cf40419ce62a4c56a8041113a15ec0d981d3030603540278e89036d013e7398041113a2b542bd81b303a6060c06a8a93009e134a06ac89d0d620452027c04101aa39cc44e81d3106e19a43768ad50366013c35888e710522392027c04f01c5045608a88e6809f158c0278cca83a7010406a888301ce03c47ec88d6822b0b34453404195262b5406a8e7300d2081c10a81b301ce2a4c0718e7305e630946fc81bb17c22fcc100802b02ea04ac08a8ceb0fd2316c60181d90e12305c606833d019a01cc0f180410bbe074a10ac0eb11fd081e54980d501c639cc0fe883f037644a430f82fd0cca441c4ee404f8b32013a0fec06917e1035606a84e715a907ae0cd81ea81ab13cc06a41fb8f3e3e1c7d940d5897607f406a81fd1ce612ec01781bb1526) (q (ReplayFast.packedGroup 6 0x4414e8124828702bc008807502862b1a092c1251292168480c86f6824b02bc0088075024a17740a1c08514d9035e48480b71d1d028e2ca870d053a04fc37b403f811200fc0508160807f058415f88b5015e142c4258075028600fc05180d70c0e0b0c12285950e2e1a4c0bb819b02c905de1748a7282cb165438686651d1e165438b869305d228520a1c161057e22d4008884b0b2a1c5436b870d0cca0a7403a81931d2e06240b286d502863e120b2c50b057e462c303416180220a742ca870d002e201442f88150ff902660cb896a80eb01d42c38089815e026203ac075011215fc2c28aed0b0e27d40d9856901422c144d1848f227e13bc3348aa1110d022603a857f0b0a2bb42c38569014213bc04481b302c2294454989ab1622065c4178659028a023c02082470496144c034902682c3098454083cb02c225c452e8ad3227d05861e581b302c226344dc833f091e0d0437484c682c30f2c0d98261032e46f441282710cd2198c324866f242e072472f848f048a0b0c4a68363151902264ff89c9141e0284247896102f6198c8de407580ea15fc574407580ea15fc2c28aed011205841e58ace82c315fc56c408989f216940b240758afe01d2019c4ed02c2139c00084f31eca00cc04481350afe00042b187f5065e1d941f5811104d50586273816109da13cc65e82f321be14ac0e0808882c332f400082ef21be158c2768377065e0fc4724412989a22fda080ce3f0b29035e2e783ad0b9903265f780f6816b21ac0c440af816a035c0578101012a03242e184610559032608080b517ee010c4df8095002203244358128819302d45fb8043015e004489080d7016a2fdc02189bf0b1e1c5436b81010eae03242278469075e14d43fe8766820302bc06b844f016a004414e82ad0326040403d8043137e179409440af82c6058415e876f01ae118c2c687ab015e212c1b14161857a1dbc06480d6820302d425e40d7a0da010c05a80110202047c0bf80d7053a0ab40c98f75141224044f9891702ed040608080b520da010c3fe801102c215342b4819f055a44840c9818f1d85067e223851682c341b402180b50022173c2e582c302c2147c83184f682c30ab489081610326063e7ba8917141105863fe85a90d02405c20189c48203040405a906d00861d0483a886f0a3602d4836810101ae047c02185d105860b4206bc44701ae10ca080c161016b15940188101096a02d2080c18f0022163420e8101033e00c2080c18f002200a432f8100833f064c8984101853a04044858888831f11142f8819e82f715e42da4143889e11aa061c00d0a6902865478003005205ba030c01b1d360302014c4ef151e14340148257000638bc4bb8e6b0a6a1384292402980520184276848a80c32a3c04a82d909de0aec0618f2f1d2e063a02ac5c70149010659181ca805301ec00b4027833a050a012c57d021619bc3648e6122de103200bc4ed036e212c2c3850909c2005c01281d1004e40b47d38487014606c2013c84b014a138400b80250b0e1594013804105ae2fdc01484af003e01541504041802e212c27080250a1202840e8402980c22772013c50903a2028c12980a0804b009c01290450372121c8f289dc802f161c2ae8509002e0744051802904a606c2014c4ef0b0e13843568029096e15942af81931096019c8e48281024205ec02040298a12157c2ae856509c2161c4258067002e0744050825b13b9005e05280170052411431741d19096161c05786071006477a0dbc003014a10720d8c509000613bc0d883c703b506c605284ef000613b420c80a103263e9c0bd81b08083143c55680408363234c8078ee3055e47f20bdc0a500060a742ca870d0cca37f40bd813f8b4a3ed2050c0a1014a13bc00184ed09c2368c0dc91ae80430ca401040a589de02942c48509033e04fc27680030972156c8ab816e827f067c84184ed036206dc0e8813f20d5074627085090c32298c0188a9d15da266c56c833f0d6906de2768003084106c627680a5033e142400184ef0a5a420c8f285cd046611141e787dd086e0b0483e82dd22ae0cb48c040a5833e16142c3857f0a1213bc30c82a7013206c45f080a483632bb456c8a9d067e358461f81c3038e00145f98daa833f067c27681a5800629aa0cfc19f0a121dac19483f707de2a920cfc5090ed611141e781a310221aac409417b82f62acc62f416183420ab208dc11b0e0d01b60368160820f01b4083400b80da002a0c6c06d0bad004e036801282fb01b4305414d80da1b620a3caf11336074451e4145832e47620a1c507062104e62bc817c826b166c2f1413380024052097c59b18b5044615182d70221046e191853f0b4a126208cc4130001045613985a70cd21b8480141118afe14e4304824e81db03bc3ff40df81be079c0f48b9481bf2db40f28b6e8193118c12940758b0e27ba039cabb01f901c62038a9280db01d403680c90e1a16442b7807100e61f7c076885081ab12dc06f407580ea035403640ed833634aa06ac4e11cfe20c2064c67901d901d63e981150e1901be0cd827280db0464036806f0fed01b60378011146a20ec2bf813500de01b421f87cd026618cc3cd406f80ea0464064806f0f1a3f3433c80110f0e20ec2bf81110f3501be08c883b025e01bc08d80d510cd046e7e9801101d61d6a037c12f00e2) (ReplayFast.packedGroup 6 0x2e245c68b850712087c0c6815d185a2d5202ec00d007200dc274800b008a012c1ac800717462e845cf8b9517020e24111818d02ba30b45ac405980160034022807907860f043c484da808b002c03c800d006e001c2b185ab0a6a0f0c4208243008a11c416c8c0f054e2e740e28004808b003400385ab00ba14d201bc567001a00dc1e083c300160e7c003854d0b5e158c2d5805900da00fc28e81bf1bf2006c0c0820f1df201144cd406d806e017e006805d8782136c0054059801a00dc1e083c30016001c2d785ab09d240c402f820f1066074426d4037807200341ac800b089e001c2b285af0ace16ac29a84e91e32143c8d9888d2062083c00d802f02ea010c5938b7b16de2de46ac8b6d16e2015c1c4821b05120a145a98b7502ba229435085ef066e00dc5bb8bd703fe0c0c08340438aca158c2b38673007e010a01cc00d06de00e2021c7c1017500e600385ab0a6a159406480970356018a006c00d166e002c2b3856300b22ccc0118bf916620d6c01c8b34801b002c021800d00b23d8c5df40598016001c2d5860f08ee030a006c0430016001c2b1856700b2003401c8ba4801b010c0068059800e16ac061400d8ace15942b18023138600fc0058043001a0ea423b84648087008c005844f0aca158c2b3832f035e010c1b0835d13862f0c23b829d020209e2021c0230aca159c19781af0016158c02c803988ee1062005c5650ace00e402e80230086002c19781ae801701b4021803900160036779800c80db010c0038ba480bb002c2b1856707a6002c2958bcf00ee2f1402e8bb7000e2e9401c80b900ae2f44274806d09822e3c818805f0179017603b800b06b2017401c8057000e03142958bcf174a2f145e883990172088406e8b65080e057c0598f6881bb16b42a882871ffa10ca062c00b06ea2efa03bc36f0015017600585630ace0f4c5d840438016158c2b383d28073002c2b1856707a62cda005c0070072010c2b1800b174a2ec45b282ab051200360e28b8e8017001c01c887100ae00341ac80430ac6159c20e846700ba2d6c5ac8b6316ce0abc1c582f307762d7435b821f0015017600384e90b5614d42b28ee300562fbc8d980628073001c00683590086158c2b38b2b166a2cec5908b3700ee0e2c1b88b3300ba10746168b2d08ce2c9475983bb02b62cbc35b821f0299003600385ab0a6a158c2b3800d0072008c2b18567083e096202ccbb9177a0d7c5984043800e16ac29a805903263c6406280430ac62b62021c5650ace00fc0218b0f1dbe2932021c1050a1e159c01f80430dfa2b6a021c567007e15342a982c30542010c53e40c5800e16ac29a856500b206ac0648f19018a2cec5d381c51721031620380c481930eac7ae40c5800e2e8459981c51711016600385ab0a6a143c2b285af0ac6159c02c806309a240c404b820f018a19cc01f80bb0f82101c5d081c7166503165bf840716f1016600385ab0a6a0164268806280b3001c2b1856509ea01642d585350b5e018c8188097041e02f41bb80c5164e2dec5bf8b6f16da2de45bb887102be0e2c45286a103fd03162b281ea817b001c25f4077800e21c405e8b2a80c7018c03b8b27038a2daa03bc1c708a1018e0038b2b16de070c5c0405f800e15942d785ab0302017a022c00701be2d145a081e3168500de01b8b31008a2c9a02fc0490341014602885650ace215a01cc41f166d001e03b8039000e008c2b285630ace263c4cd89951332052c4c840398aca07840d0805e806f00e401b8b7680bf017c2998063164e15940f0818280c7001c01185650ace018c5a583611691018e00385650ac613d40318b7b018a135c0e18b8c818b001c01185650ace0812031c0070046158c2b3835f06c2018c20f8bc480c7001c2b185671089017e03181e100be08bc8158bb080c7001c43a405f800e158c2b3805f03ce107c5be405f800e158c2b3841f1735001e2d685650a9a154c2d785630ace16ac03180fd1bae0bf417a805f000e0a6c38f80c91dc5018e06e812d018a158c157885502e614b45da8063168e21a408681c3000a08c403b8e5280c7158c1578bb108ce0d641b8837906ee11e41cb8baf00c62eaa06ec5630ace0bf40b3878a81671a9c0be40718aca158c0d080b280bf16b42b285af0ac6159c2d580fd01ba001a011c12509ce2a6409284ed152e008c02f84010685008e01185a7024a13b454b8071027e400c0cd86e50cda09cc3cb8575024904fe09284ed152e098c2d384a880e304942768a970b4e225c4b24023824a13b454b8bf50dca19b40cc843b004646f413984dd14263d4415e8796804716cc2d88125027e127c0d6802314c22a6c0388981033a1f8c51141438b36357a011c12509ce049400080230b62082427681a10b3616cc0fc85311861008e01180718b6604942d889448047049415185830ac6139c27685270a6214bc0d08a97024e066c16a81a91ad627546b28c31004609f403391c7051e1fd46818d5f08e6358c7c984291ac201c46b4413fa28a2a5a092ca9d056a2a742ca870d0cca00c47b08a22813b110404e403f80220a742ca870d0cca1b040928143007e03c42518536807f0044092829d007e066c09f403f802200fc09285950e1a0a7437b8503125d050e09285950e1a00fc008829d0286203449c4125824a058604480a1002d04962ca870d007e))) (q (q (ReplayFast.packedGroup 6 0xfc27683d9053a01d42bf881f03a9005e003807b002e0644030818902ee023e07b84fb029901ee06f8032807f00fc09f80330052001c2c3884b002e200c04886fa807f00cc276803f057e22d403d8109000d01ee019803f0b8e13cc011803d091a29b47ee843b00f638ec537407b8d8e19b48758a14807f13cc276803300c20044003800d007e01ec161875908aa023c7f886e50cda02d43ac84551fe21b9433686e30d8a06840118e8f04da1524328896914da11344538a1900d20cfc06d8048811f286c4bc8a8504c61b3a03dc007001a00fc27681210a1e01ec50d8979011e2a1203dc00709da00343ac803f08aa3fc4372866d0242143c27980231d1e258c09c8a18807f018453a403d827e13b45394033800e01ec0308017007a00cc00684f4806700cc06080c500f60b0201ec4f300f6005c0c8818300c2062401f8ff10dca19b4089403380f6005c21d803d09e60194019819082273a3c139818f01d602ba01ec07b002e212c2c3806100461ab408981a109ea166c08f85cb088a10941978067007a04d208fc07b0b0e044c030801709ea1ab401180110a56106c1f881348227018403d8017002213d407dc00102dd03060088bf702dd02fe2c3800680f701ec00340b7831202ce44b80f680f701ec008816e814b11544be8a8909f6287a048c0650322044c04880b680eb28d44358e088067060c712400780ea13cc03a857f026601d40038e59002200cc34f8172800f01d4003857f09da018405283cf088a10dc059813d0189001e2bf800702d50296008841a813f04d404d4091833a3a3c33486630de619dc13180fa80eb01840c480f702b6024404182a70052053489f86690cc61b843378bf50a96064416180a500ca01d4823808e8123056c07b806103122fcc39d81bb0baa00ac01785cd00ca01d4132811f0256051434285c706c625d203cc2ab0842359a030c4e109ce017e0c880650dfe03da02cc50b059d00a6014800f8a16003c02f4029812a0164011818f084600a40ba80fd03f900a615d850b012a01642118051031e008c0148a29013e01a4628405980ca016428582570d2e3ecc1e182bb04ae142c06f882d12ee01840ef40598a16095c287802903220aec65480bf0f12014402c83bd00f21f5c30181cf012102fe15d816902c602fc2ed80c102f1002e00588468323002c57440df8016037a0a3c00b028d063e00588d28077002c01d418d801615aa0c4c00b15d9060e00586728303002c43d409f8016027a0bec00b072105ee00588b082ef002c451417580161c7a0b2c00b10e50586005912282bf002c528415d80162b3a0adc00b13dd0536005899a8297002c56c413f801629e209bc00b15c504c600589308253002c4d14125801626ea089c00b0f4d04460058af4821b002c589410780162c5a082c00b160d03de0058a3c81af002c4b840d58016292205bc00b0fe502be005890e814f002c4a740a3801626aa044c00b127d02160058a4a80cb002c578403f8016005c451403195d628dc4ca91ef14e5002e01f8031010a002c050806522c61de4078887c80cb002c050803100ca459201fc03f0156002a018c085001600c40c980d501450216001800a80cb002c018819301a9002e01f808500ca0ab40c9803f1d7a002c3864085814e2baa005c6dd0015019605e81048017029c0058edf146d00fe0578161007e01942e380a714e61ed44ca406582c200fc04282ad0342019440b4085810a16543868665016e0622042c161007e03dc04480af014e171c53980a70b2a1c343328587010a035a07bc0f7020b16543868665014e28dc8de899481ef029401f40a789ca029c1418a330b8e15bc15681930f7628ea053c5950e1a1b7408281930c42029c01f80f6820b0a0c15680bd857e02f207bca3b14ee3efc57940a781ee165438686650326029c0c985950e1a1b7431090ff01de2342080c4170001034e06981ed0c71037e09680de81a7169c0c881370c6a18dc725869104e604c417640598a1611d402c80d281bf21cc05ec50b0179037625780568137026c1bd802280ab01543754007800e044a064c0070725024e0038092818b001c72440c3800e1cd2033c00700cd014e0038052817b001c852401f800e007a05cc007067102ce0038704812f001c1464087800e1dfa03cc0071dd901de00383cc80e3001c8cd406d800e126a031c0070a51017e0038e3080bb001c7c4405b800e3d5a02cc0071c2d015e003856080a3001c2db404b8bc6008a024cc5b008b0d4c0358a2680870c8c0114039858a016a01bc0ed0da50036151867502520442005caeb0c422bca003c54d006e001c005852b0b99002e02f8036800f002c0068037078220cc1e1839f0086001c2d685650a9a16bc2b185670b561544232880912f61b7c01f84371fb600bc153804900e100de00380370ac6159c01c8011083a2cdc5c781c5174900e601c800b000e16ac29a83ad08c900e600580070b5614d40068039075a010c2a880871e420dea021c00b085a00e4006805100860dec005847904a1010e0068043001615341cf83c3078214ac36f85cd09b5010e00385ad0aca16bc2d58551008a143c025804303422fbc109813b0d0d010e005844f000e16bc2d58b27041e010a028c051006e018a025c057001a00e401b84e9001601140258359000e0164438805d038a) (ReplayFast.packedGroup 6 0xf640168ce3004e0fc42cb8c41006a3b1c0b791e9025a015403988e9117601146a380cf01ea18343098627009e347c0ab8e99201a048c01c404f800205bc8a991e91d8e013a02ac00102de454c09691e91d8e338c01a83d9004e01146a380cf01ea1834309810f1a3e013e5e587f9003e36b415f8187038e3592022c12d07b2009c616813b0f7a347c65180b1019a1842016c003004e00b46e4804509da027a022c003008a165c1f6804709c6135c0438952808b012c016c7b10762000c2cb84af00e1009e00d8c40803b09cc3348649039a006e00b80688033004c022400f80020a92006c00300362b1c2768ac90002000c279800f003a01a4536801901d6003200ec00309da004446c88e1004e00b2006c00303360034016401b8002119c0b7400f8a7a000c00580eb123e13cc0cd800d80d2395c1394001800600042cd8003001a000400d800f20bd006e001800d003a03f40308001002e013c5f48ce3003601ac6488cdd00ea338a029c04302a9013e00180010906031c00e816c809b294c4e5403f86a2012a00ec003002e003400081670835006e5f4807b19bd003600180010b36003400e803f0c0100360068003003a0aec276850b04ae006c02c400d801a000c00e800109ce13b40d083f107d6165c03b8c310a620172006c00309ce0074000800d0b0610541f5803f023213b44bb8067009a15743b291ca809b000c78f858300ae03840bf401d8346000c01f8119000238bc20a84e7003a0d4c2cd8e6b009500fe3b5852f0006000420a859b09ce00fc02580479c3e3d9431e403f8006113415e8f51000600041f5859b09ce14c40278127007e30c201dc353009500ce07780ed023900a62718002804330ec6ae81c71b4d005e27980028027000c226844901f5002e27680038006028402f400381ee005c0a6800323de04fa001c0070016003c0148003030606441ab806480170084274804700160254009804d0342060c0328191007600cc01086210dca19740a381f500fe014c0058421155e1daa009c01300160254023808d03210136023800b012a060c0d08078808f1384010403b8016025401084e102ed00ce0058095029900860148033001600ec0108fa7009a015407c40218066002c277850900420d4c0018189029601cc0c084211add00ee00581a50067002c04a81770322002c04a808f0311002e0058085005200cc14e803b0132035201dc03b01de063a01dc007006605f414e800b0052021401d40338006064400580650052060c0078356801702140058033053a05740d3818e806705740058085006619b407b80030322168c2d480130172053439580648067000c0c890eb027e000c0c8800b010a00cc05c80d7033a43cc13686e51fc100ce0058085013a02ba005c13f02ba002c042806d0322010c27480b68017001c042801300de0574019800b0112011c04981971bdd024e2cf85430156162c0534047800e0214049859f008d02260038125031a37dc05140478026034c0448047014d00ce03780030306004c0ba8085006637ba055c59f0219002e00381070b3e004c042800b1c3901be0098007010a05f4037810501960352037c00702fa004c042806f0e061b0c05580b3183e057a055c0850026393c003817d0a16004c04280d080df001c0be850b0026021403780ab01a3024c07882c702ca054a037c00702fa004c04280b3146a1c0c0018e4b00de0642042c08502ee01b40428177000604dc0ae817501a203da042c0a10109034e07880d28133026470440d18bd2052a045c08b187a01ec6e3408b811601d461f409381260412062d12707f1030638d8662816b2c744d88a5523de2a12059c0af01e20352055c0131c9d027e29d88cc812703c4053400f82ce024c04f800f02ce024c0018175000207cc0d0888502ea0cbc0a1804302a1027e08081748133065c094409382ce04640c780eb023204c2048c45304c2042c264408d829a0444013c59f004d008e1b2802281170d6c011407b86be008a03ac361004501a6034802280e70cfc011401b80361d1201fc03f0ba90156276805480db001c0554047887a023201fc23d012500ce2cf8017800e0442009c17b079e004c00b806d02621d5c0b0843b00e6068c5b0818f08de008c0758191011643d200bc131002e05ec0ad80f701fe198c421818e8027004c0c4401782c20044088401382c2169c00180b30321001e0098007002e13b45734013802e13cc01985c709da0cbc0308011002625a420d809a8027005c279803f05ce004437c4007800e004c00b84ed006601d42d180471fba171c21d83431591011e00b84ed012213cc0118061013e3a24023801709da0244279809f00c23a240d08075007e008c04c807a808f011c0cb81eb00d226bc19f812f187d027e00b84f3004601844b4809f002e13b4048803f00ea0266295812105861efc4ca4091802e13b40d080750b4613cc01180610022066c1a1828b053a0c7c7f389690b360f7a03dc9d10b36040a03ac01709e6008c009803f00ea13b4453806900f600644b3407b92d6065c0c240758066171c5184013802e00cc068803f00220f6414e801709e6008c2bf84ed00c201d408d807b103e026413a85a3207a393c38186cb01e603a43618197135e1e844d381950af20f2c19f8e75081e38ec3be83211c52004a03dc0170022)) (q (ReplayFast.packedGroup 6 0xe00280bd000223ac0778069034226bc0cb8be30012305400188de8013000c71b400780062b2a002c003000a001c006844101e2014a003c00100c224b2002c001000a01844a340058002001403088ea800b000c00a80468003003c0008011017a000c00480130016001c002800f1286011c4a5919912790026001800b000e0014008800f017222144a5800912120b1c0608eb88027002c009400580060064003800b025a0034007800511d90066001812d001a03c42208c65001215cc39785bf058e229c001812d001a001600d8004802b01a400240118006003c0088007001626d44768ac900ba02ec07782490039004600580108027003c4664011801e16e4018400f8006003c0468011001215cc0cd8e41146100460078003000e2b42007c00f000e03bc46a80090ae6003c077819b114e3904042400f801e005c029400f83360452002c4410065000e00b800f000a11141e7800300223f640098437084e050402d4013888a0f3c00187c707f247ec04c830f0e9a037401a4011888a0f3c00187c707f23f640bf863d1e6205041878015006900160018fd900c2006400880048013000c28884bb003e005c0108013114e293c03480088043005c468800b14aa291c244804301de05c200fc5b90a2212ec00580210152007c0524021802e002c28880030a1e142c0108079011e01a40cd80411d1e03642608669048a1aa429a83af00450086468800b0cce066c39680e701de3f6457e401f8336199a001c06d000500460058010802b12cc028401187de004c1b38149224e0c4c0308015002214c402840158006027c0c5805680231fd488689dc801f003c001400980e60122002c00300da026a001c007000a0194050800b0006031c004832f002900260028065014201841aa83530a9e002404b8010802b019400280a10906012a004c00500ca0284030800906a900460018099019a0042002c0610009004600f82968013000c05680cd016d001600b800501460192002c00300ca106c04c80cb000a00ac017826706a6472c02583eb00cd00160dc8005000600b477140058112000e08b8061002201940148093053a008400a8005008a023401282611c8a01c400181b30b72002413d402580de412c0274005802200a400a806501260094013800511b62b54048803c804f019404989e4804b00440148021002a0194049829d004a2b54002889d006e34a2002c011005200540028038804b00440148021002a00940da8038804b0044014801500ca024c14e803b113500560328093053a2b1c0268027007e227c07180150336002c012403f8926232a013cad513f2001401f4021802201940148093053a009c5638021009a015456a800513f1015614e8ac7009a01540a7889e80ab001424988e8809b01140a7807e804300fc0268021113d00fe5858ad5007e27e2026c0650126038c563829d002a066c0678024804f009c01cc01100ca00a4049829d007201140468003000e017a001c00300ee01c401fc0c50105000e130857d0796042c84787370d7e19c4001827f0366016201cc01100ca00a4049829d0072008401ec01100ca00a4049829d007a02fc067881f0f361f6c564403d802201940148093053a00f456a8493160500f6130857b0366020c1a28bf317c20b14026849c8043001c47780830baa2fcc5f08009004100e601c8007114100e60328093007a00ec01c403d800e27da01dcc5504be00cc36381c723c500e650089f1113a02fc40f402788a6011456a89e7000b06cc1648027000900a6008800b0052019401c81a10356142c464803b007a012c8458534807b001c00886cd1f0e14ac043806a8077019400588c90a6600ea01cc011001600a40598c30805306f40dd80ad0d9a00bc3fa803e804f17545f98be1004100965019051161100460328483004e00a40308011007201940508e89007a30fc0128c3a807b004401c8065014201a403d80091b8100a603280a1004e022c008803900aa027406480c306a602b401484d700c600143d9803d001201a461e406b800a1ecc03e80ae80cb01ac032809500e901ae035809500c901ae053806b00ca026401c80af1b8901ae035806501322f843e4406b8102005c0354081986201f4005801702b101f6002808100fa130484b406b8a5601aa03ac0170a6601ae0138075015601ac6e840759b9601d462140ab80f6310a044c089052d00f6055804301610006000803c8153000405a40a580020292018c0010061009600080a88007009400140cf89e2000a066c00109bd032e00091e8818f164c00140c58d62000a05bc0e5000502ce00083a08163000434440af80021f12004c001001102ae0008798814f386400140a380023aba031c00100c5028620b8002813f1664001409d8b2e000a04cc583000502562c0800281271054001408f80022a12046c00114d9022600082e0810f00041714085800222ca03fc001116d01e600088bc80ef000445f4071800222ea037c001113101b62cd800280cb1674001405f8002275a02ec001150d01660008a8a80ab104c001404f800226f2023c00d126901160008a6e8073000416f403580260f3c0628fd8804f000c2798026805b000c000802b03720b848cf40279bb2000c27680351b9200b4013809e806b000c108802d80c2011c0258003000201840238dcf0826) (ReplayFast.packedGroup 1 0x2e002c0308001000e000446780030086001407780bd0012098c75c83e90cd219ac2d386e10d8a0f942a2819b09550026000910f12d9))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25128 : (runProg 6 (evenMask 217) (s25128,get4 s25128 0) p25128).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h38 h44 h64 h68 h76 h79 h80 h84 h90 h93 h102 h107 h109 h116 h117 h120 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s25128 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4443,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1112,(R Z5480 u107 107),Z1112,Z1112⟩,⟨Z2188,(R Z6759 u68 68),Z2188,Z2188⟩,Z3382⟩,⟨⟨Z268,(R (R (R Z4740 u38 38) u76 76) u102 102),Z268,Z268⟩,⟨Z1368,Z5616,Z1368,Z1368⟩,⟨(R u80 Z2495 80),Z6895,(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3596⟩,⟨⟨(R Z491 u90 90),Z4960,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1659,Z5781,Z1659,Z1659⟩,⟨Z2772,Z7204,Z2772,Z2772⟩,Z3830⟩,⟨⟨(R u65 Z840 65),(R (R Z5247 u38 38) u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1897 u45 45),Z6406,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u121 Z3046 121),(R Z7588 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4083⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4510,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1139 7),(R Z5519 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6811 u68 68),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3434⟩,⟨⟨(R u71 Z321 71),(R Z4812 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1393,Z5666,Z1393,Z1393⟩,⟨Z2570,(R Z6994 u28 28),Z2570,Z2570⟩,Z3645⟩,⟨⟨Z620,Z4996,Z620,Z620⟩,⟨Z1714,(R Z5962 u68 68),Z1714,Z1714⟩,⟨(R u120 Z2860 120),(R (R Z7253 u28 28) u44 44),(R u120 Z2860 120),(R u120 Z2860 120)⟩,Z3875⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5271,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2013 71),Z6506,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7633 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,Z4229⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4554 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1175 71),(R (R Z5542 u93 93) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u62 Z2367 62),(R (R Z6843 u28 28) u68 68),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3505⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4838 u38 38) u76 76) u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z5703 u117 117),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨Z2632,(R Z7091 u44 44),Z2632,Z2632⟩,Z3708⟩,⟨⟨Z684,(R Z5028 u107 107),Z684,Z684⟩,⟨Z1779,Z6046,Z1779,Z1779⟩,⟨(R u57 Z2943 57),Z7336,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z3976 u76 76)⟩,⟨⟨(R u20 Z971 20),(R (R (R Z5420 u38 38) u93 93) u102 102),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u120 Z2073 120),Z6626,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R Z3234 u64 64),(R Z7734 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩,Z4342⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4659 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5587 u38 38) u102 102),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2435,(R (R Z6874 u44 44) u68 68),Z2435,Z2435⟩,Z3550⟩,⟨⟨(R u65 Z430 65),(R Z4867 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1603 u79 79) u93 93),(R (R (R Z5734 u38 38) u102 102) u117 117),(R (R Z1603 u79 79) u93 93),(R (R Z1603 u79 79) u93 93)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z7131 u28 28),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3780⟩,⟨⟨(R u7 Z725 7),Z5220,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1831,Z6206,Z1831,Z1831⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7524 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R Z4030 u76 76)⟩,⟨⟨Z1076,Z5452,Z1076,Z1076⟩,⟨(R (R Z2157 u44 44) u58 58),(R Z6731 u68 68),(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,⟨Z3326,(R Z7772 u44 44),Z3326,Z3326⟩,(R (R Z4388 u93 93) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4462,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1119,(R Z5495 u117 117),Z1119,Z1119⟩,⟨Z2209,(R (R Z6769 u28 28) u68 68),Z2209,Z2209⟩,Z3388⟩,⟨⟨Z294,(R (R Z4747 u76 76) u117 117),Z294,Z294⟩,⟨Z1375,(R Z5643 u117 117),Z1375,Z1375⟩,⟨(R u57 Z2509 57),Z6900,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3613⟩,⟨⟨Z500,(R Z4973 u93 93),Z500,Z500⟩,⟨(R u1 Z1672 1),(R Z5796 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7217 u28 28),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3854⟩,⟨⟨(R u65 Z849 65),Z5253,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1984 7),Z6422,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3059 121),(R Z7592 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4098⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4526 u38 38) u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1146 7),(R Z5526 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u109 Z2332 109),(R (R Z6819 u28 28) u68 68),(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3443⟩,⟨⟨(R u71 Z328 71),(R (R Z4816 u76 76) u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5674 u107 107),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R Z2584 u52 52) u58 58),Z7037,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3656⟩,⟨⟨(R u109 Z632 109),(R (R Z5005 u38 38) u102 102),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1746,(R Z5978 u68 68),Z1746,Z1746⟩,⟨(R u120 Z2908 120),Z7265,(R u120 Z2908 120),(R u120 Z2908 120)⟩,Z3879⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5280 u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2021 71),(R Z6534 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z7689 u28 28),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩,Z4251⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4582,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z1193 20),(R Z5549 u93 93),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u126 Z2386 126),(R Z6849 u68 68),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3512⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4849 u38 38) u76 76) u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1560,(R (R Z5711 u38 38) u102 102),Z1560,Z1560⟩,⟨(R Z2638 u52 52),Z7102,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3716⟩,⟨⟨(R u80 Z690 80),(R Z5043 u117 117),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1790,Z6070,Z1790,Z1790⟩,⟨(R u57 Z2947 57),(R Z7491 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z3995 u76 76) u93 93)⟩,⟨⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z5429 u93 93),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z2083,Z6650,Z2083,Z2083⟩,⟨Z3257,(R Z7743 u28 28),Z3257,Z3257⟩,Z4366⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4674,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u121 Z1277 121),Z5596,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2475 u44 44) u64 64),(R (R Z6880 u44 44) u68 68),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3568⟩,⟨⟨(R u26 Z450 26),(R Z4884 u76 76),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5741 u38 38) u102 102),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z7136 u28 28),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3786⟩,⟨⟨(R u80 Z804 80),(R (R Z5226 u93 93) u107 107),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1846,(R Z6254 u28 28),Z1846,Z1846⟩,⟨Z3018,(R Z7528 u28 28),Z3018,Z3018⟩,Z4055⟩,⟨⟨Z1088,(R (R Z5457 u38 38) u102 102),Z1088,Z1088⟩,⟨(R (R Z2162 u44 44) u58 58),(R (R Z6738 u28 28) u68 68),(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨Z3339,(R Z7808 u44 44),Z3339,Z3339⟩,(R Z4402 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4470 u38 38) u102 102),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1125,Z5508,Z1125,Z1125⟩,⟨Z2279,(R Z6795 u68 68),Z2279,Z2279⟩,Z3415⟩,⟨⟨(R Z298 u102 102),(R Z4774 u76 76),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1385,(R (R Z5653 u38 38) u102 102),Z1385,Z1385⟩,⟨(R u57 Z2521 57),Z6920,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3618⟩,⟨⟨Z519,Z4979,Z519,Z519⟩,⟨(R u65 Z1694 65),(R (R Z5812 u107 107) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2836,Z7224,Z2836,Z2836⟩,Z3861⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5259 u38 38) u102 102) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1992 7),Z6438,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7601 u44 44),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,Z4203⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4535 u38 38) u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1161 71),(R (R (R Z5532 u38 38) u93 93) u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R u109 Z2342 109) u125 125),(R (R Z6829 u28 28) u68 68),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3451⟩,⟨⟨Z334,(R Z4826 u76 76),Z334,Z334⟩,⟨Z1461,Z5687,Z1461,Z1461⟩,⟨Z2596,(R Z7049 u44 44),Z2596,Z2596⟩,Z3666⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R (R Z5010 u38 38) u102 102),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨(R Z1760 u102 102),(R Z5998 u68 68),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z7283 u44 44),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,Z3883⟩,⟨⟨(R u20 Z924 20),(R Z5299 u117 117),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z2035,(R (R Z6554 u28 28) u44 44),Z2035,Z2035⟩,⟨(R u126 Z3207 126),(R Z7696 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩,Z4318⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4599 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u120 Z1212 120),(R (R Z5557 u93 93) u107 107),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2406,(R (R Z6859 u44 44) u68 68),Z2406,Z2406⟩,Z3524⟩,⟨⟨(R u1 Z398 1),(R (R (R (R Z4855 u38 38) u76 76) u102 102) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1577,(R (R Z5716 u38 38) u102 102),Z1577,Z1577⟩,⟨(R u116 Z2646 116),(R Z7108 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3757⟩,⟨⟨Z695,(R Z5208 u93 93),Z695,Z695⟩,⟨Z1814,(R Z6155 u44 44),Z1814,Z1814⟩,⟨(R u121 Z2952 121),(R Z7502 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R (R Z4007 u38 38) u76 76) u102 102)⟩,⟨⟨Z1032,Z5437,Z1032,Z1032⟩,⟨(R u121 Z2117 121),(R Z6698 u44 44),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R Z7750 u28 28) u44 44),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩,(R (R (R Z4378 u38 38) u93 93) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4702,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5601 u38 38) u102 102),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2481,Z6887,Z2481,Z2481⟩,Z3574⟩,⟨⟨(R u26 Z459 26),(R (R Z4899 u76 76) u117 117),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1637,(R (R (R Z5748 u38 38) u102 102) u117 117),Z1637,Z1637⟩,⟨(R u116 Z2706 116),(R Z7148 u44 44),(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3803⟩,⟨⟨(R u80 (R Z808 u79 79) 80),(R Z5233 u93 93),(R u80 (R Z808 u79 79) 80),(R u80 (R Z808 u79 79) 80)⟩,⟨(R u116 Z1852 116),(R Z6362 u28 28),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u57 Z3022 57),Z7549,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4066 u93 93)⟩,⟨⟨(R Z1097 u30 30),(R Z5464 u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2173,(R (R Z6744 u44 44) u68 68),Z2173,Z2173⟩,⟨Z3355,(R Z7823 u44 44),Z3355,Z3355⟩,(R Z4415 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4486,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1129,(R (R Z5512 u93 93) u107 107),Z1129,Z1129⟩,⟨(R Z2289 u107 107),(R Z6803 u68 68),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3427⟩,⟨⟨(R u7 Z315 7),(R Z4800 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1389,(R (R Z5658 u38 38) u102 102),Z1389,Z1389⟩,⟨(R u121 Z2542 121),Z6976,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3633⟩,⟨⟨Z548,Z4986,Z548,Z548⟩,⟨(R u65 Z1701 65),Z5856,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2848 u56 56),(R Z7244 u44 44),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3866⟩,⟨⟨(R u20 Z877 20),(R (R (R Z5264 u38 38) u102 102) u117 117),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u7 Z1997 7),Z6462,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u116 Z3106 116),(R Z7614 u44 44),(R u116 Z3106 116),(R u116 Z3106 116)⟩,(R (R Z4212 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4546 u38 38) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1169 71),(R (R (R Z5537 u38 38) u93 93) u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R u109 Z2347 109) u125 125),(R (R Z6835 u44 44) u68 68),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3458⟩,⟨⟨(R u7 Z340 7),(R Z4832 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1472 u30 30),Z5696,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2611,Z7084,Z2611,Z2611⟩,Z3690⟩,⟨⟨(R u80 Z679 80),(R Z5017 u117 117),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R Z1764 u102 102),(R (R Z6015 u44 44) u68 68),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u57 Z2939 57),Z7320,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z3939 u107 107)⟩,⟨⟨(R Z966 u84 84),(R Z5308 u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z2054 u38 38) u56 56),Z6602,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨Z3211,Z7713,Z3211,Z3211⟩,Z4331⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4650,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u120 Z1224 120),(R Z5579 u93 93),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2425 u45 45),(R Z6864 u68 68),(R Z2425 u45 45),(R Z2425 u45 45)⟩,Z3530⟩,⟨⟨(R u65 Z422 65),(R Z4862 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1588,(R (R (R Z5723 u38 38) u102 102) u107 107),Z1588,Z1588⟩,⟨Z2651,(R Z7124 u44 44),Z2651,Z2651⟩,Z3763⟩,⟨⟨(R u7 Z719 7),Z5212,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1818,Z6190,Z1818,Z1818⟩,⟨(R u121 Z2957 121),Z7517,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨(R Z1072 u117 117),(R (R Z5443 u38 38) u102 102),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2136,(R Z6720 u68 68),Z2136,Z2136⟩,⟨Z3319,(R (R Z7759 u28 28) u44 44),Z3319,Z3319⟩,(R Z4383 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4716 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1361,(R (R Z5606 u38 38) u102 102),Z1361,Z1361⟩,⟨(R u80 Z2487 80),(R Z6891 u28 28),(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3591⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4931,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u80 Z1644 80),Z5772,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2735,(R Z7163 u44 44),Z2735,Z2735⟩,Z3821⟩,⟨⟨(R u1 Z817 1),Z5241,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u116 Z1861 116),Z6374,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u57 Z3032 57),(R Z7568 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4078 u38 38) u102 102)⟩,⟨⟨Z1104,(R Z5474 u107 107),Z1104,Z1104⟩,⟨Z2183,(R Z6753 u68 68),Z2183,Z2183⟩,Z3375,Z4422⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4446,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1113,Z5488,Z1113,Z1113⟩,⟨Z2200,(R (R Z6760 u44 44) u68 68),Z2200,Z2200⟩,Z3384⟩,⟨⟨(R Z269 u38 38),(R (R Z4742 u76 76) u107 107),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1369,(R Z5619 u107 107),Z1369,Z1369⟩,⟨(R u80 Z2498 80),Z6896,(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3608⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4967 u93 93),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u1 Z1663 1),Z5782,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2777 62),(R Z7205 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3833⟩,⟨⟨(R u65 Z843 65),Z5248,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z6410 u28 28),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u121 Z3048 121),(R Z7589 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4084⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4516 u38 38) u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1141 7),(R (R (R Z5521 u38 38) u93 93) u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2294 u76 76),(R Z6813 u68 68),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3437⟩,⟨⟨(R u71 Z322 71),(R (R Z4813 u76 76) u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1427,Z5667,Z1427,Z1427⟩,⟨Z2579,(R Z6996 u28 28),Z2579,Z2579⟩,Z3647⟩,⟨⟨(R Z621 u45 45),Z5000,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1726,(R Z5963 u68 68),Z1726,Z1726⟩,⟨Z2868,(R Z7254 u28 28),Z2868,Z2868⟩,Z3876⟩,⟨⟨(R Z913 u84 84),Z5275,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2016 71),Z6514,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7639 u44 44),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,Z4230⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4556 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1177,(R Z5545 u93 93),Z1177,Z1177⟩,⟨(R u126 (R u109 Z2377 109) 126),(R (R (R Z6844 u28 28) u44 44) u68 68),(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3508⟩,⟨⟨(R u71 Z364 71),(R Z4843 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1553,Z5707,Z1553,Z1553⟩,⟨(R Z2634 u52 52),Z7096,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3710⟩,⟨⟨Z686,Z5036,Z686,Z686⟩,⟨Z1782,Z6054,Z1782,Z1782⟩,⟨(R u57 Z2944 57),Z7337,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z3983 u76 76)⟩,⟨⟨(R u20 Z973 20),(R Z5421 u93 93),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u120 Z2075 120),Z6634,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3254,(R Z7736 u28 28),Z3254,Z3254⟩,Z4346⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4666,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5589 u107 107),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u109 Z2441 109),(R Z6875 u68 68),(R u109 Z2441 109),(R u109 Z2441 109)⟩,Z3563⟩,⟨⟨(R u65 Z431 65),(R (R Z4870 u76 76) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1604 u79 79),(R (R Z5736 u38 38) u102 102),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u116 Z2694 116),(R Z7132 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3782⟩,⟨⟨(R u80 Z798 80),(R Z5222 u93 93),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R (R Z1842 u44 44) u52 52),Z6214,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7525 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4042 u76 76)⟩,⟨⟨Z1077,Z5453,Z1077,Z1077⟩,⟨(R (R Z2159 u44 44) u58 58),(R Z6734 u68 68),(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨Z3328,(R Z7778 u44 44),Z3328,Z3328⟩,(R Z4394 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4464,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1121,Z5498,Z1121,Z1121⟩,⟨(R Z2210 u44 44),(R Z6772 u68 68),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3390⟩,⟨⟨(R Z295 u102 102),(R Z4749 u76 76),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1376,Z5646,Z1376,Z1376⟩,⟨(R u57 Z2512 57),Z6903,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3614⟩,⟨⟨Z503,(R Z4974 u93 93),Z503,Z503⟩,⟨(R u1 Z1675 1),(R Z5801 u107 107),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7220,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3858⟩,⟨⟨(R u65 Z851 65),(R Z5254 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1986 7),Z6426,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z3069 u107 107),(R (R Z7593 u28 28) u44 44),(R Z3069 u107 107),(R Z3069 u107 107)⟩,Z4102⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4527 u38 38) u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1148 7),(R Z5527 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u109 Z2334 109),(R Z6821 u68 68),(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3446⟩,⟨⟨(R u71 Z329 71),(R (R Z4821 u76 76) u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5675 u107 107),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R Z2585 u58 58),Z7040,(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3658⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R (R Z5006 u38 38) u102 102),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨Z1752,(R Z5986 u68 68),Z1752,Z1752⟩,⟨(R u120 (R u116 Z2910 116) 120),Z7267,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,Z3880⟩,⟨⟨(R u20 Z919 20),(R Z5283 u107 107),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u71 Z2022 71),(R Z6538 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3204 126),(R Z7690 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4314 u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4586,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z1194 20),(R Z5550 u93 93),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u126 Z2390 126),(R (R Z6852 u44 44) u68 68),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3517⟩,⟨⟨Z387,(R (R (R Z4852 u38 38) u76 76) u102 102),Z387,Z387⟩,⟨Z1564,(R (R Z5712 u38 38) u102 102),Z1564,Z1564⟩,⟨(R u116 Z2642 116),(R Z7103 u44 44),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3718⟩,⟨⟨(R u80 Z691 80),Z5046,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1791,Z6082,Z1791,Z1791⟩,⟨(R (R u57 Z2948 57) u58 58),Z7494,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,(R Z3999 u76 76)⟩,⟨⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R Z5430 u93 93),(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨(R u57 Z2086 57),(R Z6674 u44 44),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3258 u125 125) u128 128),(R (R Z7744 u28 28) u44 44),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩,(R Z4370 u93 93)⟩⟩,⟨⟨⟨Z163,Z4686,Z163,Z163⟩,⟨(R (R Z1282 u90 90) u93 93),Z5597,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R (R (R Z2477 u16 16) u44 44) u64 64),(R Z6882 u68 68),(R (R (R Z2477 u16 16) u44 44) u64 64),(R (R (R Z2477 u16 16) u44 44) u64 64)⟩,Z3569⟩,⟨⟨(R u26 Z452 26),(R Z4889 u76 76),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5742 u38 38) u102 102),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2700 116),(R Z7141 u44 44),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3787⟩,⟨⟨(R u80 (R (R Z805 u76 76) u79 79) 80),(R Z5229 u93 93),(R u80 (R (R Z805 u76 76) u79 79) 80),(R u80 (R (R Z805 u76 76) u79 79) 80)⟩,⟨(R u116 Z1847 116),Z6350,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u57 Z3019 57),(R Z7530 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4062⟩,⟨⟨Z1089,(R (R Z5458 u38 38) u102 102),Z1089,Z1089⟩,⟨Z2164,(R Z6740 u68 68),Z2164,Z2164⟩,⟨Z3351,Z7809,Z3351,Z3351⟩,(R (R Z4406 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4472 u38 38) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1126,(R Z5509 u93 93),Z1126,Z1126⟩,⟨Z2280,(R (R Z6796 u28 28) u68 68),Z2280,Z2280⟩,Z3422⟩,⟨⟨(R u7 Z304 7),(R Z4778 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1386,(R (R (R Z5654 u38 38) u102 102) u107 107),Z1386,Z1386⟩,⟨(R u57 Z2522 57),(R Z6955 u44 44),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3619⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),(R (R Z4980 u38 38) u102 102),(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨(R u65 Z1695 65),(R Z5816 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2837,Z7227,Z2837,Z2837⟩,Z3862⟩,⟨⟨Z864,(R (R Z5261 u38 38) u102 102),Z864,Z864⟩,⟨(R u7 Z1993 7),Z6446,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7605,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,Z4206⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4538 u38 38) u102 102) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1163 71),(R (R (R (R Z5533 u38 38) u93 93) u102 102) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R u109 Z2344 109) u125 125),(R Z6831 u68 68),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3452⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4827 u38 38) u76 76) u102 102),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1469 u30 30),Z5688,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u116 Z2598 116),(R Z7058 u28 28),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3668⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R (R Z5011 u38 38) u102 102),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨(R Z1761 u102 102),(R Z6002 u68 68),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z7287 u44 44),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,Z3885⟩,⟨⟨(R u20 Z926 20),Z5301,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z2048,(R Z6558 u28 28),Z2048,Z2048⟩,⟨(R u126 Z3208 126),(R Z7701 u44 44),(R u126 Z3208 126),(R u126 Z3208 126)⟩,Z4322⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4602 u107 107),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u120 Z1217 120),(R (R Z5558 u93 93) u107 107),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2407,(R Z6860 u68 68),Z2407,Z2407⟩,Z3525⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4857 u38 38) u76 76) u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1579,(R (R (R Z5719 u38 38) u102 102) u107 107),Z1579,Z1579⟩,⟨(R u116 Z2647 116),(R Z7114 u44 44),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3759⟩,⟨⟨Z696,Z5209,Z696,Z696⟩,⟨(R Z1815 u107 107),Z6178,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u121 Z2953 121),(R Z7508 u44 44),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4010 u76 76)⟩,⟨⟨Z1044,Z5438,Z1044,Z1044⟩,⟨(R u121 Z2119 121),(R Z6713 u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3263 u125 125),(R Z7751 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩,(R (R (R Z4379 u38 38) u93 93) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4706,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z5602 u38 38) u102 102),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2482,Z6888,Z2482,Z2482⟩,Z3575⟩,⟨⟨(R u26 Z460 26),(R Z4903 u76 76),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u80 Z1638 80),(R (R (R Z5749 u38 38) u102 102) u117 117),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z7153,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3806⟩,⟨⟨(R u80 (R (R Z809 u76 76) u79 79) 80),Z5235,(R u80 (R (R Z809 u76 76) u79 79) 80),(R u80 (R (R Z809 u76 76) u79 79) 80)⟩,⟨Z1855,(R Z6363 u28 28),Z1855,Z1855⟩,⟨(R u57 Z3029 57),(R Z7553 u44 44),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4067 u93 93)⟩,⟨⟨(R Z1098 u30 30),Z5467,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2175,(R Z6745 u68 68),Z2175,Z2175⟩,⟨Z3359,Z7824,Z3359,Z3359⟩,(R Z4416 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4490,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1132 7),(R Z5515 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z6807 u68 68),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3428⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4802 u38 38) u76 76) u102 102),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1390,(R (R (R Z5659 u38 38) u102 102) u117 117),Z1390,Z1390⟩,⟨(R u121 Z2548 121),(R Z6978 u44 44),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3635⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),(R Z4987 u117 117),(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨(R u65 Z1703 65),(R Z5858 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2850 u56 56),Z7245,(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3868⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R (R Z5266 u38 38) u102 102),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨(R u71 Z2007 71),(R Z6478 u44 44),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u116 Z3117 116),Z7615,(R u116 Z3117 116),(R u116 Z3117 116)⟩,Z4214⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4547 u38 38) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1171 71),(R (R (R (R Z5538 u38 38) u93 93) u102 102) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2348,(R (R Z6839 u28 28) u68 68),Z2348,Z2348⟩,Z3500⟩,⟨⟨(R u7 Z341 7),(R Z4833 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u126 Z1541 126),(R Z5698 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2613,(R Z7085 u28 28),Z2613,Z2613⟩,Z3691⟩,⟨⟨(R u80 Z680 80),Z5019,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1765,(R Z6018 u68 68),Z1765,Z1765⟩,⟨(R u57 Z2940 57),(R Z7322 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z3967⟩,⟨⟨(R Z967 u84 84),Z5312,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2055 u56 56),Z6606,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3231,(R Z7714 u44 44),Z3231,Z3231⟩,Z4332⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4651,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u120 Z1228 120),(R Z5580 u93 93),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2427 u45 45),(R (R Z6865 u44 44) u68 68),(R Z2427 u45 45),(R Z2427 u45 45)⟩,Z3531⟩,⟨⟨(R u65 Z424 65),(R Z4863 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1597,(R (R (R Z5724 u38 38) u102 102) u107 107),Z1597,Z1597⟩,⟨Z2656,(R Z7128 u28 28),Z2656,Z2656⟩,Z3775⟩,⟨⟨(R u7 Z720 7),(R Z5213 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1819,(R Z6194 u28 28),Z1819,Z1819⟩,⟨(R u121 Z2961 121),(R Z7518 u44 44),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4023 u76 76)⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R Z5445 u107 107),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2143,(R Z6724 u68 68),Z2143,Z2143⟩,⟨Z3321,(R Z7760 u28 28),Z3321,Z3321⟩,(R Z4384 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4730,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1363 u28 28),(R (R Z5607 u38 38) u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u80 Z2489 80),Z6892,(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3593⟩,⟨⟨(R Z488 u76 76),Z4935,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u80 Z1646 80),Z5774,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2741,Z7164,Z2741,Z2741⟩,Z3823⟩,⟨⟨(R u1 Z823 1),Z5242,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1866 u68 68),Z6382,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u57 Z3033 57),(R Z7578 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4079 u38 38) u102 102)⟩,⟨⟨Z1105,(R Z5475 u107 107),Z1105,Z1105⟩,⟨Z2185,(R (R Z6754 u28 28) u68 68),Z2185,Z2185⟩,Z3376,(R (R Z4427 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4450,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1114,Z5489,Z1114,Z1114⟩,⟨Z2204,(R Z6761 u68 68),Z2204,Z2204⟩,Z3385⟩,⟨⟨(R Z270 u38 38),(R Z4745 u76 76),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1372,(R Z5639 u117 117),Z1372,Z1372⟩,⟨(R Z2501 u128 128),(R Z6897 u44 44),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3610⟩,⟨⟨Z493,(R (R (R Z4968 u38 38) u93 93) u102 102),Z493,Z493⟩,⟨(R u1 Z1666 1),(R Z5784 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2781 62),Z7210,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3835⟩,⟨⟨(R u65 Z845 65),(R Z5249 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1977,Z6414,Z1977,Z1977⟩,⟨(R u121 Z3055 121),(R Z7590 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z4086 u107 107)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4518 u38 38) u102 102) u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1143 7),(R Z5522 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u109 Z2322 109),(R (R Z6814 u44 44) u68 68),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3439⟩,⟨⟨(R u71 Z325 71),(R (R Z4814 u76 76) u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5670,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2581 u52 52) u58 58),(R Z7000 u28 28),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,Z3649⟩,⟨⟨(R Z623 u45 45),(R (R Z5002 u38 38) u102 102),(R Z623 u45 45),(R Z623 u45 45)⟩,⟨(R Z1734 u38 38),(R Z5966 u68 68),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2877 u117 117),(R Z7256 u28 28),(R Z2877 u117 117),(R Z2877 u117 117)⟩,Z3877⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5278 u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2018 71),(R Z6518 u44 44),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z3181 62),(R Z7651 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩,Z4234⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4566,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1182,(R Z5546 u93 93),Z1182,Z1182⟩,⟨(R u126 (R u109 Z2380 109) 126),(R (R Z6845 u28 28) u68 68),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3509⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z4845 u76 76) u117 117),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1554,(R (R (R Z5708 u38 38) u102 102) u107 107),Z1554,Z1554⟩,⟨(R Z2635 u52 52),(R Z7097 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3713⟩,⟨⟨Z687,Z5040,Z687,Z687⟩,⟨Z1787,Z6058,Z1787,Z1787⟩,⟨(R u57 Z2945 57),Z7342,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z3990 u76 76)⟩,⟨⟨(R u20 Z976 20),(R Z5425 u93 93),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u120 Z2076 120),(R Z6638 u44 44),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3255,(R (R Z7737 u28 28) u44 44),Z3255,Z3255⟩,Z4350⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4670,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R u57 Z1248 57),Z5592,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2452 u79 79) u107 107),(R Z6877 u68 68),(R (R Z2452 u79 79) u107 107),(R (R Z2452 u79 79) u107 107)⟩,Z3564⟩,⟨⟨Z436,(R (R (R Z4872 u76 76) u107 107) u117 117),Z436,Z436⟩,⟨(R (R Z1605 u79 79) u93 93),(R (R Z5738 u38 38) u102 102),(R (R Z1605 u79 79) u93 93),(R (R Z1605 u79 79) u93 93)⟩,⟨(R u116 Z2695 116),(R (R Z7133 u28 28) u44 44),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3783⟩,⟨⟨(R u80 Z799 80),(R Z5223 u93 93),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z6218 u44 44),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7526 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4046 u76 76)⟩,⟨⟨Z1079,(R (R Z5454 u38 38) u102 102),Z1079,Z1079⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z6735 u68 68),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3333,(R Z7799 u44 44),Z3333,Z3333⟩,(R Z4398 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4466,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1123,Z5502,Z1123,Z1123⟩,⟨(R Z2212 u44 44),(R (R Z6775 u44 44) u68 68),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3412⟩,⟨⟨(R Z296 u102 102),(R Z4771 u76 76),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1381,(R Z5648 u117 117),Z1381,Z1381⟩,⟨(R u57 Z2515 57),Z6905,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3615⟩,⟨⟨Z514,(R (R Z4975 u93 93) u117 117),Z514,Z514⟩,⟨(R u65 Z1689 65),(R Z5802 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2816 126),Z7222,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3859⟩,⟨⟨(R u65 Z853 65),Z5256,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1987 7),Z6430,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3071,(R Z7594 u28 28),Z3071,Z3071⟩,Z4119⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4531 u38 38) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1149 7),(R Z5530 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u109 Z2336 109),(R Z6822 u68 68),(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3447⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4822 u76 76) u93 93) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5676 u107 107) u117 117),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2586 u52 52) u58 58),Z7041,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,Z3661⟩,⟨⟨Z652,(R (R Z5007 u38 38) u102 102),Z652,Z652⟩,⟨Z1758,(R (R Z5990 u28 28) u68 68),Z1758,Z1758⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7273,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,Z3881⟩,⟨⟨(R u20 Z921 20),Z5292,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u71 Z2023 71),(R Z6542 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3205 126),(R Z7692 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4315 u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4587,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1206 u56 56),(R (R Z5553 u93 93) u107 107),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u126 Z2393 126),(R Z6857 u68 68),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3519⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4853 u38 38) u76 76) u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1566,(R (R (R Z5713 u38 38) u102 102) u117 117),Z1566,Z1566⟩,⟨(R u116 Z2643 116),Z7104,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3754⟩,⟨⟨(R u80 Z692 80),(R Z5052 u117 117),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1797,Z6114,Z1797,Z1797⟩,⟨(R u121 Z2949 121),(R Z7497 u44 44),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4002 u76 76)⟩,⟨⟨(R (R (R u20 Z996 20) u28 28) u52 52),Z5431,(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨(R u57 Z2099 57),(R Z6675 u44 44),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7748 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩,(R Z4371 u93 93)⟩⟩,⟨⟨⟨Z194,Z4687,Z194,Z194⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R Z5598 u38 38) u102 102),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),Z6884,(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,Z3570⟩,⟨⟨Z453,(R Z4893 u76 76),Z453,Z453⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5745 u38 38) u102 102),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7145,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3789⟩,⟨⟨(R u80 (R (R Z806 u76 76) u79 79) 80),(R Z5230 u93 93),(R u80 (R (R Z806 u76 76) u79 79) 80),(R u80 (R (R Z806 u76 76) u79 79) 80)⟩,⟨Z1849,Z6354,Z1849,Z1849⟩,⟨(R u57 Z3020 57),(R Z7535 u44 44),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4063⟩,⟨⟨Z1092,(R (R (R Z5460 u38 38) u102 102) u117 117),Z1092,Z1092⟩,⟨Z2166,(R Z6741 u68 68),Z2166,Z2166⟩,⟨Z3352,(R Z7812 u44 44),Z3352,Z3352⟩,(R (R Z4407 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4474,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1127,(R (R (R Z5510 u38 38) u93 93) u102 102),Z1127,Z1127⟩,⟨Z2282,(R Z6798 u68 68),Z2282,Z2282⟩,Z3424⟩,⟨⟨(R u7 Z306 7),(R Z4779 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1387,(R (R Z5656 u38 38) u102 102),Z1387,Z1387⟩,⟨(R u121 Z2535 121),(R Z6961 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3620⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4982 u107 107),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u65 Z1698 65),Z5838,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2838,(R Z7234 u44 44),Z2838,Z2838⟩,Z3863⟩,⟨⟨(R u26 (R u20 Z866 20) 26),(R (R Z5262 u38 38) u102 102),(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨(R u7 Z1995 7),Z6450,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z7608 u44 44),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,(R (R Z4210 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4539 u38 38) u102 102) u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1165 71),(R (R (R Z5535 u38 38) u93 93) u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R u109 Z2345 109) u125 125),(R Z6832 u68 68),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3454⟩,⟨⟨(R u7 Z337 7),(R (R Z4829 u76 76) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1470 u30 30),Z5691,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u116 Z2599 116),Z7082,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3670⟩,⟨⟨(R Z677 u30 30),Z5015,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1762,(R Z6010 u68 68),Z1762,Z1762⟩,⟨(R (R u120 Z2928 120) u128 128),Z7291,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,Z3886⟩,⟨⟨Z943,Z5302,Z943,Z943⟩,⟨(R Z2052 u38 38),(R Z6566 u28 28),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u126 Z3209 126),Z7705,(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R (R Z4326 u38 38) u102 102)⟩⟩,⟨⟨⟨Z88,(R Z4614 u107 107),Z88,Z88⟩,⟨Z1222,(R (R Z5573 u93 93) u117 117),Z1222,Z1222⟩,⟨Z2408,(R Z6862 u68 68),Z2408,Z2408⟩,Z3527⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4858 u38 38) u76 76) u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1584,(R (R (R Z5720 u38 38) u102 102) u107 107),Z1584,Z1584⟩,⟨(R u116 Z2648 116),(R Z7118 u28 28),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3760⟩,⟨⟨Z703,Z5210,Z703,Z703⟩,⟨(R Z1816 u107 107),Z6182,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z2955 121),(R Z7512 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4011 u76 76)⟩,⟨⟨Z1046,Z5441,Z1046,Z1046⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z6717 u68 68),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z3317,(R Z7753 u28 28),Z3317,Z3317⟩,(R (R (R Z4380 u38 38) u93 93) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4714 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1341,(R (R Z5603 u38 38) u102 102),Z1341,Z1341⟩,⟨(R u80 Z2484 80),Z6889,(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3579⟩,⟨⟨Z462,(R (R Z4926 u38 38) u102 102),Z462,Z462⟩,⟨(R u80 Z1640 80),(R (R Z5752 u38 38) u102 102),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z7154 u44 44),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3809⟩,⟨⟨Z811,(R (R Z5236 u38 38) u102 102),Z811,Z811⟩,⟨(R u116 Z1856 116),Z6366,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u57 Z3030 57),(R Z7557 u44 44),(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4071⟩,⟨⟨(R Z1101 u30 30),Z5471,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2177,(R Z6750 u68 68),Z2177,Z2177⟩,⟨Z3372,(R Z7827 u44 44),Z3372,Z3372⟩,(R Z4418 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4494,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1135 7),(R Z5516 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2291 u76 76) u107 107),(R (R Z6808 u28 28) u68 68),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3430⟩,⟨⟨(R u71 Z318 71),(R (R Z4804 u76 76) u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1391,(R (R Z5661 u38 38) u102 102),Z1391,Z1391⟩,⟨(R Z2556 u117 117),(R Z6982 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3641⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),(R (R Z4991 u38 38) u102 102),(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨(R u65 Z1704 65),(R Z5859 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u120 Z2856 120),(R Z7250 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3873⟩,⟨⟨(R u26 Z882 26),(R (R Z5267 u38 38) u102 102),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u71 Z2010 71),(R Z6494 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z3120 u128 128),(R Z7623 u44 44),(R Z3120 u128 128),(R Z3120 u128 128)⟩,Z4215⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4550 u38 38) u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1172 71),(R (R (R Z5540 u38 38) u93 93) u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u62 Z2360 62),(R (R Z6840 u28 28) u68 68),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3501⟩,⟨⟨(R u7 Z344 7),(R (R Z4834 u76 76) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u126 Z1542 126),Z5700,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2625,Z7088,Z2625,Z2625⟩,Z3696⟩,⟨⟨(R u80 Z681 80),(R Z5023 u107 107),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1768,Z6030,Z1768,Z1768⟩,⟨(R u57 Z2941 57),Z7332,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z3974 u76 76)⟩,⟨⟨(R Z968 u84 84),(R Z5418 u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u120 Z2062 120),Z6610,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R Z3232 u64 64),(R Z7723 u44 44),(R Z3232 u64 64),(R Z3232 u64 64)⟩,(R Z4334 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4654,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1229 u84 84),(R (R Z5582 u93 93) u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u109 Z2429 109),(R Z6866 u68 68),(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3534⟩,⟨⟨(R u65 Z427 65),(R (R Z4864 u76 76) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1600 u79 79) u93 93),(R (R Z5732 u38 38) u102 102),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨Z2658,(R Z7129 u28 28),Z2658,Z2658⟩,Z3776⟩,⟨⟨(R u7 Z722 7),Z5216,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1822,Z6198,Z1822,Z1822⟩,⟨(R u121 Z2962 121),(R Z7522 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4026 u76 76)⟩,⟨⟨(R (R Z1074 u93 93) u117 117),Z5448,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2145,(R Z6726 u68 68),Z2145,Z2145⟩,⟨Z3323,(R (R Z7763 u28 28) u44 44),Z3323,Z3323⟩,(R (R Z4386 u93 93) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4734 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1364 u28 28),Z5611,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2491,Z6893,Z2491,Z2491⟩,Z3594⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4955 u38 38) u102 102),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u80 Z1649 80),(R Z5775 u117 117),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2744,(R Z7167 u44 44),Z2744,Z2744⟩,Z3824⟩,⟨⟨(R u1 Z825 1),(R Z5243 u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1893 u38 38) u45 45),(R Z6386 u44 44),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨(R u57 Z3034 57),Z7581,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4080 u38 38) u102 102)⟩,⟨⟨Z1106,(R Z5476 u107 107),Z1106,Z1106⟩,⟨Z2186,(R Z6756 u68 68),Z2186,Z2186⟩,Z3378,Z4430⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4454 u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1118,Z5494,Z1118,Z1118⟩,⟨Z2207,(R Z6767 u68 68),Z2207,Z2207⟩,Z3386⟩,⟨⟨Z287,(R Z4746 u76 76),Z287,Z287⟩,⟨Z1373,Z5642,Z1373,Z1373⟩,⟨Z2507,Z6898,Z2507,Z2507⟩,Z3611⟩,⟨⟨Z497,(R (R Z4970 u93 93) u107 107),Z497,Z497⟩,⟨(R u1 Z1669 1),Z5788,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u62 Z2790 62),(R Z7211 u44 44),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3841⟩,⟨⟨(R u65 Z847 65),Z5252,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1981 7),Z6418,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3057 121),(R Z7591 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩,Z4095⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4519 u38 38) u102 102) u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1145 7),(R (R Z5523 u93 93) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u109 Z2325 109),(R Z6818 u68 68),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3441⟩,⟨⟨(R u71 Z326 71),(R (R (R (R Z4815 u38 38) u76 76) u93 93) u102 102),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5673 u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2582 u52 52) u58 58),(R Z7018 u44 44),(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,Z3651⟩,⟨⟨(R Z625 u45 45),(R (R (R Z5003 u38 38) u102 102) u107 107),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R Z1735 u38 38),(R Z5974 u68 68),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u120 (R u116 Z2905 116) 120),(R Z7261 u44 44),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,Z3878⟩,⟨⟨(R Z915 u90 90),(R Z5279 u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u71 Z2019 71),Z6522,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z3191 62),(R Z7688 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩,Z4248⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4570,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z1183 20),(R (R Z5547 u93 93) u117 117),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u126 (R u109 Z2384 109) 126),(R (R Z6847 u28 28) u68 68),(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3510⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4847 u76 76),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1557,(R (R Z5710 u38 38) u102 102),Z1557,Z1557⟩,⟨(R Z2637 u52 52),Z7100,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3715⟩,⟨⟨(R u80 Z689 80),Z5042,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1788,(R Z6062 u28 28),Z1788,Z1788⟩,⟨(R u57 Z2946 57),(R Z7357 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z3994 u76 76) u93 93)⟩,⟨⟨(R u20 Z982 20),(R Z5426 u93 93),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z2078 u102 102),(R Z6639 u44 44),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3256,(R Z7741 u28 28),Z3256,Z3256⟩,Z4362⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4671,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u121 Z1276 121),(R Z5594 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2454,(R (R Z6878 u44 44) u68 68),Z2454,Z2454⟩,Z3566⟩,⟨⟨Z440,(R (R Z4875 u76 76) u107 107),Z440,Z440⟩,⟨Z1606,(R (R (R Z5739 u38 38) u102 102) u117 117),Z1606,Z1606⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z7134 u28 28),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3784⟩,⟨⟨(R u80 Z800 80),(R (R (R Z5224 u38 38) u93 93) u102 102),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1845,Z6222,Z1845,Z1845⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7527 u28 28) u44 44),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4054⟩,⟨⟨Z1082,(R (R (R Z5455 u38 38) u102 102) u107 107),Z1082,Z1082⟩,⟨(R Z2161 u58 58),(R Z6737 u68 68),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3337,Z7800,Z3337,Z3337⟩,(R Z4399 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4467,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1124,(R Z5504 u117 117),Z1124,Z1124⟩,⟨(R Z2213 u44 44),(R Z6794 u68 68),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3413⟩,⟨⟨(R Z297 u102 102),(R (R (R Z4773 u38 38) u76 76) u102 102),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1384,Z5652,Z1384,Z1384⟩,⟨(R u57 Z2518 57),Z6906,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3616⟩,⟨⟨Z515,(R Z4977 u93 93),Z515,Z515⟩,⟨(R u65 Z1692 65),(R Z5806 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2825,(R Z7223 u44 44),Z2825,Z2825⟩,Z3860⟩,⟨⟨(R u65 Z854 65),(R (R Z5258 u38 38) u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1990 7),(R Z6434 u44 44),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z7596 u28 28),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩,(R Z4199 u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4534 u38 38) u102 102),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1158 71),(R Z5531 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u109 Z2339 109),(R (R Z6825 u44 44) u68 68),(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3449⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z4825 u76 76) u93 93),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5678 u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u116 Z2589 116),(R Z7043 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3663⟩,⟨⟨Z657,(R (R (R Z5008 u38 38) u102 102) u117 117),Z657,Z657⟩,⟨(R Z1759 u102 102),(R Z5994 u68 68),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u120 (R u116 Z2916 116) 120),Z7275,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,Z3882⟩,⟨⟨(R u20 Z922 20),Z5298,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2030,(R Z6550 u28 28),Z2030,Z2030⟩,⟨(R u126 Z3206 126),(R (R Z7693 u28 28) u44 44),(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4316 u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4594 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1210,(R (R (R Z5555 u93 93) u107 107) u117 117),Z1210,Z1210⟩,⟨Z2401,(R Z6858 u68 68),Z2401,Z2401⟩,Z3522⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4854 u38 38) u76 76) u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1574,(R (R Z5715 u38 38) u102 102),Z1574,Z1574⟩,⟨(R u116 Z2645 116),Z7107,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3756⟩,⟨⟨(R u80 Z693 80),Z5056,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R Z1813 u107 107),(R Z6130 u28 28),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u121 Z2951 121),Z7498,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R (R Z4006 u38 38) u76 76) u102 102)⟩,⟨⟨Z1023,Z5433,Z1023,Z1023⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z6690 u44 44),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7749 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩,(R Z4374 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4690,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R Z5599 u38 38) u102 102) u107 107),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2480 u16 16) u44 44) u64 64),Z6885,(R (R (R Z2480 u16 16) u44 44) u64 64),(R (R (R Z2480 u16 16) u44 44) u64 64)⟩,Z3572⟩,⟨⟨(R u26 Z456 26),(R Z4897 u76 76),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u80 Z1635 80),(R (R Z5746 u38 38) u102 102),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u120 (R u116 Z2704 116) 120),Z7147,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3801⟩,⟨⟨(R u80 (R (R Z807 u76 76) u79 79) 80),(R (R Z5231 u93 93) u117 117),(R u80 (R (R Z807 u76 76) u79 79) 80),(R u80 (R (R Z807 u76 76) u79 79) 80)⟩,⟨(R u116 Z1850 116),Z6358,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u57 Z3021 57),(R Z7548 u44 44),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4064⟩,⟨⟨Z1095,(R (R Z5462 u38 38) u102 102),Z1095,Z1095⟩,⟨Z2171,(R Z6743 u68 68),Z2171,Z2171⟩,⟨Z3353,(R Z7814 u44 44),Z3353,Z3353⟩,(R Z4414 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4478 u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1128,(R Z5511 u93 93),Z1128,Z1128⟩,⟨Z2285,(R (R Z6802 u44 44) u68 68),Z2285,Z2285⟩,Z3425⟩,⟨⟨(R u7 Z314 7),(R (R Z4799 u76 76) u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1388,(R (R Z5657 u38 38) u102 102),Z1388,Z1388⟩,⟨(R u121 Z2541 121),(R Z6972 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3632⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),Z4985,(R (R (R Z544 u76 76) u79 79) u107 107),(R (R (R Z544 u76 76) u79 79) u107 107)⟩,⟨(R u65 Z1700 65),Z5852,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2842,(R Z7238 u28 28),Z2842,Z2842⟩,Z3864⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R (R Z5263 u38 38) u102 102),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R u7 Z1996 7),(R Z6454 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u116 Z3105 116),Z7613,(R u116 Z3105 116),(R u116 Z3105 116)⟩,(R (R Z4211 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4540 u38 38) u102 102) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1167 71),(R (R (R Z5536 u38 38) u93 93) u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z6834 u68 68),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3456⟩,⟨⟨(R u7 Z338 7),(R Z4831 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1471 u30 30),(R Z5694 u117 117),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u116 Z2602 116),Z7083,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3689⟩,⟨⟨(R (R Z678 u16 16) u30 30),Z5016,(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨(R Z1763 u102 102),(R (R Z6014 u44 44) u68 68),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u57 Z2938 57),(R Z7316 u44 44),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z3895 u76 76)⟩,⟨⟨(R Z964 u84 84),Z5305,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z6586 u44 44),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z7708 u44 44),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,Z4330⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4618 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u120 Z1223 120),(R Z5576 u93 93),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2418,(R Z6863 u68 68),Z2418,Z2418⟩,Z3528⟩,⟨⟨(R u65 Z421 65),(R (R Z4859 u76 76) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1586,(R (R (R (R Z5721 u38 38) u102 102) u107 107) u117 117),Z1586,Z1586⟩,⟨(R u116 Z2649 116),Z7121,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3762⟩,⟨⟨(R u7 Z716 7),(R (R Z5211 u38 38) u102 102),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1817 u107 107),Z6183,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2956 121),Z7515,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4012 u76 76)⟩,⟨⟨Z1049,Z5442,Z1049,Z1049⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z6719 u68 68),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3318,(R Z7758 u28 28),Z3318,Z3318⟩,(R Z4382 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4715 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1358,(R (R (R Z5604 u38 38) u102 102) u117 117),Z1358,Z1358⟩,⟨Z2485,Z6890,Z2485,Z2485⟩,Z3589⟩,⟨⟨Z484,Z4927,Z484,Z484⟩,⟨Z1643,(R Z5759 u107 107),Z1643,Z1643⟩,⟨Z2720,Z7155,Z2720,Z2720⟩,Z3818⟩,⟨⟨(R u1 Z814 1),(R Z5238 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u116 Z1858 116),Z6370,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u57 Z3031 57),(R Z7563 u44 44),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4074⟩,⟨⟨Z1103,Z5472,Z1103,Z1103⟩,⟨Z2180,(R Z6751 u68 68),Z2180,Z2180⟩,⟨Z3373,(R Z7843 u44 44),Z3373,Z3373⟩,(R Z4419 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4506,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1137 7),(R (R Z5517 u93 93) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z6810 u68 68),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3433⟩,⟨⟨(R u71 Z319 71),(R Z4806 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1392,(R (R Z5662 u38 38) u102 102),Z1392,Z1392⟩,⟨Z2560,(R Z6988 u44 44),Z2560,Z2560⟩,Z3642⟩,⟨⟨Z599,Z4995,Z599,Z599⟩,⟨Z1712,(R Z5958 u68 68),Z1712,Z1712⟩,⟨(R u120 Z2859 120),(R Z7252 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z3874⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5270,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2012 71),Z6498,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7627 u44 44),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R Z4218 u107 107)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4552 u38 38) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1174 71),(R (R (R Z5541 u38 38) u93 93) u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u62 Z2364 62),(R (R Z6841 u28 28) u68 68),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3503⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4837 u76 76),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u126 Z1546 126),Z5701,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2629,Z7090,Z2629,Z2629⟩,Z3707⟩,⟨⟨Z683,(R Z5027 u107 107),Z683,Z683⟩,⟨Z1773,Z6031,Z1773,Z1773⟩,⟨(R u57 Z2942 57),(R Z7333 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z3975 u76 76)⟩,⟨⟨Z969,(R Z5419 u93 93),Z969,Z969⟩,⟨(R u120 Z2064 120),(R Z6614 u44 44),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R Z3233 u64 64),(R Z7727 u44 44),(R Z3233 u64 64),(R Z3233 u64 64)⟩,(R Z4336 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4658 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1235,(R Z5586 u93 93),Z1235,Z1235⟩,⟨(R u109 Z2430 109),(R Z6868 u68 68),(R u109 Z2430 109),(R u109 Z2430 109)⟩,Z3546⟩,⟨⟨(R u65 Z428 65),(R Z4866 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1602 u79 79) u93 93),(R (R Z5733 u38 38) u102 102),(R (R Z1602 u79 79) u93 93),(R (R Z1602 u79 79) u93 93)⟩,⟨Z2665,(R Z7130 u28 28),Z2665,Z2665⟩,Z3778⟩,⟨⟨(R u7 Z723 7),Z5217,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1825,Z6202,Z1825,Z1825⟩,⟨(R u121 Z2963 121),(R Z7523 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4027 u76 76)⟩,⟨⟨(R (R Z1075 u93 93) u117 117),Z5449,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2154,(R (R Z6727 u44 44) u68 68),Z2154,Z2154⟩,⟨Z3325,(R Z7767 u28 28),Z3325,Z3325⟩,(R (R Z4387 u93 93) u107 107)⟩⟩,⟨⟨⟨Z247,(R (R Z4737 u76 76) u93 93),Z247,Z247⟩,⟨(R Z1365 u28 28),(R Z5613 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u80 Z2493 80),Z6894,(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3595⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4957 u107 107),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1654 u128 128),Z5777,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2745,Z7203,Z2745,Z2745⟩,Z3825⟩,⟨⟨(R u1 Z827 1),Z5245,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1894 u38 38),Z6390,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u121 Z3045 121),(R Z7584 u44 44),(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4082⟩,⟨⟨Z1108,(R Z5479 u107 107),Z1108,Z1108⟩,⟨Z2187,(R Z6757 u68 68),Z2187,Z2187⟩,Z3380,(R Z4434 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25128 ok25128)
