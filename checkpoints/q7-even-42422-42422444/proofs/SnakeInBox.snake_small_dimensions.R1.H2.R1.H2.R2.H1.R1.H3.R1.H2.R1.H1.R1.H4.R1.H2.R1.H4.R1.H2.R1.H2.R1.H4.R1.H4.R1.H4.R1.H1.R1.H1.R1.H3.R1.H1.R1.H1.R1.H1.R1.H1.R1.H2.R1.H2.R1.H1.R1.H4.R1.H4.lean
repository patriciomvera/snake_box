import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s27348 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8412526031313100505116) (lf 90117) (lf 90117)) (node (lf 12148121765) (lf 1117018059967381604) (lf 12148121765) (lf 12148121765)) (node (lf 13758931085) (lf 7969849206241004863510) (lf 13758931085) (lf 13758931085)) (lf 3252619)) (node (node (lf 1155085) (lf 9150503889449974857772) (lf 1155085) (lf 1155085)) (node (lf 3154468903) (lf 6272631650169745866760) (lf 3154468903) (lf 3154468903)) (node (lf 1540282755513466950) (lf 828755800930730020) (lf 1540282755513466950) (lf 1540282755513466950)) (lf 3522871)) (node (node (lf 3557007381) (lf 981890277923356726) (lf 3557007381) (lf 3557007381)) (node (lf 1396146124410372118) (lf 7453151215494289850380) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 7181492323) (lf 7969903271426765963326) (lf 7181492323) (lf 7181492323)) (lf 3424627)) (node (node (lf 6375596059) (lf 1026926275271098432) (lf 6375596059) (lf 6375596059)) (node (lf 13490495621) (lf 720657311219318804) (lf 13490495621) (lf 13490495621)) (lf 1679533) (lf 136348770959414))) (node (node (node (lf 1204363) (lf 864776897476165660) (lf 1204363) (lf 1204363)) (node (lf 11745419427) (lf 130849736343656) (lf 11745419427) (lf 11745419427)) (node (lf 16040714443) (lf 999881587628425238) (lf 16040714443) (lf 16040714443)) (lf 3293453)) (node (node (lf 1187979) (lf 900818886352879668) (lf 1187979) (lf 1187979)) (node (lf 1450033) (lf 765686710423339016) (lf 1450033) (lf 1450033)) (node (lf 16711950553) (lf 1071946878650482724) (lf 16711950553) (lf 16711950553)) (lf 3195211)) (node (node (lf 1543675913) (lf 1008918473160097846) (lf 1543675913) (lf 1543675913)) (node (lf 1564735) (lf 7305604284502109274124) (lf 1564735) (lf 1564735)) (node (lf 13134604255219358924836) (lf 1071965570348154950) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 3473789)) (node (node (lf 6509830173) (lf 8412724213885960978504) (lf 6509830173) (lf 6509830173)) (node (lf 1035941177349128326) (lf 8781559987581718446100) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1080995317645164718) (lf 1026932871938015243))) (node (node (node (lf 10000343173) (lf 8855446047466539712540) (lf 10000343173) (lf 10000343173)) (node (lf 96768164659336) (lf 7305577260705321746440) (lf 96768164659336) (lf 96768164659336)) (node (lf 15101141137) (lf 8781388857392947822624) (lf 15101141137) (lf 15101141137)) (lf 3522845)) (node (node (lf 1140957193) (lf 8265042163909842763828) (lf 1140957193) (lf 1140957193)) (node (lf 132504104607917) (lf 7969849198544423469064) (lf 132504104607917) (lf 132504104607917)) (node (lf 120410617757850) (lf 7969786166841337839658) (lf 120410617757850) (lf 120410617757850)) (lf 3490139)) (node (node (lf 120407194837147) (lf 125351439925302) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115691389105) (lf 7969786150348663422988) (lf 106115691389105) (lf 106115691389105)) (lf 135805189808295) (lf 1116978478823964700)) (node (node (lf 1008911880453079184) (lf 8855446073854818779212) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 110514274869385) (lf 8781370837496880168982) (lf 110514274869385) (lf 110514274869385)) (lf 811091) (lf 123154362876000))) (node (node (node (lf 1237127) (lf 1035922479140749356) (lf 1237127) (lf 1237127)) (node (lf 24741897609229) (lf 675614717875765256) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698569875) (lf 7305793446681575456800) (lf 14698569875) (lf 14698569875)) (lf 3211569)) (node (node (lf 1204243) (lf 8412724202890844700724) (lf 1204243) (lf 1204243)) (node (lf 1387172460461703204) (lf 8191327221019652587528) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 122610177917086) (lf 108864000032838) (lf 122610177917086) (lf 122610177917086)) (lf 3309929)) (node (node (lf 1279039888305586188) (lf 8043699256020504772672) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 14161600707) (lf 8191029990041315360788) (lf 14161600707) (lf 14161600707)) (lf 66528037642313) (lf 1026919677798285323)) (node (node (lf 15235113123) (lf 9150621008329054142554) (lf 15235113123) (lf 15235113123)) (node (lf 8043708269824413548682) (lf 7231889371298733047830) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2039929) (lf 1117019160485757030)))) (node (node (node (node (lf 548875) (lf 900805692213346332) (lf 548875) (lf 548875)) (node (lf 15369412773) (lf 1117024657037197418) (lf 15369412773) (lf 15369412773)) (node (lf 5302214727) (lf 7305793441184017317910) (lf 5302214727) (lf 5302214727)) (lf 3350935)) (node (node (lf 95118293082253) (lf 8855419034664868462636) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449468967) (lf 8191093033839028895752) (lf 7449468967) (lf 7449468967)) (node (lf 1540282755110715414) (lf 828759099465662500) (lf 1540282755110715414) (lf 1540282755110715414)) (lf 3408193)) (node (node (lf 12147925139) (lf 105560230330422) (lf 12147925139) (lf 12147925139)) (node (lf 16711622837) (lf 8781316788803793485836) (lf 16711622837) (lf 16711622837)) (node (lf 15369789635) (lf 7453376426261984362564) (lf 15369789635) (lf 15369789635)) (lf 3408249)) (node (node (lf 10805829787) (lf 8855473088855513284672) (lf 10805829787) (lf 10805829787)) (node (lf 8412634141899923931268) (lf 6494019607249497178132) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7584211051) (lf 1026926277217255488))) (node (node (node (lf 1597587) (lf 8412616103305648078876) (lf 1597587) (lf 1597587)) (node (lf 11879637157) (lf 5903588682303826657288) (lf 11879637157) (lf 11879637157)) (node (lf 13893214409) (lf 7305631313796454940698) (lf 13893214409) (lf 13893214409)) (lf 3293455)) (node (node (lf 1695889) (lf 1035926877187260468) (lf 1695889) (lf 1695889)) (node (lf 62126769446929) (lf 7305703361494888349704) (lf 62126769446929) (lf 62126769446929)) (node (lf 1794139) (lf 101166210678822) (lf 1794139) (lf 1794139)) (lf 3375437)) (node (node (lf 5972877321) (lf 1008926169741606966) (lf 5972877321) (lf 5972877321)) (node (lf 4228309039) (lf 7453205258689818394636) (lf 4228309039) (lf 4228309039)) (node (lf 57731273482311) (lf 999917871512141912) (lf 57731273482311) (lf 57731273482311)) (lf 3383707)) (node (node (lf 87046201075363972919820304) (lf 8486529204579442917448) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 40136939708425) (lf 5903651740395191353366) (lf 40136939708425) (lf 40136939708425)) (lf 1974385) (lf 1117004866834595916))) (node (node (node (lf 11074117765) (lf 1116978477548781596) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 5682272789415183171592) (lf 1400875) (lf 1400875)) (node (lf 1008919579920498832) (lf 8781415878990712094752) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 3195173)) (node (node (lf 3288473609) (lf 8855337974269622157364) (lf 3288473609) (lf 3288473609)) (node (lf 132504104607889) (lf 7305793433487435923464) (lf 132504104607889) (lf 132504104607889)) (node (lf 794719) (lf 999900284157935664) (lf 794719) (lf 794719)) (lf 3440993)) (node (node (lf 10671579283) (lf 1080990361923141686) (lf 10671579283) (lf 10671579283)) (node (lf 106115624272048) (lf 7969849200743446724620) (lf 106115624272048) (lf 106115624272048)) (lf 1108012517094375590) (lf 1008900883859898412)) (node (node (lf 2885984291) (lf 1117004865827848268) (lf 2885984291) (lf 2885984291)) (node (lf 14564270277) (lf 7231862349700968775702) (lf 14564270277) (lf 14564270277)) (lf 2023651) (lf 1035953267681312868))) (node (node (node (lf 9740205138888510980100) (lf 7379562415175108132908) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1351104630041640972) (lf 7305604282303086018568) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14564237461) (lf 7969885240535582031904) (lf 14564237461) (lf 14564237461)) (lf 3326257)) (node (node (lf 10403094675) (lf 9150593965840568942644) (lf 10403094675) (lf 10403094675)) (node (lf 101716973740197) (lf 1071931485487693832) (lf 101716973740197) (lf 101716973740197)) (node (lf 193520556818464) (lf 999917876880851032) (lf 193520556818464) (lf 193520556818464)) (lf 3441003)) (node (node (lf 88521223348365) (lf 8265123235300205346880) (lf 88521223348365) (lf 88521223348365)) (node (lf 8338874188302428700867) (lf 6272586620770541846548) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 61030076801099) (lf 1080962874132037643)) (node (node (lf 55528894275619) (lf 8486529217773582450784) (lf 55528894275619) (lf 55528894275619)) (node (lf 981897982089117834) (lf 7969786155846221561878) (lf 981897982089117834) (lf 981897982089117834)) (lf 16712122584) (lf 1117024658043895920)))) (node (node (node (node (lf 1138821) (lf 1035913683047727132) (lf 1138821) (lf 1138821)) (node (lf 125906229436549) (lf 720652914045222924) (lf 125906229436549) (lf 125906229436549)) (node (lf 7449731143) (lf 7969885235038023893014) (lf 7449731143) (lf 7449731143)) (lf 3514795)) (node (node (lf 112711552966797) (lf 1008900881645305900) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819243183) (lf 7231871349203642138632) (lf 12819243183) (lf 12819243183)) (node (lf 794713) (lf 891813892295540772) (lf 794713) (lf 794713)) (lf 3547567)) (node (node (lf 12147925125) (lf 981894675969933366) (lf 12147925125) (lf 12147925125)) (node (lf 12819259547) (lf 828744804203675660) (lf 12819259547) (lf 12819259547)) (node (lf 1035953273856082082) (lf 999906876395864132) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3506553)) (node (node (lf 10671579287) (lf 9150666030031676768320) (lf 10671579287) (lf 10671579287)) (node (lf 6912860231) (lf 972878684514615316) (lf 6912860231) (lf 6912860231)) (lf 7449960551) (lf 1008916276754251848))) (node (node (node (lf 872488965) (lf 8265123215508996046876) (lf 872488965) (lf 872488965)) (node (lf 11879637129) (lf 7305541231908302716936) (lf 11879637129) (lf 11879637129)) (node (lf 16175079631) (lf 972878684917268506) (lf 16175079631) (lf 16175079631)) (lf 3162395)) (node (node (lf 1302663) (lf 7379562419573154644020) (lf 1302663) (lf 1302663)) (node (lf 11216124835161333678096) (lf 882806691161735176) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1558297154224275482) (lf 8781505954281794551846) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3359063)) (node (node (lf 5972959241) (lf 1080983764853276726) (lf 5972959241) (lf 5972959241)) (node (lf 12953575583) (lf 7305649320498383061004) (lf 12953575583) (lf 12953575583)) (lf 56631493189671) (lf 3506559)) (node (node (lf 106113677893777) (lf 8855473093253559795784) (lf 106113677893777) (lf 106113677893777)) (node (lf 57730333745221) (lf 6493974572352735019030) (lf 57730333745221) (lf 57730333745221)) (lf 202317723713584) (lf 1026940570868416602))) (node (node (node (lf 13221798021) (lf 8412526040109193527340) (lf 13221798021) (lf 13221798021)) (node (lf 10994736874783047434250) (lf 6493929528659879837704) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1080987069563076752) (lf 855785095008075808) (lf 1080987069563076752) (lf 1080987069563076752)) (lf 3309863)) (node (node (lf 11879456909) (lf 918833287144243252) (lf 11879456909) (lf 11879456909)) (node (lf 3557187619) (lf 8781532959386884407304) (lf 3557187619) (lf 3557187619)) (node (lf 778271) (lf 1071953475720249392) (lf 778271) (lf 778271)) (lf 3391845)) (node (node (lf 1286173) (lf 7527172407557188288576) (lf 1286173) (lf 1286173)) (node (lf 4765294659) (lf 8781623033578455236620) (lf 4765294659) (lf 4765294659)) (lf 66527500755045) (lf 98965106638900)) (node (node (lf 11208532131) (lf 1008926170412744794) (lf 11208532131) (lf 11208532131)) (node (lf 972888033719779464) (lf 6494001593950499291158) (lf 972888033719779464) (lf 972888033719779464)) (lf 1859763) (lf 1080989263955099748))) (node (node (node (lf 106507) (lf 9150449846254446313516) (lf 106507) (lf 106507)) (node (lf 11879686285) (lf 828750301493461000) (lf 11879686285) (lf 11879686285)) (node (lf 14094467220) (lf 7969903254934091546656) (lf 14094467220) (lf 14094467220)) (lf 3473717)) (node (node (lf 12013723795) (lf 9150611980239078457396) (lf 12013723795) (lf 12013723795)) (node (lf 101167217918116) (lf 6051198665889813790732) (lf 101167217918116) (lf 101167217918116)) (node (lf 123710025179297) (lf 1071978769453793374) (lf 123710025179297) (lf 123710025179297)) (lf 3342703)) (node (node (lf 86321998758028) (lf 8855419045659984740416) (lf 86321998758028) (lf 86321998758028)) (node (lf 55530505150469) (lf 6272613642368306118676) (lf 55530505150469) (lf 55530505150469)) (lf 1630363545429098538) (lf 109955995058183)) (node (node (lf 10773132750418740527108) (lf 1035951066711900256) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 182524098199564) (lf 882806692101259286) (lf 182524098199564) (lf 182524098199564)) (lf 7449862207) (lf 8264916049926136627228)))) (node (node (node (node (lf 1138823) (lf 7379562406379015110684) (lf 1138823) (lf 1138823)) (node (lf 10846928735012479320070) (lf 855771897982861344) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1827023) (lf 8191264178321450680342) (lf 1827023) (lf 1827023)) (lf 3211529)) (node (node (lf 7527046286980976582794) (lf 9150620983040286703660) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16040452267) (lf 747672311913824264) (lf 16040452267) (lf 16040452267)) (node (lf 6510288969) (lf 7969849213937586257956) (lf 6510288969) (lf 6510288969)) (lf 3293511)) (node (node (lf 86871553228934) (lf 109958276907062) (lf 86871553228934) (lf 86871553228934)) (node (lf 12752142490) (lf 8191029985643268849676) (lf 12752142490) (lf 12752142490)) (node (lf 13134604255219359170628) (lf 8191327255104513048646) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3375485)) (node (node (lf 14966579351) (lf 9150503904843137646664) (lf 14966579351) (lf 14966579351)) (node (lf 927851487757353094) (lf 7969849205141493235732) (lf 927851487757353094) (lf 927851487757353094)) (lf 132507192058063) (lf 1080973870792310856))) (node (node (node (lf 2483134469) (lf 9150566931048665137180) (lf 2483134469) (lf 2483134469)) (node (lf 12416491657) (lf 5682263782215928414216) (lf 12416491657) (lf 12416491657)) (node (lf 16175079629) (lf 6493992592248802672672) (lf 16175079629) (lf 16175079629)) (lf 3293467)) (node (node (lf 1695903) (lf 8486367063997741006900) (lf 1695903) (lf 1695903)) (node (lf 16174686383) (lf 999900281473581064) (lf 16174686383) (lf 16174686383)) (node (lf 122610245001371) (lf 972868785957175334) (lf 122610245001371) (lf 122610245001371)) (lf 3359067)) (node (node (lf 85232590831888008332066826) (lf 123152416636982) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 175926223028272) (lf 7305676342096147333132) (lf 175926223028272) (lf 175926223028272)) (lf 131407143526567) (lf 900805696441352220)) (node (node (lf 864779649745649808) (lf 9150666034429723279432) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 12101532535098123534404) (lf 7305631311597431685142) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 1974449) (lf 1026943867054456839))) (node (node (node (lf 188423) (lf 900814488306368556) (lf 188423) (lf 188423)) (node (lf 783720904639398026) (lf 7305586267904576503816) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1794259) (lf 972878685319921696) (lf 1794259) (lf 1794259)) (lf 3309867)) (node (node (lf 1187977) (lf 8486484157588052852788) (lf 1187977) (lf 1187977)) (node (lf 12148170899) (lf 891787499989942280) (lf 12148170899) (lf 12148170899)) (node (lf 1008928926708908190) (lf 104465953521726) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3539301)) (node (node (lf 18143888187405) (lf 8486403099391829803072) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624713411) (lf 6051207677487115059220) (lf 13624713411) (lf 13624713411)) (lf 66527500755017) (lf 981883680853491723)) (node (node (lf 11476983971) (lf 8855464095949909688410) (lf 11476983971) (lf 11476983971)) (node (lf 99740291233317385788735498) (lf 7969741119849947774998) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 958565) (lf 126450951569419))) (node (node (node (lf 1155211) (lf 8486403088396713525292) (lf 1155211) (lf 1155211)) (node (lf 3288719403) (lf 7969714090555602108424) (lf 3288719403) (lf 3288719403)) (node (lf 6376071191) (lf 8781623044573571514400) (lf 6376071191) (lf 6376071191)) (lf 3408183)) (node (node (lf 7748434236364146507923) (lf 1080962874132480052) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307680295) (lf 828743704692031500) (lf 34638307680295) (lf 34638307680295)) (node (lf 1859683) (lf 7969885257028256448574) (lf 1859683) (lf 1859683)) (lf 3457393)) (node (node (lf 4228128799) (lf 1008911876761583680) (lf 4228128799) (lf 4228128799)) (node (lf 13758931139) (lf 7305631310497920057364) (lf 13758931139) (lf 13758931139)) (lf 1974477) (lf 126452897726518)) (node (node (lf 15369281699) (lf 1117015860944126048) (lf 15369281699) (lf 15369281699)) (node (lf 1679563) (lf 999900282413105174) (lf 1679563) (lf 1679563)) (lf 3162371) (lf 7379508363183486566428))))) (node (node (node (node (node (lf 286725) (lf 8486313007608072929308) (lf 286725) (lf 286725)) (node (lf 11611185285) (lf 9150666049822886068324) (lf 11611185285) (lf 11611185285)) (node (lf 1679501) (lf 8191210135125922136086) (lf 1679501) (lf 1679501)) (lf 3260675)) (node (node (lf 42334217805837) (lf 8265123224305089069100) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228243499) (lf 6493992579054663139336) (lf 4228243499) (lf 4228243499)) (node (lf 1540282755513466902) (lf 7305676355290286866468) (lf 1540282755513466902) (lf 1540282755513466902)) (lf 3309887)) (node (node (lf 3556941829) (lf 1008911876090232886) (lf 3556941829) (lf 3556941829)) (node (lf 1396149973036613654) (lf 7969660049559096819724) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 7181459523) (lf 8191327250706466537534) (lf 7181459523) (lf 7181459523)) (lf 3539315)) (node (node (lf 4228112407) (lf 8855464081656258527296) (lf 4228112407) (lf 4228112407)) (node (lf 15369609413) (lf 6272631656766815633428) (lf 15369609413) (lf 15369609413)) (lf 131956697825452) (lf 900825483422728199))) (node (node (node (lf 1335435) (lf 8855301932278463594524) (lf 1335435) (lf 1335435)) (node (lf 15503515811) (lf 5460866824533992112136) (lf 15503515811) (lf 15503515811)) (node (lf 14966972615) (lf 1071939182069088278) (lf 14966972615) (lf 14966972615)) (lf 3162383)) (node (node (lf 1187975) (lf 981883680853508148) (lf 1187975) (lf 1187975)) (node (lf 35737416605713) (lf 8781415865796572561416) (lf 35737416605713) (lf 35737416605713)) (node (lf 16711885001) (lf 7305703377987562766374) (lf 16711885001) (lf 16711885001)) (lf 3244363)) (node (node (lf 5972877333) (lf 1026932871938015286) (lf 5972877333) (lf 5972877333)) (node (lf 4362592311) (lf 6272613637970259607564) (lf 4362592311) (lf 4362592311)) (node (lf 15369543845) (lf 972888577166475338) (lf 15369543845) (lf 15369543845)) (lf 3506557)) (node (node (lf 53330676293661) (lf 1008916274808094792) (lf 53330676293661) (lf 53330676293661)) (node (lf 1646665) (lf 972858890352525332) (lf 1646665) (lf 1646665)) (lf 131957436039342) (lf 1035940071326973963))) (node (node (node (lf 11074084997) (lf 9150593952646429409308) (lf 11074084997) (lf 11074084997)) (node (lf 101166211170440) (lf 7969660047360073564168) (lf 101166211170440) (lf 101166211170440)) (node (lf 16174882961) (lf 828753601639006240) (lf 16174882961) (lf 16174882961)) (lf 3178785)) (node (node (lf 2214731789) (lf 8412616116499787612212) (lf 2214731789) (lf 2214731789)) (node (lf 12953460881) (lf 8191210127429340741640) (lf 12953460881) (lf 12953460881)) (node (lf 1826911) (lf 792726999885283370) (lf 1826911) (lf 1826911)) (lf 3318163)) (node (node (lf 10537361555) (lf 1080989262411497526) (lf 10537361555) (lf 10537361555)) (node (lf 106115691389089) (lf 792710507210866700) (lf 106115691389089) (lf 106115691389089)) (lf 1108016365720846534) (lf 94567328563244)) (node (node (lf 1008911880453062800) (lf 9150593979034708475980) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14564270279) (lf 6272631657866327261206) (lf 14564270279) (lf 14564270279)) (lf 811059) (lf 1080987064931844192))) (node (node (node (lf 1368199) (lf 94565113970732) (lf 1368199) (lf 1368199)) (node (lf 26941055082509) (lf 8781325793804024987656) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564352197) (lf 8191237162221244547104) (lf 14564352197) (lf 14564352197)) (lf 3244337)) (node (node (lf 1812111379) (lf 8486511179185817124916) (lf 1812111379) (lf 1812111379)) (node (lf 1387172460461703188) (lf 972852293282758664) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1843297) (lf 1071965575314260038) (lf 1843297) (lf 1843297)) (lf 3342697)) (node (node (lf 88521223397525) (lf 8412634137495366893632) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235342531) (lf 675621314945531924) (lf 15235342531) (lf 15235342531)) (lf 13282196226605860044900) (lf 1035926879402246196)) (node (node (lf 8338730055520019054755) (lf 1080983764853407834) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 927853687049044106) (lf 765694407004733462) (lf 927853687049044106) (lf 927853687049044106)) (lf 1693419988130267224) (lf 1117019160754192486)))) (node (node (node (node (lf 548899) (lf 918820090991263772) (lf 548899) (lf 548899)) (node (lf 15369281669) (lf 999873891919446024) (lf 15369281669) (lf 15369281669)) (node (lf 6375989323) (lf 8191237156723686408214) (lf 6375989323) (lf 6375989323)) (lf 3416479)) (node (node (lf 112710479126669) (lf 9150566939844758159404) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449600047) (lf 738665112659066888) (lf 7449600047) (lf 7449600047)) (node (lf 1777753) (lf 7305703376888051138596) (lf 1777753) (lf 1777753)) (lf 3440961)) (node (node (lf 99516339626117) (lf 1080969471201902646) (lf 99516339626117) (lf 99516339626117)) (node (lf 16711688377) (lf 6051207673089068548108) (lf 16711688377) (lf 16711688377)) (node (lf 15369789603) (lf 7969885260326791331908) (lf 15369789603) (lf 15369789603)) (lf 3424633)) (node (node (lf 10805829783) (lf 9150620994035402981440) (lf 10805829783) (lf 10805829783)) (node (lf 4899528771) (lf 855785094202769428) (lf 4899528771) (lf 4899528771)) (lf 7584211047) (lf 1035933476472012864))) (node (node (node (lf 1597603) (lf 8855337961075482624028) (lf 1597603) (lf 1597603)) (node (lf 12416508069) (lf 6051162634893771505672) (lf 12416508069) (lf 12416508069)) (node (lf 15101190349) (lf 7453205266386399789082) (lf 15101190349) (lf 15101190349)) (lf 3326223)) (node (node (lf 1302667) (lf 98963160481844) (lf 1302667) (lf 1302667)) (node (lf 11215908654132681342992) (lf 7969786148149640167432) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232909840411) (lf 7305766428382346068006) (lf 52232909840411) (lf 52232909840411)) (lf 3440973)) (node (node (lf 2214764553) (lf 1026940568519524406) (lf 2214764553) (lf 2214764553)) (node (lf 4228309023) (lf 8191075021639542636556) (lf 4228309023) (lf 4228309023)) (node (lf 61029942616135) (lf 8781650096957661364312) (lf 61029942616135) (lf 61029942616135)) (lf 3408255)) (node (node (lf 106113677910173) (lf 8855464086054305038408) (lf 106113677910173) (lf 106113677910173)) (node (lf 57730333745223) (lf 828747003898052630) (lf 57730333745223) (lf 57730333745223)) (lf 62129856913457) (lf 1008926169741606919))) (node (node (node (lf 13221601413) (lf 9150666010240467468316) (lf 13221601413) (lf 13221601413)) (node (lf 10994466657705893576714) (lf 5903633718300100444168) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1080977173958426768) (lf 7231916398394055458848) (lf 1080977173958426768) (lf 1080977173958426768)) (lf 3162407)) (node (node (lf 3288604689) (lf 9150485879449511854132) (lf 3288604689) (lf 3288604689)) (node (lf 8855301943827497320592) (lf 7969876220142187741192) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6510338127) (lf 7969849220534656024624) (lf 6510338127) (lf 6510338127)) (lf 3490145)) (node (node (lf 14698143899) (lf 1117019159478976566) (lf 14698143899) (lf 14698143899)) (node (lf 106115624272032) (lf 7969885229540465754124) (lf 106115624272032) (lf 106115624272032)) (lf 1108016365720617126) (lf 94565113888779)) (node (node (lf 2886000675) (lf 9150666036628746534988) (lf 2886000675) (lf 2886000675)) (node (lf 13490495625) (lf 7969732112650693017622) (lf 13490495625) (lf 13490495625)) (lf 2023635) (lf 1035953265466703883))) (node (node (node (lf 13490004101) (lf 8043645201829859950636) (lf 13490004101) (lf 13490004101)) (node (lf 1351106279510409228) (lf 693629116385280008) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14497235140) (lf 8191246169420499304480) (lf 14497235140) (lf 14497235140)) (lf 3375413)) (node (node (lf 12013707411) (lf 8486529193584326639668) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740181) (lf 5534689831825006821388) (lf 101716973740181) (lf 101716973740181)) (node (lf 1585320401457315872) (lf 118759604682840) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3457387)) (node (node (lf 720662262378037388) (lf 8412697187890150195264) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1613893) (lf 828747003763834900) (lf 1613893) (lf 1613893)) (lf 61030076604459) (lf 1116991672695062580)) (node (node (lf 29140078338053) (lf 1026943867457142880) (lf 29140078338053) (lf 29140078338053)) (node (lf 1679437) (lf 8191147084731138834454) (lf 1679437) (lf 1679437)) (lf 16712122552) (lf 1117024658312331376)))) (node (node (node (node (lf 1204357) (lf 85769020948508) (lf 1204357) (lf 1204357)) (node (lf 8412526040113556504708) (lf 792710508083281932) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7449862223) (lf 8191246163922941165590) (lf 7449862223) (lf 7449862223)) (lf 3547567)) (node (node (lf 6346382602072256233604) (lf 8855446056262632734764) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040468655) (lf 7305658325498614562824) (lf 16040468655) (lf 16040468655)) (node (lf 8120901705) (lf 909828290805055524) (lf 8120901705) (lf 8120901705)) (lf 3195205)) (node (node (lf 810733704834072708) (lf 1008916274136809526) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12819194011) (lf 7231799293808627335180) (lf 12819194011) (lf 12819194011)) (node (lf 1876069) (lf 1071964470836527172) (lf 1876069) (lf 1876069)) (lf 3539321)) (node (node (lf 12819095707) (lf 8412634141893413404744) (lf 12819095707) (lf 12819095707)) (node (lf 98531217785703672605851654) (lf 999900282278887444) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7449960527) (lf 1026930675263766600))) (node (node (node (lf 1409359877) (lf 8412697168098940895260) (lf 1409359877) (lf 1409359877)) (node (lf 12416508041) (lf 7453115184498247565320) (lf 12416508041) (lf 12416508041)) (node (lf 15101173961) (lf 999900282681540634) (lf 15101173961) (lf 15101173961)) (lf 3195163)) (node (node (lf 1433735) (lf 8043645206227906461748) (lf 1433735) (lf 1433735)) (node (lf 11879702701) (lf 891813890416492552) (lf 11879702701) (lf 11879702701)) (node (lf 1558297154224209946) (lf 7453376409769309945894) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3408215)) (node (node (lf 1261056276323024916) (lf 1117012562409111606) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 105565935485086) (lf 7969732107153134878732) (lf 105565935485086) (lf 105565935485086)) (lf 61029808136231) (lf 3539327)) (node (node (lf 123705863938193) (lf 9150620998433449492552) (lf 123705863938193) (lf 123705863938193)) (node (lf 48933166948361) (lf 828750302432985110) (lf 48933166948361) (lf 48933166948361)) (lf 202317723664432) (lf 119855827992666))) (node (node (node (lf 7231862348606289805445) (lf 8486313016404165951532) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11745468587) (lf 828744803935240200) (lf 11745468587) (lf 11745468587)) (node (lf 1728595) (lf 882806692772347936) (lf 1728595) (lf 1728595)) (lf 3326247)) (node (node (lf 1187981) (lf 9150503893848021368884) (lf 1187981) (lf 1187981)) (node (lf 3557187603) (lf 7453376393276635529224) (lf 3557187603) (lf 3557187603)) (node (lf 123710025195727) (lf 882809992917844030) (lf 123710025195727) (lf 123710025195727)) (lf 3424613)) (node (node (lf 18143888236565) (lf 8043681241621995257920) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033730115) (lf 1071933684510949388) (lf 5033730115) (lf 5033730115)) (lf 57731273498697) (lf 900818890580885556)) (node (node (lf 11476967587) (lf 8855446081551400173658) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 828753600967917590) (lf 1663051) (lf 1663051)) (lf 1728691) (lf 1080989262411497483))) (node (node (node (lf 221195) (lf 7527172396562072010796) (lf 221195) (lf 221195)) (node (lf 11611185293) (lf 7010483398720960593928) (lf 11611185293) (lf 11611185293)) (node (lf 14497120404) (lf 909815092638990368) (lf 14497120404) (lf 14497120404)) (lf 3506485)) (node (node (lf 14161207443) (lf 1035926877456089140) (lf 14161207443) (lf 14161207443)) (node (lf 101167217918100) (lf 6124985642184786214924) (lf 101167217918100) (lf 101167217918100)) (node (lf 15101321377) (lf 130854232637544) (lf 15101321377) (lf 15101321377)) (lf 3375473)) (node (node (lf 87971467526284) (lf 9150566950839874437184) (lf 87971467526284) (lf 87971467526284)) (node (lf 11953832472922519257092) (lf 6493974571253223391252) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 1630363545428901930) (lf 109960223064118)) (node (node (lf 10773348923200854310916) (lf 8855473106447699329120) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1495237412451287052) (lf 891813891356016662) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 25636487262) (lf 9150359765465805717532)))) (node (node (node (node (lf 1204359) (lf 8043645193033766928412) (lf 1204359) (lf 1204359)) (node (lf 10847144907794593103878) (lf 999887086058979360) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1958095) (lf 8191327228716233981974) (lf 1958095) (lf 1958095)) (lf 3227913)) (node (node (lf 7527046286980775231620) (lf 1116987273641803820) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12819226791) (lf 8781397851398063046664) (lf 12819226791) (lf 12819226791)) (node (lf 8120967257) (lf 8191237164420267802660) (lf 8120967257) (lf 8120967257)) (lf 3342663)) (node (node (lf 10134634630) (lf 1080973869248479286) (lf 10134634630) (lf 10134634630)) (node (lf 12752076954) (lf 8781325796003048243212) (lf 12752076954) (lf 12752076954)) (node (lf 13134604255219359170596) (lf 972886378143219782) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3391869)) (node (node (lf 14966841503) (lf 8412697192288196706376) (lf 14966841503) (lf 14966841503)) (node (lf 8486430125394151096454) (lf 7969885233938512265236) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 132507192058031) (lf 1117002667811340360))) (node (node (node (lf 4630618117) (lf 8412724189696705167388) (lf 4630618117) (lf 4630618117)) (node (lf 12416589961) (lf 5903624711100845686792) (lf 12416589961) (lf 12416589961)) (node (lf 15101173905) (lf 828752502127362080) (lf 15101173905) (lf 15101173905)) (lf 3391773)) (node (node (lf 1695919) (lf 864790091615698996) (lf 1695919) (lf 1695919)) (node (lf 132504104607919) (lf 101164197412872) (lf 132504104607919) (lf 132504104607919)) (node (lf 122060489244874) (lf 8781623047872106397734) (lf 122060489244874) (lf 122060489244874)) (lf 3391835)) (node (node (lf 10404368998033136959498) (lf 1080987063388209206) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 175926223028256) (lf 7969759128750899150860) (lf 175926223028256) (lf 175926223028256)) (lf 127008828350631) (lf 1008892087498440732)) (node (node (lf 1008894837821505680) (lf 8265123241897275113548) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 12101460469257547055112) (lf 7969714098252183502870) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 958563) (lf 1026943869403299936))) (node (node (node (lf 319495) (lf 981879282806997036) (lf 319495) (lf 319495)) (node (lf 1417261) (lf 7453160220494521352200) (lf 1417261) (lf 1417261)) (node (lf 1728707) (lf 999900283084193824) (lf 1728707) (lf 1728707)) (lf 3457325)) (node (node (lf 11879587985) (lf 981883681927544884) (lf 11879587985) (lf 11879587985)) (node (lf 1466531) (lf 8781541966586139164680) (lf 1466531) (lf 1466531)) (node (lf 123160269373598) (lf 909834889216999492) (lf 123160269373598) (lf 123160269373598)) (lf 3424615)) (node (node (lf 1279039888305635348) (lf 900825485704495168) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 14161584323) (lf 6124994653782087483412) (lf 14161584323) (lf 14161584323)) (lf 66528037642341) (lf 1008905281637974068)) (node (node (lf 12013854883) (lf 9150612001129799385178) (lf 12013854883) (lf 12013854883)) (node (lf 120410416455883) (lf 8191102048734865047574) (lf 120410416455883) (lf 120410416455883)) (lf 958517) (lf 126453166194790))) (node (node (node (lf 1269899) (lf 900814490588217388) (lf 1269899) (lf 1269899)) (node (lf 3288719399) (lf 8191075019440519381000) (lf 3288719399) (lf 3288719399)) (node (lf 5973270551) (lf 999887085186564128) (lf 5973270551) (lf 5973270551)) (lf 3424567)) (node (node (lf 1220629) (lf 1116991671688314932) (lf 1220629) (lf 1220629)) (node (lf 34638307581975) (lf 7010429357724455305228) (lf 34638307581975) (lf 34638307581975)) (node (lf 6913040483) (lf 8191246185913173721150) (lf 6913040483) (lf 6913040483)) (lf 3482023)) (node (node (lf 6375612447) (lf 8855446067257749012544) (lf 6375612447) (lf 6375612447)) (node (lf 15369543875) (lf 7453205263087864905748) (lf 15369543875) (lf 15369543875)) (lf 1974445) (lf 126453166161974)) (node (node (lf 99517413499043) (lf 9150666047623862812768) (lf 99517413499043) (lf 99517413499043)) (node (lf 13758980293) (lf 101165136936982) (lf 13758980293) (lf 13758980293)) (lf 3187075) (lf 7527082315773431414812))))) (node (node (node (node (node (lf 548869) (lf 8855247889082935050268) (lf 548869) (lf 548869)) (node (lf 15369347237) (lf 1117019159479009382) (lf 15369347237) (lf 15369347237)) (node (lf 13758931085) (lf 855766399552307222) (lf 13758931085) (lf 13758931085)) (lf 3293443)) (node (node (lf 80999653353768227677749252) (lf 8412697176895033917484) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449468971) (lf 7305649318299359805448) (lf 7449468971) (lf 7449468971)) (node (lf 1540279456575832086) (lf 7969759141945038684196) (lf 1540279456575832086) (lf 1540279456575832086)) (lf 3350935)) (node (node (lf 99516339626131) (lf 1026926274868150326) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953526453) (lf 8191020978444014092300) (lf 12953526453) (lf 12953526453)) (node (lf 7181459491) (lf 8781623061066245931070) (lf 7181459491) (lf 7181459491)) (lf 3252619)) (node (node (lf 6375596055) (lf 9150611986836148224064) (lf 6375596055) (lf 6375596055)) (node (lf 13758931077) (lf 6493992585651732906004) (lf 13758931077) (lf 13758931077)) (lf 1957999) (lf 900825487650652224))) (node (node (node (lf 1597579) (lf 9150449837458353291292) (lf 1597579) (lf 1597579)) (node (lf 15503581351) (lf 5534653800828964536328) (lf 15503581351) (lf 15503581351)) (node (lf 16040714439) (lf 6272613645666841002010) (lf 16040714439) (lf 16040714439)) (lf 3211535)) (node (node (lf 1302673) (lf 1008905279020384308) (lf 1302673) (lf 1302673)) (node (lf 62126769446957) (lf 7010555456314998652936) (lf 62126769446957) (lf 62126769446957)) (node (lf 136904298930377) (lf 855785095410728998) (lf 136904298930377) (lf 136904298930377)) (lf 3260747)) (node (node (lf 2214780937) (lf 1080976068271767606) (lf 2214780937) (lf 2214780937)) (node (lf 4362592303) (lf 828750301761896460) (lf 4362592303) (lf 4362592303)) (node (lf 125909249589412) (lf 999910174930747466) (lf 125909249589412) (lf 125909249589412)) (lf 3539325)) (node (node (lf 6509830161) (lf 8855446071655795523656) (lf 6509830161) (lf 6509830161)) (node (lf 48933166964805) (lf 999880488116797460) (lf 48933166964805) (lf 48933166964805)) (lf 1080995317645164718) (lf 112157300195339))) (node (node (node (lf 13221568645) (lf 9150611967044938924060) (lf 13221568645) (lf 13221568645)) (node (lf 101166882275464) (lf 8191020976244990836744) (lf 101166882275464) (lf 101166882275464)) (node (lf 16175079569) (lf 7969741125347505913888) (lf 16175079569) (lf 16175079569)) (lf 3244321)) (node (node (lf 3288473613) (lf 8486403092794760036404) (lf 3288473613) (lf 3288473613)) (node (lf 16174817457) (lf 855758702970912776) (lf 16174817457) (lf 16174817457)) (node (lf 6510338139) (lf 999900283755282474) (lf 6510338139) (lf 6510338139)) (lf 3375457)) (node (node (lf 120407060603027) (lf 1117018059967332406) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691323553) (lf 972878683977744396) (lf 106115691323553) (lf 106115691323553)) (lf 1108016365720846502) (lf 900814492534374444)) (node (node (lf 1335331) (lf 9150611993433217990732) (lf 1335331) (lf 1335331)) (node (lf 13490512009) (lf 6493992586751244533782) (lf 13490512009) (lf 13490512009)) (lf 679987) (lf 1117015861950873696))) (node (node (node (lf 1630343) (lf 1080958476085542956) (lf 1630343) (lf 1630343)) (node (lf 1351106279510458404) (lf 5903651732698609958920) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14564352149) (lf 882793494874718240) (lf 14564352149) (lf 14564352149)) (lf 3260721)) (node (node (lf 1812127763) (lf 1008905279691817012) (lf 1812127763) (lf 1812127763)) (node (lf 11363716796102272647188) (lf 8781623031379431981064) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 193520556818520) (lf 972888582535184458) (lf 193520556818520) (lf 193520556818520)) (lf 3359083)) (node (node (lf 88521223397517) (lf 918839884214009920) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161633475) (lf 5903651739295679725588) (lf 14161633475) (lf 14161633475)) (lf 13282160193960349040712) (lf 98963160465419)) (node (node (lf 1351717) (lf 1117012562409242714) (lf 1351717) (lf 1351717)) (node (lf 981897982156300426) (lf 8781415873493153955862) (lf 981897982156300426) (lf 981897982156300426)) (lf 206716307144808) (lf 136348502524010)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981870486713974812) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517413499013) (lf 1071931485957505032) (lf 99517413499013) (lf 99517413499013)) (node (lf 7449731147) (lf 882787997316579350) (lf 7449731147) (lf 7449731147)) (lf 3449251)) (node (node (lf 95118293049477) (lf 8412724198492798189612) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879702699) (lf 6272640657369000624136) (lf 11879702699) (lf 11879702699)) (node (lf 6510288969) (lf 7969786163542802956324) (lf 6510288969) (lf 6510288969)) (lf 3473729)) (node (node (lf 10537312389) (lf 1116998268757737526) (lf 10537312389) (lf 10537312389)) (node (lf 136352328261812) (lf 6272568601973985820684) (lf 136352328261812) (lf 136352328261812)) (node (lf 15504007363) (lf 891820485338775620) (lf 15504007363) (lf 15504007363)) (lf 3449251)) (node (node (lf 12819112095) (lf 1080969471202246720) (lf 12819112095) (lf 12819112095)) (node (lf 6912811079) (lf 882806691967041556) (lf 6912811079) (lf 6912811079)) (lf 7584211023) (lf 1080969472745799744))) (node (node (node (lf 7158066364012550996100) (lf 9150485866255372320796) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11208532105) (lf 6272523563778688778248) (lf 11208532105) (lf 11208532105)) (node (lf 15101190345) (lf 720660609754202138) (lf 15101190345) (lf 15101190345)) (lf 3408153)) (node (node (lf 1433739) (lf 1080962874132054068) (lf 1433739) (lf 1433739)) (node (lf 11216124826914795126800) (lf 792708308187611144) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 50033349713947) (lf 7969849215037097885734) (lf 50033349713947) (lf 50033349713947)) (lf 3457357)) (node (node (lf 5972959253) (lf 1035947767908483126) (lf 5972959253) (lf 5972959253)) (node (lf 11732417495893667069982) (lf 720652913172807692) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 61029942616103) (lf 1071975465952804952) (lf 61029942616103) (lf 61029942616103)) (lf 3441023)) (node (node (lf 123705863954589) (lf 9150611991234194735176) (lf 123705863954589) (lf 123705863954589)) (node (lf 48933166964745) (lf 6051252714582900473878) (lf 48933166964745) (lf 48933166964745)) (lf 202317723713640) (lf 1008926172358901850))) (node (node (node (lf 11074183301) (lf 7379508371979579588652) (lf 11074183301) (lf 11074183301)) (node (lf 90068884478223274941366282) (lf 6051207670890045292552) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1080987069697327248) (lf 7969786161343779700768) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 3211559)) (node (node (lf 9731940489) (lf 8265060178308352278580) (lf 9731940489) (lf 9731940489)) (node (lf 1466419) (lf 8191237149027105013768) (lf 1466419) (lf 1466419)) (node (lf 778331) (lf 891809490222497840) (lf 778331) (lf 778331)) (lf 3514795)) (node (node (lf 14698111123) (lf 136347495776310) (lf 14698111123) (lf 14698111123)) (node (lf 106115624206496) (lf 8191327223218675843084) (lf 106115624206496) (lf 106115624206496)) (lf 9076870067985174806694) (lf 1116987274648551468)) (node (node (lf 6644097059) (lf 8412724223781565628506) (lf 6644097059) (lf 6644097059)) (node (lf 119310502109321) (lf 738672809240461334) (lf 119310502109321) (lf 119310502109321)) (lf 2023603) (lf 125353386131556))) (node (node (node (lf 13490069641) (lf 8265006130714777223212) (lf 13490069641) (lf 13490069641)) (node (lf 97318390292621) (lf 6051252706886319079432) (lf 97318390292621) (lf 97318390292621)) (node (lf 14497235092) (lf 891800694129475616) (lf 14497235092) (lf 14497235092)) (lf 3391797)) (node (node (lf 14161191059) (lf 1026919678201331764) (lf 14161191059) (lf 14161191059)) (node (lf 99517816152213) (lf 5682263784414951669772) (lf 99517816152213) (lf 99517816152213)) (node (lf 193520556769312) (lf 1071975470918910040) (lf 193520556769312) (lf 193520556769312)) (lf 3506539)) (node (node (lf 87971467575444) (lf 8486484164185122619456) (lf 87971467575444) (lf 87971467575444)) (node (lf 55530505150531) (lf 7305604288900155785236) (lf 55530505150531) (lf 55530505150531)) (lf 58830516477995) (lf 1116991671687872523)) (node (node (lf 55528894341157) (lf 8855464099248444571744) (lf 55528894341157) (lf 55528894341157)) (node (lf 42336231399437) (lf 792716004769005590) (lf 42336231399437) (lf 42336231399437)) (lf 16711876792) (lf 7084324429206577840156)))) (node (node (node (node (lf 1335429) (lf 1080949679992520732) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 101164465954828) (lf 1368103) (lf 1368103)) (node (lf 1695947) (lf 891795196571336726) (lf 1695947) (lf 1695947)) (lf 3383707)) (node (node (lf 7526974222789667537028) (lf 9150593961442522431532) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11745452199) (lf 7453232278088559411208) (lf 11745452199) (lf 11745452199)) (node (lf 729161) (lf 972878685588357156) (lf 729161) (lf 729161)) (lf 3162439)) (node (node (lf 450583) (lf 1026930672914726966) (lf 450583) (lf 450583)) (node (lf 12013887643) (lf 7453160222693544607756) (lf 12013887643) (lf 12013887643)) (node (lf 57731139264549) (lf 909835983359918150) (lf 57731139264549) (lf 57731139264549)) (lf 3187075)) (node (node (lf 14966579355) (lf 8486421118188385828936) (lf 14966579355) (lf 14966579355)) (node (lf 127007083520195) (lf 101165002719252) (lf 127007083520195) (lf 127007083520195)) (lf 7449960495) (lf 1035937874518523976))) (node (node (node (lf 2483101701) (lf 8486484144393913319452) (lf 2483101701) (lf 2483101701)) (node (lf 12416589989) (lf 8190984947447971807240) (lf 12416589989) (lf 12416589989)) (node (lf 16174915785) (lf 891797395594592282) (lf 16174915785) (lf 16174915785)) (lf 3244315)) (node (node (lf 1695879) (lf 8265006135112823734324) (lf 1695879) (lf 1695879)) (node (lf 106114751783085) (lf 909828288926007304) (lf 106114751783085) (lf 106114751783085)) (node (lf 1558295504352788506) (lf 909818391173873702) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3424599)) (node (node (lf 1269787) (lf 1026943867054456886) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 738667311682322444) (lf 1581121) (lf 1581121)) (lf 13208364209916567371846) (lf 123154362793995)) (node (node (lf 123708011454621) (lf 1080973869248757832) (lf 123708011454621) (lf 123708011454621)) (node (lf 57729259970569) (lf 7010483406417541988374) (lf 57729259970569) (lf 57729259970569)) (lf 1974511) (lf 1117012563415990362))) (node (node (node (lf 1105927) (lf 810742498040643628) (lf 1105927) (lf 1105927)) (node (lf 11611234467) (lf 7010438362724686807048) (lf 11611234467) (lf 11611234467)) (node (lf 745555) (lf 891813892027105312) (lf 745555) (lf 745555)) (lf 3195179)) (node (node (lf 10805715081) (lf 8265123228703135580212) (lf 10805715081) (lf 10805715081)) (node (lf 1482931) (lf 7969885227341442498568) (lf 1482931) (lf 1482931)) (node (lf 123710025195679) (lf 891817192172601406) (lf 123710025195679) (lf 123710025195679)) (lf 3457381)) (node (node (lf 18143888236557) (lf 8265042170506912530496) (lf 18143888236557) (lf 18143888236557)) (node (lf 5033746499) (lf 5682272796012252938260) (lf 5033746499) (lf 5033746499)) (lf 66528037642343) (lf 900818886352863243)) (node (node (lf 12013838499) (lf 9150593986731289870426) (lf 12013838499) (lf 12013838499)) (node (lf 58829979623499) (lf 7010510428015306260502) (lf 58829979623499) (lf 58829979623499)) (lf 135255098540210) (lf 1117018060974129252))) (node (node (node (lf 352267) (lf 8265042159511796252716) (lf 352267) (lf 352267)) (node (lf 792728653582860428) (lf 7231844327605877866504) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5973368903) (lf 8191327234213792120864) (lf 5973368903) (lf 5973368903)) (lf 3522869)) (node (node (lf 12013756563) (lf 8855473082258443518004) (lf 12013756563) (lf 12013756563)) (node (lf 99517749035156) (lf 6272559594774731063308) (lf 99517749035156) (lf 99517749035156)) (node (lf 15101272225) (lf 7305793463174249873470) (lf 15101272225) (lf 15101272225)) (lf 3408241)) (node (node (lf 1302559) (lf 8412724209487914467392) (lf 1302559) (lf 1302559)) (node (lf 112713432342723) (lf 828750302298767380) (lf 112713432342723) (lf 112713432342723)) (lf 1630361895557480490) (lf 123154362794038)) (node (node (lf 11611185315) (lf 9150621011627589025888) (lf 11611185315) (lf 11611185315)) (node (lf 182524098150412) (lf 909828289865531414) (lf 182524098150412) (lf 182524098150412)) (lf 25636487230) (lf 810733698457960476)))) (node (node (node (node (lf 1335431) (lf 8412580074508629049372) (lf 1335431) (lf 1335431)) (node (lf 10847144912193109417990) (lf 999910175803162698) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 13893198023) (lf 972859989864153110) (lf 13893198023) (lf 13893198023)) (lf 3178765)) (node (node (lf 647199) (lf 9150666019036560490540) (lf 647199) (lf 647199)) (node (lf 16040452263) (lf 6494019600652427411464) (lf 16040452263) (lf 16040452263)) (node (lf 8120901705) (lf 8191246171619522560036) (lf 8120901705) (lf 8120901705)) (lf 3457353)) (node (node (lf 10604437638) (lf 1117002666804314166) (lf 10604437638) (lf 10604437638)) (node (lf 11946770586) (lf 6272586616372495335436) (lf 11946770586) (lf 11946770586)) (node (lf 107598678058756990325784612) (lf 8781623065464292442182) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3416479)) (node (node (lf 1318945) (lf 8855419050058031251528) (lf 1318945) (lf 1318945)) (node (lf 1035937878814244998) (lf 8191246162823429537812) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 131957436235982) (lf 1117002668079775816))) (node (node (node (lf 2483200005) (lf 8486511165991677591580) (lf 2483200005) (lf 2483200005)) (node (lf 828759099600830600) (lf 828743704423596040) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 16174915729) (lf 7969732118148251156512) (lf 16174915729) (lf 16174915729)) (lf 3440925)) (node (node (lf 7600842271574581133446) (lf 8855301945472603127860) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12953460909) (lf 7231979435594699227144) (lf 12953460909) (lf 12953460909)) (node (lf 122060489244826) (lf 1071947978162110502) (lf 122060489244826) (lf 122060489244826)) (lf 3440987)) (node (node (lf 87421711769747) (lf 1117015860944044086) (lf 87421711769747) (lf 87421711769747)) (node (lf 1441187619047604256) (lf 765688909446594572) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 135805726941351) (lf 1035913685262712860)) (node (node (lf 1008911880453079196) (lf 9150566957436944203852) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 13490512069) (lf 8191075027137100775446) (lf 13490512069) (lf 13490512069)) (lf 958547) (lf 1026943867054456843))) (node (node (node (lf 581639) (lf 1008900880973873196) (lf 581639) (lf 581639)) (node (lf 26941055131685) (lf 7969669054559328321544) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728659) (lf 101165808025632) (lf 1728659) (lf 1728659)) (lf 3522861)) (node (node (lf 1319057) (lf 8855419039062914973748) (lf 1319057) (lf 1319057)) (node (lf 1466515) (lf 909801898499457032) (lf 1466515) (lf 1466515)) (node (lf 1008928926708908190) (lf 999906881764573252) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3457383)) (node (node (lf 1279039888305635340) (lf 8855337980866691924032) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 15235326147) (lf 828744804740546580) (lf 15235326147) (lf 15235326147)) (lf 62129454227529) (lf 1008905279020367883)) (node (node (lf 15235080355) (lf 1035947768177016922) (lf 15235080355) (lf 15235080355)) (node (lf 120410282221763) (lf 747680008495218710) (lf 120410282221763) (lf 120410282221763)) (lf 16712130791) (lf 1080990363466727526))) (node (node (node (lf 1400971) (lf 8855337969871575646252) (lf 1400971) (lf 1400971)) (node (lf 4228259887) (lf 720650714149552136) (lf 4228259887) (lf 4228259887)) (node (lf 6376022039) (lf 1071944679627227168) (lf 6376022039) (lf 6376022039)) (lf 3473719)) (node (node (lf 3556941843) (lf 9150666023434607001652) (lf 3556941843) (lf 3556941843)) (node (lf 1396149973036711974) (lf 7231790286609372577804) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 7181475939) (lf 891817186803892286) (lf 7181475939) (lf 7181475939)) (lf 3359091)) (node (node (lf 2080595991) (lf 9150593972437638709312) (lf 2080595991) (lf 2080595991)) (node (lf 13758963909) (lf 7969714097152671875092) (lf 13758963909) (lf 13758963909)) (lf 1876173) (lf 131950455947318)) (node (node (lf 125905692565667) (lf 8855473108646722584676) (lf 125905692565667) (lf 125905692565667)) (node (lf 13758980237) (lf 1071957876451164182) (lf 13758980237) (lf 13758980237)) (lf 3195139) (lf 8043591149838238384156))))) (node (node (node (node (node (lf 286731) (lf 9150395794262824747036) (lf 286731) (lf 286731)) (node (lf 12148056197) (lf 9150666050922397696102) (lf 12148056197) (lf 12148056197)) (node (lf 1695823) (lf 8781505945485701529622) (lf 1695823) (lf 1695823)) (lf 3318163)) (node (node (lf 81000834017446539126980612) (lf 981879283881033772) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228243495) (lf 7969732104954111623176) (lf 4228243495) (lf 4228243495)) (node (lf 1540282755513368598) (lf 765702103586127908) (lf 1540282755513368598) (lf 1540282755513368598)) (lf 3375425)) (node (node (lf 10537312403) (lf 1035933474257109046) (lf 10537312403) (lf 10537312403)) (node (lf 136902151184565) (lf 666609717644263436) (lf 136902151184565) (lf 136902151184565)) (node (lf 15504023779) (lf 1071961172301643838) (lf 15504023779) (lf 15504023779)) (lf 3375481)) (node (node (lf 6375858207) (lf 1035933474525855808) (lf 6375858207) (lf 6375858207)) (node (lf 15369543813) (lf 7969741118750436147220) (lf 15369543813) (lf 15369543813)) (lf 62129856929895) (lf 1008911878707740736))) (node (node (node (lf 1335443) (lf 7527172387765978988572) (lf 1335443) (lf 1335443)) (node (lf 1035923583015338118) (lf 5682227753418909384712) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040845519) (lf 828750302701420570) (lf 16040845519) (lf 16040845519)) (lf 3244303)) (node (node (lf 1433745) (lf 1026919677798301748) (lf 1433745) (lf 1433745)) (node (lf 62125695672337) (lf 7231916385199915925512) (lf 62125695672337) (lf 62125695672337)) (node (lf 136354476007624) (lf 882806693175001126) (lf 136354476007624) (lf 136354476007624)) (lf 3342667)) (node (node (lf 5972959255) (lf 1117004865827602486) (lf 5972959255) (lf 5972959255)) (node (lf 4362592287) (lf 7305631306099873546252) (lf 4362592287) (lf 4362592287)) (node (lf 1892455) (lf 1071967769371410506) (lf 1892455) (lf 1892455)) (lf 3359103)) (node (node (lf 6510092321) (lf 9150593976835685220424) (lf 6510092321) (lf 6510092321)) (node (lf 57729259987013) (lf 1071938082557460500) (lf 57729259987013) (lf 57729259987013)) (lf 131407076245678) (lf 1080976068271767563))) (node (node (node (lf 10000375941) (lf 9150620974244193681436) (lf 10000375941) (lf 10000375941)) (node (lf 101166882259080) (lf 666607518621007880) (lf 101166882259080) (lf 101166882259080)) (node (lf 1080987069697327304) (lf 765699904562872352) (lf 1080987069697327304) (lf 1080987069697327304)) (lf 3277089)) (node (node (lf 2214731785) (lf 900818888634728500) (lf 2214731785) (lf 2214731785)) (node (lf 16174686353) (lf 8781505937789120135176) (lf 16174686353) (lf 16174686353)) (node (lf 6510338139) (lf 999892582744703018) (lf 6510338139) (lf 6510338139)) (lf 3408225)) (node (node (lf 14698127515) (lf 126450951569462) (lf 14698127515) (lf 14698127515)) (node (lf 106115288670369) (lf 999900281742016524) (lf 106115288670369) (lf 106115288670369)) (lf 1071983720075411622) (lf 1008900883591462956)) (node (node (lf 2617548835) (lf 9150621000632472748108) (lf 2617548835) (lf 2617548835)) (node (lf 119310502125705) (lf 828752501456273430) (lf 119310502125705) (lf 119310502125705)) (lf 1666395640378834994) (lf 1117015862219309152))) (node (node (node (lf 1122313) (lf 1116987273641377836) (lf 1122313) (lf 1122313)) (node (lf 1351106279510458380) (lf 828747002958528520) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14161584277) (lf 8781532972581023940640) (lf 14161584277) (lf 14161584277)) (lf 3309873)) (node (node (lf 10134659219) (lf 8855446060660679245876) (lf 10134659219) (lf 10134659219)) (node (lf 1387172460461588500) (lf 999873891047030792) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1585320401457315872) (lf 999910180299456586) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3391851)) (node (node (lf 86322065875085) (lf 9150503900445091135552) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235375299) (lf 6125012668180596998164) (lf 15235375299) (lf 15235375299)) (lf 13282196226605860044872) (lf 1080962875676033076)) (node (node (lf 29140078338083) (lf 9150666044325327929434) (lf 29140078338083) (lf 29140078338083)) (node (lf 981896882577490058) (lf 7231916392896497319958) (lf 981896882577490058) (lf 981896882577490058)) (lf 206716307144792) (lf 136348770959466)))) (node (node (node (node (lf 1106053) (lf 1008892084880850972) (lf 1106053) (lf 1106053)) (node (lf 125905692565637) (lf 675616917771436044) (lf 125905692565637) (lf 125905692565637)) (node (lf 6375989319) (lf 8781532967083465801750) (lf 6375989319) (lf 6375989319)) (lf 3482023)) (node (node (lf 112710479093893) (lf 8486511174787770613804) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879702695) (lf 828753600028393480) (lf 11879702695) (lf 11879702695)) (node (lf 8120967257) (lf 792723701350400036) (lf 8120967257) (lf 8120967257)) (lf 3522881)) (node (node (lf 12147990677) (lf 918844280247222326) (lf 12147990677) (lf 12147990677)) (node (lf 12819259563) (lf 6493929530858903093260) (lf 12819259563) (lf 12819259563)) (node (lf 15504007331) (lf 972885278631592004) (lf 15504007331) (lf 15504007331)) (lf 3473785)) (node (node (lf 14966595743) (lf 1116998268758081600) (lf 14966595743) (lf 14966595743)) (node (lf 6912794691) (lf 891813891221798932) (lf 6912794691) (lf 6912794691)) (lf 7584210991) (lf 1116998269764829248))) (node (node (node (lf 1089541) (lf 9150503880653881835548) (lf 1089541) (lf 1089541)) (node (lf 12416589991) (lf 6493884492663606050824) (lf 12416589991) (lf 12416589991)) (node (lf 16174932169) (lf 882806692369694746) (lf 16174932169) (lf 16174932169)) (lf 3490073)) (node (node (lf 1695883) (lf 1116991671687888948) (lf 1695883) (lf 1695883)) (node (lf 91882494649641645491191824) (lf 855785093397463048) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1558297154224275530) (lf 855775195645329446) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3490125)) (node (node (lf 5972860937) (lf 119853881704502) (lf 5972860937) (lf 5972860937)) (node (lf 12953575599) (lf 828752500785184780) (lf 12953575599) (lf 12953575599)) (node (lf 57731273252903) (lf 1071978764487688286) (lf 57731273252903) (lf 57731273252903)) (lf 3473791)) (node (node (lf 123708011454623) (lf 1035937872572366920) (lf 123708011454623) (lf 123708011454623)) (node (lf 57729259986953) (lf 6125039690877872898070) (lf 57729259986953) (lf 57729259986953)) (lf 1657386792662138928) (lf 1008926169741606923))) (node (node (node (lf 13221666949) (lf 8264952087519248678956) (lf 13221666949) (lf 13221666949)) (node (lf 10994736873683535806474) (lf 6124994647185017716744) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1080987069697294480) (lf 792721502327144480) (lf 1080987069697294480) (lf 1080987069697294480)) (lf 3227943)) (node (node (lf 10805715085) (lf 8412634130898297126964) (lf 10805715085) (lf 10805715085)) (node (lf 3691421747) (lf 882780300735184904) (lf 3691421747) (lf 3691421747)) (node (lf 778319) (lf 972874283515314224) (lf 778319) (lf 778319)) (lf 3375461)) (node (node (lf 8043492070650799079562) (lf 1117024657037197366) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115221553312) (lf 972854492306014220) (lf 106115221553312) (lf 106115221553312)) (lf 62129454243941) (lf 1116987274916986924)) (node (node (lf 6644129827) (lf 8486511200076538052698) (lf 6644129827) (lf 6644129827)) (node (lf 14564270217) (lf 8781388851895389683734) (lf 14564270217) (lf 14564270217)) (lf 1859795) (lf 125351439925259))) (node (node (node (lf 900799099506311300) (lf 864785693569187884) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11611234445) (lf 6493974564656153624584) (lf 11611234445) (lf 11611234445)) (node (lf 118761350267028) (lf 8781541979780278698016) (lf 118761350267028) (lf 118761350267028)) (lf 3424565)) (node (node (lf 10403111059) (lf 8855464075059188760628) (lf 10403111059) (lf 10403111059)) (node (lf 101716973625493) (lf 5903624713299868942348) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101321433) (lf 122058139566174) (lf 15101321433) (lf 15101321433)) (lf 3285391)) (node (node (lf 87971467575436) (lf 981890278997311552) (lf 87971467575436) (lf 87971467575436)) (node (lf 55530505183301) (lf 6125039689778361270292) (lf 55530505183301) (lf 55530505183301)) (lf 1630363545429098570) (lf 1116991672963498036)) (node (node (lf 55528894275589) (lf 9150612004428334268512) (lf 55528894275589) (lf 55528894275589)) (node (lf 182524098199620) (lf 855785094336987158) (lf 182524098199620) (lf 182524098199620)) (lf 3113076) (lf 8043555121041219354652)))) (node (node (node (node (lf 1597573) (lf 1116978477548355612) (lf 1597573) (lf 1597573)) (node (lf 56628540137507) (lf 972854493178429452) (lf 56628540137507) (lf 56628540137507)) (node (lf 1695943) (lf 8781541974282720559126) (lf 1695943) (lf 1695943)) (lf 3178761)) (node (node (lf 7527046280383705464964) (lf 9150611975841031946284) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819226795) (lf 7969741112153366380552) (lf 12819226795) (lf 12819226795)) (node (lf 991321) (lf 1071957877390688292) (lf 991321) (lf 991321)) (lf 3227975)) (node (node (lf 86871553228934) (lf 1035937872303685686) (lf 86871553228934) (lf 86871553228934)) (node (lf 12752142506) (lf 7969669056758351577100) (lf 12752142506) (lf 12752142506)) (node (lf 57731139018789) (lf 8781560015069509140550) (lf 57731139018789) (lf 57731139018789)) (lf 3219847)) (node (node (lf 12819095703) (lf 918844282260521032) (lf 12819095703) (lf 12819095703)) (node (lf 127007486189767) (lf 1071957876316946452) (lf 127007486189767) (lf 127007486189767)) (lf 110620845065368920025317422) (lf 109960223342664))) (node (node (node (lf 4630585349) (lf 8855419025868775440412) (lf 4630585349) (lf 4630585349)) (node (lf 11879620745) (lf 5534689829625983565832) (lf 11879620745) (lf 11879620745)) (node (lf 13758963857) (lf 972862188887408666) (lf 13758963857) (lf 13758963857)) (lf 3277083)) (node (node (lf 1433759) (lf 8412580087702768582708) (lf 1433759) (lf 1433759)) (node (lf 12953460911) (lf 972878683709308936) (lf 12953460911) (lf 12953460911)) (node (lf 122610245066907) (lf 8781559997477323096102) (lf 122610245066907) (lf 122610245066907)) (lf 3490135)) (node (node (lf 10404098780955983101962) (lf 1035951066443415606) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 35738356162593) (lf 8781388846397831544844) (lf 35738356162593) (lf 35738356162593)) (lf 13208364209916567371814) (lf 85770967105564)) (node (node (lf 123708011454609) (lf 1117002666804592712) (lf 123708011454609) (lf 123708011454609)) (node (lf 57730333745161) (lf 7231844335302459260950) (lf 57730333745161) (lf 57730333745161)) (lf 16175194289) (lf 1117012563684425818))) (node (node (node (lf 73735) (lf 9150395803058917769260) (lf 73735) (lf 73735)) (node (lf 11745452195) (lf 7231799291609604079624) (lf 11745452195) (lf 11745452195)) (node (lf 679955) (lf 909828290536620064) (lf 679955) (lf 679955)) (lf 3260715)) (node (node (lf 11879456905) (lf 8412697181293080428596) (lf 11879456905) (lf 11879456905)) (node (lf 12148170915) (lf 8191246156226359771144) (lf 12148170915) (lf 12148170915)) (node (lf 123160269373646) (lf 972881985465417790) (lf 123160269373646) (lf 123160269373646)) (lf 3506533)) (node (node (lf 15944730714125) (lf 8412616123096857378880) (lf 15944730714125) (lf 15944730714125)) (node (lf 13356277955) (lf 5903633724897170210836) (lf 13356277955) (lf 13356277955)) (lf 62129454243913) (lf 918833285130780683)) (node (node (lf 15235063971) (lf 1026940568922259546) (lf 15235063971) (lf 15235063971)) (node (lf 99739700883462732043010058) (lf 7305658333195195957270) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 991349) (lf 1117018061242564708))) (node (node (node (lf 614411) (lf 8412616112101741101100) (lf 614411) (lf 614411)) (node (lf 1433647) (lf 7305631303900850290696) (lf 1433647) (lf 1433647)) (node (lf 6376071239) (lf 972865487422292000) (lf 6376071239) (lf 6376071239)) (lf 3359031)) (node (node (lf 14161240211) (lf 9150620987438333214772) (lf 14161240211) (lf 14161240211)) (node (lf 101167217803412) (lf 6493920523659648335884) (lf 101167217803412) (lf 101167217803412)) (node (lf 123709958062240) (lf 882809987549134910) (lf 123709958062240) (lf 123709958062240)) (lf 3441009)) (node (node (lf 2214846487) (lf 8486511185782886891584) (lf 2214846487) (lf 2214846487)) (node (lf 13490495683) (lf 7231844334202947633172) (lf 13490495683) (lf 13490495683)) (lf 1974501) (lf 125353386082358)) (node (node (lf 12148056227) (lf 1080987063388291168) (lf 12148056227) (lf 12148056227)) (node (lf 13758980293) (lf 972878684648833046) (lf 13758980293) (lf 13758980293)) (lf 25636356158) (lf 7084360458003596869660)))) (node (node (node (node (lf 1597575) (lf 8486367050803601473564) (lf 1597575) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 1071978764957499486) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14966972619) (lf 8781623039076013375510) (lf 14966972619) (lf 14966972619)) (lf 3195149)) (node (node (lf 81605370723245044590002182) (lf 864790088797044788) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040583343) (lf 7305676339897124077576) (lf 16040583343) (lf 16040583343)) (node (lf 15101272265) (lf 972867686445547556) (lf 15101272265) (lf 15101272265)) (lf 3490121)) (node (node (lf 2214780949) (lf 981896874993221686) (lf 2214780949) (lf 2214780949)) (node (lf 104465551409306) (lf 828747003226963980) (lf 104465551409306) (lf 104465551409306)) (node (lf 13134604253569890156580) (lf 999907975907491910) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3441021)) (node (node (lf 4362346525) (lf 9150566955237920948296) (lf 4362346525) (lf 4362346525)) (node (lf 1035941177416278150) (lf 891794097059708948) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 131957436235950) (lf 1026932874287022156))) (node (node (node (lf 9463472261) (lf 1008892085552283676) (lf 9463472261) (lf 9463472261)) (node (lf 101166882275492) (lf 7010429355525432049672) (lf 101166882275492) (lf 101166882275492)) (node (lf 16175079625) (lf 738678306798600224) (lf 16175079625) (lf 16175079625)) (lf 3490077)) (node (node (lf 1187857) (lf 9150449850652492824628) (lf 1187857) (lf 1187857)) (node (lf 16174686381) (lf 7305766411889671651336) (lf 16174686381) (lf 16174686381)) (node (lf 122060489179290) (lf 7305703380186586021930) (lf 122060489179290) (lf 122060489179290)) (lf 3473755)) (node (node (lf 10671595675) (lf 1035953265466703926) (lf 10671595675) (lf 10671595675)) (node (lf 175926222913568) (lf 7305703363693911605260) (lf 175926222913568) (lf 175926222913568)) (lf 131407143297191) (lf 1116978478555529244)) (node (node (lf 8265006124671624773776) (lf 8412724216084984234060) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 119310502125765) (lf 720658410730946582) (lf 119310502125765) (lf 119310502125765)) (lf 958515) (lf 1035951068658057312))) (node (node (node (lf 1122439) (lf 1026915279751790636) (lf 1122439) (lf 1122439)) (node (lf 26941055131661) (lf 8191029983444245594120) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569923) (lf 7969849211738563002400) (lf 14698569923) (lf 14698569923)) (lf 3178801)) (node (node (lf 1450129) (lf 9150566944242804670516) (lf 1450129) (lf 1450129)) (node (lf 1482805) (lf 8781559980984648679432) (lf 1482805) (lf 1482805)) (node (lf 123160269275294) (lf 972886383511928902) (lf 123160269275294) (lf 123160269275294)) (lf 3178857)) (node (node (lf 1279038238836817932) (lf 9150485886046581620800) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13624729795) (lf 7969669061156398088212) (lf 13624729795) (lf 13624729795)) (lf 66527500738633) (lf 1008905281906409524)) (node (node (lf 12013887651) (lf 8855473103149164445786) (lf 12013887651) (lf 12013887651)) (node (lf 120410416439491) (lf 6494019608349008805910) (lf 120410416439491) (lf 120410416439491)) (lf 16645021926) (lf 1080990361923141643))) (node (node (node (lf 1663115) (lf 9150485875051465343020) (lf 1663115) (lf 1663115)) (node (lf 7449485359) (lf 8781370829800298774536) (lf 7449485359) (lf 7449485359)) (node (lf 6375923735) (lf 828753601907441700) (lf 6375923735) (lf 6375923735)) (lf 3506487)) (node (node (lf 29139004465171) (lf 900825483422728246) (lf 29139004465171) (lf 29139004465171)) (node (lf 1396149973036711958) (lf 7305577262904345001996) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 6778806339) (lf 8781541996272953114686) (lf 6778806339) (lf 6778806339)) (lf 3391859)) (node (node (lf 4228112411) (lf 8486529200181396406336) (lf 4228112411) (lf 4228112411)) (node (lf 15369576645) (lf 8191075026037589147668) (lf 15369576645) (lf 15369576645)) (lf 1876141) (lf 136348502523958)) (node (node (lf 125906229436579) (lf 9150621013826612281444) (lf 125906229436579) (lf 125906229436579)) (node (lf 1679557) (lf 7305766419586253045782) (lf 1679557) (lf 1679557)) (lf 3227907) (lf 8264952078723155656732))))))
set_option maxRecDepth 524288 in
private def p27348 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x180c00645ff8bfe00322fec5fd001917e62fc800c9cab05fc141832c9ca717746e04d9b80fa366a6b7c0dd1add0f8603f83e0813701e404d409780f2025a1f1c07f07c50f9e03f83e6844f018c113425980fa09621cdc065073501be02f806e812b01e404a409380f2024a04cc0790131046603081189a8301ec6a0414f80f6053a1cec06507390e7e032839e9ca317742f44d7d86be35f20e1c045038534e60318d389c9f14241b44e4d8316376e0308dda9c97039c08dc061023539261348b7b8ce2196e37d865a96532ca40aa815316012ca6594815716f537a613e80cb066e0aaa08ec0610316047231bc07502fe18dc09b46559bd21952723c4f5089d39160c784f10375390e27881bc874301941d046378c6e0942720c4f11c7f063c26f46579b1a137a31bc6570c6d1a9e06e844a8d071b0c34146318d0a1a9a30ec61d0e2a18c2042c071018a098c01c80849c7b12942f44e3b80f606547184e39831602f26b3c0451acd38de2568d569b9f098c0628dce8437016c10d4e3581be105c05e4e3388aa3572718c0df1c5f106405e46098c12021a716c2b7017938ae15c80bc8d2b1a5430b43d98d221a3c19f421d86aa0f6204fc21d013d38a606f8e268d431c5c3504e2780fa0a3405e43e580fe0f92311c057013e188c38a861700d2000c6e84e2581b606ea1f4c07f07d1388e031828f0179388620c84e09c3f032420486009c3b0324207852f0c0118ae315809e9c37027c31187150c2e01a21ecc56b07b118061d780570c013866311809e9ba3374410d46ff8e3a1bfc2e34e1789ea06f26bdc04d1af5199e19b82b0843b199c10e4ddd801a027c6ee85fc8cb31b0c32c4e158176113a709c06103320462707c17f00e6383a708c0e7022d383e19681370d061b0c31c46098c12027a312c625013d3836704833e9c17115426284b0849701d412545e58bae179232bc6ef0cad188632c86c30c413826385868a8e3717bc384871d0e35114622884e69c0f1cac35dc71d0d751c2e386870a8c5318a404f4e058d6e1b343984e038bb6047c1714e01836a0d32170c5db05c137fe26485f68bcf179c2f74d558aa235526fec4cd111537ee20d80bc9b9702940558dca822f01840cb81169bf3072c299821e8c9f1c14327461b8e0a186a4c6c0dd09ea07024c3c9870b1626326fbc6551bd20ab26f8c0411b15187e38b861e9b9b37341564d578b8e17bc6ab86fc8d9f35143674de59b06146a34dc07500b6072c6f8824d0c9a1a5e38b86548ccf199c3274651836a0d3a325c05b1be1182631187150c39181e34d809f0c1218aa2fdc64b0ca217ec30386170d323792313c627013d180604f86230c4e17ec30086170d2e37966f280689beb1c1434b4df38ca21b0c34c4df18396086a6f7c1971bdb018408e42af855e027a6f5c0850556187c6f4c7170cc1379e03f8415017926364c685911311199e3828626855f18a415786070ccd3796002839290a716444294de38dde18da6f0c3bd071137666ec864a9bbf1c5432546338e2e18ca34ac7150d29377638b86249bb7039c08b4dd98e2a185a6ebc6070ca1375627e856f0c2b18543724dd38e561b9e38e86e69ba3194404f86070c51373e1558dcd813e197c38a86229b97011c04946f98b5e183e30786f89b931c9c2fa468186fa11aa309c6130d0107760ed81dd0ba9371e6dc84e49b8b305c5eb852d1829370e18585ea9b83128c2f44dbf8342139a6dec7270bed357e384860b8c161c6c6af466d8e3a19b26ddc0bb09bd36d62f784e91b6a1c6a393c7270c2b185438cc7190bdd36e66d486c69b6f1a1c33bc7290ced1c7e38f85ee9b6b1c74363466f88aa12c2306c66f067618343454db38e4e1ca43354db185c636062f78d810cdd36be0d18dad867636ae3448da98c161c6c2f74701822a0bfa317c7010b8d1846308862e8d731ca435c4da78c1a19ec17f46b18e521ac26d2c31906360b6c12c463d8c7a0b26386866e85770b2415d80bc9b47009c01485108117022c0d9816e9b4306c4045816e9b3f12446cec1150905366e14a82589b3312842f44d978be616b439387290de51146385870d0d91111e22380a908a1365619182fc9b270c6418e807d03a60a5c12c4d6b86be35aa6c8c0e70225363e156864b0e2a197a6c6c0a9017206ea1ccc0650731362e02f80d500dd362616a82f09b0f02bc05a802c9b0b17642908d838bde1b4c6c0c70d0e3d35fe0ea81d70ba935f6032841d073135ee17781129af301942f485dd074135de02f80dd079e01ba6bac427017935ce0c784d8879b131c27441c381aa017c1e6806e837b070c05281bc9ae312942f64d6f89e635b620c844e9ad701fc20e83e09acb01fc1ac8d6489b7105c03283bd06ae0e6a26bc4db0172135a6b4c05f082e0f141cd4d6780be03641e5806e9acb0fdc20a83e09ac717bc19c871b0e3a1a226b0c21103fe00b22f3c71b0c161c242f34d5f8bae17ba6aec3d51ab712bc6acc5ef0d72355e39487189aab175c2f2851b1aa71c24368c71d0da135462f7865b0df61c826a7c3d50969353621684410179352e2f28d498bea351e3838d458e521c9a6a1c5d7092e179a6a0c0f7029d34fe22d845d005934f62eb85e69a770a942d94d3983b20a541134d37898a11542574d35891e124c4aa4d3392fa12344af4d31854a09922f1c5d70bc5) (q (ReplayFast.packedGroup 6 0x355a7bbc07f00f612fa7bac5dd0bd53dce08a8bf89ee336e42734f6f9a8a17d27b6c5d71ed71c6435c8e0a9867131c6194f699a7a3ccc3844b6b96ea2dac0aa8af88e270b8c33a87131a793d9e24f846a9ecb1b543384f63859e3d8608082e29ebf0b3c1714f5d80f201ec0b84ee580f201ec7ae4b719dca17ba591c4fd0a352c7603e8b1d164605540ab8b7096472c7403c807d15ea054c5914f5d836a05ba7adc3d50add3d661ea84ae970f03ec0b84a3f947e04a417d8b8697332d54575815516ad28fe51f812917313d5e3db8f5580fe01ec7a74f5387aa15d27a8c07900f605ba7a7c45909813d3622a8d4e9e971cc436584e8984b1bf430785ac8df31be437e4b698dfa1b5428c4b1d80f201f403d8b1d184a05645b44f498dca15c2740c4091d013d1e37e8f458c1e16c26d3cda70e5935666ac84b09e870bfc7a0cd3d0c261c4a79fc72305fd3cf601080ab02313cee317872c9e730a842d84f378bae3a9279ac04b012d3cce2ed8da883c316446e441df83be07842ea4f318baa078418e4f2f89be029422645f980b6071c2fc4f2d850e061c3134f2b818a032c514426d808e034413680969e53063c05e4f27884a0e7a792c04300dd3c8e2af855b13613c862aa85590aa226aa65ccd2d197214cc68d4d538ab614846a985e49e3f13f428f4f1d9e2202f403d831c9e370a946b14f198b5e1c3e307870e9e2f176c6de4f15960604a45754f139c0e12c2125c25d049503960be80e5026d3c4603e829701793c3e2fe86189e1b0144016465584f20aac32a824a9e17104429583929e13064407781189dcf10747734f078ae23c161908249062d3c0e36087311e0316242f94eff84e2034404b4efd82da13c425e4efb9cb60d3a77ccd450be53bde27d851a9deb37fc2738ef38d961cc2778c2bd069d3bbe18482f29ddb0c2c2f64eeb84020bc2774c5890be93a7e2ed87189d3b069c2734e9788b21a0274ac29706651f6626983e28f97116423547a38dca3a52354c6a90fb23a743e587a30bb23a7a3efc4a11db11aa635486ad0dc61f7c74b4ee786be0e6a772c64102bd3b8e2ed86fc9dc3034c04b4edf859e3b7633a82e09d3f185474f4edb898e139a76cc45908d93b5e16a831c9d9b116423847df80ee01d42bb8ecd0fbd3b1e0a381708fb301dc03a857d0aee1e8c3ef87d91d3a3b1c2b94ed586fe11ca769c20905ed3b46167832305fd3b3e37e86e50ae93b363ec85738b1215ca765c1b506953b2619083189d8f1b8c3544ec58d8e1392761c14709793b0626384b29d7f0b141a74ebd8e1234f275dc10d08e13ae6285850900593ade0b9819d09d93ad622c84ba9c1334f4704833a9d6706cc0d680bc9d63043c17a4eaf8e16350a756c49f1d570dfc2354ea986420cea753c6410bdd3a9638d85e29d47176438c4ea183a6096274fc57d0fb23a643e54e9d80ee01c41f84e9b8bb21c0a74cc07700ea3a2274bc7cb1d2b176437e4e93891e3a462eb85e69d1f0af41a44e8d833a0d32745c1a302b93a2627e85749d0f016c34c8df51bae189c003821a9d0b0d5c1df83989d07012c04a41bf81ba06fa740c355075e1a561c9869500d139fe0c780dd1c5d39f601b80c9076a01a273dc27d066e18a4341832c9cf3106c2d044b7896e350273bc0a9014e168a126c25d0392093273ac0bb089539ce30b80689ce3004c08d4e6f89521362726c41909bd2fd67268bf49cdb0a441654e6b86c60d842ea4dd99bb2086a734c62f0d7a12ba733c6af0ce52dee5bd82649ccb13cc0e04e3980c238e2731c4fb0a3d06fe27981be9cc305fc09b4e5f831a06e272ec3310179396e148819b1c6135d60cd829f1ae93966211839e9c3f105c70f4e57882e0e6271ac2e10cda1a2419c4e1f86ae0e6270ec02b0711363e13d852d0b56363c10d4e19804e084a6fccd8105c135fe6bf82129bef18143354df3884a02f2126c2791bee09326f5c29f066537466c1851e9b9f0d5c1c4440581a6101269acda90cf134ce06e81ba8e531a3c19d435b86ba0d6c2ea4725809209cc202c405012d1c8e33b866a8e431b2c272470d818a00e4131870c8e3b0374224471787de1abc38147159be60e4a386c0711bd51c160388dce8c1301c430446fb80b6374204fc05b013d1bc603b8e1e8c6f09ec70e45fb80ba17ea141c2830c6d199e13e8666843b01dc10e46ef80ba37e2375cd351a651b6e0328e348d370a0434d406980ae01a228ec5d90a39147e2ec851e826f01cc09b421980b60862043c071010d093e03a824e849b01d4126413980e604e209dc07302750e4e02e8392843f016c10f43d780ee0f5a172c5db05c90b8e2ed82e285cf176c173425180ea0942290c5d90a4114662ec85188a37176428d462f8e1a18ba369c70d0db51ad638686b48cf71c3433d46cd8e1a1b4a31dc71d0c7517fe38285fe8d231c5470c45f98e2a17e2347c6910d1d19d634886748cbb1a4432e46418d221902365c6cd0d951b0636686c08d6f1b3435b46af8d9a1aba34fc6cd0d3d18fe366863e8dcb1bec37546dd8df61b72356c6fb0d591a7637d869c8dab1bec36a46058e521812371c7290dc91a1634286f08dc31a1437146c38d861b82323c6ef0c8d17f638b85fc8d271c5c34946498e2e19222f7c7250bdd1c0e39185ee8dfb1c842f745c78e06171a302c6fd0b8d0036302800c8c07) (ReplayFast.packedGroup 6 0x3052304c597025600ea2cbc60900be01940308a59007628c42cb4a918bd229062e5846c9463017c032806114b213cc27a8ad708f22b52304c05f00ca00ec559805f00ca018452c83a30162028c7f88ad5094e047c7ef8a768b2f047c53b403b87463f846048acb074a019402f803b0b2e13d453b459780be165c27a8a748b2f017c1d384f514f900ee6048acb00ca017c01d8ba5156500ee5488c0915962904032805f1a1a2b2456c806500be0e8c01d8ffd146100ee0bd83a3018600ec059806500be007430485b90af616d47ff8aa904b22b6c569827b153e104c29685968c1302d405980a300ca017c02a801d08960fac2c083f904b22b4c54f840b0502182412f8261155208d45424ffd816a028c2019007089534365208acb181211fc54cc06100be295c1d38a6095233024565806500c6017c5498a91074e2a62604cc09076a34341d283a300ca018460a8d191ff9402613180869a3313d47f04c0987463f840328acb1a1a0e940308c0909ea4022687c125181934361d783a914822b2c030847f1819342e2c5853498c7162c5cec3230be92b2e1d1900e948b04945bc43a587460e941d983a9075e0eb468743b3874a0e8c032900f07650e96032805f074a2b541d18ae3074e403c56543a58746403c1d243b38766342c1db8d0c87670ecc5ce4a4198c629145208d18a027072c37d4ff7824a3072290c1ed05ce3d942904d19875a0ebc1d483a31a1f403c6874a45948a29046318d1900ca018427990131fee3042325c2810c95404e63183b7148a290468c84f300ca31b40308065024a3052807c0b501460ffc800844a9fd71fa4152878e9a33019468c83b71a3d318e5228a4118c613cc032806100be3fac8079013075629640938a76a027403c032805f20262b62330c6490cc1404e030805f08f629826e6c2631b99403e05183a3016a403c225501183ce1bea807c05f00ca2b541d18ae320020e9c5655007801e15ec7704feb9482019402f83ff1fd62b5456583a715c53fae1ff83a580ca017c1d28ac907622b621d2c05f074a0eac5674a6d949a2a1c0938a6c98c7019402f8ae115ae0eac5734a41948a2904032805f18c613bc56b8ae7074e11a45664c63948a3fac631500587f2112a7f5c3a9076a01942778d1e98c72904522846900c213bc27a8c0b024a318a522d00514892e9655d83a7156129165228ba5075e3faa5d2c0b50162137c7f74b9d876a346a522d005148a02d40588065173a3464803846a948b403c5208fe30f8a2914032846907061eec2af8d1b173b403c7f184930f8929161d180b501461122520ca4500be01945208b9d016a02c45cf83b7173613bc26f4a45874629141d783ad17462e942778fe0948b017c52283a320223f8c7f884a71485404602f8061146e11ec2778a42a01f138c806c3a31fc11a86350864c9fa73f4c2f94feb875a3fac694454b8cda0b9a2a3c54b0b92151a614c0b101460702593cbf1024a314a590cb211852055c5934b2182b2054c590500b8b8a1202804c12518c13efe03280611f7e2ee2802c3a32009401e22c84d8a00b3f8c2535003838e3ec2800c01f001e15e42bb83889fff02d400f8ffe94cb1d343b581ed0fa928a6384866d05c1289e5138a3b1446055451c4a27944e28a40ab8a64944f05640a98a269fff15e41f146958016000c34a4ffd824a31b27fdc4fb0a313f96030805f1fc93fe608a8c1a9fef04946344e35859e38d27facedd1ded3fce032805f15ca14cc56a4fe39fd63f8a622c06300c2017c54b8bd9024a31127f8c491092a1e427f5c0b50162137a7f1cfeb06163f8c7f8806118363fbc05880a30382049463a4ff19fc63fc47f98fef00c202c405181c102622ef27f9c30b1fd53fc67f181291fdf0194030805f15c2297c23d8ad69fd73f8c7f54fed8b16365a7f5c0b5016201847f58fed0252137c5fc4fed816a02c426f8ce89fd702d4058805f09be2ae27f4cab7024e294a7f2cb751fca28f4030805f1fcf047c5294fe580c22dd402f8a7096eb2dd4092812b16b92dd65ba812117653f8e2518fe098b7049462d4fe1816a028c227857908913f76030805f14be3f7453d4fdf861607027eec11f14893f6e55c8bf902422e4a7eccef90d893f5e7e985f69fab1aec7054fd38e421cc27e8c3230bee3f3e19c8fcd8d1e1cca7e5c00f003a15f42c082129f93051c0b64fc78cda0b8a7e2c2a104813f0e7d98d9e9f831e440d387849f7f04845bc4fbd822a2ebc5df852f17713eee35b867e9f730194030805f17e62acc0928c549f6f01940318fb58a0e15227d9c6b10d893ec613d86fa8bf717ec10d4faf838e3eb6144821a807f00fc066806e9f5710941cd4fa9817202a40e04fa78152029c2d3413981c6055c09c4fa586860c5a7d1c3670ba91a6e05180a106b2013c016421f8502087a342c0f30231165e03b856b03961bec10d869b0ca60a9c34285969f4310841b383e29f3f1b9435f4f9d8e121b4428c468189461a027cdc5c305c93e6627e85189f2f06347884f95898e3e542e0856f1ba617ca7cac4c71e063e2a7c9c16f02da011c04b4f9181063e3e37e86ad07e93e3616c810905e93e2e26384ae9f13161c280856e9f0f0c8c19d4f858096026a7c1c6cd0ded3e0627e851b1dbb3b7436c4f7f8cda0b927bec2c905c13dee10082f69bb337640344f798a02))) (q (q (ReplayFast.packedGroup 6 0x15e487251239172238c46c84c7034e1142890c31d06320a5c12c511f89163a425e3c11503da2f1a88ec13522370c8418d5119a1e211aa228c4511a79445e16791158e3e444e16486cd05ca442428f51118da614d2887c45908d63b64886c359009e0e22310cd7d0a8d021e3108086a217435478f4eaf8bae3abc38f510986d603ec238510783463e1a882c45900a2013423851038bee04d476451018646358a855c591205e42aa87fc2c9216543f61998316a1f70c8c71a50f9891e3da287bd0ab1ba643ba87acd831f3143ce6ab82cf124143c62458f68a1df16442f94ebd859e1bfc75e50ed859a0c5a875c02b04b143a60418160a1cf096418b50e5882a0f92871c2cd063943862e685d10a85437e23f8b049bf30b3c2ed8df8a1bb1b0c34c50db899217ca6aac4fb1aa943661678604a07740ec38350d7858a0d2286acf6505cd434e7e78b9ca1a3069c68650cf8e061b2c86550cd864640c2865c4c909c9432649e90b51129431e0d3833ea18b0c64861c3211b7943061918dfea17f07b4514c2cf145234f285ec13506420c7a85dc299062d38ae78285f4858f0b1c71550b983da13ec1678edd0a3d42de2458e50a16b07b4859c2cf05c13e8e1b28fa2a16307b481250af8dfa1b9485550ad83da0b9a855c5010b2215ba854c08307e13b7e76f85eea02b020c80a50a7859e427a852c1a321470c8c6d650a19eca0b92306c3230c19427e0f282e0a13b0c8c4a2509b86be10741f150998ba60c62394c7290e65425e16784551aad425645288d521270c8c84250918bb640c2847c03b0f2118ee31d8688a11b13f46f2508b8926178a844c06f0481152e2a58d3ca10f01fc69f846b08da0d64083802c9ee713247b95085899a36f2841c1a11a1941be03f906f005942060d0881ca0ff02e41995075833e41d2837c35920dd41f600b835920f93aee1c28ebaa0fb11c483dc0e9022541e62eb85d911e141de01d879a8f0b00ec3c2507586463822839c03b0f2d41c62eb85db0ed541be08984709d8b1aec762506d81f60b8a835c437017941a60ce833a9c1b383469e506791fa41544745065827e05ba831c1c102dd1c2e385872ca0c30b34829505f8aaa178a82ec3231299416e19188aaa0b30374227460d8c1a3d7a82bc4210b4541567ca88dea0a704d418c50518a0e411a827c4cd095d41367538160a0971bd42d650498b1617ca823c5dd0a85411637482c905cd410e4588323114126c62c485911361410608a8bfc93e716242c889f2a07f16242c888f48a97152c384503d927213347e8503b9a8a37fa81cc9f9098e279281bc4c7206b068c7b85033899a3dca4dac9af136940c62648dbc8ae715cc2c4902f8dca2e5e39785f497172e2c5cb85f1172540b62c585f4a057079417350299d4e4082813c03b0ea540966c082e6a04700ec39c50218346056a80fc3c30a8d3b3e2ec84fd1d9d407614c85a29feb153c7fa43b38aa20eca796c05b1e593cbe20c8f2ea01300e48044f958b123e52791c5511e45199e0658666843b102410e46ef850a1bba6a5c5d71a953cae0648f2aa037153c77b5019864617da6f5c19b1bd506fe0c781be9da70c14769501785aa0c5a25bc195096d1f3e3b487cf012d40566a882689d3301241094e8587ca0f8c22c835908e11f4e1f283e306ca3b0a3e7c015002e096405d83e28f4f14cc2fd47a5828e12fa3d1c41507c51e860a384bd0edb174c18e4769814e02a412c802b07c51d962138299017918562118e84896b12d430a807700e20fc43568ee28ebb07b4134475581f60b9a385c70b0bc91d2e0a38d9a8c2b176c03b80750e9615dc2be87a50f4e18542b942679aa2099a3a5c74b0bb61e842bc87d30f9e18543aa474b8bb61d943a585810eb91d9603a807103da09a43b0c65d0eaf176c2f7474b8bb61d5c3a5475d8eae1e9225ac4b50f461d823abc6151d3112d603b80710afa1d943ab84b50dda1abc1f84759898617ca25ac4b50ed21d5603b80750ae512d603b80710af215dc3b287570ec23a6437686af0d820fcc1b78755096a1d743b68d370eb11db63b285770ec23a6437686af00ee01c42bc875707e60dbc3aa836b0dd21c2c22c846b0916128c69e876c8f471d943d18e98a01f17746e144b580e601dc1b5849f096a11aa806c4a3200f11ac7ffc5cb0bd112d62298459096a1d627fec5d10a913fc606485fa9fc30b5418c4fdf81a602627dfc25d1bd11a5621082990b4117ee34a85fa843f072c10f4fad899a38ca7cec55d0aae15844ff49af8b1616244d74f218a9e15742ad89b29b7326b479089a89b37116425e4acd8baa0d6c565c50f0059167e0ec8d9a81df03bc08b41d183a2089a2cec59d0176167a1d9c4fb07652b2627d86c70d8a1b446a285190a5617ca54cc2cf1aad0ece7ce85e4874b14cc7d6403b80c20ecc1d2803b15320eb41d78c1c9533018402f8a5d0756298201dd00d074a0ecc01d8a99075e13d4030812b177d2a661d283b30746403c54c43a587660e941d18db9159a0ecc1d783a915960e942778ac8959b0e941d983a3159a36e66dc84a6959b2b2c1d283b300be13bc23f8acd074e2b9a6dcc47f1fc534662f98d471a7934366dc84ec981313bc7374ba581962ab2564c47f1a21165e109823c87670ecc1d18d190b2d1826152833e8b2f00ec30480fb1f7e165a518c06500c2) (ReplayFast.packedGroup 6 0x214447788a709923f461528fd09e633cc489051af87a63b3a8d5d1ab0fa742dc2e987d2a01b13048ac900c8fa7051c18e87d322b23a528d6c3dd22bd46ae22c814709823b0c1ed915909bd3df6381871f0d8212c42e28f7ca3530c2c1a551a79d760de48af4f818aba0b3c0f68f809ddf0b540878eee9e931bf427e8f48a34b19b4316519185aa051c8c851a3a272120a835c42920d53e7e7cf856e9be701946f94f659eca147a8d0c36f07de3c7c1e981ed10d63d3e0a38f4ea22f17644a988b110d223fc22c81ed222d467e1ea83ee9feb0b3c7fa51919b260c246c4506385aa0c1c8c847d3897e1f4c3e787690172418a8ced00d098135266a48d3c8d1b183c346519b81721122863c2a51b521a24863519981e6046a7e1cfc309c9465e06e81c1232b02e422650d18bae43428c9c5f71fc304d41908fe0a323364c17846f9854a1be28c7c5891e8f0a947a3518d85aa41540168eb701660ccc80b518b86163afa8c4c04b02e1461e2c48b9ca30b17342f5518389923f8a69dc5571a75460674a80a5031a3e4a74ac31d1d2a0c628bfc2a50b5d45f62668d5c87b30f64399517b8b1616ba8bcc28d062d3be677c86f2a2ef0f4c1f85175883e0f8a871c2490ae1180e11185488a0b09248714503899a12c2071c5db0e3e0b24859803d059e1c0c3608a990a0a35743178d4f0302140c07181371bc6180a8b9c0450481392672482e0a2b302ac8ac516fa0fa4564806907ca2cb0284057844ea2af409c01d8f690f3544d603d801922d9448e8af8316a0cf00740f1825701793ade75b9164a0bf0e642a3505580f6008c8904b9197ee2adc0908b908ebf1d7c3ad91648927277c249503b915640ec22a8d9ea077131446d4493a18a124a806c41f09bd15862b0855711ed3e962a48543044a168a249c493201a15dc2be84469ef30f548ab4d61892e3cda249c4930afa358408785771d5e419a75bc0b304b1361e1a58235069935862be84711eba174c22d845d1b0e3de409a8eb705ea0bcc6b081ff0422028c059809704b23e940b94f79a24205b40b880150362025a75bc4930aee361c23984710b9e114c245857d0a4a3adc7bc8d4320a93de646a88e511ce417c2668f029d6f1c2438886bb0d96417c81d83211ef23ada82fc8d5119a353c4724d8788e611c422e845b0b9e3d742be85770926149482f81ff042235846c380a30899417e83385cb0916175c6d4870920be3edc0fc916ea0bf44d482f9122a2a7454c18c9171831a05b282ac8fd11f6237c46983d520a945be1058d3ea26b082c3b39134a0cf23ec46f88d307aa419a8b6c319063601f48af516b80f601f418d5169814202ac8b3c1c11ea145968af802d22c7050c8905161859e36c28afc2db05ba00b27f5cfeb0e99454e0b68171019e070288cc933124e25342628d5c9d8b0f5476250f9851a0962249c493218b116485bcf550e96051c260841f22b2137a853c35907c5414e1ea85749e0f0f547ca4ec5898a3b1469b44938926277e1bf83830e4315dc223448d8e061324246872093bb069c6da49a38a02164478385f48927268c82984930bb615dc4ef89dd0b12278e2648fb093bb279438c87031a8a1b2c264904909ca42dc4ee49df8bb6278c2f787190cea351426490ef13be141c29290a71261268e24985db0e321ae426385ef0cea268c25881350e061b2c272848b08d6174c8625053a1f2124a7d8c7270be53eb66738cdd07da2d1a7bcc049012e3bfc0d8834c9e73414c25849a388a617148a947af859a0b82249c5770926268c8a487ae9383172c23185e88f5f15dc4e9858911061ebc2ed89c113aa3eb44b48929059e3ce423884530dfa17bc38c8d571ef2183c3098d45022a141417f83010be616c419584cf054e3ec279cc2cf022a03ec2c482e30ce219ac339860f1a8a18442fa832120da11ac2458133033a3ce41a6506d8b9611942f44fad91060a9488d89289e333f3c2fa49c18bb617bc33a8929059e41b4167847308e2122c2e78d3d0e1219b44e049a3892615dc2be85db13463a962c489f18e3235148aa49c1a13e14924d1cfad13811c5e1ea871692733c642f244938aee27dc4e8849313f2176c266845512720b3c38c8dbd1aae351435c832109f241242f984b113e2161409a85dd0a8a167c18d449393ee176c88c837f134615842498ea4a233176c2f785e7223219d424585cf08e61494815c0fb205545762a4854522b710941cc5159816e066c6d2511b973a0c8c7e74ec18b12436a2bac7190d721bf437284c71d823e2c09a85c10aea36f4124911aa2af11542668f03095d455626685f2a2a741b4238504f88aa413a5c3c2cf04d3176c38f86fd0592196c172826901022e1a8a8cea702c1453e2838524a29b13248244dab9b560cfa566c02d05b62b328a5c10105cd45261c1837f088d451e2648dbea28b098c1735143871a342a6c2c1ed1b094506170913f8cda1aca89ec30b17f144ee38c858b1a8a436a89cc6b50d7944de1528e3583da38d289ac1f91a7d44ce0f68df912713b7e2ed889113d63b7c49c51318346139a76fc1ed1dbd3a9e2ed8ea6a24b0ae411e507da0fa449288ac1ed222941f63a58459097a41f42bc87a2a25f0b346d8c5db1b6143d62ec90f48c1b04040cf860c9f370b247cd512d8462151a895c933064625ca894c9331116449e0f68df8a24b)) (q (ReplayFast.packedGroup 6 0x69c18b83211b59383e10381f71c1634fc238846d06ee129a705c1f7040e00b26fbc333053e0a6c2a34d6b9e7617da5bdc24906260d341508b7b05c127b62c48f011ba615c24f5c6c11d3526fe47e90b5129d258e2ec8da90e32423437a86e30b5e248e12e91b0911b042c10382f4910b17643de84fd1ed627923dec71f0e0626043608e0b12651ee62ec893d110a43222cac5d90bcd069608a81a486cb1adc6cf41a5a34612c2071c365034a124c07190c5139a24d426b87af022a133489e40e386ca06942498595137e27ac3de87b902a224d48d589cd1dde23841678db108aa038a2cac1a509260d942ca89348fa73dbc379459586ca06942498975111a15e44f682a513d60f66191858921a50d960d2836511220f6489988e487b30d940d282d507b20c1c83182f3026a051c0b189d1069615d6190892087b30d940d285d907b21f4c4e887190d7215d4281c13508aa140a1ecc365034a46444bc81a513a222442bc89f7054a40f21b2d0c5034a0d94491896309fa176422a84cd1aba43cc4664365834a43141ec89230af2258c0a8833509fa176438c86b91a8a115426690851aae0d942f984b105a60b3c2ca8e0e92c713f446a8883125207b4443c5d9110e1c7a491c96507b1248622a84cd1e2617da1ecc1a51dde431427e85d912c60f64441909310b90f660d285d9218a3bbc1ec84fd12c642540f689230e3237e435c89211a6f0f5482743d9834a3bbc86283d892070a947e7489389462302444c02722c50f662bc84fd0bb20f64444884f1106224c42e858908aa2e744c0872c911313f444482a5120616248aa8a1d9e8a1cba481c8d51252236c71a43d992d222d44bd890308aa13341ec496392d222d484b890292472354893892891b70c8c49448cf85c6047c17f48898bb224ec4e988e703da0b3c22a8df7216522161678df690df122c2f44593822a12541c68c108aeb0b54087915286cb3c0447341a589260d944b190c50992233c2ed81a513ae250422a8888834b124c1b28963218a233c2ed84c91b521c7c6de8575096a19e439582c9110a24ac87785f3059e0ca41958491022a164c7b882e10602069480845758aea36a439585f30ad221ba467c4c9119e235a444cda910c71acc6cf436586ca236c50e8862910f0b3c2ec898108a6444a431c5d90e3e0b244448887098e176438c86b91b521cac35984551c1634dc88e813510de09242e182691b3e218a444c5d909fa35ac2ec871f059236a439584c91e02248c44490b51261221e49790b5110d2e1e0f68b869b4307b487f4981859e18ba46dc5d906ca260450e84c91b521acc46d85d91b521cac6d090ef201e23626d0c5d909fa35ae437857491b740ec46d4a1d86ca26042ec8493028e42dc2e9905506320c748908321003a35ac8b78a1c9ad70cc419081470bb2160c6d08f1107b628763d289dd898636f24c0c36512cb0b5418391bc87b30b3c1ec469f8d3e1b5a467c8ed114e11546cf86b30d6e1aec3988f8b1e020f544778579119d258e1b2849305aa0c1c83187af05e604d40a3816309ae0d2c1908963099217dc7ea872a92c73dcc495496187aa3a22491c30b23160b140ce83490bda0c842458ef48f5f3c2408d802709cf0b7489043d99e763c021b2d1ab09260f643d784d712c2139c1b284c91246258c2ed88ed07aa3c1c50e907d11dd258e6d490530e5640644a04923919e176c6de832312450d9624991ab07b21ebc26b896109ce0b54264896312ca16f41b291931b3e25021b2c5bd07aa43dc7c58a1d0d820f9c1b283670e62175480c85dd127d259624991ab07b21ebc26b896113ba139a4b1c4552326367c49144e78992069c2488f7109ce16f436486b51b3e24aa4b0c98112c625ac1ea84c920a6287487b83e51ad60f9c2108367208e25fa3d7c3d91dde25848df87ae90df1c6435c8da90e5637fc70590611c6d1ebe2ec89650f5e414c43747af8bb2414c6d485ef0e3222ec39586750d7207b46ff8e0b064204d43d7831892cb131c2ec896509fa11546de8f6b1aae4186190906092c33bbc1ec91ab23721764459896112de132427e8da90dfa1cac36a86ad21de25b48d08e53222d46fe2ec89dca37b043c17949dd898a27728dcc5d9236d464e26386b30d6e1aec39891931c154476705911d1bfd46d62488d0ca18f3ccc37a50319e661a22484cda90d1218221ecd031026a15e48d58493236a13241ec898313b2382c36087312032250a1ecd1b5092646ac8188135099224241ec91b9218e16f425886c10e6240642f9858912810f66264888513ae0a940d3858907b217ca484c4c9121225aa8ddc36b0a3d46e626491b91c161b0439890190be6162443151b98992221c0d384911fb316247ec84e6a36b17648188135235646d48dbc4c913b946d62bc91b5099217646d4872b12123c044b751b5899225c422a8e0b0d7a1ad46cf890a9213115470586bd0d821ad439885f30b12367c48451b38b1246c2848d06d0e5509a60f682689c9307b4724506d8bb236a2818c493206241b42bc82d50b9a37048b482db21220c8418d8da50b3e0a3405380b7038205bc74c803f048140c683691690ba615e481883211b4a029c05d8681089d40c62ec9030a0db448418e857920da3a5412b80a50596167c00a8d930d024222817d02f236313f42b8506da0da454a848d091116e) (ReplayFast.packedGroup 6 0x167c07184450b72412a32ec8bf115e3dbc46f41d39112038c250830d011e15e424f90952301023e2c1865d01c6128424f808f20ee1d22047c0e30cba3f5418c813f011e128444481d30fc9023e047898d02e51f964a6898f064642da0e9c0e309423f5418c814711123dc47b983170492197424f84fd03a605cc04087e5113a13344f647e59c920b3c4a785af1239074e44480e309423f54186849f0fca0c5c2cf865d1eba06cc6c5903308e20de40e98eb6a0670c342cf8d3f03a7074c12b82cb0479197632e85829ee322fc47e8857115e3dc446f4fd182de3f446d2465d9112038c250865d0f5e0c3416680fb1faa434c0a384ef1b6222bc81988dea1a7038c250830d093e043416d82130636022c2cf825900de0a3411e465d88ca3f5407184a11112127c2ec8319028e197477c4f359e6a05c27eacfd50b05424e05380a506653f5684980e30622434c7ea50ffa066219a879c29b047943ae44c81ed11ed434e0d6898ca193174c7aa91ad09811976862865d110f17640f68887111519762ec865ca12b04fc84a4f359e6a11c2862c8fd10ae3cec46547e58fd21f943a68f3b0f3542de44d88fb129a282489b898ea143079411e509781c63a540d68fd4a127038c2c184a1093e2224849813f061a425619980a705220a6c825509381c6364c890831d0116005412b859f05964222823d04702c613da846c5d10ba60434234906386d2457a830c04b1e6a0e2405390ea992f22040f688d29927320464b856b192541561ab839c9e3b10c42228f1c978f226c47d8bc71299414e27e856e8e93174c7ae8748a0970914792823e91130b5408782f3060a222271ac553140d222644682d5021e0bd46c9813f05e62224184822b1c6a116c238835b06ae177c74dc5b50a8d22362c182d5021e0bd46c9813f111241544468e9b003e38d274dc1f71d36382a823c3ff08e536762668d9ca07b0c1475f503b822a2fda808ce0b05e1383e70783169b3b11546ce4fd5880605ba7e8c0a7012d3dce4b9888b1266279c89591369ee313347e8461d8c3a03927b7c4cd08aa2e1a7b6c4550c093dae44e81ed11f93d16368904a96470c8c5914f3b8aba3ce62c489629e3304fc8ac4ef9910e2792241c4830be52c8e2c482a51e31248e2668455022a120c78045af8aba162426684550be63be43958b230b5e1b9c4914f1386461ca45ce4eef8bba38f276fc42b09c13b7626681a588aa0692707c2492361224605484e087b7051c18c832f06620f6a43ac3230e4e40b2431c3231e350f6e82a80e3028e4484045801d017a0f6c26987a48ebf16243a3c7271739124e0f682cf06de1ef221dc54f0b0e258a132c43b085602f2071c2650e8e124c3af80e3092e27ba3afc2650e8e124c0718e9113dd1d1e13280e309261d1c500848f0e8e099424980e31d2228023a3ce9309260994071874711e2176c3af85d3216e276c26390530f7336a44e2872b0af23c04501475f84ca038c249874711e2176c86289db098e3b723a4d1a708e11d1e13280e309260b5408782f511121f543eb8e0e84cb218c13282d50e8e239489988908e8f218c13282dd05b60b342e987b91dbe122c236846b01f604341b5875f1c6e1d1c3a4802d093a0ddc43a475f84ca174c76f848b08da043423587b910c60b5416d875f093a0ddc4604edf8b2a1ee6071886304ca0b5447485d3112a0b343dc486384ca0b7416d85d301c6218c76f848b08da11ac086848f0fce1f94016849906ee26da76fcedf1ed23bba77ac7b311353bbe76f886301c6226c13285d30f653b7e431826505aa038c2ca88fa9c6f07b48508f1e910b17647b84863910a218a4dfc5890aba365a3dcc4fd0f71218e27e8265059a174c2ec80e3216e26fc4338863111526fe07185d904ca0b3416a84fd0ba642dc88a88af11be218e26284550dfe218a3dcc5d9222909964df82650f72124c76f4887899a3b723dcc7b9137e099427e90c50bb238dc3dc89bf110e3da275ec5cf08b6457271bc88310ba115424b8ebc9597143456547b984ca038c86289d5137e13f422a87b896471cac39686d10d6a2c8c71b8f1e9dbb115438190850d820c8479c46038a1e180a702c147063126fe7028497137d3a6e69f8e8986f211c2702c595137f099407189bf11d12e1e08a90190907381424149bf84ca038c08782f50f8a222482a8e0e910f122c2ec81ed0e3e0b2436682e71e3e09a607d82688963351488184b084cb0994442c48f0b291ef676e8f1e8f6717640f6865d8e3e0d9636682c905ce0b8407d85c3237611c2134c36b08e5099644380e30f660d94134813504c909a625485d904d211543de42698b822212132c0e30f66221c1b285d9063a092413484fd04ca07b484b886684d3226c5c3894c84cb0d9425480e309fa176438f8719211a0b24371857104ca42cc43342658bb217bc32e871f059209a413285c5059e16ac88c8579137d0d9607185d9115e1c0c262845506c9221e07187b3218a222c4f288df03da24cc27e88869c6f0e9c24047b3821e0bcc18287b29c6b07dc103918c8f67043c17a8d93026a38d47b68e35091e043c17a8d93028e222482a80e303ee081c71b87b31c1d38de0878d3d0e121b4417a8d93027e07944448f1f06d611c422d918c9c6b043c17983050bb2043c17a820703ee038c44490551c1e415400f878f1d6e)))) (q (q (q (ReplayFast.packedGroup 6 0x4cc58b862d0e1a3dfa5d7c7c10f8a2a46030849717ed248e03080630f821f1405a80b1092e2f642538bd312462a4407d8bdb09b211645adc3c908e12a46030806500c62f5c20787c10f8a125c5ec84a70746017c527873500aa248c019812b175e30a41a1834717aa2a440c380c904fa386a491c06300c202c40518b5b12461d6c182810f0f0e070439d819f175d248e3e087c512461dd2707cf0f00d1248e1678f4106011f06032806300c23f8c3e0908f111a2f5c23b84a317b1223608a87748f831dd408a87c10eb60c24032806117f62fcc2978f750f7d1f063ba87c106161e1c05180b103821dd416780b300c2017c19983231da229545da867902563f1a3e0c06500c6018402f824317f62fcc0f2852f0f7e1c8c80787868583175423282f4855f16a439a80b300ca018c030805f00aa00742a385850f8217942d78d4b0e120c840c386e70eea0c8c19487871c1e173418b8259099e248c12d82c1111a03241574e0f80c601942a385850a923edc2e88e0f0f75418603280630a8d40260629008a08f176c83c4a998bb62a6251fc121147d39ee0bc8e7a8e2b14cc38a83a48007000c10d50339b521c7c34482c9228a0cfa7fbc04100dd3f9e24f84f69fab3abc4a64fd181ba37ea7c0c25306353dce08087129ee3131c2fb4f6d816e02e42d14f3b80f601fc2604f358b96173407c4f19815602b419991349dfb06d475f4ef99e12321277ac0ab09bd3b7e27084f68a7b14f42ea4edd836a05ca75dc4c309ed21be1c3886e9d6f06340b54e99805a050c8b64cc1831a3a52646c491112932165ba8a711fce28f25bec37b08b611c25a0c07b00fa0c7259dc07f16f92cce0cd83188e8b1d146608b4104c232323a2c74504ba098c59d47459666097c6424145828a1d1272ec0a5233538de16a82f296fb0d640164a439c6e2df4521812516bd38de6768a5d02562eea676c11f024229e2666c4cd09922752651c5d30ba2418a448c0a51121325663b8ff715c504f609e816d031603e25f0cce90be233b25e8d17509811c8e85987231da105060a084bc979309e43784105820a00b25e3c2d705b200b2437c37b10dd1016025840496f710642244a91994611fc5e8492394c211fc56c488d97da11fc6664889853a089a437c10f1f1a0bd416b802c8fcb34fc016810708d91f662ef85d48f5f19ec396475f81d603b42ea4749811205ba3a2c46109791c2e0cd83328b5f1c2c2f94595865e3972249c08f0916325407184390926125c04744938bb2223424987e50b2a21c444e875f10cd16563f280e308664314893894f1e762472249c08f091621bc2e587d887b73a8480b408f8b2a023c07187af07b6160c0da8493088a3e4c0a38edc8927038c24f84a111120b345488493113627944a681ed1245124e24985af0e8a1d22548c0e309de1d2a444c1d31522176424985af0e921d142e282cf22fa249a3a4c881192e219a3a2c1ed05c21ef4335836f0d62367449345af923a325c4cc4493937a222c4998493133d0f6e0718c950942127c2bc907707b60b343a2874901f616bc4f2894d1b3a44fc17145af911213f42ec82e31eda19aa1edc0e3192a12841ed85af1523226c4f2894d03da0b3c491d1411b3916be24f84a10af2222425085790b5e227449188668b5f15e424f84a1152206d40f68bc706ca1cb40f684cd0b5e17dc4a78321059e0c645bd8316978f119420181729523247449189b89113279c44589331f02267a3d7c08f11122a442c187af01c63b940da84f7087e10c422285b91e320d34197902701791ebe04780e311122a442c18ee5036a127c25087af11f6215c3b588af1196234c08a836f192e237c22c81470e962f1c0e984d3110e3e4c0b78f1908d20b6c15d87691d322f245f3825d17c1325e22a83d5099a367489c84ae95232a4464ac0e3036a13dc1ff84031e3211ac0b784591d6d2a462bc85d901c6127c25088cb11f61dac45784fd15220b343a288df08aa1bfc3598d9c952323f442b88fb07b616bc46f47458ba63aec0a390c8811f1654047465d8aa2156c47a459780761d12047c889011e19742bc85970ba60b342e682db08da11ac07d810d06d617a4109830d192a299464b908719ca221c548889b03da23ea548c3d511be38dc4454887828e13022cbc65d0af2074c04788890bb22a4477c8597110e038c2bc81d31dba3924186846d08e6325422d8051087e0e22548c08f0cba2a44071857903a6392476ec0e309ee3c6421884e083a7038c22c8147224200ac0e94eb79dbe411a724c1ad02c63a52719c45b19270de423549ed99d211fc66f465d811e160c32e85d30fb30ffc235465d81c6023c2c19097208e051c09f8ede8b2f237c26688df1c66234a0e9c74b0fb21302047c0e3011e15e42508889093e074c2e982cd0b2e27b4238836b178e197464981351c921ef477a4e4983da222c76e886699270c6c8308170978f051c77e49ed8b2e074c16d888901c6128418687af093e41dc0478579021a084c5e389ed0cba39247a88fd1027e0c5475b8c9303da43fc4454eb789c2107c211908c992741f42da8c929c93058c6f8831b0b3e449412c49ed81c6051c7aa874b09e23f422cbc1d305b6174c44480e309420c340478579093e424c1888f93035a0ccc148829b1e6a04346f8859683a7222407184a1061a023c24f81d3062e) (ReplayFast.packedGroup 6 0x296c03d8a4909562a047bb87b69503177403f8a5b00f22894012801107d60fb452b8dc1071129a60578ef4945b01f403d8ed68ef728b4540826315391d0e3bd874314d21db63b68f3b150b02bc05584e08edb01f403d876c94d301ec534807f15a51d0e2ee85eb0bba1d0c03d807d0a9229662e8831c8e8702ac010811914b201f454f8079045e08ac5548275150a097408a87428ef72a4c3bd4ad3897e2b4c3db4a93815e02b401185a7044e2b6c2968a928ef702ac010811914b204543bd47918aba1e4268bc2d301fe0b8a32ec65d11d615544774cd9897235ca66ac5c305c132de0da84f6996b08541204cb384f6086a654c3d1194b034c2008e8298b7211c2a7884a985332a45fd82fb19b1309e18290d698330c2c7474c0b84aa0c72603c0151c392fae023809a97d30e0c2354b97861a08fa599c1951665198602b805900ba2962155c0c904f2072401a825d055619840f8470d866e09f43864b698056008c00e8015224501260248ee089ff013c235415788aa3d620a9c5890ae1002e5cb815702a50016131800b000a193430f8649201207cc27f836d16d12f6e2a78fec97af01f414c8fd0972f05640a94b7999aa14bc6524b6f87ba0da23d3c4110f4d1c9e06080688b772e5c372856f1dd216ec3934b6d882e0e7a5b3c36f0a31121633d86b505fe17142424b259f9a3e1a58fc0dd09ed2aae5558cb51a2a14cc6934aab955632cc2958cb6955714bc2968d1682ab055457f4a87950e2bca0aacb7902aa2db2543cb6702aa2dba0a9cb2502a62c7a0abc157184d015602a85b28ccb1f5c3a781ed0edd191e14f85a2835306a4323866494a32f5c7f44a4d949a04c40928be8949b2a1c5284391949a04c41c84a87824e2aaa526ca87024e29325ebc131024a2fda5e5c02702252ebe1bd8582907b0fdc41e4b638ebe044a569cad709562b4a5b0c127146d2d7e27781990d0a11b25aac4a9029d2c5e0928b6294730e2401481129463037c2254923877a387a446c0a50172112a41ec415214d1efe00987be8f8b06646f647c396aa049451c47c1833a321232ac1c904ba19523dfc02907111d5e41e81a7103d10766f6811b014a004c037435f883a0d7c1d046fb8a5a3ebc32986e10ac9002674383930012002c37d458d8cea1d5a265c58d099617ca3ddc4d3082a12ea3dac05104251eb61848209230a0bc23c8c36f0f0f16b43bacf830a311d6e0c6873b81aa06ea39acebf031a34ca38acd3f08d51b7636e872e8e1f44443964645a01e0c2c69c823e8c8717647a4462d84f63fc2308cda70bed17e618d807d0b0236922d0c0571c3514761e780d909de2dea1f0c2a121410e460928bca871f030474041cd9d261e3a081c5a10006147400191830c8600ec08a85f90722122c05a80b109be000c032806300c2017c00f84c9094e0e3c308862d17f2297c5ed8c1316c207341a3810306fa2fac3a583e11842032460c852f1d01190e1d2877e8c5b01847ee862d16fe04945b0462d824204ac5de4611800602c4051806103821e3c7ee81a716fe04845de45f9800613241c8801b001e11a4089848b016a02c426f8fe3094e0e8c3bf81cd8ed641c4032806300c20b3c08a8bdb1826302c1a8874b0f6a11546ce84830d66104438a81cd0dfd178e6d38dfe88a3051c84c4391872202d405884df08a202d405884df1fc6000c0308491042e306a228c003091e018460d8fef024a000c24784508b433a4c001455197f2316c55c4531816a02cc2bd85a0855f000c74982ae8a3b460c3b544578a5e30721d2cfe30723132400142af8006460c157438f800602c405180610036003c39f8113037606840808b5685f301940318061180e2f542998bfe855f1dfc08a80030922172c05a80b100ca018c26f84c90bbe151c2c285f309061cc422a86cb0f6a36fc25e81470e7d085e08a877e80ab1c3c2f24003911a000a019c121023e29f2001c77500c6019401987bf0a8e16143e0800309161f1469e87070d62351401d8923016a02c4051806100be003c02a8bf314a6091426f8b9d1b3a35242f984cf0f0e1eb414385fb057a1d2c06080c7012606ec59240338f821f1401985510aaa1eec2bb87c280ab1f04001848b0f8a34f438386b11a8a1c2433680b50162019403185470b0a137c5ce8d9d0f0e1eb4182874b0eb63d8c39d40338f821f144918775055e1efc518853300660be46a54033855e1efc518838f124614c43ba82170f82000c3e2848b0bc61c4430887090cda1b4401d87910bae1bfc2298457072200cc063813301f62d6a019c03b0e6a018402a83a51c1e00cc01b82e50a3a1d6c3dd820917990e9601a85f91ce50e46030805f14c10abe3e087c5016a02cc0328063055e168c2a340038f821f1403280610006125c6084003975e00ec49187c10f8a018402f849714ba18b45dd8a43018e000c18282ef0f0e1dd45e58d43038e00d438380691a8a185c6ef83a51739000e3e08baf061a1f043e2849700be01844918baf0c5a290c007801b022605443ad8a5d1776031c01d873500aa0cd43ba8b1702f20a1c0d486450c86186c327869100d20e440014b17859e1f047a187c48c5b018402f8a5d00761cd405a80b1014607041a181bb066a0c141a38c010eb61dd45f482f9050e03243168b5f006601a476c861b09b2306c2078f2c8c5b05440ce80fb02d2)) (q (ReplayFast.packedGroup 6 0x188e06580c915de001c51145a7832e066c86f8aea856309fc158451d96063c54098818b15dd0a1628e8285160d1476209840d160a066478a4285850a2bcc28e8aeb024a2bbc0c7818d160a17c457d451d851205d40c58aef018e1bec311428580ae019c0ba85a7050a0a2c5758afb0322062c5768aef00e6031c3488af90cbe1472206c411081a2bfc5808a9f878635f237dc3a3075e0ed457f8e1f15f9169e2d3818d15de049434cc0431445169e02185a68ca7049457745a794462bec0928aef031e17c4582456595ee158e1178af88a3b08bc57b8337056316ac158428b831a1472142c0b9014a02c4511828505162bd457d8f970a3b065c1c9ca9f15dd070e57e83510ac9001e003804384662be2003cb0701aa2bcc02180071606070c1c98aff078e2aa46c58f2515ea005c0178af107ae072c2b14393800e2c0c28e8b0503862bf40218af3160e006402f852f074e0d4420783930d32375c3258af50532169c575818b1fa1169e0038b030a3a437a003cb070b4e2bfc021801901aa017c32980b708f6001a2d3c3c50b4d194e20d8e7f1c722bac23c8b048b4f2bcc0218aa915ea072c5838d6701aa3c940378af107ae005c01785639f56149c325864d0c922be40f9823b0b4d010e6b38b0715e62c2457e8ad300862c0c1d88a810df5010e5848ad3160e2bcc296804315e20f5c37d8faf0746194c37084f50ac617842534043808635da569cb070b562a4a37dcaf107ae1bea558c3a3076a0e6c1ab8afc9553109406a805f00fa0a6405e8e39031e2bac582847916060f1c6c5801722b52a7e0928aea953b049452c4a9b88fe296254aca8115e1035e02f80d701790a0613d828115ee38a457a4a4586b63c3228ec0d509e214741e785791ad906162978b06830306140c08a4515d52a4e57b8a8d84762be2156c25d055915962958afd07ae0e9c78590dd0ac92a1e6be8afe950b01d48094a8380322c1a311c52d0002188a540c23915f1001e6f68aea800300040038dd894e3063c2118a5b89e6137a52cc11915d5295e1158af8887b10445848d751f4210f473b4a4982ea37b2522cf0915d906a66f4833702f206a251bc08902e5002e0058b6a945f07441234a2b98b21f6e538812917651f5e094812f02622d5a3e3c7c704c2097458747c79616097c5e24781964e2ac23a1c3511e15188e14486228cb30c740c983168c7341b4363460b81b23fda2b6c19f1e251376022806e895b14047ad424f821e3d720e7c37f229d039624f8ed4815b127c2364019815a1c246a18018815b182c00c4025964a406200cc0ad1eae02b43a180ab01421f5c3a09167015a1f5c3a0801909521d0c3e380af015601ec7a8916b068613746194019815a1f5c3a1874109521f1c05780ab003201fc03c8025002201f403d8a2d0ede2d048b691691ea2176c3c082cd06420d141a184dd098e17dc3088cc919ce2d1c662872d01ca097c25689810c72073c2b68659049d1f5e05687430f8e068405580a102a206ec3eb8a2d02a20084008807b0ede044c0808b648faf1f1c0d080ab014205440dd87d7095202bc0108011095628b43b78113020213645bf47d782a201fc03c8021002201ec6158b29145a044a257c3d51f3e12ba056c0ad015e00941d080ad015e009472983988f87098412f8b848e8702b405780250e860e6477783a08edb17646ea47439eaa1edc3a1832122d51d0e516876f0bb642121fac5d9210902b651680ac86ab079413a423f81060fd2056c0ad06aa1dbc3c082cf00ce02ac010801102321db43a0811302023d7c33586770f8645ac11f8343022a2d7211fc32100fe01e403d8b750e86055458e8b99047e0d04594817d024a2f245b947c38022008408980ab0232028418681b919091db61aa876c8ef731440928bee8edb45ac3b78781059e0c847ae80fb0e9f1a8c171474380ce1d0c090812b17511d0e3e18b648d47045479f435586aa199601280111e310d5603e807b06aa370a11fc2fd05fe14bc5224237834636aa09cc5db1ac502b603e807b22d60c8409c8a2d015a0c742e68dc30fce1dbc3f185db03c102b605680ab066505565908154827304e4057807d00f6141c18e85cd0aee3e92118c77b046228ac12e8a2e8463097c1308a82845b15dc2d14139815a0284008802302721d0c3eb806f045a1f8c113854f046245ac3f58011004628b411b857b042508de516876f07460084008823f172e0d0c7a887410226040435142318e861f5c11687e30a9e1fac0568023044e08dc15f823b145a1994648852f18fd08b63a1807900fa01ec18e876d145a08cc118822d04ea1d3c3328c811912097c597476d8b9a3ff23a1c011014201bc2518dc10b960f2c23546a5822a2d62351c07900f62c7454381550a5e192c2b386e10ca5169e12e8af687af2bc428b8afc827304e43a180ad01561a8c1eb852f0fc645ac6e1833287af02b405785a7015a008c113807f152a01f41eb8a9b0a561f6a351c5cd16810f5e546856b153504e603e807b02720d562e6831c827301f403d813914b2150a09cc139015e02b42d141399eaa2a1409c916b0e8602ac00880231bee15ec516900f0cca084c23f8a8882731db479e85270e8601fc03c807b1492289452f8a5b0956103c0c0835515020f5c35186a51bea378c1c9813908ee0e9c51b8a5d08d2295a540ca5f00fe) (ReplayFast.packedGroup 6 0x24144817d1c4e2bd4070864b1bbe185c01b8aff0822070a01bc00714462ac40038a2300d200dc1428afd1e2a0d5c1df839a82fb0a2400c80071446002405d840702fa070c36d8afe83870ebc2fd417d800e03820bac019001201ca021c27f0c4d001e5498a81160e05f4584801900be03640048175082e02f45788043160e16ac13b8623000e2bbc29681c70436363c327825d0cc62bd4333829715f505f6583801900be03640048175082e02f4311800715de0a6414f8af515f60cdc540865515e105de17d8a5882eb03645838019000e2bbc02f800915fe05d40bb8b09083602f414e8299053e2bcc57a8afb0c96193c3318fbf152905de57f8b070b562a046b381c282eb0364583801900be0024297852b15e62c2414e8dfa82770d8423840e19446036e14280c715de188c57b800915f20d1c4c68f1481af060c5248aea817f046478a407381be05d202cc029078e2bfc0398aed00b2101c207840902fa2c1202cc05915e614f458283c715fe0a14575800908f62c0c06b8623017e2bdc05d84ef0a3a0a4c14684d916122bd4299821f0d4204ea06bc3c715fe0a14575847b160614f4582801b0042035c0bb8aef1cfe02ec72040d780b22bcc06b8afb078e2bfc0c2805915e601cc57680db150a0c4c57a40d7878e2bfc1428aeb00b22bcc17d80e11612035c0c280db00b2027c57940e180b22bcc1e38aff01b614cc04f853d160a01cc576802900ee2c0420f80e082fb2c04070c4b907d1016629e8b0501c20a5457a829d161201d406d828f15ee188c1428aeb00b20a6c57d81830c5618c409d80bb0012138209dc07315da0f1c57f84a9097208745804137883e3362070c53d160a0a14575801b0042002420c853e817f006c0108009017e38ba06bc07315da00a403b8b01084205341f44073878e2bfc1428aeb21be04dc57d802101ae006c29d828b050a04d479a83c715fe01cc2048b01087a1522039c02101ae2bdc1c9801b0012188c2a080bd050a2bac0be807300b2036c07086250c6604ec2548890826f035c57b828b15e60a1457582fb026d035e1968b09050a2bac00d802100120a4c06b8541865a2c241428aeb078e150457f453b865a2c241428aeb078e2bfc29d8541884e437a29ec3c715fe0a1423f8aea8a7700241968b0915ee0e4c010801b1f4e02f209bc3930c4604dc1428aeb0036008400485408727188c1968b0905162bcc1428aeb02fa0f1c57f80db01c200a405d829f05322bec57a82fb072614f409d840909520fa4580432d85162bcc1428aeb02fa0f1c57f80db0a66104419685a115ee188c2b282fb0a762bea2d0c32d01760f1c57f828b15e60a14575817d01c20024146829115ea2bec17d847f08f61bbc5828b030c9a18cc604813a865b0cb41428aeb022a15961e38aff08220a14575817d01b601cc1458af30a66027a196c3c715fe0a14575801b0042002405f80bd0832437a145c02705160cb43118af70ac70a3c113432d85160cb41428aeb02fa01cc1e38aff01b6158c5848af904662c1c511852b0c01158e145802711110cb61e38aff004e10444448b0885170a2c5834137878e2bfc1428aeb00e605f407080db08f62c0c23f8b0500b218a434186250c6639ec196813715de0cd40a88e428a7b0f1c57f828515d601cc0be80e101b611ec581847f160a016431486830c4a18cc7308e5502a239ec19a8e4315dd0a2e09a83c7050a2bac00d8021001214f414e828b0a83101c29fc1f301790a2e14283c7026a14f414e828b0a4e0a14575817d00e60f1c57f80db15f208cc3008a228a7b3cd487085430b9e03e229dc291052e2bdc57a86231509010e0218af28a732bec7888af48a3b0a14575801b0042002472d80df15f6388c17d8af2878f105c0148399005f0a14575802f14460f0c78a40018002027a017c007078e00bc57743d78ac62bca1c9c6350c9e072c10cc2fb04310a2e00d8021001202fc6fd4285801237b2140c53b0a8217520f9c0dd01b2064657781251445036e06d8191161209fc2b241918836008413b801b01b600a4009802722be064411385390a79064606d8277004e0024079846115d6089c29f8aff08fe138458240db95e6006c1448b090012106c14040d781ae02f451180db0ca505d61498dfa8193005c037402f824e2c0a004c00915ee03245468a2280132c1c0648a23000e2bbc0c88af302ea09ec065802f07460f3c1e28b0315fe14bc004840f160a066423d8aea805f02940c88af304f62c1c0648a23016e359c0378f2507ae005400b802f15e2071c142821b0c9a19240f9825b04ba096457a42858a4e14bc6b48afe81932c1c14580c715de062c575818f160a11fc57f80c915ee02e405282850a3a2c241e184f50b6e113a145c39303222bcc0ba828b15fe14bc1d78009050e169c57d428b83222bcc1c981750b422c0403b8691050a2c241458afb0d322bac8ad802902351a6614382fb013e149c7934691878614721c9c393160a103c57f840b1602168654f851c872706640c78392832305d40c88aef000e062c0c4818f031a288c78a8aed160a2bec142807316122be4117822b160e2bdc57880c904fa16820c8c69902ea0494142851d018e2bac5848af9032e06440cc822b045e2bec5768b05160e2bc457b827d00e6168601a869115fe0ebc20785a08d2314fc32fc3c316d9))) (q (q (ReplayFast.packedGroup 6 0x23a017c0df005d198e01887268caf108480e4655879e182a329c2db20cd019e0338a3e8c9f176c4c0464d824633b209dc3570275192e51782448c93175c2ed88de8c6f044c02787ca878b0f143054037882a00da31ac0c51b9918ce0868107159518c61ab8de08c5706840d388208c5313247eb46278b02038a312c6810b963702311c67b05f9181e264851a89b3136447284c90c0d187e2c58c248c37131c7eb46178cb609aa30ac419014a137a303c4d911ca124427286c70d921ad44558d9f0b7a36a2300c18f0cad146e0d1802489b3180426c8eaf1b3223ea26cc8c71d5e23ec26c851b11f217742ce88f31cb2162c2ab838d1a41180675788fb09b2130c28d88f91dde12944798eed1176416c5ed858b11da16842bf82a510a917f6250846c8bf712842e340f381ce03cc23645c78d0a376c23645a79df63b2a2bac4270b4513662ba85a7091613622d3c4a10ae9168650e85f48aeb15d445d8eed1d5e23ea2bac51b11f215d42d085a711f617a42ee88ab11e6162c78945a791f2175c2ad88ed0afe242442a45a18b42358447d45a19ca223cc28d88f90b16416c2074575833a13da2b2c7cb107a3ad229fc4972075146e2bb851b11da23ec21c88d1087e231c2508e510a7d157e2508eec8a7f23cc2ec85530a7d15662ec81868a8341b4344453f89f6360c5b3453d8942443a29dc49d1d2114e62ee8d988a3715dc476843f118e357c28d451d83f2087228dc55f211514461b58f9089b33a4447d41f18bb236b207fc3c71a720c5a02dc05b140e1644504405b8b12162c50240398ef62aba002c1c700b6098c01c80710c9a001430f86490bfa02140f882d301fe36c225cc5010b2214da259c0831aa209aa21ec5891e8a3e62207c7d30b59036e2c580da85130a243e38b0c881b0b3c3a7440b822a0c02203c11502650fa686a901a87af310c5e98125151d0f1e14d82268787064c19943bf87ba3ad21cdc4a10bd90e4e080916086bf36dc17e432d90ea219a156c5db0dfa17bc36a867519aa146a10fc05d043d0a66161834e852f05bc0cd8427052b051c270428f830a14446d1801502250a2e27d85c6851302043e38bc304c62f7a142ce6b073109fe074816e84f7033c04c427782de011c0b6425181d2053a126c047012904ce0808133234a3d7a004c0091f3a09342af855913f909367ce824d1405050626a8140849b144c7ce8e34843f1d0c2088606843b3ae429241f3a16636cc5ce41cb8a4a174417a41c3870a11c20c8c10b05e9061e0cf8dac830b00a400b811280ff01fc20f8f2880b301645a18b3504ba2cf20c1c84b020223f20c0c4c9139d05f626489d282ef2e440bb8b5d025e294a0bbc129024628f20baca11209904de2bd8581089503861ea8f030965036e2a784fb0f0d035e5288a2a817f0b3c7b9409f86fa11ca04ec31d062e04d42ba407796b611b203ac19b09bd01a606980928087032c021405980b2330c1308c8e80b3098c12f8c8680af064c75b402f852616dc16540099b723c8c79089b8800f0b5417a4001850a2bac0f980db013a2bfc032800100d22bcc13d80071446188c02b8009082e00bc5838019017a0a6457a807500b2189c542861b0a4e39f426d8afc80b300bc04e8aff00ca105c0048b07003202f414f80d715f500be017809d15fe027c05f8b011612027457f84170012019402c80e11e222bd42b5806915e6072c000827b0c96193434b825080b302fc5808077013a2bfc20b80db00ca00040348af304f6188c0048137150a016429c4137813a2bfc017809f8a4e2db202cc0db000201a4579827b0c4601640048177013d038657d84170012061c0bc8b0514b62bba017c09d005e2bfa05fc09d15fe0d7c0348009000e288c02c80e1203e02fa070c09d150d036e0038a23050a3c541428aeb080e027457f8065000e288c004840d1612036c582840b16020f0c6f38ee7024a166c7238aee81b70a14575809d15fe001c5388190813b016400480e1013a046406d40e1800e288c000862300d22bcc13d818503862c1a06dc00100d22bcc13d80071446188c57580db0a4e2c1c0e186f1081e2c04582819109e611ec09b8b0302e2391206dcaeb000201a4579827b0c46036c584853308221aa408a809e81b72bac000806915e609ec0038a2300122c1c20d852f075e1aa4378863716022c140c884f301b62bd43258ddf0c2e39f478a8afd07920fdc22440db97ae1a5400f8795086a45d2034c0db052a2bd414e8b090002188c0038a23160e16ac52b8af1049a01a42b586631602186c41e8e7d15f9036e03180091bce2c0407080db15fd03860318009082e038206dc0630012036c582841901c32a0c05e40db80c62c1c00080071446002400c80bd08362c24295827f03021bc2034c279055900060008af6806f0fdc2254001960e0f5c0008019001214b42978b0915fe0a4c6f940018002001c511806100b2002478a8a9d15f22bbc1a3898c800305d45848019000e288c004803700d22bcc2a3828902fa389c05e8af501c20a4403a864b15f6193c06d828515d63c540c182fb081a000206dc00714460ed41db8afd160618542068f2d160901a600c800714460024711821d15fe08a457880db00d10876147801900121b6a01bc03707ad01a60038a23006a01640048e811602107c54d8b04806f05d458480071446) (ReplayFast.packedGroup 6 0xafc3ee806500be021401d879507a20be405980b50b4a0734058806300c20c243b183330ef21834191873d1a0a32b46008cf91582163c09280670182317c0b48b4885f30dac0e6808500761e5405980b100ca01841bf87c900aa1f84184876306661de41678323022a1c9c308405580c6017c6a9855b03ca3f1402a42bf855e021415f82af00760be421f90770f2a125c1afc06300ca151c2c2803b039a20043b942f9855e00ec05880a300ca018c030800303820be483b86850f2a126c2a38bbb18d2161423f8d1885f3000c15780b500ca018c00f843505f2151c1f185b70162028c0e08003055e00ec0e681a70922019402f8c4514f231a46388c4d081218b217cc1cd0fc2126c86842bf807639443ca843f0612040a157c0b301620afc17c833300760734032806300c20abc21f8773064604545ea8bff0a5e301217cc7370a4e073405a80b3016216941af87d10eee0ccc191872908f20be21afc457057e02cc29380b50b4a021423d830906bd11ee03180610f1614fc23d8bdd0a66308a29fc06500c6018402f8ad9025237121afc0b301620ccc29380b50b4a0734032854f0ece1df4167832306be14b42f244578166149c05a85a500ca018c030805f08f2115c6e2813114c214bc5274479824e049423c42bf8e6e3abc01d81cd0166028c030805f0f361f5415f8541034e000c21f82cb1fd6293215fc05f00ca021401d879b07a20dac27d852700c60afc120820106190afe15082bf0fd214fc3ba85b28a831f5427d805f039a018c36582410542150419f46cb8faa1d3402f8065010a00ec3cd83d106d6073405880a3003a07943da82ef0a3e1b5c36c86cb0d1e18243f4843f00060704276806100be1f5c525812314751cde032805f0e6e0dfc1e8445780ca018c0308bd908ae3042157c2af0bd11cde01d81cd016602c43b9833306461cdc2bb87988e6f149c05a80b300ca018c2d487970b4a1c466838cb10bcb14bc67f45558aaa018c02f82410bca41ca23bc5550a4e02d405985a50b1611da2f2c2a10e2116be087847288f3018c02f8ff3152d11de03280610b5e179423b8479182d1c462c389388c3b2154601454b8fba354c3e4453f8ab6153c3f043e187661f4217dc5cf0b9601940318548842f13c47e4408585f6085c1f081cd0162028c030805f07ae035c0bb81b902d2058c0a8853f00c2017c0bb80fb14a21d4424b8bf7168a30c4706854b0c3a021217dc21707c20bec1ebc49f02050bee3c4877f0146018402f80d700ca04545f98bf708ee063c5fc421787c202c4051806100be085c0e081b9093e043c0bb421787c21e240e6806100be035c7f2849f021e000c0d38bb3042e018400181a71766017c06b848b1f72018c1eb82fb1a7a1c44365873708fe36fa1f0c789039a018c030805f007641dc3e0836b07c227f44f99023033e0f5c5d987db0ee60bee17d8e0893fb409c1f0878920ee3f9407d803b00c2017c06b848b0e260b3c3b943e18f820dac3c490770076073405880a3033a06e43b989f3204e125c1f049f3821e11c42e982f2930307946aa87928f8300ec3b9878920ee0734030805f130227cc24584690f820f8471b902687c334f4384866d00c6017c16782e107c238324fbc2cf0e0127ce01d8773022a1e245489076930300ec3b980b30162018c653806117e20bec1998cd292f3129408147978b121e5a3c7c4a102051e263c48d7107491e2605980b106660734032806300761dcc19187890bd617745bc87948f1701940318cb88f13018c0308c288f0b129c06b47498b0e16b22f2c06500c225e20e6c1cd0bca1d243c2878f1a7a1c1c6a287890bca1d243c2878f13021e2c3a485a9137702d4059898d8b4641824c0c5a9016a02cc03085270b1615542d2898108fe308a4c0c0651a4125e668e847f183d1e3642a8c008f1341244bc85f28f0b16a43c280b5016601940318eef094a1e2c2d2858b1a3a32ec2978d2c8bcb17943c6878e8bcb1d24245878500ca017c2f2855b0f11179603280610bca1c1c6a2898108ee11e460a49818e9216bc82489798b0a41843c5478d8e92122c2d48785016a02cc032805f1dde1e2c2d2878d0a9e1e261e8837f0f111e362c5806500c2348423d8c228a3313ec2a785188e931e340e6843f0f09073600184c91fc607320d8c1b10e9123ee027918891f311646a048f3934e15744fd48ed80b6341a472c1150e4523462e584a31d55231e6778ce108fe2fea45dc4c9099a2352455c4cd107116ee2c485ba9123127c23948899a7e11c242ac85508fe11e467c485599f611ec681483f88c2117c01640f98b9e03e23d3c12918f11c9639281728ecb27cc4fb407d80fa1d92060c0c10f4d208605280b9089d200669e8d4717391f4e83e8eb48f871f0c00047c7913222742a788968f0f037c227477b892e12444d3474f860a3bf23a1c5d308b611747058eb08e531ca4816472788ee11e45ff45458b9a17442a246fb830a3a12378c0a9017206e2377c2850a991a5e34b882486bf0d7c19d435581020d52364c02102251aa60fa820300591a8658f81b909ed1a660ce8eba81f303e45654697834e210a34acb8100662efa348c8e11002068c45b462b8c5625e40cf883e8d0b00ec7e0448188aa13342404683939a0dbc4dd4667a2d6369210cc2870431063e0c78e648927144c249408f8a26)) (q (ReplayFast.packedGroup 6 0x412a3f0c1b501c5087600c8469020e08723eec0a905951f6e2838fb506ae45723e8c37f093e1f42284c2090a111f4600c850b0fa211aa3eac49f1ece142c3e8c45b08ba1f223e6c2bd0ca11f2610581f90059142e29285cf08d5142600c81cb8a4a072c284850b0eed1f0605380bb08991ec60cf87568f530e1c2c7479f858e09023cdc377091d1e6684885f48f2f13344e64795851e2d8a3c9c4590ba91dde08887768f1f137c0ca84c089ff13fc236478b9ace09023c4c05122e51e161e98eb48eeb11643ba4285882e0a123bfc19b01791df6842899c8ef30f548574777821200b23bad1051afd1dce2d583388ed7449c43e4299836e0a6202ac0550e951d9e6d6819d0ea51d8e127862c8e8b043c12787448ea7277427b4091812205ba3a8c1150bc51d3608a84cd0c211d16316846c8e870af470045a7836a3b942d38cb68e7f3004560812518bd1bee37d91748e7b1efc00147398af6038a39bc91d092e3a4448e440783421244203472586d6036a38acf6312391c4e081846c8e13029c73a429d814e0a748444707872229b461e812917591b5e4d686d71d211bbe8878f4e8db313146da46d7892e26b2365c10f1c6d1aa675789b88d4b443c75a46938b9e174c377468d98ba2aec0928bfa8d0b064c8b8466385861552001c003111101f6001807c8c67000c41f40f9800603e2316c0030e85186600186a88bcb000c31945a78006169a163c003058d0876001821c80ff000c03f45b380062b2a2cbc0031bcd16560018a4480e7000c039458f80063ae22aac0031c59152e00187148a83000c891453f80063f42298c0031d3114760018ca289d3000c59d449b80061652247c0030fc911ee0018bc688ef000c437426580060992228c0031e390f86001906a87af000c70543a58006457a1b9c00322d90d7e0018acc86a3000c83742fb80063c4215dc0031d650abe0018e7e852f000c71d4237800638c210bc003057502f600180bc820b000c6a6402d800600b2081c0031a7d02fe0cf8160816b15ec04740b3833e0cfa058c3d50ed9028e2c0849281370a9411b409383da0ab2032c305057a08047bd82471be20d3a031c09b1f0a011c238406188a2221a02fc5d3110d015610b8ed88077000c80840318c121a348bf401f8006147200ec0030f423b0c12a883e803706240b181b8801f000c085810480070154001830b000617b400184a10749000e0078055003602d40588003003a27cc1eb81030f96138465b401d8006003c02a806500be0c141eb83d08007003c02a8003057a0b141bf837d0b05003e02a801b014600740da801f001e00c408789f30e4a0bda018d157003f125c83b400f80aa0c14813803b0ee60b3c83b8003057a165c00d801d036a003c85f87130f2603ec2be8eff02e5007600180b500aa0b143c3401b8062000c007801b003e044c081801d0ea2125c7b4401d8076125c00e8061093e1ce2030c497017e0f5c8134031801e006c00f81130146000c02a82bd012601843a6873f0ed6040400080830f523f2c2be877f14ca1a9200fc00f00aa0c140518003057a024c032806100be00ec757874d0e7e1dfc83b811517e6294c58880310cc6020c30c87a90d260df45f8835106e5007602a806100be05dc1a38a4280070d7c00e877f0206019402f800300c609040f2801f07a20dfc3ea835f016a02cc21f87e9131a0aba00fc35f07ae000a00ec00306be0f5c0818433087e019402f83d106d6018c12081e50036003c00e837f0f6a09cc00f829702263b6423682fb0a9614c46aa8aab0f3e1ec41ea87cc852f01540328063036a32dc70082970a8e152c23b83e088f319b47b14457833a13a2157c7e11fea1daa001c00320ee0d7c24b803b204e1dcc69e87070cee00ec02a82cf022a1c0415783b386420d321afc05500c6017c18282448007015400183050205000e00184a7020608f60e682f2800741dc001806300be00ec11e848f03ca0d7c3a98a290ee50d7e05880a300c2017c08781bb0f090be608782f88583043c0e68eb0803f02d400f858107c50afe0e682f4855f01540ce81b502661ce20e6c5d308d90706087847082d30a240928230818329bc5d8812918990216118874502520a22033cd990942290202ac055223e03040338055010a073405880a300ca018c03082af02d2127c00181c1034e3ef43bf4169818201540b48084855f05a43f040c180aa122c042803b039a030418487730f360abc83a9022855f021401d80c106121e6c033879500aa0afc1af82af0b9e174c2bb898105810d7e02a803b00ce1e54060808500760c243cd848b1a7a1e6438486d106be1e4c104855486bf043c80d83b303ca0dac17cceb10ba611c215fc08500760c243cd848b1a7a1c2436885cd057e1e6475881e50412406c3c942bf8b960abe087900108e1030602a90270f1e00ec878879a80cf01540428067018241dc184878e845b0b3c1918b9d0e561cb4789866d0cf6233a060c055010a03040b4c30912f1030603380c100c601942a380b5016608b43ea40c1a0da1cac060800300c601942a3858521b50306836806700aa129403180650a8e161439581cd173a1dfa033c05509160d7c03180650a8e161402a848b1a7a1c1c6a290db093e000a02ac2bf13760afc157803b00ca017c3ca87dd07a20dac03387e100aa0dfc3e44067855e) (ReplayFast.packedGroup 6 0x6479e81b90d190bce6c4820703ee064c17b83c305e628b408183be8787174c176846c86c71ddc081837706c50bde0c983cf1b1207dc16a81df05ee08042dc824501fe08941e143bf8eee0ddc23542f785aa0bcc08481df1b12082410081f7145a1ddc2c183c3016e02ec26f83bf08f5064e3148192857304544a741939b1207dc16a8eeb03be0ae46c48207145a07dc08181931c6e1ddc64982d503be11dc06b86f10d4d064e16a8d8903ee3bac0ef819305730f0c15c82450fca03fa0c9c73505ee13bc0ef90931c6e042416a8695063a064c199847b0176401475a473585aa0c5c17b84ef0d2b38dc0848a2d1b1207dc3bb82d51dd6077c34a847b1d6a0f7c1fc876908951a5605b83c285ef28b417b82d51dd50bde0ef81bd0e6a0b5471b83c308ee029c17b80d703be0b541e18d89014e0bdc15c81f70d2a03fc122473583be0b546c48e37078607dc10481090eee02dc05d847b0e6a0f742c1473589be3ad234ac7d50bba129a314c0d905ed16be2ec8de48b4f02dc05282ca88f7053c74a44779e12384418c43678a9e2262182cda90e563ba46de84c913f106062c48a0082fb06040be41df83be11ec0fb8a2d005221545228f6683bf0c140ef802905e628b42e9898108e1077e08781de850f3abc66641df860a077c39a90d68453467425e41df805211dc516847b03ee0c140148a45021229241bb846b04520424516847b03ee0c145248029148a0bb410084a30bbe077c3c98367098212ec0a58e4c83bf177c17681de84530424516847b03ee0c1452480290412080411482870b05165631489fa845311ec0fb82010451060626481810a9e1e5a1b1c3d1072a0d8c3ec447b860a3622183c59d1a5a3cdc02d42d989ee037c2dc841908950b062558adc85231a540958b16849f2a2c556825d154100ee6328d0f159d00a6014896508f60a44014803b060a093c0878a64852316bc014403b8052169c22382d9052211ec183803a85230b640148577021e0b04148846c88f700a400784a685b300a418289f280530c140144033806629820efc22903be3cc444482508523116c0288579071108a616a9121119e094206ac5d308b61ddc17a402980520bdc16180d5069d07fe2ef8594807717ac2f685cd08d20bca014cd89007600a41628245207a06bc613829b05aa1142032c4cd137900a61148051145a07fc0328a2d0452014414880290b050a4623482f3145a11ec5408bae845308a42358a2d148908a616c803b094213d4277834f045208241488b6d0012231a148c03b069e037c1a58291145a2a4c215849a85e30de4223403b807615e481e8d8d0e3900ee178803a8ef712543bd41ff83fe0dec53642f185e2129a4d8c9b1136929b623d8a6c952b172c1b44a938896223436dc6db0836151a548c02b07312a3e05380b703752a3620c84f68ad734bc663856b1a492a1e26689da950b13344f342f79e4a01bc08882f6950716242074a8188d229961bc8a648077111c8b28029948a11ac2368379021200a401d4a79838e00146594a7187fe111a537c47f19c51f5651682d51c6e1f542e8850d0a1e29b63bb82f28f5b04544a245c9922e153c48a417d899a05f2178c30705e217b21edcd8d20b10bc603283070bd6173417882f308d21eb408485c90b963dd42c18a2d1b260f6c0a7803b07ba3ad472c83688fab11942ea435986fe1f5215fc459131a0d6426041fb912221540fd82be94cb00a4179498d88b22f446cd4841834221b23b1c19f0ffd163e08681070b1d062e60e8ded1c9610740c58ba315c604ac63b41c18ec607023a7c19f0e9d208e191870084230824108413d823637b4078813c8fff208c0d3884086c31ffc0cf908112e90b5e1ce836108d500a62e982d6804300840144477849e263200ecf770039084623b824f0421063e06e818e94b7116c7444a598bb640ca329c0230ca50a2e2ec828a8353032c0d44a578bb64362520c88d1bd91ffe40e81a710751d3e0d387fe801f043c769824f060a003c3a78a4085b3392c08d82d905e50dd632c837488ef093c23b4a538446078a528c65921f9293e6888d1f07522b9a316ccfd158a0ea467b400f8c5a3a24007463590aa3d9a038c0710c691c4e0fb820705de1c4a524c77707ae0bda16bc2d70eee070c23d4a45860a174c22e845b007521561c083770eee040c0564637856e0d04873427f836a09fc76e43759bee0c5a17cc2230c6d0a1e286839506ea117c5b74211821e0be4238821110a9086e143821a8b4f0c142d34a41860a194415e8582947f0f2465b4a2b86fe1422079c0f3023528a66f68def03160d2a31bc25503c50e3e0748636806b33e45608d0519322d2468080350a560e3a511c5cb0b9e3e9250ec0190b96180c08149fd97de04a455745418836168a0a4c14b029212fc2e98b328293052c26040298052004c2a0837304a6052405e49bba0fa12fa0c0c4cd03012636182898c89cf0534273499d858a0746123824503a20a6c1a4498d821e27cc179898187020ddc23d400f9302081c0fb800e93030bc417b810b08f5003e007847b05e525e60cf8f8687870b546c489790786364a4bcc2d51b123a8418b49398b36151a467c0b704b22226198901690fb15ac1f8486f8ba612ea42ac1ff020520fe2028edc87b702dc19883da90030c8c81747e987ae001a3f2c0a7044a))))) (q (q (q (ReplayFast.packedGroup 6 0x438c10041cd973a1ccc347872b0dce0c8c504889d0ae23c4c1248339033e0c7412e825f1096059c59b41cb9f9e40b2055c005042202aa0c0c9b713320f544cf40ab945a001410480ab06fe072a055c181000a08240ef8eaf00da0c240e6805b03c60dec7c68695052e02ac1408323123a205c2ab827c850317d420787330aae1a3c14040ab9d5e02ac7e6824c852f09541004281923a25e4416424d929625e442341e39d5e01b418481cd00b60604002857f0a12078c207832304fa205a0f1c899052e211a0e6c0050412001c16a81df229e15fc027814106f63e340e6846720be151c054806f03c50606002821103be3abc0368309131e03542ce8589000a082400388250302257c2be89670afe21c45f5808314562d4a0c0c1df1d5e01b4184898f01aa262c280858905aa155c2078321062e0924140815281ab0014104857f01a9001600281df1d5e01b4184805b03020804124824d1412280c4c88801129d09360ef806d061200140c0820104920b54757805b05d209341598eaf05d6190c4a642eb8bb221d2159c94b10022812126ca0113fe251428091871ba6054a100c201000e0b540ef8a51063a029c159858104ea059c12642e99d5e263c4c589850a9e0ba4397860f0e910ba64d182818dce1bd43a441819d5e016c0c085d9050226443a3894e85030604757805b050109f613e829710cd09f6191827c852f067c01842818bb23abc140854f052e1be41964297931e10ec43842819316281c4a588631131015e003820703ee0b5451681df07ae14c40a190931d2a025c02b41978442294201acf091d2a065c18c40058502080416a8eb10502080416a82eb00da001c51681df1d5e00141848f8d0eee044401a810305da07341ca850d06d2151c1ba83d3046609241e8848b082a16042269093052e0ba4767835685d3176475782e90b290a5e0de8eaf06c21b2c50c829685d7143c17c42e99d5e0c1214bceaf06c225148518984850301b406a82e904560bbc00281df145a364c140852d0a8e0e541eb80f70a8e407c491846e85033a84528421988b201da0c0ceaf03021b2c5018897128a26144818b9c839b14b47b690570aea3ad423d4193832604c40938a54832729cc0948bb481ab077c16a800701aa14b42a040d58282151c06a83c504810506112859f14a1042e0a080bc806b0ddc3bb400580da0c2401a80091d5e167402d82d5000a001c5d382390402364c1758ae8800b077c01a806d06120b540028eaf00b616740a88009039a0bbc0858e4908ee328463e8c23024a2ba401f823b00de2d4c66890930e1a064a0e3c5df06b500160368309006a00240ef8eaf0b3a016c16a8a2105022ba401f823b047208cc5a98cd1000e328465e84770082071c0028c2300de086484981928503077c01a806d06120b54757856d00b6167400482811a260a5c1838469000e2e9c1008d9305d73c240908c22852f0eb426d8d2085033abc02d859d07522db469041ff8f7e07fa13ec19f0e5105e620b8a30806b01b401a8239000e182c01a4109924e0c8c4b3403582120804003810f0069042614081c10069035606f8e6d22f20b2a01ac2f70402001c0848469022201b417582f704023e34652883d03be0c24757856d145a11dc2d9892305f2198406a82f5111a0c6418b847b04a61a942a084c3037e0a5c01a86cb04fa12540bc40358ac6125401a45638c6a301217bc10905030ffc2c1410983be01b41848eaf039a0bdc235847109ea13bc17582810b4e392c084856d0b02169417a8eb5062e18a432b856304fa1b2e84e89848ac7158c6068a61075230522d3c06d02120bac0ef8d7d1d6a169623d858111190bde2e585cf08b6395c511841b0a850a06084806d05d60bbc0e681df145a1694232858307f21b2c23d8f6d0b4e0904111828105ee1dda1abd05d131d095e05d83c321cd078e1ab81df145a1a5414085b30732078c12b87dd048115b64dc882d12be24744db85890ad910461118240866f0a24090823084fb15744c88323129d05e65a78c77199e346c64f8d2d02f20cdc13e84110e091a4e2e785cb0d26105c2a641818302280a2b1ceaf05723abc31a85f10ac630940928a0c8d9713bc1fc84ba8c6b0ae46cb8589131e21244a6862d833e009206ac0d519261dda17ad0930786112a0e6c06d0612073425380090ef60c1a0e6c06d061218b411c860b05ea129c0e642918c16001a019c2910066291a316c06d061218b40368309094e18d42234695945a1ddc3f4463585aa28b403681df0e2616040038f8d022216cc2d2846706f20fec3bb822303c6095c12085a7059611ec30a84ba8b4b01b45168713000e0b547c681df0b4a088c23587cb0b9611ec05c8f6d0d2518b625387448c5318b43148abd075e33d2314c3b5074e2afa311cded19090bb608882ec8b4b04442a5406d8d9601b22b1cc6718de0ea453f452d8176191c85d43c3817641fa1dfc6dd20590d8e296852b19550bde2868a950a850bce05380a90b4909162fa86230e5908f659984de80fb37ac03e8316805f00bc12241b981be0b2a0c9c00911d902be1238563048502ae757805b13162e744a54039815613d401c40ab93fa335a050c1a1033e25f2036c1931b1207dc10382f305da3d5405780ab093e08f40ef80a100da06e476f42ed820618d2050cd7105da127c1b180a10156) (q (ReplayFast.packedGroup 6 0x59418d427b86160efc34a8005045e045c155834d04f615f421a83970d4503de19b849701ed1a5600285619196158434b4537802a2f2a1dfc00506160aac08b822f04560d3469c8857115e047408a8bcd17c609745f642ab8616001447b82150af615fc47e86a309b213ec1cb85870a6e093e36986f70b59045e1858005042a0c8408b88570afe0efc3514117878e009c08b83431a720cd4117823304561aa40a0824f0d2a0aaa354c25b078e009c08b801506420c2c00288af11ee34e4117822b042a1a9414483030c261ccc35485770d46154c46584351dc11aa647b902d11f91a96002830b022a22ba34ac695024a093a1dfc8f70af613641cb83bf11f91a8e18580051d5e23c2155cbe305562fb234bceaf000a23f447b88cb0aee154c478469594fa30fc62782ab188d1a4e75785668cc33abc4a746598952135a32bc10d0205190e0cd82fa8c6b1aa4314c6350c8626946ff872b0c5241b44d546438c8620ac32b895d0052232448d82cf0c6a1a8c7b14657894218d431489ab0bb21d9a329c4a10ecd193608a87010c2219ec261868b20d213da321c6291356028c31489ab0c6a176425086ef0ef918d631489ab12360c8c4ae8029119218d43b5463d88aa1334734463592360c8c32146298c5218f44d28635123518f61cd863d1236001446481150616257476886130e6626c45ce4643864230644ae463d9236001446485dd0c7a453c2bf87db042a0b3c08a83010cf219b47b1882b1b32038a31ec0051192246c0f290b30cd619dc167900f1046257231ac407105618ae2bf80e28c53001446446218bb2176c461420f914207b442c41fd841e07f4016461d8eae008c0d089768c331ffc0d0876312f5185e55c84ab14cd1856002830c8c03049c0948a7c8ac7158c1d383b514ed0dd61ba90488b4b07b42d245b983da398a2d3c5db2049169600288ae8b2b127c04f458f94861f5c2c7864d025a292a2c7c7d716c228ea0c9c1930e7d15b6393861c8ac731841d78a748a973e8c3d145339f521c72296ccc1063111be7ff846e873f3ea482c43918262049c1c88a4d04c62892064c39f073a02a4064451d82760e7228cc61904e9052650081491f11143e2c88fb08a1b164426c450b9b7e212a284c261197d139626484e51de64122100c7a9040112e631e8160895f13f42c48790892f00043e18263171104ee0c2813a877f0efc25c447b82021fca1b3c367113911de0c28a5a888722540d087f2831318040c443d7821a23ec23843c5821a0e04238439791fa153c47b439583da223a1bac6cf0a310da622c8228860b07b42ec830486b706547264357a07e1362196c5d309fd014e046820300d60e04086805286131e6c2a5430796661382182c71f1f3616ba17cc51d063903be70880ef02d9042e22c810a85ef33f42998cae85eb23fc176d12710d10bae27d8a5685d3114c23642c7809a0ace70c8112853f301c3da424d899a093214ec4fb22850a5e06c844a852311b427f8a3908d5007e00a801e850323446e0427d883e1bea12bc293053909460028d7e843f0e9c10f421d821a0872011c3350f61007e011801e831306246cd424d88aa12ba085cee50f76042a108c31302dd082614f834c840f3b9408242018b9e163c23841ff836a3e4a0fbc6170ce107c627a8c5c83c70dfc24f850a83bf065405e41cd8922451a0e3c0a5232907064ed8a0102ae27120cbc09f22ca040a0adc497191905264e289db07aa2802055d1210156350207cc5d101f1050661f8bcd024a2a2a088c5d91b8d043e1bf850a821317646e840f78f862e0a03ec1a700f902860cf815a80fb067c3f8406d834e07c202bc8db12d1001e0508696800b001c2bd8004800f01f400382d5000a01b41848579021e07040e3805680fb00142bb800500fa001c16a806d0612077c21f8eaf01ee17642f786fd1b521a3c372872b021209344d1894d0c563e1a084c98f1346262a07bceaf14020d844ff8945130a1644789407d800a15dc036800500fa001c16a8a2d061215e407b82ef03ee081c0ff800281ef001400382d5145a077c07b81090b720902084cd39032d03de07f825701561e7a03ec239052100d689080ab04a1001e002857b000a16d400281df05aa05042a380070af201b401a82ef0276015a01ac2d51d61001e002857b006a00142bb82d500da0c240ef80070b361664528824904b200ac2bc83e3087e3abc0e680f71d6a052430a807c81ef3abc0844007806a00142bb843f006a077c16a81410a8e0e540368a2d000e0bbc6c983d701ee01da003c1df00da0c247578035000a0b540a08547039a0e5c1ca8443145a001c7c68777022216cc529865304922ccc21a83e31d6a04266668eaf0bb21bf46de86e506ae04244b0912a839b0d844f78945130a03562648024806b00142da80050af6001416a8a2d03be05042a38621006a15e42bb869301aa073474a81e308f6094401380130e79078e2778eb4839b02e454880aa81ab11ac27f8dce815702dc12c8658806b077c16a8141145a01b418484a70e2601b418484a70c4200142a381df1d5e0b5451680071f1a044401a8eb50f962ccc21182c70f1500d6253877b037a00d423d84d7199a029463a8c1b00de0494570400581aa0014104800705aa01b418481df1d5e02ac4c8894f1412167402d8a07173a140439586e7039a) (ReplayFast.packedGroup 6 0x136421d88e28e8b229426c850f11ce3abc4748745077f403c1df83d911691d164718eaf11d2143c47387450616229445a83bf017d1d16471850f11ce13642c38eaf11d21674679855705022302287c50f0bb215dc470450f81c6143c4718eaf11d2403c45288b50e9e428a287c57711c2176426c85010b221cd445d850e8e7f1154317473b86d60dbc44987ca8e6b1c647d886e309861e142b7426b8d9637220acc76103da0a9413585db1b020b9c0ac89088e4f13d41cf42bf88b213041fd82be871f1f7c250838e8e3b3abc011471398da31941d48a7c8e1b16241814705a2c224f237dca5902c11be646f88391ec624ca2d2c5a510cd1bc608088428dbb3ccc36346cf8bb61c0a14ec55d0b16093c14e46cd86061b2e2c484d886ab0d5474546a986fe039424f804d01d91a9608e8def06991a8e1d783b51a111a6e266899e8d2f1ad42404695800a232a348c8ab1bfa020c0324681946a04a458c465d892a20b2327c3310699139e01384e68c5745844a245f789360c5a2d2c5a5128916ee8238dbc80bf017c18e456d9c964664238413d9c96466409e4561831a2a3c39d864a8a7b001445643c7892213247ec429582de09dc06983c6818b066c14a40c381860314627451f84a60cbc18d450d808e03a40b38112897300ac00b821285571974155444d822a34d476842ad9e121f1415643d189e62dea1e3c403026e3b8217ec78f09ad0ab68cc84bc839712a46b241398af23972076c11301da11aa066c0cd02dd02fe19181ca810316746794061854a43ea011c4b9140a008c2bd8a070e323514030898b230e252a011c0611316226409c82a5140e001447b8081108e0bf405f843900460ab205fc899000a23dc030898b05fa020442389c701063a9c05f42fd81020f42156ca5922a104e600288f70bb601844c58081108e36a434480b281a30924876408181a227fc2ec8061010227d48db898a81a318ac040c3c701a20184040898a81a301844c585db01a227840a38139140e3c6c44c8dad033a09dc00e82298bb6277209cc0d113c201844c5857b0aee22644ff81ed0bb636b42f7819d0cea1d547e440d18bb60b7c06889c7045227fc2f7871f0cea1b3409c8a070af643ac17085c30a3e0dbc21f89b2827303444e3822913fe01844c585db0dfa1ab42f78613027228141ea876d0b560fc4156894b14f20b3c17e42298aee281c502820187aa16ea068c5db00c2262c2bc8a071e36160444c40818646252a030c0610af60202030c00511ee0184423839312950186100808100c2029c05d82b50b02380422640618402020403080a5017204fc0d580d101221132030c081040228143a1853d0ba6018450389f504520f4c286453d80c21f8c1f089c7040238144f080610fc60f54082822880c30804030813f01a22082030ca0500c214f4114c201140e27d47ca89e11c0a051c2e982288a7b08043a1808080c308041e98061140a27841ea89c70b020202286c7e3110e278478383e1138d0806190800511ee176c10044b98bb60f1a237c4550c9d10760808f63034212e21e8c101108d080602d8dc88103001447b85db0102211c4a5871f05923d8a040c081078d07de33d8700810307dc44c894b010227fc6d086bd05be02044ff90eb138e252c16780e3140a023c2458cb70986055c3de89e106d61f2a040c9c712960b3c07181b5140a080435e841d01f60b8c335867712960b3c3808321010204d40a383d0883b05b402a813507a33d344f0420192960b3c3f182c90cf642cc7af81e501f63b7438083211c023bfc009804b040214921e3c00511ed07de2be849313fd034670081b504ee05bc06887430636025c14685f8810338040da816d01f605bc068808104ee0a843a18899012e15f44ff81ed03ee0b9a1d0c58922a90cde1fb8d65006e111c60387bf0d361f7a196ccf114de2ff218fc56d0f190c0e2648fd284f7001426c422188321dfa08bc115022d076e1d18b6c822f0e8c5b68c15023a392c20e8c6d173e04ac56c410f914e153c45640ff800a0c0c110827b045603fc47b82ab11fa043c0f1848b09ca23a207fc3030442006408b84a31a720c7c0ed8309065a03fa18fc4a30466001418f81bd074200540138113066d0e8625182270bd2172c34087c0863f34e42518e3d00ce172c2e684ff0226009c07483c7063d0c0e1108303087e1ce219bc11b0b1d0c0e1818221045e045c119822b000a128c1408dc1087e172c217833719520f441c0846d1a7206f46c88113004e03a411380b706d2137c26c88bb074217643488a1a874309d47d8808510a50cde26d83a1030a11ba181c00504f615dc82388f7022e13642c88005117e372419188ae844309ec0028561022e00141818221092e0cda110c117060615f41108709044d088669c81db8442076c5284303842a00142bb853d116223144508323022a0c0c30987330a1914f629e8553116e229c1918495071a0454242872d0a1b14342fa453d915222e41918495022a0c0c33f86130d6e1ccc6ce85f71bfe236426188e308b212ec21c853c8c5342445ce4497892e23142a788c2892f15742ab88ea866f23bc19b8628877f22d447382a5109d0cde2ae855311e90aae1cb88f084f700142f0830d022f3abc69c830b045e08ac00281170556215c1a686a504f60474144427b845e045c1a68d3904f6))) (q (q (ReplayFast.packedGroup 6 0x220a177c00504db19242f786750df1098e12f82631905084e00288ee83a3045433041659de207440b282bd0426191413a42139dda080c6bb41658bd617340e88e8f007e35c43ad816504de0c720e8cf75057a07420efc41903bd025e05b8331027e193c0b6816f0bf209b418d400f836a3f9c00780b9027e0a52007c00f0bae1d2c4f38cb7091606d4109834d01be025a109c321129e0b3c6ce8fbb0e01025e3a58cb7036a3b9454289e709160d342aa842b012e05bc09a8212812f32dc24581b5012e05b47e4813513ce2a14109c1a5129d025e06989cb196e122c0238097003a253c4f38c971411081642585891091075e2ed90b083ab122c15f418191a6201c0418856824f1d4c093813114c5031e54782ae809b148c177853700220134081846b018e0bbc0c285770d5215f41158e570a8e106c73b844a818f0bbc10285370022013408180c700c60d642bb811301d2061411c81e501f6122c234851d131a0f9c0c08e91004607542ab889d1412279c4e5884b07aa020c3518a3283ab03ec0f282ef018e122c234804d022603a40c2898d040a3a4400883590a3a08e42bb818109de14dc0818063149e167402d869116a5060631a8e91004626dc0c088cb0b0e1404822856e818f0bbc0088537009a040c5f480c7087210cc27a842b045608d4177857d0b0212e482f86150c8e0d32063c2ef009a15f42c0821303aa075c23287d88187031c0618b2c8ef3127c18440bf854a02fa3a6c2cf0e9912d600284b48eef03ec033476b89463bb23b4c76921ae0cc475f80dd0e7206ea3b4d0d706620cbc75f85771dfa114421c84f5087e174c14846c98c16359c238401180221b220edc4a101e6076c60847638bb6420a382c705077d1d8641789670346270a066cdf1019a01ba3abc615037a3174003ceaf000d180601683a51815031e0638ba48a53325430085288eab11ec42b45f19d5e2272076c473008203b225bc4b709fe41ec236459589360c6208ec11d0f8a13da211c4231af114be0538e148a5329840988bbe8423084413a44ed822a0e3424a81db1822392c5cd439988aa09e209dc13b07310f066f884708573153c2a9863484871854121428b800a175a01ac027020e03ac01a4219981e2b440928c6682ef36b42f88db482930404422412d801203ec00282ab02023abc3b0812d02ee0524002904709da05b47848891093e05f66b3858e8293008c2a78005208e05248da89ee82930014011854f208e00242ca80ad08b21bf4372814882ef03ec00282ab02023abc011812d02ee05f42a787ac82fb03ec00282ab020204b475782b902ef00243b08023000a0aac823817d059e047410c8a0309da02b4448849f036a114c30a817707820a2c5f986130a5e0c02276d1b513f50866011800505560b3c2a7821913de124400282ab0dba13b210cc023001204740029047015a224424f81b508a618540bb83c11aae14a45f9417d928a008c2a7894e825b0014155810101f604b408f812b1d5e00240ce875500461d843ab817d1e1205b20bec009043200241e7817c8eaf11b4239919914ba2fdc119875682fb135c0be8a5e8ec3316c42247558eaa22423abca5d17b20f042978c108eab127c0798d6714b916562ca80088ab7156c011475394fe1e9c5e0407d80fa21043f64749976e29d40908b7684a3014412847478bb217bc084867519a91cee75788668e6f001482345bf8b7e1c6239ac589128d1c4e0d083c684f312447e1405f828e017a125c02b21f1072613c81c904951b5e2ed90cc81db03b4239422d8b1208b215fc147057d0aa66d4872b0d121c7c33d832322020cec154873a8c4313345ed42bf857e1f2a2dcd0d50b71158e2b1871283f7127c0fd45f7968217da303c0f102350f4606e83d0803f009c00f45d79d5e23f20cbc19708d902ae2e980aa89f317145c3441d814615f41c742578bb6278a0e9c38f03a615dc31a41d3871e074c2be890e83a70e3c12b87370bb60fac48c85d7122215fc0e980e30b9a366212bc737083a24642c4857d121e16a42ed85d7122224647d884c30e6a3ad427c85012136149448b9051070e095c82b45d78ef23c1c48b8539122510762ed88090e3e0b240f2914a871f10744ab891506460e3c41485d7135a188430389a08c4312843b380050c41175e1c78829083a255c48a83230bae3a446d68daf091606743a989a0871f1b5c20e8957122a0c8c1c780050e72230c3a2c4a1059e193220ec41d1d5e157c4d6441d8e8a21dc01488c3071e15e44c989a10e7220a4041841d12291d162bd838f922a1d1c3aa838f10521d1c261874a871f1d1c2618eaf135a1d144ab802902a21d5c3a4838f1b351d5e3a38755899a266a3a4c4c913411d1e3a2895700521d1c3108d810e8a255c01488c31ec620a23a3ceaf135a1d144ab87471342128465b8419036a0a540a3813f1c411d1e248874512ae00a43108dc68e8b1d144d08915000a188486647459d5e26b448a83230c6a00144618539135240b4394872b0e5a19b433d8f5f023e3b4239dc2cf173a40646fc8d95082605ec80143bf81b610ec47340db89b20efc06d857f11c1036e75788e90e8a233427e85890f22093446088d51ca61cec06d88e284d70c8c2ec826a8e8b16041df450f8d5a467a21dc57b077f143c47384d91d5e23a445283bf0e8a238428788e7109e) (ReplayFast.packedGroup 6 0x3421f88371dde20d42c5857f1066153c2ec8c2484db0014099820d022e003421f8eef04da22cc46c88dd033e1ca419188a284db09b42bf82a70c1a24aa153c117001a04cc140896a84db04cc0809161120208340808117001a3bbc3068ea31b62351437182cd125a268c4974117822e3abc15c89db04da0a9c4de857b06de279c2ae82eda1ea2792153c58104db045c75782b913b60a9c0998973033e09b4080820d111607b417386730cda18fc344860913ce10e487489bc857304cc08b8eaf054e25cc0cf826d020215f44de8ea702c2020c2bf888a84db001408b88df093a09b469e42a7822e20e4002849d1ed21ff208bc2a705da20d415c83a3092a2db41c68117106615dc2c38836822f0a9c1768835071a154c08b880c85db0ae472842a785da083415c82a70746001429c851d0c1a24b424a838d1a36155c2a982f5926215dc49542ed841a0a9c08082b9026614e44b684ed12010ae6250820c854f001424a820d1146045425080f3054e15dc72888d711b2154c60e42a7800a237400288a30317045424a83a30bd2062c2ee855711b1083e39488d8841b00141068577054e083c3fe83bf11ae068c2ec90a31145083e153820f10621b5c406420f8572083c49442b98c1a0a9a040c08101950a9e0998901103600141c988b284db192438d420d841a09b44e9813312d2001415483be841b001415384d9054e0ae413685db214a083215cc13312dd0a9e106826d026600141c988b311ba068c153833b0d0e35148c342a78266001419188b284db083409980051146240449489310bb6068c4978da91dc61c0c2f786890dca18fc33a809b1b5e0cfc42d8321054209b4124857f236624aa136c31706360b3409a835505c1083640680050ffa04cc40d82a9106d04ce757800504da3bb425084d7000a04cc264820d054e228a106c1330992135c1068101101a0a9e08a830b14522fe2106c4c90ed60034776848b041e203408a8f5f0cd61ac4243838d0419083e36e81cc82673bb42458005077e20c449482cf1ec6045433581330cee0674380832123510836807883483e7001445b41eb8cd619b46a286890ee617d20f3ceaf0f8d07861d1869283a7153c2ad41c1950e07020d2c58b12850646106819082f7441c31d902082b30b3c2ff40d5834e0352065cda90bde1cac06540818bb236a4395867909f62a64768847d20310036002817b02b218d42bb838f0bb2003404084d9118a410c0f0417b800a06940ac86351ca215dc1c7848b016a02042ec800d11621fe4821818682b3001400684d9001a228404088b102b20e3c2bf8b23109905660068081208616243cc400d801a074c0bd800d071e15fc040815910d2176c2bb863512b61c7c16490b303ce07ac2c48dc906560ca46d4872b0dfa183c356857d12a21e0c4aa80e3099620642d88f911a2e42a415383530aa905ee0d281658eee45820acc00d071e15dc31a82a903a50036040800d11fe0204006816505d900360068165034a056431a857910e607b44cb817b0b222654728848b016a1a54413417b801a056431a857902ca21cc0f681f3121d05660b2815910f608b442c4159801a07b40ac8061121e107440440d183da2392006c1a501a205ec836872b041e07b42ed871f05921bf437286d50bc242cc04982e112321dc416682d105a63c7c4d1837106da159c361800c841f02040b28859218221a20bdc08102ca176c0bd8859089a21a20bdc1ed0bb6069438f85a7059203ec85a80671225034616f81650bb605ec37e871f0552196c1648859041e3c6c69882e1064203420bdc16501020bd20b2c0810af618d40b282b90af618d42c4817b04ae244c1678b9d0b921cac3368e031e250ae60d2857b0c6a02040bd89550d220ae44ac85dd0bd2122c38646918af618d42c485db184905ee2bd86350b0202040bd890f132e08b44a8417b834a12840bd45c9a30e1ebc768417b8af618d4289817b0b1213f42c082df049a1724488910f08b213040a382908b930b7c1678581010217fc4a985c908b20a422ffc3230c9917262c086ee82f715ec31a808102cb2464154895a810317fc31a81a50616403c04089190b3a26bc34d408180520694040900f061617fc6e186350b9a26bc0b2817b0afa0e3c2e48497057221e46d0869082f717fc31a81a5201e0c2c4d7859d02ca00a42c1851302f61a6e51490408d2b04042d34081810218d42ffc02906c60692040c5a9034a0c2c80789b10101069675786950bfe06944af8635123a0aa62ed887505511a46374872d1c5646ca0d2c0291196069441685db0bde19d438a41a5936e00a446585ff0c6a06944d38f330e563b020d2c029119617fc31a891d059e069419089b70c8b3ba40fb872c834b380448e81b5012e1e7416182bd0cc60adc54681a50bf207fa0d2c48b026a051c4cf869b034917fe2bd891d0aee0e3c43f8005224e232a2f5c41f1c7d161e2ab8d1a89731bc41df42939a4634a42558c3684130a4c10442f785ee1c4225acad718260494635441394f6047c52f417b83a62282065cb9d2032104c19182cf0d1e19d43098339067642cc6ca80cb02f612e21b1c30b0ed10bde1b182f688b7116c72742a9896a0aa210fc4b5043d010e25a80428aab12d46ee44b9896a400a006c4b5001910ae25a85fe81832934060407380e6151a1f3c86b034e)) (q (ReplayFast.packedGroup 6 0x15ec50187430642191206dca030e1a2802068ccdd19b612ac61740858326030404281a918d22ee40948a76815707b42dc406b8c4a01aa04fc09f0eaa04048938816813f036c2d3406b80d610cc313406b88663abc2bc857d00d6005466681170bb2034424580ab013d034638f8da90d6a1b1c39580d101fa36fc6ce881681fb3c044fc40ab80d60df42c0846b0156001429b40a38f660efa035c43506fa3b342be80fd0b0201ac88280050565020639586c721b60734102406b9d2e122c748837d1d9a03f42c08e97093e028c2be84e7000a044c0238429010201ac12082250b46167c1568f55023a06241f0411d8282045c08e813d175a310461c85ab03a105060b48442827b3dac28b82190b562f9c6258125154d047608b814100b23dac221889b078e2252040c5811d2e127c07e857d06fa3d542148005023a185400381bd0eae314c61d85171d5e020208ec2c30cc60adc24d814b0ccd045e5018a0113de1c4c42240a3814603f674b849f0c4d028e2c08e97093e04740a580a3086e06ea051c5df08b20df476680050afa0a3c2ea811d062a1e5403587751d2e127c08b84350b3a03ec24582ad027a008c02d80fd014604545e08b1b179e0984221413da08e179a08ec4591d2e127c8068d9a822f001476680470a1a1e541b4857f1b9503f62d2894f128a0fa445740dba2c21692068c50b13f5028e5518c49024a2f92040d047112e280c4f789850136189c42240619bb6046422e84708087105c09d40258a76003200ac081002a009402180610aee00344b4849912e21c344b74015802a020401280a312da2404030800d16da04742c9401589420052021c081004a03444b880250102240408a8061001a125400a80430a72076c1c6896c81a30204012896b00c200342ae80d106d6036a068c081004a03444b68061001a157401280811202045400a856d0a7225a426b84c91841036e21e896e81a3018414e800c817f162c2d04081802a3bb4250806101a201b63138739088d018600a8281002a01b42528eed004a3bbc0308901023a045421f802512da25c42c5854f0b3a308a036c0150ed6135c012801501a225a448084c909220454251813d1835018601280150ed625aa012c005002a009403088d70aee237403680db0102003445184a1031501b601288a309c601b2040c02500c2235c140801480c3001401288a3000a0094030826b11b901b6191802511761d4424884f880c30184012801506461764002865308750186191806c8063176c04040258062138c012825b01c6034202bc557001900c6012801500ae02fc495892905ea0a04250800d1ca224b4030858b0aae1bcc0188d45033a3aec82440bf80ae009400a80fd017e128408b87771ebd02fe4e689cf0aee02fc4e940fd804a015c05189cd0aee274c15283d913a1028e29c801480c30bd469d892c80af015c00a802503da12840308015094239442f4892d0b9613ec2fe846b01f60dac7b282e680c3045c85a4057804a07b402189d300c224a2021c73901a100960be80150086128c00681a7051a028c2648025125615ec49889bf125d010e0be848b051a09b40518335002a27343d5892900ae0b3c08a870109461c8c30886790cfa184c33d800d03d207bc26784d10cda1a74399868b1ebe2e742c0833b067203f40218683025610ac1c583ba82fb09b415c80d1066a24a402b82cf0e0219e433d813d0cda1a2c7af833b01f606740be84728573028c0d3849109920094442892a854f1264006428d84da0cd444183e70992009442d426d84da028c1468015094a38f42e6842d054e067415c42a781a20a9c15cc30709ed0a9e19a86650576094c18b90311d510a362c0828d0af6003415383231262247c257892e854f00341538931125e157454142a78e8a0052146c9d7125615ec11689d8814715fc051826d90b60b3c42d8323002a128432640a38a2609b416783230ea2028a136c5db236e24a20fbc33903ee1a2a051c8830afe273200fc3c50ef10056757826d002a15ec4f34015800a237c00a801f12e50056146801513b6001446f82a70a2a24cc16789e50b12028c006800511be00544ed85d91b62355c7d880fb08a602b466642a784da034415e89e515060c8470089d509221c32051c2a7002a276c4f3855d014626f41b782ec854f15ec136428d926600146fc88de84db001446f80152252276a107c1ed0e8d08360da8cb7012e38820ebc36f087e003200fc2a9126500562bf857713ce00544f289331dd21cb433d800513ee237a00ac0d10f6e0c8489587e1002a174416d8d870a4a0e1c1bd8530802b0344190912b01c61f8404b8ecb1c02028c18b8637051a005477f8173040e0b64234801e826706ac83240a381a2028c2be89da822f0c8c335866d1a8a1a2480c86990675034675782ef03ae0a9c0688133000a075c459810104da21ac08b800d041a0bbc777896d03da0fa421f897083af001410782b903ae228a15cc20f022e0bbc194800c841f0ae4068819f022e003410682ef1dde00143068323041d0ca6140892a85730344194860d05720bd2194c117001a0834002843f11b90ae6068860d03af0344080826d03ae216a068c26d05de04cc00287fd10361fbc15c88370aee20cc068880c8573045c006820d1dde20d4099881b0b160a9488d880c84db0bbc136820d022e) (ReplayFast.packedGroup 6 0x15fc042415189e6037400d803a810b1014725860b000a138c26d8a8d0896029c06f90930a46090411381d90a6e0544042442b8e3a0edc02b857707060a3400285d70bb60dac00e883d0e2e10a606283bb00a613bc0a384b6876f1c740a48054873711a427a8d67190a39c41cd801909ea11a46b38c85085201541ec83b70872045c08d43b79ace321478483b7022e223408c44298aee0e0c52043b78802002c0b5825a83e3359c0f883b7156e0ebc4918cde876f359c0f883b70756248c55941f19ace2aec0f88ceb075a248c67041f19ace2aec0f8846902562e5220ecbab09562fe21fecce5156a04c40948bf518ad0fa620c8e6e87cf0a7404982ac87cb1324153913087c30a742bb81d700a905d61b7817d01db01ac2bc857d07c10186174820506de3f7c0c0829d02fa05140ba84f5035e144423580ed00c203142668681169905d659584cd1f1e05d4062910887c301542eb83d90bae136408e896287730dbc1dc8181053a1bf435683f107a642141ef43b988721c646a2811d0be90ba61748dad064607ba174c19f0289026e0a283bf03460ee46d490290d8e03ec04d828b07c2131c76d8d5909160ba21f0d07d07bf0314029409b877e05141b7809b02f90ee609a803b028a0efc2489036801b0ee400643a9875200321d6c3ad00190ebe1d7800c87570eac00643a7874e00321dac3b500190ec61d8800c876f0edc00643dd892a00321c6c38d00190f662ae800c879f12a427043c789520f9200ac4bd00290f1625f80148777130400a414b829600521d1c3df00290e661ee8014872f134c00a439389aa00520a6c14d0029051e0a380148723117c00a41ab88c2005201ac4e70069031e27980c6812f06ac04b41ff804a07fa1c7c025107d0d8e002836287170dec22d41df80f6077a1bec0050ed10dc6245839086df0dbc2bd85d686df16a408e857f00aa00743b683d309fa411c37e86e51b521cac1b78f01098621bc1b3436f803a15fc8238da90e560e8400a436d859a0d9a1b4c06b001a157412e436782a63c147744263851a3b0400e425d8afa0152106c20d04c62ce412e8b3e84c7098c2844287800a0a72004c05b0b3a0024690414f8422068c0d8406f9ace036414383cf1fee12840378ecd002611c42e585d31b8615e42248e5d0786038c0a78318850f359c803427b86de0032134c5630019097e7fb8470841b320c598825f191507de0be91610e7507a614e81ed055906a626187d3050d00760d4857f00aa001400e84d883b71d2c00a401d803a07a40188fd483ab159400a41a984f606a400e81e903aa076c1528fd506460b3c0fb41d583aa083400e81e90aee01542ec819f21463f520eac1d5002a15dc02a85d9035202d4245871f0e320b2435c826906aa1362134c1ed05ce09a43a341d58aee01540ea80b486ab13348428fe10cdd01567578054813f3abc04f40819d5e02021a9ceaf097106067578180801f3abc007433b9d5e1d5219cceaf0ec10cae757870486533abc2d243139d5e1972183ceaf06cd0bfe757839685f33abc7b542f59d5e11ea177ceaf11e5060e757818280b73abc02d42ed9d5e1dba16dceaf0e810b6675787ea857f3abc4be42b99d5e2642159ceaf124d0ab67578880853b3abc469428f9d5e259a146ceaf139509b675789c284d73abc41742619d5e210a12dceaf1095084675787f2841b3abc42442059d5e22fa0f7ceaf115d07a6757898e83b73abc50441d19d5e24320e0ceaf112906c6757887083533abc44d41a79d5e27ea0c5ceaf12790626757882482fb3abc42b41459d5e201a011ceaf102d0076757801d002a0514011802513f240e41cc8fd480473abc002802309b1017e35c84b0803b09ec757801d004721240809161129900760a2801d011a0434763401d9d5e05143f3801d00be221c12a8632803b3abc0a281470a3e15ec00e8575098606c4504817d00aa1f9c20f807f0b2a024484d8bdb21c2008a0bec57f028b00140a24167816a0cbc24a810500190516757814510921f844a684d902ce005436786c122c203ec281816c82cf3abc0b389f9028a21243a584ef057d05a675784930afa01520a2ceaf028a25320b3ceaf129a138c0718849000a101c26c41498aa600320a2c39309b105067c080bc827b3abc4a68589129d04de757889d0b12226a08ec6cb0bad042e0a28014818b116400a40659d9a0052029c4bb002900ee6cd8014804b15fc77281b50b020af470080251fce127c029819b151a0c242208e2105f6009c0158ed9131a059c28c4025804a02a405d810b002a0af470081b5151a16041908ee521ca105c490813502de05b413b826f08d20be2012c7cd061606d40128055001a0af470080ef0b0204dc0d88a37011215ec062831304221d2c1068647001e08e41f284690aba00ec1b789c900ca15aa02aca0100aa0054543873708aa35743dc40fd833e040437d4055800a015206dc48d00190156478862b029201544c2909d01b6130c3d283d30f4209240a38005140226ec2b98a0281b700142dd405580aa038c07e89ef0af6124406d4117804e1cf202ac055140215e45018589036a045c0a3816f07fa3d3a08bc94500d6003400a8a87022a115424a848280ab251400288f1059e03f42c182c51c02045419082ff0cf219b435d8f5f01f601540e040fd928a001450088f1059e)))) (q (q (q (ReplayFast.packedGroup 6 0x2e42188119094e06ec2c7405180320084084892303d608940d28445017a011402881d303ee08bc06a41f7848e18540d7864e834b00140848387208e01541c2810d03a63974726857b000a0dac0d280c500a60f4c0f9c6fd03261ab41f781e882130ffc0e9800500420dac4918a1d03e611142bb8055208e1efc60384e9003a15ec08483bb00a6077c112893883e70ffc0e98e5d1c9a00844918a1d03e615dc02a41f3800a0dac28987bf180e13a4029801d0bb215ec08441f185d20812099c1bd0c2a035c2348c84821b04cc2bd804b021a008400c892303d6089407181f302e507ae2a385b70f1104ce01081eb044a088c0f885cd0af6101412c8a510e7204cc228831683e710c415d41f1804207ac11181d30032248c0f885b506ba150a0f8c5770712123c21c84a683d7248c74d802083a70dfc035857b00420e041de8a1d000a411c02a842f087e0dac0d281c7907a04ba0d2c01d021313f408486fd0a1e07a20c9c5d90dfa1d1c356829d02fa08fc0a2412d82fa0bd40fb40d5873607c2042c25b080e1982010c0850e3a00841b5812d01aa0dfc02a81d3034e15ec00283bf038242e40c5413180b6278a096c08501aa0dfc098805481ab02141db802113bd02fe1538302810b00841b580bf010a270407983c901aa3bb4098812c82cb132477687f7037a12440e681a1159231a2096c16512ee00141df857b00ee04b44364165800a00c41df412f85fa014a06ac08501e60f2477680bf004215dc0028165116e03541df40f3810a15dc05f8021000a359c0ac80f3025e059445b83bf09220c8c860838d022a1214396416582ca25d430687391075059608a82cf080e178c1918739103904be4f488eb0dae25fa079c14901e625dc1df81150e4615ec1ca40f3854e132439c861d09d61b1c362866d1a8a40640b28f63103d0216010812f22920cdc41080bf010a136c0798eed0616118c6f68e4d0b3a014c22a84cd04f21d9419640f3804204bc4109149010a136c0d281c7032607ac72680f283d702fc0109149025e0cdc410848b08c639347b78052838f02140109149025e069419180be834b26240a489828327424c1e1844e825f008405f808509b601ac1e48eed038e1f041998e4d1bda0c7c191897b092213247fc40bf810a0084097914912860214097853d0bb6008449d80bf02920f2477691b7121504be0978d6702b30c2c4ce412f804202fc097857702b2241426484911d3a1b146a290ef1281056601080bf025e04c62ec8491219d04be4e0857706d624d40a483c9000a0efc2bd846d10ba04b607d80aa817f02140108937129213242bb893f06c6124448386391d3902160108085017e17642a789370e6a278a05fc0850b52008405f837f127e24d40d2800504ae043a05fc0850b52008402b8447070624fa042c5a90042021402b83d91042111c1c189e9017e11a46b38ded000a23ac16789e909921d447268fdb06460c2c4bf40bf87b2015c00288eb1dda25fc19181eb1ebe03ec23680c5054e186a042c02109b60f2c1e4837f017e0212093c0fb01ff031423640bf8b523bb403581c70f820ccc00c80bf0b5616244c3832301fe4064399868f024e04b4098833c825b332c11b8d02824f2b0c11b8aa481ff130c079c5c7063d02fe2a785a91dda071c3e083331cf202fc3148164817f153c2ec80bf064607ac6828ac7025e3d7a05fceed13c625da042c5a91dda01ac0e387c1066602142ed80bf12ea44ec4bf40cb824e1d4c60f812515c902fe2ed80cb00d616a43e08e79038e3bb419982cf0b160c8c122821505ed02162d48e7903e600144758323010a02fc07f82a1145d021619182f68043136c1b58085079610fc1e4837f004203cc2af812d02b2064c0f9800511d6318c191872d1a8a19ec2df8700832738f42e680671c96157c220842d0bb2153c0b280050646061c0c9880282cb001445c41598abe10fc0ac80051179056621f80671c7a084c2ec85cd1c96157c220842d064600140c98187100904b621f816501e71c7402a800505fe0b3c0ac80f3025a185408a82e317ee2fcc335847505d50566002805505fe0b3c0e9871d025a02ac1838025057a007412d8f630cd6442c33b81e5196a102a010c08506ee0dfc1c083c907960dac21f802100aa074c3304021887e0014220842d00d600642af8e3d00ce392c2e68159021e176c1208943120a069411381130ece3d1c190802110bd090608785db00ce392c2af80190a9e242c4928241022620540c38f910642008443242418abe089e2478227032742140a884f703260e4c17d81470639056603380fb0abe00644a48907115224fc2ed8159020e123c113908503d642b443081470c01089e1908b6904aa160a0acc8a90bb6044c40880e91d92061a042c4db0856019c3058e4b01f62704250855f000a02142bb8439052215ec202857703b20f740ac8227016a24fa113c149071a229c482885f16962b540928a58810b10ac2af800500ce392c30584a109b6021411384db07ba056408a894911520f642ed893f0afe21848c78946844f241c0ecc3dd022a056660883af14b90216215855f000a019c6cc85cd0942015c0a48159010a037400d86a707860c620acc38311de260c0ac8942810b2a340a480571c96182c22582f32126076404283ab0a560ebc57241d99306250c1918192810b) (ReplayFast.packedGroup 6 0x2b403b8fdf01d6359c06c84710b2e03142668fac81d703ec31140e781f6039c27a847281cf035401080fb005e0f7407384f508d902b6056829c81cf031423184cd19d1035607d802100a102b6080826a80a313bc6b7803480933b740da803f1df205b2017c0fb005e06dc0da81af00a20124722842708da0f3c0624049805e01442af8005036e00841ee85850092114c06284cd090627c408a85db03dd012607d83dd0b0a11c426e8049099a11542418121141627c2024c05308420fec853402f805e181c7848def1bda45ac05280b90b2900be056855f01f60084002802f08e2172c2e785d3018a0a140248183099a035411c82330a4a152402a8bdb0e39012623885d30b960a142e7855f1dba009401f84030092034c225841b0066150c29283b6805f157c07d8d67005e00ca072c5890519035625a841301f60ea4095874881832b9c1608a6a815b03ec277803588e613dc6b38b5f0b1d008607d8891093e0394056838f08ba00847f38e13079600d429440218abe03ec07280550182007427e8891071e00141b780510b0a040401040cb8a861c72060c06b01f603942c1405181f601440148a2d00d603940fd858280a3157c0da80fb0306014424583dd08da039482380c5099a3ec4039c589003901462af8073023a0142039c55f036a060c039801c80ef157c00e8f79018a15fc238805506d60f6421e40738202176c2c480fb0d9e3ec435784c3099a0314238805306d60f4c1fd83ef04d501460da855f06de05d40c08fdf09ea2d42016c59b0b3200b40db8343035e45ac05e402d81f610fc2af857700aa00b476e803f02da3c242c78045891602d2016c0fb0b32166c21f804500a2040401640518abe16142bd817d01da157c2bd817d05da15dc02a801d09fa0a747ef8e85049a03141dd8053072611c47848217053e301c12c8289022a07ba016c0450abe00b40a24045887e00a2016c55f0af608442bb8055003a07b42bc826b03ae1ef41678022804301ac056826b049a0312009c021005e17746cc89df124600d400980450042006401685b30bca01dc1ff8116805b00bc01a8013008a00842ee8d990032150c2a481dd201e16d4016404b84620ebc106402d809600b42ea404b86ee0bc2016c02d091e03d43af84a30e4e045c200816a808b008401785dd0032040c4918602806b00d4010802f0792394201ac02f004217746e1802f004217746cc803514e100de1b083d90c3100d601780210bba36644e0883d006a0eec1ad8052806b00d401b8b5507fe1efa01bc021005e17746cc8138806b00bc01085dd1b3204e401780210bba36642f48d67124606f40028469091627046528013003237b407c85d50a920e9416e821506f200d2009c02f070200842ee8d99070a111c4e08e5d009e393441e80530bd2122c491800500960114009900f03d614cc10a8739006b2d5402880350ff61fd464b84d8806b00d401b4051944e0ebc0aa4037901e202c7628812806b0b3c205867f0d6e3672017c02100a203040178381070a0e1c027804b111a0154491800507b2175c01a82150cc2032c1678edd0816096c23c8678806b00640398788805f0014017838300a200842bf840506fe1c24446837b0182006401b80df01b2035401680cb04fe37b42918259006a03dc09640d583f21042065c0c10c2a035201bc051005e0e0c1bf80210afe00dc2258419082e106c50e854721c2014c2cf83170042105c20d85470b3e4384190831d018f04d4490402f907a031c02a80cb07b20ef4010836b005e01541ec8a1d00ee03ec002806b0326035e02a85d903d20ca48b0817d1f220512017c3bd06ee0f24060844100d60f2c0108019091e088c2a3802f036a07fc51f820903bd00be30a802e818f015406583d9004203041bb83c9079600640638111091d031e01080c100aa032c1ec83bd018e287405640c78182015406583d9085a11041de800507920f2c233811301d203ac07383bb003204341fe80d7018e107430b812913d9043600c85950c29032e065805100420304035828d077a01541b58005143a175c03b80fb021a17c417c812f04b608fc1b286aa825f149c0f086df1bbe015400c801f038a42b4330866b059e045433b830104361c02086c021077a28741e580c10032043400f8111804a088c0fa8242821b0144060800500420ef450e80770bae11042168055021a0ae40188660821b001400c811301d203ac2ca40cb87fe18c406580510cc21efc44680c106d6043401281191ace18541cd81d8821b0074330828d000a175c12d80050852467c7338f628197001402a805105f2175c1b580ca82130be4065c661059e1ef400e40c1818201440658447070a0fdc8a4805505de00844918a1d054e04bc262811100a9032e02880cb034e0424262845504f21982084c0c501820e041bb8019074a20f411e805281970ef41c08021143a01448a480c1038e015400e85d91d49030620b80b900a2452402a8d67021211a46ed80c107b2076433040c186ee02e40848ddb08d2013c6b38021082e106c2a380a90a4e0064111848f194a06ec09980cb01ae0cd411780c10b563cac15881e10dc219a2084cd670042105c20d854701720064084810d070237b42c78d8d04460c22086c0510042111c1118385032d04261e484a680a3074c08681090026011402780510152)) (q (ReplayFast.packedGroup 6 0x172c2e7854280c3014c00e8045028e0c642e983bb002a00d41e984c321ee1c72029c045028e014c18d831904de174c0b783bb0bd60052029c045028e0134137830f0a5a05ba026c321003a051c18e85d30b9a17441dd801507a6426c0168deb21560a6c2a6871c808b15ec00e862700a601140d3828d07aa15fc02a84fd0bb201342e282cd1f160c6436083210e623dc2029c627008a15fc02a801d0b12014c058826c80a700742bf805509fa176478385a908aa098c39586e70dfe14140a94045826a15ec02281a70c4e09b400e84cd01c1013614683d50c7901162bf805513d6011469b801c808b131c2bd81350c4e098c703866e807309bc0b740358a3e0eec00a909b20ae107c870823c805f46bc1dd402d8e160c6a008c147078900360748b5480170afc018818a800300342af800b005a003c017804500020044190834d033a00d2008c0010bb6157c007802f005a00340088f6305ce0ca42bb813d1b9100462c68001805a01140078fdf001e00b4008800b0abe0014006818103de00047258115141e01841dc819d076500d68b091510e76020c159400f8016380419080110abe007401a800f007210cc2be805507b22a0a01cc00b1c0200e405481ff0286051c0088417082a00d419785410abe00b465b8583001e00741908ee5000a00341c587c900920f542c4840f043a2e8201cc09700223b940058e01065e041401a85410abe32dc007801d064206d4077800509360a5c14a80d3028e3b741e384690072012614e874d056500e61ea8589081e2b7c1da8218806b002c7008ee5088a10c424d402f8abe00140a2800d005d00b6002855f06de003401a85db0af600b438c40358abe00142c6836e805b1b8c6a28f5f05c619842e182cd06ce0072008c55f000a00441b7855f002200e42bd802c802301142af800d002215dc02a8049003a00d40f6910b009a075c159404d801a458402440358abe00440028045009200742bb805509fa411c261800b001a0ab439d82cf1ebe19ac35c86770c0a055c3808453064238041a6827d036e391401a40498abe004400282ed0aee015400580491c02066c0b340498f8a157c00281ef022a0114008801d07c20a7400681811fbe09f40008b1516260f542348467006b12dc1dd40118abe001402980450016004470083210336007419781b50bae0a741008397028e081c14a40118abe0014029817d05da01240228011001600340c080351fbe0d64000804d0e12223415784ef0c16376c5088371142d00d6002855f00a6130c01a40538abe014c00580450072130c01182b30e76020c0068f171d4e0c84746816080a70114005855f1c020c84006840d1c0200741908ee5036a19841598201072e051c24d80d302dd0126002855f208e130c86180050abe411c022800b001a38041a6819d036e391402484b7225e0c62024c14503024132022c55f008a00140f7800d0b02169c2be8328808b00142af8175007300348b04035823a3ec2008c00b00220d22017d16100450046002855f002200bc0ba40118532002c328855f09860d241908011000a0dbc04c8181142a36f2017c321045100462ed800b06920c844ee400b800a157c00682a1057a0b0c15b8011005e002c01a817d007202640a28181142a099c2f782490c82057c09a831b05da088201cc00505da0b0c0ff8ecb026a0654190866312420e5a01ac55f00160b140069161005b176c26187191a8a04f42f9400b805e00d4005834b06620adc082802c8017157c0028ee5001500b601a802f14520b14008802d058600142258179082a106c214912d099a154201ac02f14520adc00681af068a45ac3318035008a37c401c853f09ea0f745f0404597262d7423f8b8b084a2e3a01ac1af068a45ac15b8104805f0b1401682b7045e0d048b5802f0172168c016822f068e0d048b5802f017208ec11a801105860af4162855f000a00342a38035033206540ff84ef1246453c294870700aa145c06b403589ee407c225402f856e1b6c3314011802200b40d780b905860af4162833106963db411785470a8a17dc219824b1cad004615e855f02d200bc1a08345056e00142af8265001701ec03c82db0022002a017c2b722d60992016c55f005a00bc00c871d058a001400687d100ae175c2ed857d003a016c14685010cc23d7c16786710cd6181437284530ade12b41e98053072e0e4c331402f805a157c162859d00b615f4162800d19e608d41a3823b174e2ba40f18c7d111a04946ed8c22805b157c38e82bd058a0a84002800d00aa13ec01a802f06d601242eb802d008a162c37b872f0be61b4c2668d0b018a3d9c1c64049857a0b1415080050abe003402286710e5e42b42f89049098613340ed812c808b1b543078ef722f60be201ad04700aa00340f390b1055500be02a8ffb0da21bd4016852122f617c2016d17b0bad00865ca8021171a41545c783af147a036426e4021874e2db45c7400d81f6157c010857700aa00340da804500690036010837d0abe00842bb857b005e3f7c02a8431087e00a419d80ad02760f740eb802d0e3a0edc1c68ffb0d3e0032016c0210af603ec0168547058a08cc11586a50b3e03da017c439004301dc07d8021005e01242af8005030605d40738ef10afa0cec02a8369012501de06a80e701f6008401780490abe00140c18709111a) (ReplayFast.packedGroup 6 0x400180550016024c008c04d0361002e02a85d9000a00040f84009800601ac02a83d907560e9c004800502120a2a004c439000a000402a85d9035207c46e3800a8007022c000c0010006160400e800500060dbc2ed807b0bde1c6433a86b90012198416780111a6e0a32008c2d9000a00bc1b740098bb61c643718da90e5617bc33a8589011e00547d884c3099a0f7c01d814d00220f4c0f2905305ca015407d8b7d03f9000e042803500f6002400287030d5e1c643718da90e56007400185cd0b96025c046805509fa0d9c0d385f104b60a3417c84c90159023603d8005011a017a04bc09d013e162404b8fb10986133404083df010645da046c00506fe11ac245847101f6023204fc0db034d0216004807b000a176c39b805f8bae02c414e400980f6001403580090bb6017a004c07b000a0214004825c810b01ac06d405f823a02aa004c06b077e070417781ed1b0a0c142d7871906d603ec2e0847100ca174c266805e800700140018035208e36a4363808500120efa042c09f00a900260e681448007002401a80b503f2082c042850700f60014291801d0b1200545b18002816b00242be807b039e111a042c07b000a00d40d380850bad02c61df801d023a1c347bc80ab09160314755407b8af201ea055c0bf077d01ee03d8577000a411c01a82c5003a06a402a80ab077e09b413081ed015b020c3818fb1202a1abc43e40aba0da36f4363832108ae0d32052c29d03d21d1a04ec0db04d90256062836480f715ec002817d0bb607040ad90ce801301ec2bb800880f7001400080090e3a0074823859103523ec2004c0090002001401a835306550026002871d0002002403d8095091602742ed8130813b175c27283be812b167402d8447013a056c04a8491077d025638e8095018a049c235836b06fe02ac02a409d9e5e34ac26681d4801301ac253800880f70014000809d0986133401d83df018a01ec01a8011029a07d41018350813b00141b785db00b63ec2004c71d00d638cc2be839d071a002204cc5f1051a020c12d4095899a196450f8fb0810313240e04079816e36ea017d09f0021009600282f8803310e40e04017826a130c01d401580f2431c00c4011811600440a580a5017216542e982bd066202dc1dd80250699004601780a701160ad41298581002209d404a8017017617dc0008014805f022c000808b0102026415e8015811616042e98011005e005418881bb069900561dd91750029026604e80170102174c0088581005e02f404a83a3013209d2017c08b0af639dc00e85d10b9a174c2bf8055005e09d4067834d06220eec00a83d32136130c87b80ca805f174c1248315005d027615e808a81330c541dd40818af6001404c81a700220dbc2bd8f33010102661b7801d0afe015427e85db1dc636a4372872b06cd025e05f8260811715ec002836f0022176c38f82c90e321b8c6d4872b012e0074045808f1ec1025e011825a81230b7c15981e91bf1008e01182a90311023e2e1836c811b0cac8b08763004501fe002807e81170ae412d860d0cc1006600c85ad05b102262ed8f7c801f004400780e280ff1ecc2eb4079945a0bb2007c045001d018605281ad027e3e4a029c05309ed003e02a8011011e122c00781470091003e0308287001e01540309127056501de002820480c300741ea805509fa176431e904f059a1afc3728f5304920272029ca8d079d003e008800502fa176c007801d08aa014c02a849322fa0ab2029c00f00220074002817d0bb615dc75285f0809b0c8c39d400f803a00440228035028e003c02a8583016a122c024c0c500760eec2358397214d003e008800f000a05f40d885770be208b439d4045802205a2007c00f006b0044071402b8f9e022c1cc82fb06e5009605e807f031a426400a401f88de0aca008c01f064200440638146803f00440a38455006a00940088147026a15ec2bf805500560c5c1668581003a176427e862f0d7a1cb46a7801e805700440a381350af615fc02a8249003a13f42c080530dda1b94360872f1a9e0e84146401f81ca0a3c5ce82b2802315ec2bf80550bb2004400f831b06320924166801d09fa1604029873f0dd1007e01a8025003e066c00883c3079d007e1908011006a0094332857f00aa01141eb858100c21804015801f000a0074026827b0091013601a8045004a19941eb857f0b020184300802b003e00141908011009a033418683c300920f1c1ea83fd08d20342026c035008a009433283d70afe160403086010056007c002804d02e200fc139827106660c348794061804e041c00f811680a715c47a980e4809b011401a80250cca029405c81ad0d0a09dc02681070c010136015803501220094332857b003e112a022c035004a19942e9831d04aa011432b8684808b174c01a80251d2900462c08045002200542e585d30a95011601a80250cca01340b7805303660112029c31b0632094c2e982bb072e0052026c035004a19940468089009a0e5c02983930281014e01a80250cca0234026808900890136085801507221802022c035004a16041cb8643009900d6313857b0afe015400e84fd008a051c2ec8061064200d400883bb098629a422985d3072206ac6b5831d0c0209240c8902f06de0b3c09e403580c20c84022814700a6147c00e83d32136415c855871d006a))) (q (q (ReplayFast.packedGroup 6 0x111c2bb90cb0d8e13246da906d0b7a007200fc0010022007c00280290056394c45c402b8002004445e8281116e128c31080c50e4a11aa014c43f000200442518dc10b9611ac1bb836b08da392c00f80051ca222e414088b7113e0efc2648165084606f408a81a11779007e00f800500020a0445385d900520efc0d1817713c500a6000828100023bbc45488a70bb210fc456810f0c3d007e00084a3003e00141df862d098600942668022804b019c00040238022054427b401f8002128c28d84c3098e00ec07f813501f605ea00ec8a7099209e2008c0010616004200acf750001004600080151dda359c00980110946157c00e83db104237b4346401d8002403c0ac40178b2e0f7a00ac0010616005c1a780011b86172c77684a30586097c0008dc30b9611c400080150616403c0088eed094600a42af8537015e0b1c00cc57d0011005e00080111dda128c2af80171c4a0b14410401780023bb4008855f151e370c2e5900f0616128c1e0864a802b0004807830b0022157c15e8ef10ac23a3a008c0010abe1ce40008eed0946157c3138446801f0e9c1da8ab2801717b4000400980020a0439040078aee3ffc1484003911a014a000c0030afe0014000800700120a3c0228001000e062410285db0e3e0b247b181d08013002400e8007000206c4005818905720fac7bc800e8017000415c82050bb61c646a28ee30d5a020c11f83f106d60f4c005802f0189002e2ed87191a8a11c407d8b71026a00bc1dd4007800e000c2bb800b053a0a3415482b28017004400380030aee005400580990106008c0c04011800615dc00a821104b605142ed80731e8d002e0018577001605f401185f08017000c2bb800b054a0064145400b800e000c00b857700160314756801500c600040088a130e1206e200cc5db0021005e0048003000e017c003801d002e1c7400a800b0006176c37e85ef0d5a19d404b837f039e40ac0324017802a002c2938017003a016c2808e9f1a8a1b8c2b783d30eb20f7a00bc5d7077e051426481a31e96453200ac00b000e003e0628001006a076c0a3806107ae01241cb84f107763e4c0b7802b014e00b2005c00700160a7400485d71ef20072005c007099a11542ed8e9f0d72351438f8d5b22aa00740ab8569003d00262bb8002800f15f4001c00f000a005c001800b06461cec00480550bb2133400b84550e321ac4003848909020ba42ec85ef0cea048c856400b804a0026004857b002900260078015001210fc02a85d90002006402a85d91b521b1c06287b3000a031402a8145039a002a00ac0170006003c00a85f1000a05f4011c2a90e75002e02683be80130014007800b00aa008c000808b0012024413d820e80470004045801700aa00c439d4015802a005e000808b001e001400081b1040a01540f680010312002414785d9202a09243d980550bb21c6435c85d3018a421426690bd0cdd002600380550bb20004035801700ba002437580228013000c007807100120842038c003002e017403580070012070415383e51f661202004c00500120174266806b000e01542ec871f059241b435981ed01261d1c17083b120150176002800101160024062801700d601542ec804d00ba0a9c686405d80aa003c00b80c50002022c004804d0f66053a026c7b3038100be1d0801c804b0fd402a40178b020014007800100d6001c02a85d9004a08440be81b1067636a475383dd1b621acc050900b0902005a012c001001e01540128189040a07b434a402580aa003c03580070bb241b438f86b3004a051418981ed09020252012c43900210026000800f0011008e34b871e800f003c003400b8002002602a85d903e1001e001800900aa17640008007001600540c482b9051e1c7c38c8d45000a081404981ed012a12cc2d59154802b0014000801504b6008c0a2401580aa1764008c19f0bde1a3c320860901fa175a005c0010022002a003c00b0012000402a800703620c941938005000217642f7868f04220ab40d885a902fa005401280b3055a01742ec8f8f03e610240384025800217640eb8019810207040a78db4802b1764000871f0e8e02540eb81c1029e1b62003c00b001201542ec800704d61bf438f87190cb60b2435c8005028a07b404a82e1041e413c2668d3705a60b441f6808905061d72003c00900aa001c00a800501490056004800b00020a3c193832500aa005419c843f000a0e9c1f3401580aa176400087191a8a17bc347871f051e0cfc151800507ce0a740f4821f22aa0252003c0550bb2000400a81d71b521b1c38c86b91a8a17bc320868f06d6020c005800702ba05840bf80fb00ca19641e682bf064a0cfc151915506aa087c049809a800f0004003401580aa17647c8400b8016002400a800100aa176437e87190d5a351400c8189051e42146ff80831b7a0afc26181d707be0f4c1f9401980aa176400c9085000a03143d981448033156402a4015800201542ec80148017000402a85d9001600560d881870421002e2ec8015210a002a00ac5d900023c6c84280c50f6601da005c0c500fd002602a85d900d6000c004800b002a007438f8019004a0a2c842809480330f6479c401580aa176409b8dc880170024000800300aa176400581b1042236bc00c400b80120154002843920da1cac2ec90851bfe031405140098012) (ReplayFast.packedGroup 5 0x11c200ac017002a052c26f4015802200041dd823d00f201d416a85f904f9004600e80e2800700440018023007d000e0008002802300040328003803611aa000c5cb00a200d401780150b9600d4017800500a2031402486590002013c0218019007609a402a8011029215ec266805b00c63af4014804d03da1d3c001404f8b96014401a803f805e01b2000c5cb006a00bc01f8051104215ec000403f8b9600d4017803f08ca05cc47c85d30089013664d8a8907523272025c4690067004c019403b8cb2133468f8d1107522b9a00fc02f0796007a01bc46b005b004c294401f803e11aa00dc01b08da007e2e580348037007c26d801a801735ec00540298456002a00dc02d003610fc39c8028803701ac01a85cd01ba017c00d803700ce0c6201bc1ad008900b60278005009600dc1c18df100760f440e5802c8077013401d404b82c641ea01bc0371be2119c06e83f70026013400d800f077500de6f8800508ce4434148816307760f44016c013001f0a4c06083ad001d007e00f8065003e13d401c862700e100860258058801f345468f84ab1869002e005811b01e237bc78483188017003c005802d005e0056038857900b9003e005802f002a003c06486551ace00dc0108c53074e3172010c015001600bc00780c90caa00dc6b3802117e20e9c5fd40218016003c32a8015005e047c010403797e6315408f8b8e801f002c0178c8508d21e0400a865f001e1a32015c0df005500b6011800a8007000c0164011802200da000c06f000101c6008853280cf004472f40658022385a031c01100f9018619b800080bf00448cb405d80220e7a02dc0110c39015600883608037004400d405380221862028cd9900010136008818e80932704000404580223a5201cce53000100d62f4800080631774000402f89460002016c0110fed00ae00882ca805300440de40238942000200fce510001005e05c80a90176106400b401d802203140a381db077601e4016841f1c7e00e2003d05505ad000e00180070872000400880070a72000c2be801f003a22f445c88b7092e162c1c684fb049e14d200ec001003e000c003857d0a72007429e88f511de0e340a484fb06ae1c3c5ce401d8d9600040018007094215f400f8539092e007406280ff004612dc23583fb077500768aa872b0e5e41b4307917f0b022142003c003003e0efc1538579003a0f943628d45000e436a00ec011054e1b3445e4007877e132426c85890afa40d42ec88ee800700440008029003e00742508007111a1a842fd8051037e000c062860b08d603cc2944007800e000200ec01f003900a6000801f0a7200761df81a10922)) (q (ReplayFast.packedGroup 4 0x30fc5968c47007a021c0e4400b8012001c01880510016003c008800d1c9a006c1ef4011800e00e401880511cba15e4410400f8012002c05c800d002d002e003803100a200e4000800b05ba3cc42c0857b088d002e0038031006a00e400280090a6e11a402880030016044c0208047001e04ec1348011088e14bc3c3858100c609640104011800e00c4000857b0b6a4384798400f8012001c01c8005030a02e472b841b21c20112004c007007200c4028806c800f000c0038023000211ac6b380251c9600b2003c009000e00043644009803e001e00a8b6d002a0024410806d000e0044001800f003a11a401d826900b6015c029401d802a0024008882107d201b40018001003211c4030836b0026007402d805500a613341ba400f80da000c0008f09001a00cc2384007802a0014008800109fe11b432c800700da41ea004c0150e7200a400780031e120024009804b0a5100a6002851c801f00545b680110cb2000c004800f0396004c00ecc7b18e612ac616400f8022196439c8577002a016c02a84cd071a052468f40098e7215dc00a8011000600ec134805b02920152003c015000e0054008800108d6004c004800e802b000c017800108da392c01b4011802a0f7c008801700370fe400d8005030a0f8a004c3f70012443200dc001107a) (ReplayFast.packedGroup 2 0x28579000e00e4000803100a23972000c0070062014401c800b003200d4001800108e2359c00487bf0232012a004c579000b002c003803100a200640048039000a000c00084470a5e0fac2c08477038611c40218251005601a46b38013018645941af802704b200840318b81189e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27348 : (runProg 6 (evenMask 217) (s27348,get4 s27348 0) p27348).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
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
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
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
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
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
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 54] [57] 0 0 (by decide))
  have Z6033 := (m.poolC false [5, 10] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 43] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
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
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h61 h63 h64 h76 h84 h91 h93 h94 h104 h106 h107 h110 h116 h117 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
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
  have u29 := (R u93 Z1447 93)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u118 := (R (R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126) u128 128)
  have good : Claims4 f s27348 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4946,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z901 84),(R Z5858 u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u104 Z1963 104),Z7261,(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z3322⟩,⟨⟨Z247,Z5266,Z247,Z247⟩,⟨(R u7 Z1141 7),Z6794,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R u43 Z2210 43) u59 59),(R Z7502 u28 28),(R (R u43 Z2210 43) u59 59),(R (R u43 Z2210 43) u59 59)⟩,Z3579⟩,⟨⟨(R u12 Z452 12),(R Z5435 u91 91),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R (R Z1365 u28 28) u59 59),Z6895,(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩,⟨(R u57 Z2518 57),Z7783,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3837⟩,⟨⟨(R u7 Z720 7),(R Z5639 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u106 Z1753 106),(R Z7080 u116 116),(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R u126 (R u118 Z2818 118) 126),(R Z4364 u91 91)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4987 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z944 84),(R Z6709 u116 116),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u71 Z2019 71),(R Z7290 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3378⟩,⟨⟨(R u71 Z318 71),(R Z5315 u91 91),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1182,(R Z6827 u116 116),Z1182,Z1182⟩,⟨(R u106 Z2280 106),(R Z7566 u116 116),(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3663⟩,⟨⟨(R u12 Z548 12),(R Z5457 u91 91),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1553,Z6925,Z1553,Z1553⟩,⟨(R Z2586 u54 54),(R Z7832 u116 116),(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z3877⟩,⟨⟨(R u12 Z771 12),Z5687,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1817 u107 107),Z7162,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R Z2874 u117 117),Z4531⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5039,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z6741,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u104 Z2074 104),Z7410,(R u104 Z2074 104),(R u104 Z2074 104)⟩,Z3458⟩,⟨⟨(R u7 Z335 7),Z5356,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1223,Z6852,Z1223,Z1223⟩,⟨(R (R Z2346 u110 110) u125 125),Z7639,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3739⟩,⟨⟨Z629,(R (R Z5495 u91 91) u117 117),Z629,Z629⟩,⟨Z1637,Z6988,Z1637,Z1637⟩,Z2659,Z4116⟩,⟨⟨(R Z809 u76 76),Z5735,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1848,Z7201,Z1848,Z1848⟩,(R u57 Z2945 57),(R Z4658 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5217 u91 91),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1082,(R Z6762 u116 116),Z1082,Z1082⟩,⟨(R u121 Z2128 121),Z7461,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3546⟩,⟨⟨Z387,Z5397,Z387,Z387⟩,⟨(R (R Z1310 u28 28) u30 30),Z6878,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2453 u107 107) u127 127),(R (R Z7752 u28 28) u116 116),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3799⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5600,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1700 65),Z7050,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2683,Z4291⟩,⟨⟨(R u65 Z856 65),Z5830,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1919,Z7230,Z1919,Z1919⟩,Z3071,Z4702⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4954 u91 91),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z905 84),(R Z5869 u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u7 Z1990 7),Z7265,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3328⟩,⟨⟨Z287,Z5289,Z287,Z287⟩,⟨(R u7 Z1148 7),Z6803,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R u43 Z2215 43) u59 59),(R Z7512 u28 28),(R (R u43 Z2215 43) u59 59),(R (R u43 Z2215 43) u59 59)⟩,Z3615⟩,⟨⟨(R u106 Z476 106),(R (R Z5439 u91 91) u117 117),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u84 Z1435 84),Z6900,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u121 Z2541 121),Z7797,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3859⟩,⟨⟨(R u71 Z733 71),Z5644,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1761,Z7107,Z1761,Z1761⟩,(R u63 Z2827 63),Z4446⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4996,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z997 84),Z6716,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u104 Z2057 104),Z7300,(R u104 Z2057 104),(R u104 Z2057 104)⟩,Z3388⟩,⟨⟨(R u71 Z322 71),(R Z5322 u91 91),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1202,Z6832,Z1202,Z1202⟩,⟨Z2295,(R (R Z7595 u28 28) u116 116),Z2295,Z2295⟩,Z3671⟩,⟨⟨(R u12 Z555 12),(R Z5481 u91 91),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u63 Z1571 63),Z6940,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2616,(R Z7849 u116 116),Z2616,Z2616⟩,Z3881⟩,⟨⟨Z782,Z5693,Z782,Z782⟩,⟨Z1822,Z7173,Z1822,Z1822⟩,Z2878,Z4546⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5052 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1023,Z6748,Z1023,Z1023⟩,⟨(R u104 Z2078 104),Z7433,(R u104 Z2078 104),(R u104 Z2078 104)⟩,Z3489⟩,⟨⟨(R u7 Z340 7),Z5360,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1228,Z6856,Z1228,Z1228⟩,⟨(R u63 (R u43 Z2407 43) 63),(R Z7694 u28 28),(R u63 (R u43 Z2407 43) 63),(R u63 (R u43 Z2407 43) 63)⟩,Z3760⟩,⟨⟨(R u93 Z637 93),(R Z5500 u91 91),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R (R Z1654 u94 94) u128 128),Z7005,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R Z2663 u116 116),Z4228⟩,⟨⟨(R u1 Z817 1),(R Z5748 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u104 Z1855 104),Z7207,(R u104 Z1855 104),(R u104 Z1855 104)⟩,(R u121 Z2955 121),Z4674⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5235,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1101 u30 30) u54 54),Z6772,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u106 Z2177 106),Z7470,(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3551⟩,⟨⟨(R u65 Z418 65),Z5401,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1316,(R Z6883 u116 116),Z1316,Z1316⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z7763 u28 28),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,Z3805⟩,⟨⟨Z689,Z5625,Z689,Z689⟩,⟨Z1706,Z7056,Z1706,Z1706⟩,Z2731,Z4303⟩,⟨⟨Z873,Z5838,Z873,Z873⟩,⟨(R Z1923 u117 117),Z7244,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R (R (R Z3118 u116 116) u122 122) u128 128),Z4722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4961 u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z910,Z6041,Z910,Z910⟩,⟨(R u7 Z1996 7),Z7274,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3337⟩,⟨⟨Z293,(R Z5294 u117 117),Z293,Z293⟩,⟨(R u71 Z1163 71),Z6810,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u43 (R u12 Z2249 12) 43),(R Z7524 u28 28),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,Z3620⟩,⟨⟨(R u106 Z486 106),(R Z5446 u91 91),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u93 Z1485 93),(R Z6907 u28 28),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2556 u117 117),(R Z7815 u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3863⟩,⟨⟨(R u71 Z742 71),Z5650,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u43 Z1782 43),(R Z7133 u28 28),(R u43 Z1782 43),(R u43 Z1782 43)⟩,(R u63 Z2836 63),Z4486⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5029,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1002 84),Z6724,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u104 Z2064 104),(R Z7358 u28 28),(R u104 Z2064 104),(R u104 Z2064 104)⟩,Z3441⟩,⟨⟨(R u71 Z327 71),Z5340,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1207 u20 20),(R Z6840 u28 28),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7604,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3716⟩,⟨⟨(R u12 Z564 12),(R Z5485 u91 91),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u93 Z1582 93),Z6952,(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2629,Z3885⟩,⟨⟨Z798,Z5699,Z798,Z798⟩,⟨Z1832,Z7191,Z1832,Z1832⟩,(R (R (R Z2902 u40 40) u54 54) u64 64),Z4626⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5202,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1049 u29 29),Z6753,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u104 Z2082 104),(R Z7444 u28 28),(R u104 Z2082 104),(R u104 Z2082 104)⟩,Z3505⟩,⟨⟨(R u71 Z363 71),(R Z5369 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1244 57),Z6862,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u63 (R u43 Z2420 43) 63),(R Z7732 u116 116),(R u63 (R u43 Z2420 43) 63),(R u63 (R u43 Z2420 43) 63)⟩,Z3776⟩,⟨⟨Z652,Z5587,Z652,Z652⟩,⟨(R u1 Z1663 1),Z7033,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2668,(R Z4254 u91 91)⟩,⟨⟨(R u65 Z840 65),(R Z5819 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1868 u116 116),Z7216,(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R u121 Z2962 121),Z4682⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5245,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u118 Z1118 118),(R Z6783 u28 28),(R u118 Z1118 118),(R u118 Z1118 118)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z7475,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3568⟩,⟨⟨(R u65 Z427 65),Z5406,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1336 u94 94) u122 122),Z6887,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2487,(R Z7767 u28 28),Z2487,Z2487⟩,Z3825⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5629,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1731,Z7070,Z1731,Z1731⟩,(R (R Z2741 u54 54) u61 61),(R Z4321 u91 91)⟩,⟨⟨(R Z885 u20 20),(R Z5843 u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z7249 u28 28),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,(R u63 Z3231 63),Z4930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4979,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z938 u20 20),Z6313,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z7280,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,Z3352⟩,⟨⟨Z297,Z5305,Z297,Z297⟩,⟨(R u71 Z1171 71),(R Z6816 u116 116),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u12 Z2260 12),Z7535,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3649⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z5450 u91 91) u117 117),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z6914,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R Z2581 u54 54),Z7827,(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3873⟩,⟨⟨(R u71 Z749 71),Z5661,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1813 u107 107),Z7141,(R Z1813 u107 107),(R Z1813 u107 107)⟩,Z2857,Z4502⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5034,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1010 84),Z6732,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u104 Z2070 104),Z7400,(R u104 Z2070 104),(R u104 Z2070 104)⟩,Z3447⟩,⟨⟨(R u71 Z331 71),Z5347,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1215 84),(R Z6845 u28 28),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2336,(R Z7628 u116 116),Z2336,Z2336⟩,Z3733⟩,⟨⟨Z621,(R (R Z5490 u91 91) u117 117),Z621,Z621⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6975,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2652,Z4074⟩,⟨⟨(R Z805 u76 76),Z5705,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1839 u40 40),Z7195,(R Z1839 u40 40),(R Z1839 u40 40)⟩,(R u118 (R u104 Z2920 104) 118),Z4649⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5210 u91 91),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1072 u117 117),Z6757,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z7449 u28 28),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3524⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z5392,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u121 Z1271 121),(R Z6867 u116 116),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2449 u107 107),(R (R Z7739 u28 28) u116 116),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3783⟩,⟨⟨Z663,Z5593,Z663,Z663⟩,⟨(R u65 Z1692 65),Z7039,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2674,Z4283⟩,⟨⟨(R u65 Z849 65),Z5825,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1897,Z7223,Z1897,Z1897⟩,(R u62 (R u57 Z2970 57) 62),(R Z4695 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5253,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1132 7),Z6789,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u43 Z2196 43),Z7485,(R u43 Z2196 43),(R u43 Z2196 43)⟩,Z3574⟩,⟨⟨Z436,(R Z5412 u117 117),Z436,Z436⟩,⟨Z1352,(R Z6891 u28 28),Z1352,Z1352⟩,⟨Z2507,Z7778,Z2507,Z2507⟩,Z3829⟩,⟨⟨(R u7 Z713 7),(R Z5634 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u106 Z1743 106),Z7075,(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R u126 (R u118 Z2812 118) 126),(R Z4350 u91 91)⟩,⟨⟨(R u84 Z894 84),(R Z5848 u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u118 (R u104 Z1953 104) 118),(R Z7254 u28 28),(R u118 (R u104 Z1953 104) 118),(R u118 (R u104 Z1953 104) 118)⟩,Z3317,Z4940⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4947,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z902 84),Z5860,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u118 (R u104 Z1966 104) 118),Z7262,(R u118 (R u104 Z1966 104) 118),(R u118 (R u104 Z1966 104) 118)⟩,Z3323⟩,⟨⟨Z267,Z5285,Z267,Z267⟩,⟨(R u7 Z1143 7),Z6795,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R u43 Z2212 43) u59 59),Z7505,(R (R u43 Z2212 43) u59 59),(R (R u43 Z2212 43) u59 59)⟩,Z3611⟩,⟨⟨(R u12 Z454 12),(R Z5436 u91 91),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨(R (R Z1366 u28 28) u59 59),Z6897,(R (R Z1366 u28 28) u59 59),(R (R Z1366 u28 28) u59 59)⟩,⟨(R u57 Z2524 57),Z7791,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3841⟩,⟨⟨(R u7 Z722 7),Z5640,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u106 Z1755 106),Z7083,(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u118 (R Z2821 u117 117) 118),Z4421⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4988,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z947 84),Z6713,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u71 Z2021 71),(R Z7292 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3382⟩,⟨⟨(R u71 Z319 71),(R Z5319 u91 91),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1196,Z6828,Z1196,Z1196⟩,⟨(R u106 Z2282 106),Z7581,(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3665⟩,⟨⟨(R u12 Z550 12),(R Z5458 u91 91),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u63 Z1560 63),Z6934,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u118 Z2605 118),(R Z7838 u116 116),(R u118 Z2605 118),(R u118 Z2605 118)⟩,Z3878⟩,⟨⟨Z774,(R Z5689 u117 117),Z774,Z774⟩,⟨Z1818,(R Z7168 u116 116),Z1818,Z1818⟩,(R (R Z2875 u117 117) u127 127),Z4535⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5040,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z6744,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u104 Z2075 104),(R Z7413 u28 28),(R u104 Z2075 104),(R u104 Z2075 104)⟩,Z3469⟩,⟨⟨(R u7 Z336 7),Z5357,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1225 84),Z6853,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2401,(R Z7641 u116 116),Z2401,Z2401⟩,Z3756⟩,⟨⟨(R u93 Z631 93),(R Z5496 u91 91),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1638,(R Z6990 u116 116),Z1638,Z1638⟩,(R Z2660 u116 116),(R Z4196 u91 91)⟩,⟨⟨(R Z810 u76 76),Z5736,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u104 Z1849 104),Z7203,(R u104 Z1849 104),(R u104 Z1849 104)⟩,(R u57 Z2946 57),Z4662⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5218 u91 91) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1088,Z6763,Z1088,Z1088⟩,⟨(R u106 Z2164 106),Z7465,(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z3547⟩,⟨⟨(R u1 Z392 1),Z5398,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z6879 u116 116),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2454,(R Z7753 u28 28),Z2454,Z2454⟩,Z3800⟩,⟨⟨Z679,Z5602,Z679,Z679⟩,⟨(R u65 Z1701 65),(R Z7051 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2688 u20 20),Z4294⟩,⟨⟨Z859,(R Z5832 u117 117),Z859,Z859⟩,⟨(R Z1920 u117 117),(R Z7236 u116 116),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R (R Z3092 u59 59) u64 64),Z4704⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4955 u91 91),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z906 84),Z6017,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u7 Z1992 7),Z7269,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3331⟩,⟨⟨Z288,Z5290,Z288,Z288⟩,⟨(R u7 Z1149 7),(R Z6804 u116 116),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2242,Z7515,Z2242,Z2242⟩,Z3616⟩,⟨⟨Z483,(R Z5440 u91 91),Z483,Z483⟩,⟨(R u84 Z1438 84),Z6903,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u121 Z2542 121),Z7799,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3860⟩,⟨⟨(R u71 Z736 71),Z5645,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u43 Z1767 43),(R Z7128 u28 28),(R u43 Z1767 43),(R u43 Z1767 43)⟩,(R u63 Z2830 63),Z4450⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4999,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z998 84),Z6717,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u104 Z2058 104),Z7301,(R u104 Z2058 104),(R u104 Z2058 104)⟩,Z3390⟩,⟨⟨(R u71 Z324 71),(R (R Z5323 u91 91) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1203 u20 20),Z6835,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2310,Z7598,Z2310,Z2310⟩,Z3674⟩,⟨⟨(R u12 Z557 12),(R Z5482 u91 91),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u63 Z1572 63),Z6943,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2619,Z7850,Z2619,Z2619⟩,Z3882⟩,⟨⟨Z787,Z5695,Z787,Z787⟩,⟨Z1826,(R Z7178 u28 28),Z1826,Z1826⟩,Z2885,Z4621⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5054,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1044 u29 29),Z6749,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u104 Z2079 104),Z7436,(R u104 Z2079 104),(R u104 Z2079 104)⟩,Z3498⟩,⟨⟨(R u7 Z342 7),Z5361,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1232,Z6859,Z1232,Z1232⟩,⟨(R u63 Z2409 63),Z7701,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3762⟩,⟨⟨(R u93 Z641 93),(R Z5501 u91 91),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R (R Z1655 u94 94) u128 128),Z7018,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,(R Z2664 u116 116),(R Z4239 u117 117)⟩,⟨⟨(R u1 Z823 1),Z5750,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 Z1857 104),Z7211,(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u121 Z2956 121),Z4675⟩⟩,⟨⟨⟨(R u84 Z183 84),Z5239,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z6777 u116 116),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z7471,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,Z3563⟩,⟨⟨(R u65 Z421 65),Z5403,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1317,Z6884,Z1317,Z1317⟩,⟨(R (R Z2479 u40 40) u64 64),(R (R Z7764 u28 28) u116 116),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,Z3806⟩,⟨⟨(R Z700 u110 110),Z5626,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1712,(R Z7058 u28 28),Z1712,Z1712⟩,Z2735,Z4306⟩,⟨⟨Z881,(R Z5839 u117 117),Z881,Z881⟩,⟨Z1924,Z7245,Z1924,Z1924⟩,(R (R (R Z3119 u116 116) u122 122) u128 128),Z4724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4962 u91 91) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z915,Z6057,Z915,Z915⟩,⟨(R u7 Z1997 7),Z7275,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3339⟩,⟨⟨Z294,Z5295,Z294,Z294⟩,⟨(R u71 Z1165 71),Z6811,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u43 Z2250 43),(R Z7525 u28 28),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3633⟩,⟨⟨(R Z487 u76 76),(R Z5447 u91 91),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u93 Z1487 93),Z6909,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2560,(R Z7817 u116 116),Z2560,Z2560⟩,Z3864⟩,⟨⟨(R u71 Z745 71),Z5657,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1788,(R Z7134 u28 28),Z1788,Z1788⟩,(R u63 Z2839 63),Z4490⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5030,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1004 84),Z6725,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u104 Z2067 104),(R Z7359 u28 28),(R u104 Z2067 104),(R u104 Z2067 104)⟩,Z3443⟩,⟨⟨(R u71 Z328 71),Z5344,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1209 84),(R Z6841 u28 28),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7612,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3718⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z5486 u91 91),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R (R Z1604 u91 91) u127 127),Z6955,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,Z2632,Z3886⟩,⟨⟨Z799,Z5700,Z799,Z799⟩,⟨Z1833,(R Z7192 u28 28),Z1833,Z1833⟩,(R (R (R Z2904 u40 40) u54 54) u64 64),(R Z4634 u117 117)⟩⟩,⟨⟨⟨Z87,Z5203,Z87,Z87⟩,⟨(R u93 Z1051 93),(R Z6754 u28 28),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2083,(R Z7445 u28 28),Z2083,Z2083⟩,Z3506⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z5371,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u57 Z1245 57),Z6863,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2429,(R Z7733 u28 28),Z2429,Z2429⟩,Z3778⟩,⟨⟨Z653,Z5590,Z653,Z653⟩,⟨(R u1 Z1666 1),(R Z7036 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2669,Z4266⟩,⟨⟨(R u65 Z843 65),Z5820,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,(R Z7217 u28 28),Z1871,Z1871⟩,(R u121 Z2963 121),Z4683⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5247,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u118 Z1121 118),Z6784,(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R Z7477 u116 116),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,Z3569⟩,⟨⟨(R u65 Z428 65),(R Z5408 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1337 u94 94) u122 122),Z6888,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R u104 Z2489 104),(R (R Z7768 u28 28) u116 116),(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3826⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5630,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1734 u42 42),Z7071,(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R (R Z2743 u54 54) u61 61),(R Z4322 u91 91)⟩,⟨⟨(R Z887 u20 20),Z5844,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7250 u28 28),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z4935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4983,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z940 u20 20),Z6337,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z7287,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,Z3353⟩,⟨⟨Z298,(R Z5308 u117 117),Z298,Z298⟩,⟨(R u71 Z1172 71),Z6817,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u12 Z2261 12),Z7543,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3651⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z5451 u91 91),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z6916,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R Z2582 u54 54),(R Z7828 u116 116),(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3874⟩,⟨⟨(R u71 Z751 71),Z5681,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1814,Z7154,Z1814,Z1814⟩,Z2858,Z4506⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5036,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1013 84),Z6733,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u104 Z2071 104),(R Z7401 u28 28),(R u104 Z2071 104),(R u104 Z2071 104)⟩,Z3452⟩,⟨⟨(R u71 Z332 71),(R Z5348 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1217,(R (R Z6846 u28 28) u116 116),Z1217,Z1217⟩,⟨(R (R Z2342 u110 110) u125 125),Z7629,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3735⟩,⟨⟨(R Z625 u29 29),(R Z5491 u91 91),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6978,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2655,Z4094⟩,⟨⟨(R Z806 u76 76),Z5725,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1840 u40 40),Z7198,(R Z1840 u40 40),(R Z1840 u40 40)⟩,(R u57 Z2935 57),Z4650⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5214 u91 91),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1076,Z6758,Z1076,Z1076⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7450 u28 28),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3531⟩,⟨⟨(R u71 Z368 71),(R Z5393 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z6868,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z7742 u28 28),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3787⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5594 u117 117),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1694 65),Z7040,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2677,Z4286⟩,⟨⟨(R u65 Z851 65),Z5826,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1899,Z7224,Z1899,Z1899⟩,(R u62 (R u57 Z2972 57) 62),(R Z4696 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5254 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1135 7),Z6790,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u43 Z2198 43),(R Z7486 u116 116),(R u43 Z2198 43),(R u43 Z2198 43)⟩,Z3575⟩,⟨⟨Z440,(R Z5413 u117 117),Z440,Z440⟩,⟨Z1358,Z6892,Z1358,Z1358⟩,⟨(R u57 Z2509 57),Z7779,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3830⟩,⟨⟨(R u7 Z714 7),Z5635,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u106 Z1746 106),Z7076,(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u126 (R u118 Z2813 118) 126),(R Z4352 u91 91)⟩,⟨⟨Z895,Z5850,Z895,Z895⟩,⟨(R u118 Z1956 118),(R (R Z7255 u28 28) u116 116),(R u118 Z1956 118),(R u118 Z1956 118)⟩,Z3318,Z4941⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4949,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z903 84),(R Z5864 u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u118 Z1969 118),(R Z7263 u116 116),(R u118 Z1969 118),(R u118 Z1969 118)⟩,Z3325⟩,⟨⟨Z268,Z5286,Z268,Z268⟩,⟨(R u7 Z1145 7),Z6799,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R u43 Z2213 43) u59 59),Z7508,(R (R u43 Z2213 43) u59 59),(R (R u43 Z2213 43) u59 59)⟩,Z3613⟩,⟨⟨Z472,(R Z5437 u91 91),Z472,Z472⟩,⟨(R u84 Z1431 84),Z6898,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u57 Z2525 57),Z7793,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3854⟩,⟨⟨(R u7 Z723 7),Z5641,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u106 Z1756 106),Z7084,(R u106 Z1756 106),(R u106 Z1756 106)⟩,Z2825,Z4422⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4989,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z950 84),Z6714,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u71 Z2022 71),Z7295,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3384⟩,⟨⟨(R u71 Z320 71),(R Z5320 u91 91),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1197,Z6830,Z1197,Z1197⟩,⟨Z2285,(R Z7588 u28 28),Z2285,Z2285⟩,Z3666⟩,⟨⟨(R u12 Z551 12),(R Z5461 u91 91),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u63 Z1562 63),(R Z6936 u28 28),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7840 u116 116),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3879⟩,⟨⟨(R u12 Z776 12),Z5690,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1820,(R Z7170 u116 116),Z1820,Z1820⟩,(R Z2876 u127 127),(R Z4539 u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5045,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z6745,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u104 Z2076 104),Z7419,(R u104 Z2076 104),(R u104 Z2076 104)⟩,Z3471⟩,⟨⟨(R u7 Z337 7),Z5358,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1226 84),(R Z6854 u116 116),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u43 Z2402 43),(R Z7649 u28 28),(R u43 Z2402 43),(R u43 Z2402 43)⟩,Z3758⟩,⟨⟨Z632,(R Z5497 u91 91),Z632,Z632⟩,⟨Z1640,(R Z6997 u28 28),Z1640,Z1640⟩,(R Z2661 u116 116),Z4206⟩,⟨⟨Z811,Z5741,Z811,Z811⟩,⟨(R u104 Z1851 104),Z7204,(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R u57 Z2947 57),Z4666⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5219 u91 91),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z6764,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u106 Z2166 106),(R Z7466 u116 116),(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3548⟩,⟨⟨(R u1 Z398 1),(R Z5399 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1312 u28 28),Z6880,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z7755 u28 28),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3801⟩,⟨⟨Z680,(R Z5604 u117 117),Z680,Z680⟩,⟨(R u65 Z1703 65),Z7053,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2689 u20 20),(R Z4299 u117 117)⟩,⟨⟨Z864,(R Z5833 u117 117),Z864,Z864⟩,⟨(R Z1921 u117 117),Z7237,(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R (R (R Z3093 u28 28) u59 59) u64 64),(R Z4714 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4958 u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z907,Z6025,Z907,Z907⟩,⟨(R u7 Z1993 7),(R Z7270 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3333⟩,⟨⟨Z290,Z5292,Z290,Z290⟩,⟨(R u71 Z1158 71),Z6806,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u43 Z2247 43),Z7518,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3617⟩,⟨⟨(R u106 Z484 106),(R Z5441 u91 91),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R (R Z1443 u76 76) u91 91),Z6905,(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨(R u121 Z2547 121),(R Z7801 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3861⟩,⟨⟨(R u71 Z739 71),(R Z5647 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u43 Z1773 43),(R Z7129 u28 28),(R u43 Z1773 43),(R u43 Z1773 43)⟩,(R u63 Z2833 63),Z4458⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5000,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z999 84),Z6719,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u104 Z2061 104),(R Z7305 u116 116),(R u104 Z2061 104),(R u104 Z2061 104)⟩,Z3433⟩,⟨⟨(R u71 Z325 71),(R Z5324 u91 91),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1205 u20 20),(R Z6837 u116 116),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2313,Z7601,Z2313,Z2313⟩,Z3675⟩,⟨⟨(R u12 Z559 12),(R Z5483 u91 91),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R Z1574 u29 29),(R Z6944 u116 116),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2620,(R Z7851 u116 116),Z2620,Z2620⟩,Z3883⟩,⟨⟨Z788,Z5696,Z788,Z788⟩,⟨Z1827,Z7188,Z1827,Z1827⟩,(R (R (R Z2899 u40 40) u54 54) u64 64),Z4622⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5196,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1046,Z6750,Z1046,Z1046⟩,⟨(R u104 Z2080 104),Z7440,(R u104 Z2080 104),(R u104 Z2080 104)⟩,Z3500⟩,⟨⟨(R u71 Z361 71),Z5366,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1235,Z6860,Z1235,Z1235⟩,⟨(R u63 (R u43 Z2413 43) 63),(R Z7716 u116 116),(R u63 (R u43 Z2413 43) 63),(R u63 (R u43 Z2413 43) 63)⟩,Z3763⟩,⟨⟨(R u93 Z644 93),(R (R Z5504 u91 91) u117 117),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R Z1656 u94 94) u128 128),Z7031,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,Z2665,Z4246⟩,⟨⟨(R u1 Z827 1),Z5817,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1859,(R Z7213 u116 116),Z1859,Z1859⟩,(R u121 Z2957 121),(R Z4678 u117 117)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z5240,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1105,Z6779,Z1105,Z1105⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z7472 u116 116),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,Z3564⟩,⟨⟨(R u65 Z422 65),(R Z5404 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1322,Z6885,Z1322,Z1322⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z7765 u28 28),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3808⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5627,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1718,Z7061,Z1718,Z1718⟩,Z2738,Z4307⟩,⟨⟨Z882,Z5840,Z882,Z882⟩,⟨Z1931,(R Z7246 u116 116),Z1931,Z1931⟩,(R (R (R Z3123 u116 116) u122 122) u128 128),Z4924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4963 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z917,(R Z6061 u28 28),Z917,Z917⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z7276 u116 116),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,Z3341⟩,⟨⟨Z295,Z5296,Z295,Z295⟩,⟨(R u71 Z1167 71),Z6812,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u43 (R u12 Z2251 12) 43),(R Z7527 u28 28),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,Z3642⟩,⟨⟨(R u43 (R u12 Z503 12) 43),(R Z5448 u91 91),(R u43 (R u12 Z503 12) 43),(R u43 (R u12 Z503 12) 43)⟩,⟨(R u93 Z1490 93),Z6911,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2564,(R Z7821 u116 116),Z2564,Z2564⟩,Z3866⟩,⟨⟨(R u71 Z746 71),Z5658,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1794,(R (R Z7135 u28 28) u116 116),Z1794,Z1794⟩,(R u63 Z2840 63),Z4494⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5031,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1007 84),Z6728,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u104 Z2068 104),(R Z7381 u116 116),(R u104 Z2068 104),(R u104 Z2068 104)⟩,Z3445⟩,⟨⟨(R u71 Z329 71),Z5345,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1210,(R Z6842 u28 28),Z1210,Z1210⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7621 u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3719⟩,⟨⟨Z599,(R Z5488 u91 91),Z599,Z599⟩,⟨Z1606,(R Z6957 u116 116),Z1606,Z1606⟩,(R Z2634 u59 59),Z3947⟩,⟨⟨Z800,(R Z5702 u117 117),Z800,Z800⟩,⟨Z1834,Z7193,Z1834,Z1834⟩,(R u118 (R u104 Z2907 104) 118),Z4642⟩⟩,⟨⟨⟨Z88,(R Z5204 u117 117),Z88,Z88⟩,⟨(R u93 Z1054 93),Z6755,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z7446 u28 28),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,Z3519⟩,⟨⟨(R u71 Z365 71),Z5390,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z6865,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2431,(R Z7734 u28 28),Z2431,Z2431⟩,Z3780⟩,⟨⟨Z654,Z5591,Z654,Z654⟩,⟨(R u1 Z1672 1),Z7037,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2671,Z4267⟩,⟨⟨(R u65 Z845 65),Z5821,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1879,Z7218,Z1879,Z1879⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4686⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5251,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1123 u94 94),Z6785,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u43 Z2191 43),Z7483,(R u43 Z2191 43),(R u43 Z2191 43)⟩,Z3570⟩,⟨⟨(R u65 Z430 65),Z5409,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1339 u94 94) u122 122),Z6889,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u104 Z2498 104),Z7769,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3827⟩,⟨⟨Z705,Z5632,Z705,Z705⟩,⟨Z1739,(R Z7072 u28 28),Z1739,Z1739⟩,(R (R Z2744 u54 54) u61 61),(R Z4342 u91 91)⟩,⟨⟨(R u84 Z891 84),Z5845,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z7251 u28 28),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R Z4937 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4985,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z942 u20 20),Z6661,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u71 Z2016 71),(R Z7288 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3372⟩,⟨⟨(R u7 Z315 7),Z5310,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1174 71),Z6818,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u12 Z2262 12),Z7549,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3656⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z5452 u91 91),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z6920,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2584,Z7829,Z2584,Z2584⟩,Z3875⟩,⟨⟨Z758,Z5684,Z758,Z758⟩,⟨(R Z1815 u107 107),Z7155,(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R (R Z2872 u117 117) u127 127),Z4508⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5037,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1017 84),(R Z6738 u28 28),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u104 Z2072 104),Z7407,(R u104 Z2072 104),(R u104 Z2072 104)⟩,Z3454⟩,⟨⟨(R u71 Z333 71),Z5349,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z1219 84),Z6848,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7632 u116 116),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3737⟩,⟨⟨Z626,(R Z5492 u91 91),Z626,Z626⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z6980 u116 116),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,Z2657,Z4102⟩,⟨⟨(R Z807 u76 76),Z5730,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u104 Z1845 104),Z7199,(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u57 Z2936 57),Z4651⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5215 u91 91),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1077,Z6760,Z1077,Z1077⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z7451 u28 28) u116 116),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3534⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z5394,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z6872 u116 116),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2451 u127 127),(R Z7745 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3789⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5595,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1695 65),(R Z7043 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2678,Z4287⟩,⟨⟨(R u65 Z853 65),(R Z5828 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1902,(R Z7225 u116 116),Z1902,Z1902⟩,(R u121 Z3046 121),Z4698⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5255,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1137 7),(R Z6791 u116 116),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u43 Z2202 43),(R Z7488 u116 116),(R u43 Z2202 43),(R u43 Z2202 43)⟩,Z3577⟩,⟨⟨(R u12 Z443 12),Z5415,(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R (R Z1363 u28 28) u59 59),Z6893,(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩,⟨(R u57 Z2512 57),(R Z7780 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3833⟩,⟨⟨(R u7 Z716 7),Z5636,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u106 Z1749 106),Z7078,(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u126 (R u118 Z2815 118) 126),(R Z4358 u91 91)⟩,⟨⟨Z897,Z5854,Z897,Z897⟩,⟨(R u118 Z1960 118),(R Z7256 u28 28),(R u118 Z1960 118),(R u118 Z1960 118)⟩,Z3319,Z4944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4950,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z904 84),Z5866,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1977,Z7264,Z1977,Z1977⟩,Z3326⟩,⟨⟨Z270,(R Z5288 u117 117),Z270,Z270⟩,⟨(R u7 Z1146 7),Z6802,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R u43 Z2214 43) u59 59),(R Z7510 u116 116),(R (R u43 Z2214 43) u59 59),(R (R u43 Z2214 43) u59 59)⟩,Z3614⟩,⟨⟨(R u106 Z473 106),(R Z5438 u91 91),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1433,(R Z6899 u116 116),Z1433,Z1433⟩,⟨(R u121 Z2535 121),(R Z7796 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3858⟩,⟨⟨(R u7 Z725 7),(R Z5643 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u106 Z1758 106),Z7103,(R u106 Z1758 106),(R u106 Z1758 106)⟩,Z2826,Z4442⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4991,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z969 u91 91),Z6715,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u71 Z2023 71),(R Z7297 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3385⟩,⟨⟨(R u71 Z321 71),(R Z5321 u91 91),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1198,Z6831,Z1198,Z1198⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z7589 u28 28),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3670⟩,⟨⟨(R u12 Z553 12),(R Z5462 u91 91),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u63 Z1563 63),Z6939,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2613,(R Z7842 u116 116),Z2613,Z2613⟩,Z3880⟩,⟨⟨(R u12 Z777 12),Z5691,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1821,(R Z7172 u116 116),Z1821,Z1821⟩,(R (R Z2877 u117 117) u127 127),Z4543⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5049,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z6746 u116 116),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u104 Z2077 104),(R Z7432 u116 116),(R u104 Z2077 104),(R u104 Z2077 104)⟩,Z3472⟩,⟨⟨(R u7 Z339 7),(R Z5359 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1227 84),Z6855,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u63 Z2404 63),(R Z7685 u116 116),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3759⟩,⟨⟨(R u93 Z635 93),(R (R Z5499 u91 91) u117 117),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1649,(R Z6998 u28 28),Z1649,Z1649⟩,(R Z2662 u116 116),Z4226⟩,⟨⟨(R u1 Z814 1),Z5745,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1853,(R Z7205 u28 28),Z1853,Z1853⟩,(R (R (R u57 Z2948 57) u59 59) u61 61),Z4668⟩⟩,⟨⟨⟨Z141,(R Z5220 u91 91),Z141,Z141⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z6769 u28 28),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u106 Z2171 106),Z7467,(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3550⟩,⟨⟨(R u65 Z415 65),Z5400,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z6881 u116 116),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7756 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3803⟩,⟨⟨Z683,Z5606,Z683,Z683⟩,⟨(R u65 Z1704 65),Z7055,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2691 u20 20),Z4302⟩,⟨⟨Z869,Z5835,Z869,Z869⟩,⟨(R Z1922 u117 117),Z7240,(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R (R (R Z3094 u28 28) u59 59) u64 64),(R Z4716 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4959 u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z909,Z6033,Z909,Z909⟩,⟨(R u7 Z1995 7),Z7271,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3335⟩,⟨⟨Z291,Z5293,Z291,Z291⟩,⟨(R u71 Z1161 71),(R Z6808 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u43 Z2248 43),(R Z7520 u116 116),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3619⟩,⟨⟨(R u106 Z485 106),(R Z5443 u91 91),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R u93 Z1484 93),Z6906,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u121 Z2548 121),(R Z7813 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3862⟩,⟨⟨(R u71 Z740 71),(R Z5648 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u43 Z1779 43),(R Z7130 u28 28),(R u43 Z1779 43),(R u43 Z1779 43)⟩,(R u63 Z2834 63),Z4462⟩⟩,⟨⟨⟨Z35,Z5010,Z35,Z35⟩,⟨(R u84 Z1001 84),Z6720,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u104 Z2062 104),(R Z7354 u28 28),(R u104 Z2062 104),(R u104 Z2062 104)⟩,Z3437⟩,⟨⟨(R u71 Z326 71),(R Z5325 u91 91),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1206,(R Z6839 u28 28),Z1206,Z1206⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7603 u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3677⟩,⟨⟨(R u12 Z561 12),(R (R Z5484 u91 91) u117 117),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u93 Z1581 93),(R Z6949 u28 28),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2623,(R Z7852 u116 116),Z2623,Z2623⟩,Z3884⟩,⟨⟨Z794,(R Z5698 u117 117),Z794,Z794⟩,⟨Z1828,Z7189,Z1828,Z1828⟩,(R (R Z2900 u54 54) u64 64),Z4623⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5201,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1048 u29 29),Z6751,(R Z1048 u29 29),(R Z1048 u29 29)⟩,⟨(R u104 Z2081 104),(R Z7442 u116 116),(R u104 Z2081 104),(R u104 Z2081 104)⟩,Z3501⟩,⟨⟨(R u71 Z362 71),Z5367,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1239 57),(R Z6861 u116 116),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u63 (R u43 Z2418 43) 63),(R Z7728 u116 116),(R u63 (R u43 Z2418 43) 63),(R u63 (R u43 Z2418 43) 63)⟩,Z3775⟩,⟨⟨Z647,(R Z5506 u91 91),Z647,Z647⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z7032 u116 116),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,Z2667,Z4248⟩,⟨⟨(R u1 Z830 1),Z5818,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u104 Z1862 104),Z7214,(R u104 Z1862 104),(R u104 Z1862 104)⟩,(R u121 Z2961 121),(R Z4679 u117 117)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z5243 u117 117),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u118 Z1112 118),Z6782,(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨(R (R u106 Z2186 106) u122 122),Z7473,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,Z3566⟩,⟨⟨(R u65 Z424 65),Z5405,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1328,Z6886,Z1328,Z1328⟩,⟨(R u104 Z2485 104),(R (R Z7766 u28 28) u116 116),(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3823⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5628 u117 117),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1724,Z7069,Z1724,Z1724⟩,(R (R Z2740 u54 54) u61 61),Z4308⟩,⟨⟨Z884,Z5841,Z884,Z884⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z7248 u28 28),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z4929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4964 u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z932,Z6085,Z932,Z932⟩,⟨(R u104 (R u71 Z2010 71) 104),Z7277,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,Z3351⟩,⟨⟨Z296,Z5301,Z296,Z296⟩,⟨(R u71 Z1169 71),Z6814,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u43 (R u12 Z2252 12) 43),(R Z7530 u28 28),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,Z3645⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z5449 u91 91),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z6913,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2576,Z7822,Z2576,Z2576⟩,Z3868⟩,⟨⟨(R u71 Z748 71),(R Z5659 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1797,(R Z7136 u28 28),Z1797,Z1797⟩,Z2848,(R Z4498 u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5033,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1008 84),Z6731,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u104 Z2069 104),(R Z7393 u116 116),(R u104 Z2069 104),(R u104 Z2069 104)⟩,Z3446⟩,⟨⟨(R u71 Z330 71),Z5346,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1213 84),(R Z6844 u28 28),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2334,Z7622,Z2334,Z2334⟩,Z3722⟩,⟨⟨(R Z620 u29 29),(R Z5489 u91 91),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1614,Z6958,Z1614,Z1614⟩,(R Z2635 u59 59),(R Z4062 u91 91)⟩,⟨⟨Z804,(R Z5703 u117 117),Z804,Z804⟩,⟨Z1838,Z7194,Z1838,Z1838⟩,(R u104 Z2914 104),Z4644⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5206,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u93 Z1060 93),Z6756,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u57 (R u43 Z2099 43) 57),(R Z7447 u28 28),(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,Z3522⟩,⟨⟨(R u71 Z366 71),Z5391,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1270 121),Z6866,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z7737 u28 28),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3782⟩,⟨⟨Z657,Z5592,Z657,Z657⟩,⟨(R u65 Z1689 65),Z7038,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2672,Z4271⟩,⟨⟨(R u65 Z847 65),(R Z5824 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1893,Z7220,Z1893,Z1893⟩,(R u62 (R u57 Z2966 57) 62),Z4688⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5252,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1129,Z6786,Z1129,Z1129⟩,⟨(R u43 Z2194 43),(R Z7484 u116 116),(R u43 Z2194 43),(R u43 Z2194 43)⟩,Z3572⟩,⟨⟨(R u65 Z431 65),Z5410,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1340 u94 94) u122 122),Z6890,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z7774 u116 116),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3828⟩,⟨⟨(R u7 Z710 7),Z5633,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u106 Z1740 106),Z7074,(R u106 Z1740 106),(R u106 Z1740 106)⟩,(R u126 (R u118 Z2809 118) 126),(R Z4346 u91 91)⟩,⟨⟨(R u84 Z892 84),(R Z5847 u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u104 Z1951 104),(R Z7253 u28 28),(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z4939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4986,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z943,Z6705,Z943,Z943⟩,⟨(R u71 Z2018 71),Z7289,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3373⟩,⟨⟨(R u7 Z317 7),(R Z5314 u91 91),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1175 71),Z6822,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u106 Z2279 106),(R Z7562 u116 116),(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3658⟩,⟨⟨(R u12 Z547 12),(R Z5456 u91 91),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z6922 u28 28),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2585 u54 54),(R Z7830 u116 116),(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3876⟩,⟨⟨(R u12 Z770 12),Z5685,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R Z1816 u107 107),(R Z7156 u116 116),(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R (R Z2873 u117 117) u127 127),Z4530⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5038 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z6739,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u104 Z2073 104),(R Z7409 u116 116),(R u104 Z2073 104),(R u104 Z2073 104)⟩,Z3456⟩,⟨⟨Z334,Z5350,Z334,Z334⟩,⟨(R u84 Z1221 84),Z6849,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7636,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3738⟩,⟨⟨(R u93 Z628 93),(R Z5494 u91 91),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6985,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2658,Z4114⟩,⟨⟨Z808,Z5732,Z808,Z808⟩,⟨Z1846,(R Z7200 u116 116),Z1846,Z1846⟩,(R u57 Z2937 57),Z4654⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5216 u91 91),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1079,Z6761,Z1079,Z1079⟩,⟨(R u121 Z2126 121),Z7457,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3545⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z5395,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1288,Z6873,Z1288,Z1288⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z7750 u28 28),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3793⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5596,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1698 65),Z7049,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2680,Z4288⟩,⟨⟨(R u65 Z854 65),Z5829,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1908,Z7227,Z1908,Z1908⟩,(R (R (R Z3069 u91 91) u107 107) u127 127),Z4699⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5256,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1139 7),Z6792,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u43 Z2207 43),(R Z7491 u28 28),(R u43 Z2207 43),(R u43 Z2207 43)⟩,Z3578⟩,⟨⟨Z446,(R Z5431 u91 91),Z446,Z446⟩,⟨(R (R Z1364 u28 28) u59 59),Z6894,(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩,⟨(R u57 Z2515 57),Z7781,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3835⟩,⟨⟨(R u7 Z719 7),Z5638,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u106 Z1752 106),Z7079,(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u126 (R u118 Z2816 118) 126),(R Z4362 u91 91)⟩,⟨⟨Z899,Z5855,Z899,Z899⟩,⟨(R u118 (R u104 Z1962 104) 118),Z7258,(R u118 (R u104 Z1962 104) 118),(R u118 (R u104 Z1962 104) 118)⟩,Z3321,Z4945⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27348 ok27348)
