import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s34806 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506547) (lf 828759099599880230) (lf 57349)) (node (lf 125905692565667) (lf 864785693569187884) (lf 125905692565667) (lf 125905692565667)) (node (lf 8560262142083443769540) (lf 1008926169741606998) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1957999) (lf 828743704692031500) (lf 1957999) (lf 1957999))) (node (node (lf 95118293049477) (lf 94565113888779) (lf 8560181059691454447664) (lf 95118293049477)) (node (lf 3288719399) (lf 112155823800372) (lf 3288719399) (lf 3288719399)) (node (lf 6510223433) (lf 138003608666132) (lf 6510223433) (lf 6510223433)) (node (lf 141303956185273) (lf 7674728317161321299980) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 85771907383428) (lf 112159514869836) (lf 999913479639531588) (lf 85771907383428)) (node (lf 9224227824150620029098) (lf 102261695627322) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 120410684874907) (lf 1130534359092019232) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227927) (lf 999913476418306068) (lf 3227927) (lf 3227927))) (node (node (lf 8117414157133615890572) (lf 7527109337371195686940) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 55530505183301) (lf 109958277005384) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108474179749) (lf 16846143672) (lf 128108474179749) (lf 128108474179749)) (node (lf 3293515) (lf 7305649331493499338784) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1204363) (lf 3539325) (lf 8560145025396877279270) (lf 1204363)) (node (lf 7046750245) (lf 981879282807242796) (lf 7046750245) (lf 7046750245)) (node (lf 1679437) (lf 1026940568922259546) (lf 1679437) (lf 1679437)) (node (lf 7449944113) (lf 6272586616372495335436) (lf 7449944113) (lf 7449944113))) (node (node (lf 1695889) (lf 126453166161972) (lf 1071961177267748926) (lf 1695889)) (node (lf 12819226791) (lf 123151745466420) (lf 12819226791) (lf 12819226791)) (node (lf 5839167571) (lf 1130511268676403222) (lf 5839167571) (lf 5839167571)) (node (lf 2105565) (lf 6125012668180596998164) (lf 2105565) (lf 2105565))) (node (node (lf 1777825) (lf 9329000532) (lf 8781623067663315697738) (lf 1777825)) (node (lf 516155) (lf 8486403099391829803072) (lf 516155) (lf 516155)) (node (lf 123160269373598) (lf 1130500274633703462) (lf 123160269373598) (lf 123160269373598)) (node (lf 3326241) (lf 999892585831284758) (lf 3326241) (lf 3326241))) (node (node (lf 14966579351) (lf 8486403079600620503068) (lf 14966579351) (lf 14966579351)) (node (lf 1026930679425286276) (lf 1035937872572366920) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407277777095) (lf 1071961172771455038) (lf 131407277777095) (lf 131407277777095)) (node (lf 3539285) (lf 909828290536620064) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1351813) (lf 918820090991050763) (lf 936849888971980842) (lf 1351813)) (node (lf 6862972516324592599178) (lf 8486511174787770613804) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724033677) (lf 138000118751274) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007267) (lf 7305631306099873546252) (lf 2007267) (lf 2007267))) (node (node (lf 10805715085) (lf 1026922976333217803) (lf 972891881070067792) (lf 10805715085)) (node (lf 864788446912544912) (lf 1117018059967332404) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1540279456911474710) (lf 1130496975293464602) (lf 1540279456911474710) (lf 1540279456911474710)) (node (lf 141303889002688) (lf 8560027921910960783380) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 102815008776339) (lf 1117012562409111563) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115691389105) (lf 981890277923536960) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025113761) (lf 1130507971483648042) (lf 123710025113761) (lf 123710025113761)) (node (lf 3506485) (lf 7305793441184017317910) (lf 3506485) (lf 3506485))) (node (node (lf 15100813471) (lf 9150566931048665137180) (lf 15100813471) (lf 15100813471)) (node (lf 126457260597442) (lf 8486484170782192386124) (lf 126457260597442) (lf 126457260597442)) (node (lf 7047274597) (lf 1130531063107223622) (lf 7047274597) (lf 7047274597)) (node (lf 3408225) (lf 8560181050895361425440) (lf 3408225) (lf 3408225)))) (node (node (node (lf 106507) (lf 94561490010123) (lf 909828291610361904) (lf 106507)) (node (lf 97318390292621) (lf 105558888153140) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448523) (lf 1103509461450686476) (lf 14027448523) (lf 14027448523)) (node (lf 958565) (lf 8560054939110678544396) (lf 958565) (lf 958565))) (node (node (lf 12013707411) (lf 105560230330375) (lf 8560181067388035842110) (lf 12013707411)) (node (lf 4228177943) (lf 900822185827434554) (lf 4228177943) (lf 4228177943)) (node (lf 136904298930377) (lf 1103475377931894816) (lf 136904298930377) (lf 136904298930377)) (node (lf 3260685) (lf 122058139926548) (lf 3260685) (lf 3260685))) (node (node (lf 88521223397525) (lf 136348770959466) (lf 88521223397525) (lf 88521223397525)) (node (lf 4765294659) (lf 1026926275271098432) (lf 4765294659) (lf 4765294659)) (node (lf 7181459491) (lf 1103500667773452336) (lf 7181459491) (lf 7181459491)) (node (lf 3506497) (lf 7010483408616565243930) (lf 3506497) (lf 3506497))) (node (node (lf 11208532131) (lf 1035922479140732972) (lf 11208532131) (lf 11208532131)) (node (lf 128106595147973) (lf 136347495612500) (lf 128106595147973) (lf 128106595147973)) (node (lf 136355080093924) (lf 1103509466550960216) (lf 136355080093924) (lf 136355080093924)) (node (lf 3391851) (lf 882806693040783396) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 548869) (lf 3424633) (lf 855785095410728998) (lf 548869)) (node (lf 1026915284114751620) (lf 900814489246040108) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979607107) (lf 1026943867054456918) (lf 58829979607107) (lf 58829979607107)) (node (lf 909415) (lf 7453151215494289850380) (lf 909415) (lf 909415))) (node (node (lf 6346382602072256233604) (lf 102258474123275) (lf 8560226095687728234544) (lf 6346382602072256233604)) (node (lf 4228243499) (lf 1026932871938015284) (lf 4228243499) (lf 4228243499)) (node (lf 123709085573321) (lf 1130488178931875862) (lf 123709085573321) (lf 123709085573321)) (node (lf 9445854497302812229816) (lf 7674737324360576057356) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10604437650) (lf 1026932874555457612) (lf 1071978770259099716) (lf 10604437650)) (node (lf 9224227823600260169882) (lf 8412724206189379584058) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224362949183415074970) (lf 134702523777060) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195163) (lf 5903651740395191353366) (lf 3195163) (lf 3195163))) (node (node (lf 4228128799) (lf 9150422815860589019164) (lf 4228128799) (lf 4228128799)) (node (lf 97926090784102505085681668) (lf 1026930672914841672) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003056068993060733092) (lf 138004682702958) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3457357) (lf 828753601639006240) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1597587) (lf 3441023) (lf 999907980068044838) (lf 1597587)) (node (lf 162734700544036) (lf 1116987273641623596) (lf 162734700544036) (lf 162734700544036)) (node (lf 44535388872717) (lf 1117012562409242714) (lf 44535388872717) (lf 44535388872717)) (node (lf 202317522337840) (lf 7305604284502109274124) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 1433759) (lf 136348770959412) (lf 122058945527876) (lf 1433759)) (node (lf 1450033) (lf 136347495612468) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 1103496267982045206) (lf 14698569875) (lf 14698569875)) (node (lf 2007229) (lf 7305604288900155785236) (lf 2007229) (lf 2007229))) (node (node (lf 1269787) (lf 119856096297046) (lf 1044957173300133968) (lf 1269787)) (node (lf 864796144299262110) (lf 8043699256020504772672) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1843297) (lf 1130507971215212582) (lf 1843297) (lf 1843297)) (node (lf 3195179) (lf 8560081966206000955414) (lf 3195179) (lf 3195179))) (node (node (lf 53328528793629) (lf 9150503880653881835548) (lf 53328528793629) (lf 53328528793629)) (node (lf 43435608825923) (lf 1008918473160163404) (lf 43435608825923) (lf 43435608825923)) (node (lf 131407143526599) (lf 1103500669115629636) (lf 131407143526599) (lf 131407143526599)) (node (lf 3490135) (lf 1044936279357980704) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13221601413) (lf 85767678558219) (lf 7969849217236121141290) (lf 13221601413)) (node (lf 837765199679471754) (lf 9150611975841031946284) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8117504253868195217548) (lf 1130484879725854732) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023651) (lf 7969732107153134878732) (lf 2023651) (lf 2023651))) (node (node (lf 1450129) (lf 102261695397899) (lf 122060287705176) (lf 1450129)) (node (lf 434227) (lf 7379562422871689527354) (lf 434227) (lf 434227)) (node (lf 66526426882133) (lf 1130511268944838682) (lf 66526426882133) (lf 66526426882133)) (node (lf 3219847) (lf 7969741118750436147220) (lf 3219847) (lf 3219847))) (node (node (lf 8043492070650799079562) (lf 123152416636939) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 141300197744817) (lf 105560230510656) (lf 141300197744817) (lf 141300197744817)) (node (lf 9445746397716005191888) (lf 1130522265135022122) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3424567) (lf 7969885235038023893014) (lf 3424567) (lf 3424567))) (node (node (lf 106113677893777) (lf 8486529180390187106332) (lf 106113677893777) (lf 106113677893777)) (node (lf 44535120453701) (lf 8486511192379956658252) (lf 44535120453701) (lf 44535120453701)) (node (lf 8121032805) (lf 122059347632202) (lf 8121032805) (lf 8121032805)) (node (lf 3539297) (lf 1044957170078908448) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1155211) (lf 864785695783780396) (lf 1044936280431722544) (lf 1155211)) (node (lf 103915728511117) (lf 1035933474257109044) (lf 103915728511117) (lf 103915728511117)) (node (lf 13893198023) (lf 1130491477332590612) (lf 13893198023) (lf 13893198023)) (node (lf 2007269) (lf 8560081960708442816524) (lf 2007269) (lf 2007269))) (node (node (lf 14161207443) (lf 1116998270033264704) (lf 999913479236878398) (lf 14161207443)) (node (lf 16711688377) (lf 900822187169611834) (lf 16711688377) (lf 16711688377)) (node (lf 136354476007624) (lf 138001058627616) (lf 136354476007624) (lf 136354476007624)) (node (lf 3211535) (lf 7674701299961603538964) (lf 3211535) (lf 3211535))) (node (node (lf 86322065875085) (lf 8264916049926136627228) (lf 86322065875085) (lf 86322065875085)) (node (lf 13356277955) (lf 918844280784126024) (lf 13356277955) (lf 13356277955)) (node (lf 15504007363) (lf 1130534360165761072) (lf 15504007363) (lf 15504007363)) (node (lf 3195205) (lf 7969714100451206758426) (lf 3195205) (lf 3195205))) (node (node (lf 11476983971) (lf 7527109346167288709164) (lf 11476983971) (lf 11476983971)) (node (lf 128107668906183) (lf 119853881704532) (lf 128107668906183) (lf 128107668906183)) (node (lf 136355080077512) (lf 130856782831726) (lf 136355080077512) (lf 136355080077512)) (node (lf 3539307) (lf 972878685588357156) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 286739) (lf 3187075) (lf 936849888703545382) (lf 286739)) (node (lf 319523) (lf 900814490588217388) (lf 319523) (lf 319523)) (node (lf 120410416455883) (lf 1035953265466703958) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449960527) (lf 8559955859918876213260) (lf 7449960527) (lf 7449960527))) (node (node (lf 7527046286980775231620) (lf 109955995041803) (lf 8781623053369664536624) (lf 7527046286980775231620)) (node (lf 7449600047) (lf 5772050484) (lf 7449600047) (lf 7449600047)) (node (lf 123709085524113) (lf 1130493676490096662) (lf 123709085524113) (lf 123709085524113)) (node (lf 2056379) (lf 8560199054298754662412) (lf 2056379) (lf 2056379))) (node (node (lf 1777815) (lf 1117004867103031372) (lf 8781587036667273412678) (lf 1777815)) (node (lf 12953559213) (lf 1026922976736215098) (lf 12953559213) (lf 12953559213)) (node (lf 14832853149) (lf 1103496268921569316) (lf 14832853149) (lf 14832853149)) (node (lf 3440925) (lf 7969714098252183502870) (lf 3440925) (lf 3440925))) (node (node (lf 10805829787) (lf 8265006121918684200988) (lf 10805829787) (lf 10805829787)) (node (lf 125907571876035) (lf 8412697192288196706376) (lf 125907571876035) (lf 125907571876035)) (node (lf 61029942616135) (lf 936853183950094398) (lf 61029942616135) (lf 61029942616135)) (node (lf 3244369) (lf 828759099197227040) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1409392645) (lf 85771235328007) (lf 999917875672842278) (lf 1409392645)) (node (lf 58827831877675) (lf 1035922479141011500) (lf 58827831877675) (lf 58827831877675)) (node (lf 1495239061920055308) (lf 9150621011627589025888) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 958563) (lf 999883789067042828) (lf 958563) (lf 958563))) (node (node (lf 1187857) (lf 900822189384204346) (lf 972886383511928902) (lf 1187857)) (node (lf 401453) (lf 119853881704500) (lf 401453) (lf 401453)) (node (lf 12544308436063486623812) (lf 134705073799190) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 9445858999802391134396) (lf 6272613642368306118676) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 85232590831888008332066826) (lf 136347495612427) (lf 1071978771601277016) (lf 85232590831888008332066826)) (node (lf 105565935485086) (lf 918839884214009920) (lf 105565935485086) (lf 105565935485086)) (node (lf 193520556703776) (lf 1130517866820010022) (lf 193520556703776) (lf 193520556703776)) (node (lf 3375405) (lf 936849887629803542) (lf 3375405) (lf 3375405))) (node (node (lf 10625756950164884652048) (lf 1116978477548601372) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 98530627489893313900199942) (lf 1117004865827668044) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266394278) (lf 936857581996605510) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359067) (lf 8560145022098342395936) (lf 3359067) (lf 3359067)))) (node (node (node (lf 188423) (lf 1008892087766876188) (lf 8560226092389193351210) (lf 188423)) (node (lf 24741897609229) (lf 900822184887795764) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898083468) (lf 1103472078054785036) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056403) (lf 7674593209172499939340) (lf 2056403) (lf 2056403))) (node (node (lf 14027202705) (lf 900825483422728203) (lf 130856783380590) (lf 14027202705)) (node (lf 417827) (lf 8043645209526441345082) (lf 417827) (lf 417827)) (node (lf 53332287332425) (lf 1130517866014703642) (lf 53332287332425) (lf 53332287332425)) (node (lf 3350935) (lf 8560054943508725055508) (lf 3350935) (lf 3350935))) (node (node (lf 1286173) (lf 125351439925259) (lf 1286173) (lf 1286173)) (node (lf 141300197695649) (lf 8486484164185122619456) (lf 141300197695649) (lf 141300197695649)) (node (lf 9445746397715736690848) (lf 101166881873968) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3440955) (lf 8560226081394077073430) (lf 3440955) (lf 3440955))) (node (node (lf 15101075617) (lf 9150620974244193681436) (lf 15101075617) (lf 15101075617)) (node (lf 57729796874311) (lf 1035940071595622476) (lf 57729796874311) (lf 57729796874311)) (node (lf 8121032777) (lf 1103500669920936016) (lf 8121032777) (lf 8121032777)) (node (lf 3457381) (lf 8781397866791225835556) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1155085) (lf 94567328809004) (lf 7969849220534656024624) (lf 1155085)) (node (lf 6936768500368374268044) (lf 109956800512052) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040714439) (lf 1103478675661520916) (lf 16040714439) (lf 16040714439)) (node (lf 1693419988130267224) (lf 909828289194442764) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 46732801122323) (lf 109960491614280) (lf 8560262132181328658494) (lf 46732801122323)) (node (lf 34638576050203) (lf 102260353433658) (lf 34638576050203) (lf 34638576050203)) (node (lf 190221619183642) (lf 1130512368859136032) (lf 190221619183642) (lf 190221619183642)) (node (lf 3326223) (lf 7453367392674450538516) (lf 3326223) (lf 3326223))) (node (node (lf 103914654638221) (lf 9150359765465805717532) (lf 103914654638221) (lf 103914654638221)) (node (lf 14161600707) (lf 8486421118188385828936) (lf 14161600707) (lf 14161600707)) (node (lf 57731139018789) (lf 134703329247300) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162439) (lf 8781415875692177211418) (lf 3162439) (lf 3162439))) (node (node (lf 8338730055520019054755) (lf 7379562415175108132908) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027399365) (lf 123152416637012) (lf 14027399365) (lf 14027399365)) (node (lf 1630363545429098570) (lf 1130534363923857512) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3441009) (lf 8560172045895129923620) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 1071957877524906022) (lf 1138821)) (node (lf 15436406946) (lf 8412634126500250615852) (lf 15436406946) (lf 15436406946)) (node (lf 927853687049044106) (lf 1117019159478976598) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16040706222) (lf 7674521151578461880332) (lf 16040706222) (lf 16040706222))) (node (node (lf 81605370723245044590002182) (lf 5637570571) (lf 936853188446388286) (lf 81605370723245044590002182)) (node (lf 16040468655) (lf 126450682986548) (lf 16040468655) (lf 16040468655)) (node (lf 1008921229322190992) (lf 134702523662358) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056413) (lf 7305586274501646270484) (lf 2056413) (lf 2056413))) (node (node (lf 1515669) (lf 119852807913483) (lf 1044957172629045318) (lf 1515669)) (node (lf 4362592315) (lf 1116994970223198266) (lf 4362592315) (lf 4362592315)) (node (lf 123710025195727) (lf 138003608797220) (lf 123710025195727) (lf 123710025195727)) (node (lf 3178785) (lf 7010510428015306260502) (lf 3178785) (lf 3178785))) (node (node (lf 10671579287) (lf 7527172387765978988572) (lf 10671579287) (lf 10671579287)) (node (lf 125907571875973) (lf 1008916274808094792) (lf 125907571875973) (lf 125907571875973)) (node (lf 13208364209916567371846) (lf 138003609010238) (lf 13208364209916567371846) (lf 13208364209916567371846)) (node (lf 3391829) (lf 8781442900588476366880) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4630683653) (lf 837755296490422283) (lf 8781695105466144456742) (lf 4630683653)) (node (lf 90068884532267569981440010) (lf 8486484153190006341676) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121509793849541) (lf 1117018059967381604) (lf 121509793849541) (lf 121509793849541)) (node (lf 679987) (lf 6272613637970259607564) (lf 679987) (lf 679987))) (node (node (lf 3288604689) (lf 102260353220619) (lf 936859785516154954) (lf 3288604689)) (node (lf 106114751766673) (lf 123152416636980) (lf 106114751766673) (lf 106114751766673)) (node (lf 48934106587159) (lf 1130534358420930582) (lf 48934106587159) (lf 48934106587159)) (node (lf 25636487230) (lf 7674566191972782178324) (lf 25636487230) (lf 25636487230))) (node (node (lf 120407194837147) (lf 1026940571136852058) (lf 120407194837147) (lf 120407194837147)) (node (lf 175926223028272) (lf 1008911876090396736) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025212065) (lf 1130531060959739942) (lf 123710025212065) (lf 123710025212065)) (node (lf 3375413) (lf 1071957876451164182) (lf 3375413) (lf 3375413))) (node (node (lf 10625756967207516209168) (lf 85769021210652) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 98531217821735768159698950) (lf 1035940071327055948) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870067985174806694) (lf 122059079196742) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490139) (lf 999906880153747488) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1646725) (lf 85769020735499) (lf 1071978768514269226) (lf 1646725)) (node (lf 1351106279510458380) (lf 1116994970222805044) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7449747535) (lf 1130507969470382092) (lf 7449747535) (lf 7449747535)) (node (lf 1728691) (lf 7231889365801174908940) (lf 1728691) (lf 1728691))) (node (node (lf 1812127763) (lf 981890277923356683) (lf 7969876249829001691198) (lf 1812127763)) (node (lf 1387172460461703188) (lf 864793390150582330) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 12691792317210438565960) (lf 1130534358689366042) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3383707) (lf 8560081965106489327636) (lf 3383707) (lf 3383707))) (node (node (lf 18143888187405) (lf 126450951569419) (lf 18143888187405) (lf 18143888187405)) (node (lf 9445602264933595480224) (lf 8486511185782886891584) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7181475939) (lf 1103489672657010736) (lf 7181475939) (lf 7181475939)) (node (lf 3350935) (lf 6051252716781923729434) (lf 3350935) (lf 3350935))) (node (node (lf 2885984291) (lf 94563637559340) (lf 2885984291) (lf 2885984291)) (node (lf 57730333745221) (lf 123151745466452) (lf 57730333745221) (lf 57730333745221)) (node (lf 136904835916005) (lf 1103509466014089296) (lf 136904835916005) (lf 136904835916005)) (node (lf 3408231) (lf 828759099465662500) (lf 3408231) (lf 3408231)))) (node (node (node (lf 81000834017446539126980612) (lf 1008900883859898412) (lf 7674728336952530599984) (lf 81000834017446539126980612)) (node (lf 8707709974640019669132) (lf 1026930672914726964) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510223439) (lf 1103490770289606676) (lf 6510223439) (lf 6510223439)) (node (lf 141303956299961) (lf 7305766414088694906892) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10182981046450943836164) (lf 1035937874786959432) (lf 7674737355146901635140) (lf 10182981046450943836164)) (node (lf 1414162721943142426) (lf 102261695610938) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122610379350219) (lf 122056529059872) (lf 122610379350219) (lf 122610379350219)) (node (lf 3277077) (lf 7674737328758622568468) (lf 3277077) (lf 3277077))) (node (node (lf 8117288054694580748428) (lf 1026906483658752028) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1613893) (lf 981894675970031688) (lf 1613893) (lf 1613893)) (node (lf 13134604255219358924836) (lf 134704134553680) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3342663) (lf 1044936278955327514) (lf 3342663) (lf 3342663))) (node (node (lf 3557138469) (lf 8043645201829859950636) (lf 3557138469) (lf 3557138469)) (node (lf 128107668971721) (lf 1117018059967332436) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906676941) (lf 6051198665889813790732) (lf 15906676941) (lf 15906676941)) (node (lf 3359091) (lf 6494019617145101828134) (lf 3359091) (lf 3359091)))))) (node (node (node (node (node (lf 90117) (lf 3252619) (lf 7453277330577507614758) (lf 90117)) (node (lf 125905692565637) (lf 9150449846254446313516) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663051) (lf 1035947767908483158) (lf 1663051) (lf 1663051)) (node (lf 7449960551) (lf 7010429357724455305228) (lf 7449960551) (lf 7449960551))) (node (node (lf 112710479093893) (lf 94567328989228) (lf 8781541988576371720240) (lf 112710479093893)) (node (lf 4228259887) (lf 112155958018100) (lf 4228259887) (lf 4228259887)) (node (lf 101553310987325458780586000) (lf 1103509461987557396) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 136904835801273) (lf 7969876222341210996748) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1237015) (lf 981896874993221643) (lf 8560226106682844512324) (lf 1237015)) (node (lf 9224227824150620029082) (lf 1116994970223034426) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029675210) (lf 1130494776941264932) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3277079) (lf 8560226080294565445652) (lf 3277079) (lf 3277079))) (node (node (lf 1302559) (lf 8043618171436002656284) (lf 1302559) (lf 1302559)) (node (lf 55531042054213) (lf 1117002666804412488) (lf 55531042054213) (lf 55531042054213)) (node (lf 130307497435301) (lf 134705745166440) (lf 130307497435301) (lf 130307497435301)) (node (lf 3342667) (lf 7674584212968361459744) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1335435) (lf 3359103) (lf 8781505954281794551846) (lf 1335435)) (node (lf 7046832167) (lf 1008900880974118956) (lf 7046832167) (lf 7046832167)) (node (lf 44535388921925) (lf 9150612001129799385178) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449747505) (lf 828747003226963980) (lf 7449747505) (lf 7449747505))) (node (node (lf 1302667) (lf 7113965579) (lf 891820490707484740) (lf 1302667)) (node (lf 16040452263) (lf 125351037157428) (lf 16040452263) (lf 16040452263)) (node (lf 6107603027) (lf 1103490770423824406) (lf 6107603027) (lf 6107603027)) (node (lf 2105533) (lf 6272586620770541846548) (lf 2105533) (lf 2105533))) (node (node (lf 14564139169) (lf 136347495596043) (lf 999917878491414608) (lf 14564139169)) (node (lf 516127) (lf 900825485704495168) (lf 516127) (lf 516127)) (node (lf 1008928926708908190) (lf 101166210785318) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3408169) (lf 828759098526138390) (lf 3408169) (lf 3408169))) (node (node (lf 14966841503) (lf 9150485866255372320796) (lf 14966841503) (lf 14966841503)) (node (lf 1026932878448541828) (lf 9150620998433449492552) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407277777063) (lf 1130534361105285182) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359063) (lf 936849888300892192) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1613957) (lf 918820095219302428) (lf 1044936280029069354) (lf 1613957)) (node (lf 783720904639398026) (lf 1008900881645305900) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 130306155323533) (lf 138001460928574) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007251) (lf 7674566187574735667212) (lf 2007251) (lf 2007251))) (node (node (lf 11879456909) (lf 1026922978950807610) (lf 122059750834256) (lf 11879456909)) (node (lf 105564995960976) (lf 126450951569460) (lf 105564995960976) (lf 105564995960976)) (node (lf 1777753) (lf 1130500273828397082) (lf 1777753) (lf 1777753)) (node (lf 3162371) (lf 828753600833699860) (lf 3162371) (lf 3162371))) (node (node (lf 120409073901723) (lf 1117012563684425818) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115691389089) (lf 1008911876090413120) (lf 106115691389089) (lf 106115691389089)) (node (lf 141302345490593) (lf 1130512369530224682) (lf 141302345490593) (lf 141302345490593)) (node (lf 3522869) (lf 7674728322658879438870) (lf 3522869) (lf 3522869))) (node (node (lf 10805813393) (lf 8412724189696705167388) (lf 10805813393) (lf 10805813393)) (node (lf 126457663258823) (lf 981896876067078220) (lf 126457663258823) (lf 126457663258823)) (node (lf 8121032807) (lf 1130534361642156102) (lf 8121032807) (lf 8121032807)) (node (lf 3440993) (lf 7969930276531855818784) (lf 3440993) (lf 3440993)))) (node (node (node (lf 221195) (lf 837764092583575563) (lf 936849889374634032) (lf 221195)) (node (lf 95119232770189) (lf 981890277923356724) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448519) (lf 1130534357749841932) (lf 14027448519) (lf 14027448519)) (node (lf 958549) (lf 828759097855049740) (lf 958549) (lf 958549))) (node (node (lf 14161191059) (lf 105560230330379) (lf 8781541996272953114686) (lf 14161191059)) (node (lf 170428463464486) (lf 8265042167208377647162) (lf 170428463464486) (lf 170428463464486)) (node (lf 15101272265) (lf 1130496975696117792) (lf 15101272265) (lf 15101272265)) (node (lf 3293453) (lf 1044936278552674324) (lf 3293453) (lf 3293453))) (node (node (lf 88521223397517) (lf 774704901304713244) (lf 88521223397517) (lf 88521223397517)) (node (lf 5033730115) (lf 1035933474525855808) (lf 5033730115) (lf 5033730115)) (node (lf 15504023779) (lf 138003608895536) (lf 15504023779) (lf 15504023779)) (node (lf 3522881) (lf 7231844337501482516506) (lf 3522881) (lf 3522881))) (node (node (lf 11476967587) (lf 94565113954348) (lf 11476967587) (lf 11476967587)) (node (lf 13490512069) (lf 1008926169741606996) (lf 13490512069) (lf 13490512069)) (node (lf 128108541542600) (lf 1103512765085892696) (lf 128108541542600) (lf 128108541542600)) (node (lf 3441003) (lf 891813892295540772) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 155655) (lf 3449251) (lf 882806693175001126) (lf 155655)) (node (lf 125355399856260) (lf 8043681230626878980140) (lf 125355399856260) (lf 125355399856260)) (node (lf 99739700883462732043010058) (lf 1035951066443415638) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 909391) (lf 7674512144379207122956) (lf 909391) (lf 909391))) (node (node (lf 7526974222789667537028) (lf 102263909990452) (lf 8781587024572645507120) (lf 7526974222789667537028)) (node (lf 7449468971) (lf 1035940071326974004) (lf 7449468971) (lf 7449468971)) (node (lf 123709085556937) (lf 1103469879702585366) (lf 123709085556937) (lf 123709085556937)) (node (lf 9187586568371679461560) (lf 7969885229540465754124) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1237141) (lf 1035940073810214988) (lf 8781560015069509140550) (lf 1237141)) (node (lf 12953559227) (lf 8486511182484352008250) (lf 12953559227) (lf 12953559227)) (node (lf 9224371956382669815962) (lf 138001058660388) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244315) (lf 6051225692985136201750) (lf 3244315) (lf 3244315))) (node (node (lf 2080595991) (lf 7379562406379015110684) (lf 2080595991) (lf 2080595991)) (node (lf 97926681079912863791333380) (lf 1035937872303800392) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074083391570215076) (lf 1130511271360757822) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3490125) (lf 7305658338692754096160) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597603) (lf 3473791) (lf 7969930279830390702118) (lf 1597603)) (node (lf 162734700625958) (lf 981879282807259180) (lf 162734700625958) (lf 162734700625958)) (node (lf 1495239061920104516) (lf 1026943867457142880) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1657385142991847472) (lf 7453178237092054122508) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 1695903) (lf 864793387331960843) (lf 1044942878038360132) (lf 1695903)) (node (lf 4362477615) (lf 1008926169741606964) (lf 4362477615) (lf 4362477615)) (node (lf 119860928987282) (lf 1130517865746268182) (lf 119860928987282) (lf 119860928987282)) (node (lf 1941725) (lf 7674539170375017906196) (lf 1941725) (lf 1941725))) (node (node (lf 50031738724379) (lf 123151745466379) (lf 1071978771064406096) (lf 50031738724379)) (node (lf 105565935583406) (lf 8265060184905422045248) (lf 105565935583406) (lf 105565935583406)) (node (lf 53332287299617) (lf 1130511269750145062) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244331) (lf 8781442895090918227990) (lf 3244331) (lf 3244331))) (node (node (lf 53328528777233) (lf 1026906483659014172) (lf 53328528777233) (lf 53328528777233)) (node (lf 47833655337027) (lf 1026932871938080844) (lf 47833655337027) (lf 47833655337027)) (node (lf 135805726941383) (lf 134705074176068) (lf 135805726941383) (lf 135805726941383)) (node (lf 3178841) (lf 7305766425083811184672) (lf 3178841) (lf 3178841)))) (node (node (node (lf 11074183301) (lf 85771235803164) (lf 8781505956480817807402) (lf 11074183301)) (node (lf 1417261) (lf 9150620983040286703660) (lf 1417261) (lf 1417261)) (node (lf 8707800064226900869260) (lf 1130485979237498892) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023635) (lf 8560027917512914272268) (lf 2023635) (lf 2023635))) (node (node (lf 1712273) (lf 102263910383674) (lf 1044953873154637912) (lf 1712273)) (node (lf 3959857203) (lf 7527136375461634375738) (lf 3959857203) (lf 3959857203)) (node (lf 53332287348809) (lf 1130512368456482842) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227907) (lf 8560036929110215540756) (lf 3227907) (lf 3227907))) (node (node (lf 8043618172539944263818) (lf 123154631311456) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115557171377) (lf 1116998268757917760) (lf 106115557171377) (lf 106115557171377)) (node (lf 8302034753247350751392) (lf 138003608846378) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3522871) (lf 8560181045397803286550) (lf 3522871) (lf 3522871))) (node (node (lf 123705863938193) (lf 1026906484061798428) (lf 123705863938193) (lf 123705863938193)) (node (lf 48933166964805) (lf 1008918473831350348) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047258185) (lf 134705074225226) (lf 7047258185) (lf 7047258185)) (node (lf 3375461) (lf 828753601907441700) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1269899) (lf 900814488306286599) (lf 1071957878195994672) (lf 1269899)) (node (lf 130304007577741) (lf 105560230330420) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966972619) (lf 1103472078591655956) (lf 14966972619) (lf 14966972619)) (node (lf 16712130791) (lf 8781442889593360089100) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013756563) (lf 918844280247222279) (lf 8560226103384309628990) (lf 12013756563)) (node (lf 16644571321) (lf 8265060181606887161914) (lf 16644571321) (lf 16644571321)) (node (lf 1794139) (lf 1130507970812559392) (lf 1794139) (lf 1794139)) (node (lf 3244303) (lf 7969849205141493235732) (lf 3244303) (lf 3244303))) (node (node (lf 103914386186381) (lf 8412490002516081475612) (lf 103914386186381) (lf 103914386186381)) (node (lf 13624713411) (lf 918844280918343752) (lf 13624713411) (lf 13624713411)) (node (lf 15504007331) (lf 104465953628222) (lf 15504007331) (lf 15504007331)) (node (lf 3227973) (lf 6125057707475405668378) (lf 3227973) (lf 3227973))) (node (node (lf 12013854883) (lf 837764094328520748) (lf 12013854883) (lf 12013854883)) (node (lf 14564270279) (lf 1117012562409111636) (lf 14564270279) (lf 14564270279)) (node (lf 61030076801099) (lf 138004683014254) (lf 61030076801099) (lf 61030076801099)) (node (lf 3285391) (lf 122058140057636) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548883) (lf 3219847) (lf 972878685722574886) (lf 548883)) (node (lf 843815) (lf 918828887621337132) (lf 843815) (lf 843815)) (node (lf 120410282221763) (lf 125351439925334) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040902862) (lf 8781316788803793485836) (lf 16040902862) (lf 16040902862))) (node (node (lf 253969) (lf 109960491499572) (lf 1071978768916922416) (lf 253969)) (node (lf 11879702699) (lf 119852807913524) (lf 11879702699) (lf 11879702699)) (node (lf 1008921229322191048) (lf 1130494776001740822) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3113076) (lf 7969930265536739541004) (lf 3113076) (lf 3113076))) (node (node (lf 1319061) (lf 5772050439) (lf 999917877820325958) (lf 1319061)) (node (lf 12953559197) (lf 9150611983537613340730) (lf 12953559197) (lf 12953559197)) (node (lf 15101305037) (lf 1130517866685792292) (lf 15101305037) (lf 15101305037)) (node (lf 3473693) (lf 8560009908611962896406) (lf 3473693) (lf 3473693))) (node (node (lf 10805829783) (lf 8412580074508629049372) (lf 10805829783) (lf 10805829783)) (node (lf 125907840311491) (lf 981894677043822664) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029942616103) (lf 1130517868430622782) (lf 61029942616103) (lf 61029942616103)) (node (lf 3260753) (lf 7305703374689027883040) (lf 3260753) (lf 3260753)))) (node (node (node (lf 2483134469) (lf 774704900767711243) (lf 8781623047872106397734) (lf 2483134469)) (node (lf 90067113590792198824411146) (lf 94565114232876) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724082885) (lf 1117015860944126048) (lf 114912724082885) (lf 114912724082885)) (node (lf 958547) (lf 8559982881516640485388) (lf 958547) (lf 958547))) (node (node (lf 2214731789) (lf 918836583665713163) (lf 122059079745606) (lf 2214731789)) (node (lf 4362477613) (lf 1117012562409111604) (lf 4362477613) (lf 4362477613)) (node (lf 12544308436063486623764) (lf 138003608682518) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3129454) (lf 828750302298767380) (lf 3129454) (lf 3129454))) (node (node (lf 85232590957989897477251082) (lf 136348770959446) (lf 8781695132953935151192) (lf 85232590957989897477251082)) (node (lf 105015844126878) (lf 9150503900445091135552) (lf 105015844126878) (lf 105015844126878)) (node (lf 1585320401054597152) (lf 1103500667102363686) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3391789) (lf 972878684648833046) (lf 3391789) (lf 3391789))) (node (node (lf 10625756967207516225564) (lf 1008892084881113116) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 98531217785703672605851654) (lf 981896874993303628) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8781695141208057757862) (lf 1103496271203270726) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3391835) (lf 7305793446681575456800) (lf 3391835) (lf 3391835)))) (node (node (node (lf 319495) (lf 1026906483658555403) (lf 8781587021274110623786) (lf 319495)) (node (lf 26941055082509) (lf 1008908577555300404) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 1130493675819008012) (lf 1695823) (lf 1695823)) (node (lf 2056371) (lf 7969741114352389636108) (lf 2056371) (lf 2056371))) (node (node (lf 1204243) (lf 918839882200645643) (lf 1071984267011932264) (lf 1204243)) (node (lf 12550824099) (lf 8265006138411358617658) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769429) (lf 138003608715290) (lf 66526963769429) (lf 66526963769429)) (node (lf 3449251) (lf 828759098391920660) (lf 3449251) (lf 3449251))) (node (node (lf 18143888236565) (lf 125353654567012) (lf 18143888236565) (lf 18143888236565)) (node (lf 7121298999747529801888) (lf 981890278997311552) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 9445746396616225063072) (lf 134702523875376) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3473723) (lf 8781587010278994346006) (lf 3473723) (lf 3473723))) (node (node (lf 8265006124671624773776) (lf 1116978477548781596) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 57730333745223) (lf 9150621000632472748108) (lf 57730333745223) (lf 57730333745223)) (node (lf 991337) (lf 122059750285392) (lf 991337) (lf 991337)) (node (lf 3506533) (lf 828755800930730020) (lf 3506533) (lf 3506533)))) (node (node (node (lf 42334217805837) (lf 94567328825388) (lf 999903582692556848) (lf 42334217805837)) (node (lf 8707709976289488486564) (lf 109956934729780) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040845519) (lf 134702523645972) (lf 16040845519) (lf 16040845519)) (node (lf 206716307144808) (lf 936849886958714892) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 46732801187861) (lf 981894675969933323) (lf 8781623061066245931070) (lf 46732801187861)) (node (lf 1414164371814629418) (lf 1008908577555513402) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 190221619118106) (lf 1130514567882424352) (lf 190221619118106) (lf 190221619118106)) (node (lf 3178773) (lf 7674728321559367811092) (lf 3178773) (lf 3178773))) (node (node (lf 121506840682637) (lf 864776894657495068) (lf 121506840682637) (lf 121506840682637)) (node (lf 15235342531) (lf 918844282260521032) (lf 15235342531) (lf 15235342531)) (node (lf 13134604255219359170628) (lf 134703463465030) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3211591) (lf 7969786158045244817434) (lf 3211591) (lf 3211591))) (node (node (lf 1351717) (lf 7527136367765052981292) (lf 1351717) (lf 1351717)) (node (lf 128107668906181) (lf 1117015860944044116) (lf 128107668906181) (lf 128107668906181)) (node (lf 1630363545429098538) (lf 5534689831825006821388) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3457393) (lf 7969930278730879074340) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1204357) (lf 3441021) (lf 7305766428382346068006) (lf 1204357)) (node (lf 15436464295) (lf 8486421102795223040044) (lf 15436464295) (lf 15436464295)) (node (lf 981897982156300426) (lf 136347495776342) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 131407076245678) (lf 7969669056758351577100) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1187979) (lf 5771788299) (lf 972881985465417790) (lf 1187979)) (node (lf 11745452199) (lf 7114227764) (lf 11745452199) (lf 11745452199)) (node (lf 1008921229322158224) (lf 138001058545686) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2056381) (lf 7674521155976508391444) (lf 2056381) (lf 2056381))) (node (node (lf 1777813) (lf 123154631229524) (lf 1071978770393317446) (lf 1777813)) (node (lf 4362592315) (lf 7527172407557188288576) (lf 4362592315) (lf 4362592315)) (node (lf 123710025195679) (lf 1103509463061299236) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211553) (lf 7305658333195195957270) (lf 3211553) (lf 3211553))) (node (node (lf 12819095707) (lf 900805693018800156) (lf 12819095707) (lf 12819095707)) (node (lf 125907840311429) (lf 9150593976835685220424) (lf 125907840311429) (lf 125907840311429)) (node (lf 13208364209916567371814) (lf 1044939575007182910) (lf 13208364209916567371814) (lf 13208364209916567371814)) (node (lf 3424597) (lf 855785095008075808) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4630814725) (lf 864776894657298443) (lf 828759099868315690) (lf 4630814725)) (node (lf 102816082665643) (lf 981879283881033772) (lf 102816082665643) (lf 102816082665643)) (node (lf 112713566560397) (lf 1117019159479009382) (lf 112713566560397) (lf 112713566560397)) (node (lf 1666395640378834994) (lf 828750301761896460) (lf 1666395640378834994) (lf 1666395640378834994))) (node (node (lf 5436088337) (lf 102263910219834) (lf 122059348181066) (lf 5436088337)) (node (lf 864788446912544912) (lf 1117015860944044084) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48934106488855) (lf 1130491477735243802) (lf 48934106488855) (lf 48934106488855)) (node (lf 17249018081) (lf 7969714097152671875092) (lf 17249018081) (lf 17249018081))) (node (node (lf 102814874558611) (lf 1035947770391609434) (lf 102814874558611) (lf 102814874558611)) (node (lf 175926223028256) (lf 1035933474257272896) (lf 175926223028256) (lf 175926223028256)) (node (lf 123710025179345) (lf 1130534359494672422) (lf 123710025179345) (lf 123710025179345)) (node (lf 3391797) (lf 7969849206241004863510) (lf 3391797) (lf 3391797))) (node (node (lf 10805829789) (lf 1116978477548617756) (lf 10805829789) (lf 10805829789)) (node (lf 127007486189767) (lf 1117004865827684428) (lf 127007486189767) (lf 127007486189767)) (node (lf 1908841) (lf 134705074192454) (lf 1908841) (lf 1908841)) (node (lf 3539291) (lf 8560172043696106668064) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1646737) (lf 85771235967004) (lf 855785096081817648) (lf 1646737)) (node (lf 1351104630041640972) (lf 900825483422728244) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5302214727) (lf 1130514566540247052) (lf 5302214727) (lf 5302214727)) (node (lf 9224480056518695862450) (lf 7453250294686092181516) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5570224147) (lf 1008911876090232843) (lf 7674737351848366751806) (lf 5570224147)) (node (lf 11363716796102272647188) (lf 9150449853951027707962) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12691900403601495457864) (lf 1103472079396962336) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3178765) (lf 855785094202769428) (lf 3178765) (lf 3178765))) (node (node (lf 1279039888305635340) (lf 126453166194790) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 9445602264933327044768) (lf 1008911876761583680) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7181492323) (lf 1130512369932877872) (lf 7181492323) (lf 7181492323)) (node (lf 3408193) (lf 6125039693076896153626) (lf 3408193) (lf 3408193))) (node (node (lf 2886000675) (lf 94563771777068) (lf 2886000675) (lf 2886000675)) (node (lf 57730333810761) (lf 125351037157460) (lf 57730333810761) (lf 57730333810761)) (node (lf 128108608659657) (lf 1071971068376105040) (lf 128108608659657) (lf 128108608659657)) (node (lf 3424615) (lf 7674638258362913259556) (lf 3424615) (lf 3424615)))) (node (node (node (lf 95118293082253) (lf 1026915279751708683) (lf 7969876242132420296752) (lf 95118293082253)) (node (lf 8707709976289488437388) (lf 1035937872303685684) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53331750395977) (lf 936830094205911060) (lf 53331750395977) (lf 53331750395977)) (node (lf 136905775456473) (lf 7453340366678639755276) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10182981059645083369476) (lf 109958276907019) (lf 7969885260326791331908) (lf 10182981059645083369476)) (node (lf 105015911276699) (lf 1116994970223018042) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245066955) (lf 134705073881120) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326229) (lf 7969885233938512265236) (lf 3326229) (lf 3326229))) (node (node (lf 8117414157133615939732) (lf 1035913683047710748) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 42336097181763) (lf 1008916274136907848) (lf 42336097181763) (lf 42336097181763)) (node (lf 128108474425541) (lf 138002669437008) (lf 128108474425541) (lf 128108474425541)) (node (lf 3162443) (lf 7969885237237047148570) (lf 3162443) (lf 3162443))) (node (node (lf 6778363941) (lf 8265006130714777223212) (lf 6778363941) (lf 6778363941)) (node (lf 14564335817) (lf 126450951569492) (lf 14564335817) (lf 14564335817)) (node (lf 15906676909) (lf 6124985642184786214924) (lf 15906676909) (lf 15906676909)) (node (lf 3391859) (lf 828755801064947750) (lf 3391859) (lf 3391859)))))) (node (node (node (node (node (lf 155653) (lf 3375481) (lf 7969786164642314584102) (lf 155653)) (node (lf 94569074278532) (lf 7527172396562072010796) (lf 94569074278532) (lf 94569074278532)) (node (lf 58829979623499) (lf 119853881704534) (lf 58829979623499) (lf 58829979623499)) (node (lf 909419) (lf 7231790286609372577804) (lf 909419) (lf 909419))) (node (node (lf 112711552835717) (lf 1116987273641295883) (lf 8781560002974881234992) (lf 112711552835717)) (node (lf 7449485359) (lf 981896874993221684) (lf 7449485359) (lf 7449485359)) (node (lf 114912858317001) (lf 1130531059751780372) (lf 114912858317001) (lf 114912858317001)) (node (lf 9445854497302812360920) (lf 8560172032700990390284) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 5838659603) (lf 1008918473160097803) (lf 999917877686108228) (lf 5838659603)) (node (lf 9224227824150619963546) (lf 981886980462428218) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956933029675162) (lf 1130496975964553252) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326231) (lf 8781587009179482718228) (lf 3326231) (lf 3326231))) (node (node (lf 2214846491) (lf 8264979100320919928860) (lf 2214846491) (lf 2214846491)) (node (lf 55531042086981) (lf 981894675970048072) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074085041039229124) (lf 130854232694894) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3375437) (lf 7969732118148251156512) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1597579) (lf 3383707) (lf 7674737338654227218470) (lf 1597579)) (node (lf 7046832165) (lf 1035922479140995116) (lf 7046832165) (lf 7046832165)) (node (lf 44535388921869) (lf 1035947768177016922) (lf 44535388921869) (lf 44535388921869)) (node (lf 7047094321) (lf 7010456379322219577356) (lf 7047094321) (lf 7047094321))) (node (node (lf 1433739) (lf 136347495333895) (lf 909834889216999492) (lf 1433739)) (node (lf 16040583343) (lf 126450683002932) (lf 16040583343) (lf 16040583343)) (node (lf 6107619411) (lf 1130512368188047382) (lf 6107619411) (lf 6107619411)) (node (lf 2007277) (lf 828747003763834900) (lf 2007277) (lf 2007277))) (node (node (lf 1777849) (lf 136348770959444) (lf 8560262142076933308496) (lf 1777849)) (node (lf 106115691405487) (lf 918839882737614912) (lf 106115691405487) (lf 106115691405487)) (node (lf 123160269275294) (lf 134702523793446) (lf 123160269275294) (lf 123160269275294)) (node (lf 3424553) (lf 7674638250666331865110) (lf 3424553) (lf 3424553))) (node (node (lf 8191210140627843104918) (lf 8486421093999130017820) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1026932878649892996) (lf 1117002666804592712) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 135805324288199) (lf 1103490773510832196) (lf 135805324288199) (lf 135805324288199)) (node (lf 3408215) (lf 972878685319921696) (lf 3408215) (lf 3408215)))) (node (node (node (lf 10000375941) (lf 85767544340491) (lf 1071957877793341482) (lf 10000375941)) (node (lf 837765199746654346) (lf 9150593961442522431532) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 121509793800333) (lf 16846143605) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007219) (lf 7969714092754625363980) (lf 2007219) (lf 2007219))) (node (node (lf 14026940557) (lf 1035930178205564986) (lf 1044949475108126800) (lf 14026940557)) (node (lf 105564995944592) (lf 1117019159478976564) (lf 105564995944592) (lf 105564995944592)) (node (lf 53332287348821) (lf 138001058578458) (lf 53332287348821) (lf 53332287348821)) (node (lf 3187075) (lf 7305658332095684329492) (lf 3187075) (lf 3187075))) (node (node (lf 120409073868947) (lf 1026943867054456843) (lf 120409073868947) (lf 120409073868947)) (node (lf 141300197744825) (lf 1026926274868330560) (lf 141300197744825) (lf 141300197744825)) (node (lf 123709890896033) (lf 1130514568553513002) (lf 123709890896033) (lf 123709890896033)) (node (lf 3359031) (lf 8560172038198548529174) (lf 3359031) (lf 3359031))) (node (node (lf 12953329821) (lf 8486511165991677591580) (lf 12953329821) (lf 12953329821)) (node (lf 126457663250626) (lf 9150566957436944203852) (lf 126457663250626) (lf 126457663250626)) (node (lf 7047274569) (lf 936859781019861066) (lf 7047274569) (lf 7047274569)) (node (lf 3490145) (lf 8781587015776552484896) (lf 3490145) (lf 3490145)))) (node (node (node (lf 352267) (lf 837764098019508268) (lf 972878686393663536) (lf 352267)) (node (lf 103915460059277) (lf 1008911876090232884) (lf 103915460059277) (lf 103915460059277)) (node (lf 14966989007) (lf 1130485979774369812) (lf 14966989007) (lf 14966989007)) (node (lf 958517) (lf 7305703363693911605260) (lf 958517) (lf 958517))) (node (node (lf 10403111059) (lf 105562445267008) (lf 7969903271426765963326) (lf 10403111059)) (node (lf 170428463464470) (lf 8412616119798322495546) (lf 170428463464470) (lf 170428463464470)) (node (lf 16711950553) (lf 1130500274231050272) (lf 16711950553) (lf 16711950553)) (node (lf 3326221) (lf 1071957876316946452) (lf 3326221) (lf 3326221))) (node (node (lf 103914654638235) (lf 7084324429206577840156) (lf 103914654638235) (lf 103914654638235)) (node (lf 5570601027) (lf 9150620994035402981440) (lf 5570601027) (lf 5570601027)) (node (lf 15369789635) (lf 1103509463866605616) (lf 15369789635) (lf 15369789635)) (node (lf 3547567) (lf 7305631313796454940698) (lf 3547567) (lf 3547567))) (node (node (lf 12013838499) (lf 1116987273641361452) (lf 12013838499) (lf 12013838499)) (node (lf 128107132035271) (lf 1026940568519524436) (lf 128107132035271) (lf 128107132035271)) (node (lf 1117020816129425608) (lf 134705745477736) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3457387) (lf 909828290805055524) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 155659) (lf 3473785) (lf 891813892429758502) (lf 155659)) (node (lf 125355869642884) (lf 8265042159511796252716) (lf 125355869642884) (lf 125355869642884)) (node (lf 99740291179273090748661770) (lf 123152416637014) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 909359) (lf 7969660049559096819724) (lf 909359) (lf 909359))) (node (node (lf 7527046280383705464964) (lf 105557411659787) (lf 999917876343930928) (lf 7527046280383705464964)) (node (lf 4228243495) (lf 112157300195380) (lf 4228243495) (lf 4228243495)) (node (lf 114912724066449) (lf 1130491477466808342) (lf 114912724066449) (lf 114912724066449)) (node (lf 9445854496202495295672) (lf 8560181039900245147660) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1319063) (lf 112157300195339) (lf 7969930297422576746566) (lf 1319063)) (node (lf 12685107373) (lf 1008908578226700346) (lf 12685107373) (lf 12685107373)) (node (lf 15101305051) (lf 1130507971080994852) (lf 15101305051) (lf 15101305051)) (node (lf 3277083) (lf 999883789738131478) (lf 3277083) (lf 3277083))) (node (node (lf 4228112411) (lf 864776896133988380) (lf 4228112411) (lf 4228112411)) (node (lf 97926681115941660810297348) (lf 109958277021768) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074085041038983332) (lf 1130512370872401982) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3178833) (lf 7674593220167616217120) (lf 3178833) (lf 3178833)))) (node (node (node (lf 873787397950750852) (lf 3506559) (lf 8560226090190170095654) (lf 873787397950750852)) (node (lf 162734700625956) (lf 1008900880974135340) (lf 162734700625956) (lf 162734700625956)) (node (lf 1495239061920104460) (lf 9150612004428334268512) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 202317522141232) (lf 7674539165976971395084) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 1695919) (lf 864793392365174842) (lf 1071964475802632260) (lf 1695919)) (node (lf 4362477615) (lf 1026940568519524404) (lf 4362477615) (lf 4362477615)) (node (lf 46734814781461) (lf 1103500666028621846) (lf 46734814781461) (lf 46734814781461)) (node (lf 1941693) (lf 7969687075554907602964) (lf 1941693) (lf 1941693))) (node (node (lf 50031738740763) (lf 7114244107) (lf 8781695128555888640080) (lf 50031738740763)) (node (lf 105565935583390) (lf 8412634137495366893632) (lf 105565935583390) (lf 105565935583390)) (node (lf 193520556769360) (lf 1130512369261789222) (lf 193520556769360) (lf 193520556769360)) (node (lf 3309867) (lf 855785094336987158) (lf 3309867) (lf 3309867))) (node (node (lf 53330676293661) (lf 1035913683047972892) (lf 53330676293661) (lf 53330676293661)) (node (lf 47834058006599) (lf 1035940071327039564) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407143297191) (lf 1103509465208782916) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277145) (lf 7969849211738563002400) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13221666949) (lf 981870486713761803) (lf 8560181056392919564330) (lf 13221666949)) (node (lf 26941055131685) (lf 1116987273641803820) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898132620) (lf 1130488178260787212) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023603) (lf 828753600296828940) (lf 2023603) (lf 2023603))) (node (node (lf 11879587985) (lf 1116994970222805003) (lf 1071975470918910040) (lf 11879587985)) (node (lf 3557187619) (lf 864793388674187322) (lf 3557187619) (lf 3557187619)) (node (lf 66526963769431) (lf 1130514567479771162) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260675) (lf 7674611227969055965204) (lf 3260675) (lf 3260675))) (node (node (lf 8043618171440365453450) (lf 1117015860944044043) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115288670369) (lf 8265123235300205346880) (lf 106115288670369) (lf 106115288670369)) (node (lf 9445746397716005191840) (lf 1103509463463952426) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3359035) (lf 8560199059796312801302) (lf 3359035) (lf 3359035))) (node (node (lf 123708011454621) (lf 9150611967044938924060) (lf 123708011454621) (lf 123708011454621)) (node (lf 57729259987013) (lf 8486529206778466173004) (lf 57729259987013) (lf 57729259987013)) (node (lf 860261) (lf 138003609108554) (lf 860261) (lf 860261)) (node (lf 3391845) (lf 7969741127546529169444) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1400971) (lf 900814492802809900) (lf 7231979457584931782704) (lf 1400971)) (node (lf 103915460010125) (lf 1116998268757737524) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040714443) (lf 1103473178103300116) (lf 16040714443) (lf 16040714443)) (node (lf 16645021926) (lf 855785093665898508) (lf 16645021926) (lf 16645021926))) (node (node (lf 7748434236364146507923) (lf 109956800512007) (lf 8781587032269226901566) (lf 7748434236364146507923)) (node (lf 1531963) (lf 8486421110491804434490) (lf 1531963) (lf 1531963)) (node (lf 50033349713947) (lf 1103489671583268896) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260687) (lf 8560145015501272629268) (lf 3260687) (lf 3260687))) (node (node (lf 121506572230797) (lf 8486276978811053899804) (lf 121506572230797) (lf 121506572230797)) (node (lf 14161584323) (lf 8043699260418551283784) (lf 14161584323) (lf 14161584323)) (node (lf 1035953273856082082) (lf 134702926594110) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3260741) (lf 828753601236353050) (lf 3260741) (lf 3260741))) (node (node (lf 12013887651) (lf 8043618180232095678508) (lf 12013887651) (lf 12013887651)) (node (lf 15638012103) (lf 1026943867054456916) (lf 15638012103) (lf 15638012103)) (node (lf 61030076604459) (lf 1071984262515638376) (lf 61030076604459) (lf 61030076604459)) (node (lf 3375473) (lf 1044936279626416164) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 548899) (lf 3375485) (lf 122058140074022) (lf 548899)) (node (lf 11678310562) (lf 8043699245025388494892) (lf 11678310562) (lf 11678310562)) (node (lf 120410416439491) (lf 1117018059967332438) (lf 120410416439491) (lf 120410416439491)) (node (lf 16040902830) (lf 5682272791614206427148) (lf 16040902830) (lf 16040902830))) (node (node (lf 647185) (lf 112155286732811) (lf 882809992917844030) (lf 647185)) (node (lf 11879702695) (lf 123151745450036) (lf 11879702695) (lf 11879702695)) (node (lf 8265082710607389065360) (lf 1130496975025029142) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2105595) (lf 8781695091172493295628) (lf 2105595) (lf 2105595))) (node (node (lf 12416458901) (lf 5772050443) (lf 8560262136579375169606) (lf 12416458901)) (node (lf 12684992669) (lf 1035930175990972474) (lf 12684992669) (lf 12684992669)) (node (lf 15101304989) (lf 1103500666968145956) (lf 15101304989) (lf 15101304989)) (node (lf 3490077) (lf 828752501456273430) (lf 3490077) (lf 3490077))) (node (node (lf 12819112095) (lf 8486367050803601473564) (lf 12819112095) (lf 12819112095)) (node (lf 125907840344261) (lf 8412724213885960978504) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731273252903) (lf 1103500668712976446) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342673) (lf 7674638256163890004000) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4630618117) (lf 774704907143184412) (lf 1044957170481561638) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 1116987273641639980) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130306155323595) (lf 1035953265735155812) (lf 130306155323595) (lf 130306155323595)) (node (lf 811091) (lf 8781343810401557757964) (lf 811091) (lf 811091))) (node (node (lf 3288473613) (lf 918836587893719098) (lf 1044943977549987910) (lf 3288473613)) (node (lf 532529) (lf 1026943867054456884) (lf 532529) (lf 532529)) (node (lf 12544308434414017740820) (lf 1103509462121775126) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 25636487230) (lf 7010483405318030360596) (lf 25636487230) (lf 25636487230))) (node (node (lf 85232590957989897410068490) (lf 1008926169741606923) (lf 1071984269562069096) (lf 85232590957989897410068490)) (node (lf 1581121) (lf 105558888316992) (lf 1581121) (lf 1581121)) (node (lf 123710025212121) (lf 1130522264866586662) (lf 123710025212121) (lf 123710025212121)) (node (lf 3457325) (lf 122058139942934) (lf 3457325) (lf 3457325))) (node (node (lf 87046201075363972919820304) (lf 1026906483659030556) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 98531217821732469624815622) (lf 1008918473160179788) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076843046387410583718) (lf 1130517868967493702) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3440987) (lf 7674728328156437577760) (lf 3440987) (lf 3440987)))) (node (node (node (lf 581639) (lf 1026906486276390940) (lf 8560262121186212380714) (lf 581639)) (node (lf 11068262641749675245580) (lf 1035930175722176564) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5436465227) (lf 1130494775330652172) (lf 5436465227) (lf 5436465227)) (node (lf 1859795) (lf 8560036924712169029644) (lf 1859795) (lf 1859795))) (node (node (lf 1543675923) (lf 105558753935371) (lf 7305793463174249873470) (lf 1543675923)) (node (lf 12550824083) (lf 8412580091001303466042) (lf 12550824083) (lf 12550824083)) (node (lf 66526426865737) (lf 1103509462390210586) (lf 66526426865737) (lf 66526426865737)) (node (lf 3482023) (lf 7674638249566820237332) (lf 3482023) (lf 3482023))) (node (node (lf 18143888236557) (lf 1117018059967332363) (lf 18143888236557) (lf 18143888236557)) (node (lf 9445602264933595545776) (lf 9150566950839874437184) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1859683) (lf 138001058758704) (lf 1859683) (lf 1859683)) (node (lf 3506491) (lf 8781623039076013375510) (lf 3506491) (lf 3506491))) (node (node (lf 1335331) (lf 864785690750517292) (lf 1335331) (lf 1335331)) (node (lf 48933703852101) (lf 1117004865827848268) (lf 48933703852101) (lf 48933703852101)) (node (lf 860233) (lf 134705074274384) (lf 860233) (lf 860233)) (node (lf 3539301) (lf 7453250307880231714852) (lf 3539301) (lf 3539301)))) (node (node (node (lf 80999653353768227677749252) (lf 981879286095626284) (lf 8560145030894435418160) (lf 80999653353768227677749252)) (node (lf 8707655931444491223180) (lf 981894675969933364) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781650092566125297862) (lf 138001058529300) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 206716307144792) (lf 1044936278015803404) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 46732801122309) (lf 1008916274136809483) (lf 1071978769856446526) (lf 46732801122309)) (node (lf 1414164371814629402) (lf 1026922976333430842) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1558295504352788506) (lf 1103496268653133856) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195157) (lf 7969876226739257507860) (lf 3195157) (lf 3195157))) (node (node (lf 103914386137229) (lf 85767544537116) (lf 103914386137229) (lf 103914386137229)) (node (lf 14161633475) (lf 9150503904843137646664) (lf 14161633475) (lf 14161633475)) (node (lf 13134604255219359170596) (lf 138002266783818) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3227975) (lf 936849887898239002) (lf 3227975) (lf 3227975))) (node (node (lf 6778298403) (lf 864785692092792876) (lf 6778298403) (lf 6778298403)) (node (lf 14564270277) (lf 1035953265466703956) (lf 14564270277) (lf 14564270277)) (node (lf 1630363545428901930) (lf 5682263784414951669772) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3482023) (lf 999917875538624548) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335429) (lf 3473789) (lf 7969849215037097885734) (lf 1335429)) (node (lf 126455515504802) (lf 9150503889449974857772) (lf 126455515504802) (lf 126455515504802)) (node (lf 981896882577490058) (lf 1008926170412744794) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 131407076245678) (lf 6051225687487578062860) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1302673) (lf 119852807651339) (lf 122058542874686) (lf 1302673)) (node (lf 12819226795) (lf 136347495596084) (lf 12819226795) (lf 12819226795)) (node (lf 1008921229187940496) (lf 1130507970141470742) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2105589) (lf 7969669061156398088212) (lf 2105589) (lf 2105589))) (node (node (lf 14564139157) (lf 126450682986507) (lf 8781695123058330501190) (lf 14564139157)) (node (lf 4362592303) (lf 900825484362317888) (lf 4362592303) (lf 4362592303)) (node (lf 123160269373646) (lf 1130534359360454692) (lf 123160269373646) (lf 123160269373646)) (node (lf 3244321) (lf 7674593214670058078230) (lf 3244321) (lf 3244321))) (node (node (lf 14966579355) (lf 900805693153017884) (lf 14966579355) (lf 14966579355)) (node (lf 1026932878649893058) (lf 8486529204579442917448) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 13208364209916567142438) (lf 1103509464806129726) (lf 13208364209916567142438) (lf 13208364209916567142438)) (node (lf 3473749) (lf 882806692772347936) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1155205) (lf 900805692213133323) (lf 8560081977201117233194) (lf 1155205)) (node (lf 102815948431523) (lf 9150566939844758159404) (lf 102815948431523) (lf 102815948431523)) (node (lf 121509793849485) (lf 137998105485324) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023669) (lf 7010483400919983849484) (lf 2023669) (lf 2023669))) (node (node (lf 5436219409) (lf 981886979388424203) (lf 1044946176573243466) (lf 5436219409)) (node (lf 105564995961004) (lf 1035953265466703924) (lf 105564995961004) (lf 105564995961004)) (node (lf 47834326425623) (lf 1130493676758532122) (lf 47834326425623) (lf 47834326425623)) (node (lf 17249018049) (lf 999887088138846228) (lf 17249018049) (lf 17249018049))) (node (node (lf 120407060603027) (lf 119853881704459) (lf 120407060603027) (lf 120407060603027)) (node (lf 1441187619047604256) (lf 105560230494272) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123710025179297) (lf 1130500274902138922) (lf 123710025179297) (lf 123710025179297)) (node (lf 3424565) (lf 999903580947726358) (lf 3424565) (lf 3424565))) (node (node (lf 106113677910173) (lf 8265123215508996046876) (lf 106113677910173) (lf 106113677910173)) (node (lf 113263121064130) (lf 8265123241897275113548) (lf 113263121064130) (lf 113263121064130)) (node (lf 7047274597) (lf 138003609075782) (lf 7047274597) (lf 7047274597)) (node (lf 3318163) (lf 7674737335355692335136) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13422952580) (lf 1116978477548142603) (lf 882806693846089776) (lf 13422952580)) (node (lf 1351106279510409228) (lf 918839882200645684) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 7449731147) (lf 936825696159399948) (lf 7449731147) (lf 7449731147)) (node (lf 2007157) (lf 7674611223571009454092) (lf 2007157) (lf 2007157))) (node (node (lf 10134659219) (lf 1026926274868150283) (lf 7969885257028256448574) (lf 10134659219)) (node (lf 1387172460461588500) (lf 7527172404258653405242) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 12691900407449987498056) (lf 1130493677161185312) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3195149) (lf 891813891221798932) (lf 3195149) (lf 3195149))) (node (node (lf 1279038238836817932) (lf 1117019160754192486) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 9445602263833815416992) (lf 9150593972437638709312) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 6913024067) (lf 1130514568956166192) (lf 6913024067) (lf 6913024067)) (node (lf 3440961) (lf 6272613645666841002010) (lf 3440961) (lf 3440961))) (node (node (lf 3422904355) (lf 981879282806980652) (lf 3422904355) (lf 3422904355)) (node (lf 114912455614661) (lf 126450683002964) (lf 114912455614661) (lf 114912455614661)) (node (lf 136904835915977) (lf 1130534362313244752) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457383) (lf 8560081973902582349860) (lf 3457383) (lf 3457383)))) (node (node (node (lf 112710479126669) (lf 1026915282369413164) (lf 7674737344151785357360) (lf 112710479126669)) (node (lf 1433647) (lf 109958276907060) (lf 1433647) (lf 1433647)) (node (lf 5436448841) (lf 1130517865612050452) (lf 5436448841) (lf 5436448841)) (node (lf 136905775456441) (lf 7674701295563557027852) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10537312403) (lf 112159514853452) (lf 8560181070686570725444) (lf 10537312403)) (node (lf 105015911211163) (lf 1008908577555529786) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245066907) (lf 138003608764448) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162391) (lf 7674755343157132083220) (lf 3162391) (lf 3162391))) (node (node (lf 8117414157133615939724) (lf 1116978477548339228) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 55531042021443) (lf 1026930672914825288) (lf 55531042021443) (lf 55531042021443)) (node (lf 125909316706469) (lf 134704671424600) (lf 125909316706469) (lf 125909316706469)) (node (lf 3195211) (lf 7969930273233320935450) (lf 3195211) (lf 3195211))) (node (node (lf 6778429477) (lf 8412580083304722071596) (lf 6778429477) (lf 6778429477)) (node (lf 15638077641) (lf 1117019159478976596) (lf 15638077641) (lf 15638077641)) (node (lf 15906480301) (lf 6272559594774731063308) (lf 15906480301) (lf 15906480301)) (node (lf 3424627) (lf 7453250308979743342630) (lf 3424627) (lf 3424627)))))) (node (node (node (node (node (lf 286725) (lf 3408249) (lf 8781442903887011250214) (lf 286725)) (node (lf 125355869642914) (lf 900814489111822380) (lf 125355869642914) (lf 125355869642914)) (node (lf 58829979639883) (lf 1117012562409111638) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449960495) (lf 7305577262904345001996) (lf 7449960495) (lf 7449960495))) (node (node (lf 112711552966797) (lf 1116987274916986924) (lf 7969930285327948841008) (lf 112711552966797)) (node (lf 3154468903) (lf 1008918473160097844) (lf 3154468903) (lf 3154468903)) (node (lf 123709085573325) (lf 1130534358286712852) (lf 123709085573325) (lf 123709085573325)) (node (lf 9445854497302812360888) (lf 7453376395475658784780) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10256777031044682629126) (lf 1008918476045942860) (lf 8560262135479863541828) (lf 10256777031044682629126)) (node (lf 9224218816401005428890) (lf 9150566947541339553850) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224371956933029609626) (lf 1103478676735262756) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162395) (lf 1071978767037874196) (lf 3162395) (lf 3162395))) (node (node (lf 2214846487) (lf 837755299711893532) (lf 2214846487) (lf 2214846487)) (node (lf 55531042021381) (lf 1008916274136924232) (lf 55531042021381) (lf 55531042021381)) (node (lf 9003074085041039229092) (lf 134706147819630) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3440973) (lf 8560027928508030550048) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1335443) (lf 3408255) (lf 7969885243834116915238) (lf 1335443)) (node (lf 1333122667527847972) (lf 94565114216492) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 42336231399437) (lf 9150621008329054142554) (lf 42336231399437) (lf 42336231399437)) (node (lf 202317522337872) (lf 7231817308207136849932) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 1695883) (lf 136347495333899) (lf 936856486981271620) (lf 1695883)) (node (lf 8781505959783715651750) (lf 7114244148) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698569923) (lf 1130514567211335702) (lf 14698569923) (lf 14698569923)) (node (lf 2007261) (lf 7010456383720266088468) (lf 2007261) (lf 2007261))) (node (node (lf 972878685320429716) (lf 119852807929867) (lf 8781623070961850581072) (lf 972878685320429716)) (node (lf 106115691405471) (lf 918839882871832640) (lf 106115691405471) (lf 106115691405471)) (node (lf 122610177917086) (lf 138001058676774) (lf 122610177917086) (lf 122610177917086)) (node (lf 3457321) (lf 7969786155846221561878) (lf 3457321) (lf 3457321))) (node (node (lf 1318945) (lf 918820093004709916) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 981896874993287244) (lf 1630279) (lf 1630279)) (node (lf 128108608413863) (lf 1103496271069052996) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424599) (lf 122058140024864) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11074117765) (lf 85771235786780) (lf 7453340383171314171946) (lf 11074117765)) (node (lf 837764100167843978) (lf 1026915280154820652) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8707854109071898132676) (lf 138004682154094) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056439) (lf 828752500785184780) (lf 2056439) (lf 2056439))) (node (node (lf 1319057) (lf 102261695397895) (lf 1071971072872398928) (lf 1319057)) (node (lf 1466419) (lf 136347495776308) (lf 1466419) (lf 1466419)) (node (lf 48934106603593) (lf 1130507970409906202) (lf 48934106603593) (lf 48934106603593)) (node (lf 3195139) (lf 7674593213570546450452) (lf 3195139) (lf 3195139))) (node (node (lf 6862900449933387776138) (lf 1035951068926492768) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691323553) (lf 1035933474257289280) (lf 106115691323553) (lf 106115691323553)) (node (lf 141302345375905) (lf 1130517867088445482) (lf 141302345375905) (lf 141302345375905)) (node (lf 3408183) (lf 7674737329858134196246) (lf 3408183) (lf 3408183))) (node (node (lf 15100813469) (lf 1008892085552283676) (lf 15100813469) (lf 15100813469)) (node (lf 1646665) (lf 8412724216084984234060) (lf 1646665) (lf 1646665)) (node (lf 860263) (lf 1130517869235929162) (lf 860263) (lf 860263)) (node (lf 3514795) (lf 8560262115688654241824) (lf 3514795) (lf 3514795)))) (node (node (node (lf 614411) (lf 864785690750451723) (lf 122058140155952) (lf 614411)) (node (lf 97318390243469) (lf 1026926274868150324) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040730831) (lf 1130488178797658132) (lf 16040730831) (lf 16040730831)) (node (lf 2040053) (lf 7969786150348663422988) (lf 2040053) (lf 2040053))) (node (node (lf 12013723795) (lf 1116998268757737483) (lf 7969930293024530235454) (lf 12013723795)) (node (lf 1396149972701069334) (lf 8486403096093294919738) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 16711885001) (lf 134702523744288) (lf 16711885001) (lf 16711885001)) (node (lf 3162383) (lf 7305766418486741418004) (lf 3162383) (lf 3162383))) (node (node (lf 121506840682651) (lf 774704903452196892) (lf 121506840682651) (lf 121506840682651)) (node (lf 5033746499) (lf 1116998268758081600) (lf 5033746499) (lf 5033746499)) (node (lf 15369789603) (lf 1071953476190060592) (lf 15369789603) (lf 15369789603)) (node (lf 3178821) (lf 7674566195271317061658) (lf 3178821) (lf 3178821))) (node (node (lf 15235063971) (lf 7084387488397454164012) (lf 15235063971) (lf 15235063971)) (node (lf 14027399367) (lf 1035947767908483156) (lf 14027399367) (lf 14027399367)) (node (lf 136355080093896) (lf 138004280361064) (lf 136355080093896) (lf 136355080093896)) (node (lf 3506539) (lf 936849888569327652) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 548875) (lf 3539321) (lf 909828290939273254) (lf 548875)) (node (lf 1368103) (lf 8486403088396713525292) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385788735498) (lf 1117015860944044118) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449960551) (lf 999880490532110348) (lf 7449960551) (lf 7449960551))) (node (node (lf 7527046286980976582794) (lf 105562444922932) (lf 8560262124484747264048) (lf 7527046286980976582794)) (node (lf 7449468967) (lf 1117004865827602484) (lf 7449468967) (lf 7449468967)) (node (lf 123709085556881) (lf 1103472078725873686) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056411) (lf 999910177346502668) (lf 2056411) (lf 2056411))) (node (node (lf 1515671) (lf 1117004865827602443) (lf 8560226107782356140102) (lf 1515671)) (node (lf 12685107357) (lf 9150593969139103825978) (lf 12685107357) (lf 12685107357)) (node (lf 14832853197) (lf 1103490771363348516) (lf 14832853197) (lf 14832853197)) (node (lf 3375389) (lf 828750302432985110) (lf 3375389) (lf 3375389))) (node (node (lf 4228112407) (lf 8043645193033766928412) (lf 4228112407) (lf 4228112407)) (node (lf 97926681115943860034904068) (lf 1117002666804428872) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1892455) (lf 1130514569895690302) (lf 1892455) (lf 1892455)) (node (lf 3211601) (lf 7969741125347505913888) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1089541) (lf 3539327) (lf 8781587019075087368230) (lf 1089541)) (node (lf 1400875) (lf 1026915279752052780) (lf 1400875) (lf 1400875)) (node (lf 1495237412451287052) (lf 1035951066711900256) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 202317119488048) (lf 7969687071156861091852) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 927837191354318986) (lf 900822184887795723) (lf 936857586492899398) (lf 927837191354318986)) (node (lf 4362477613) (lf 1035947767908483124) (lf 4362477613) (lf 4362477613)) (node (lf 48933972254741) (lf 1130522263792844822) (lf 48933972254741) (lf 48933972254741)) (node (lf 1810621) (lf 6051252713483388846100) (lf 1810621) (lf 1810621))) (node (node (lf 85231410240267290920763402) (lf 9329000534) (lf 1044957173837004888) (lf 85231410240267290920763402)) (node (lf 864796144299262110) (lf 8486421113790339317824) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 193520556769312) (lf 1130514568285077542) (lf 193520556769312) (lf 193520556769312)) (node (lf 3326251) (lf 882806692101259286) (lf 3326251) (lf 3326251))) (node (node (lf 10625612834976808796176) (lf 85769021194268) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 56630687899719) (lf 112157300260940) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870068535266394310) (lf 1130514570432561222) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3342681) (lf 999903581618815008) (lf 3342681) (lf 3342681)))) (node (node (node (lf 13221798021) (lf 1008892084880637963) (lf 7969930282029413957674) (lf 13221798021)) (node (lf 26941055131661) (lf 864793387331960884) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854107422429315212) (lf 1130491476795719692) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056419) (lf 7453232280287582666764) (lf 2056419) (lf 2056419))) (node (node (lf 14027071633) (lf 1116994971498381370) (lf 127558248497256) (lf 14027071633)) (node (lf 483379) (lf 864793388808405050) (lf 483379) (lf 483379)) (node (lf 66526426882121) (lf 936833392740794394) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326211) (lf 999892585697067028) (lf 3326211) (lf 3326211))) (node (node (lf 8043618172539877081226) (lf 1117015862219309152) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 141300197695665) (lf 8412697187890150195264) (lf 141300197695665) (lf 141300197695665)) (node (lf 9445746397716005126304) (lf 1130534359763107882) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3391803) (lf 7969930271034297679894) (lf 3391803) (lf 3391803))) (node (node (lf 15100813457) (lf 1035913683316555804) (lf 15100813457) (lf 15100813457)) (node (lf 48933703852103) (lf 9150611993433217990732) (lf 48933703852103) (lf 48933703852103)) (node (lf 8121032805) (lf 1130534361910591562) (lf 8121032805) (lf 8121032805)) (node (lf 3424613) (lf 8560036937906308562980) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1663115) (lf 918828891312324652) (lf 7305766433879904206896) (lf 1663115)) (node (lf 130303739076749) (lf 918844280247222324) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972615) (lf 1130494775867523092) (lf 14966972615) (lf 14966972615)) (node (lf 2039929) (lf 882806691430170636) (lf 2039929) (lf 2039929))) (node (node (lf 1220629) (lf 109960491597896) (lf 999917877283455038) (lf 1220629)) (node (lf 34638576115739) (lf 918836585679126586) (lf 34638576115739) (lf 34638576115739)) (node (lf 190221619183690) (lf 1103490771094913056) (lf 190221619183690) (lf 190221619183690)) (node (lf 3293455) (lf 7305793440084505690132) (lf 3293455) (lf 3293455))) (node (node (lf 88521223348365) (lf 774704904928591900) (lf 88521223348365) (lf 88521223348365)) (node (lf 13624729795) (lf 8412634141893413404744) (lf 13624729795) (lf 13624729795)) (node (lf 1876069) (lf 138001461477438) (lf 1876069) (lf 1876069)) (node (lf 3342661) (lf 8560036932408750424090) (lf 3342661) (lf 3342661))) (node (node (lf 15235113123) (lf 8264979109117012951084) (lf 15235113123) (lf 15235113123)) (node (lf 119311039013061) (lf 1035951066443415636) (lf 119311039013061) (lf 119311039013061)) (node (lf 58830516477995) (lf 1103512766159634536) (lf 58830516477995) (lf 58830516477995)) (node (lf 3408241) (lf 1071957877390688292) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391869) (lf 1044936279760633894) (lf 77978150488493595035746308)) (node (lf 126455515504802) (lf 8265060173910305767468) (lf 126455515504802) (lf 126455515504802)) (node (lf 8043708269824413548682) (lf 126450951569494) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407076245678) (lf 7305586270103599759372) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 647199) (lf 112159514787892) (lf 891817192172601406) (lf 647199)) (node (lf 12819243183) (lf 125351037141044) (lf 12819243183) (lf 12819243183)) (node (lf 941365585509941392) (lf 1130500273559961622) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2056429) (lf 5682272796012252938260) (lf 2056429) (lf 2056429))) (node (node (lf 14563942549) (lf 9328836692) (lf 8781623065464292442182) (lf 14563942549)) (node (lf 1564735) (lf 9150620990736868098106) (lf 1564735) (lf 1564735)) (node (lf 14832738461) (lf 134705073913892) (lf 14832738461) (lf 14832738461)) (node (lf 3522845) (lf 828753600967917590) (lf 3522845) (lf 3522845))) (node (node (lf 14966595743) (lf 864776897476165660) (lf 14966595743) (lf 14966595743)) (node (lf 112713432342661) (lf 8486511190180933402696) (lf 112713432342661) (lf 112713432342661)) (node (lf 61029808136231) (lf 1130522266477199422) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375445) (lf 7969786161343779700768) (lf 3375445) (lf 3375445)))) (node (node (node (lf 2483200005) (lf 85765396856843) (lf 1071978768245833766) (lf 2483200005)) (node (lf 90068884532267570048622602) (lf 8265123224305089069100) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 114912724082829) (lf 9150621013826612281444) (lf 114912724082829) (lf 114912724082829)) (node (lf 811059) (lf 6051252709085342334988) (lf 811059) (lf 811059))) (node (node (lf 5435957261) (lf 102260219002891) (lf 1071965575314260038) (lf 5435957261)) (node (lf 106114751783085) (lf 1035951066443415604) (lf 106114751783085) (lf 106114751783085)) (node (lf 12544308436063486509076) (lf 1130531059885998102) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3129406) (lf 7305631310497920057364) (lf 3129406) (lf 3129406))) (node (node (lf 102815008792731) (lf 1026940568519524363) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738356162593) (lf 981890277923520576) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025212113) (lf 138003608813606) (lf 123710025212113) (lf 123710025212113)) (node (lf 3522861) (lf 1044936278686892054) (lf 3522861) (lf 3522861))) (node (node (lf 10625756967207516225552) (lf 1035913683047989276) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 98531217821735768226848774) (lf 1026932871938097228) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076870068535266164902) (lf 1103500669249847366) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473755) (lf 7969876233336327274528) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1187973) (lf 1035913685531148316) (lf 8781623050071129653290) (lf 1187973)) (node (lf 1351106279510458404) (lf 102261695397940) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5436465223) (lf 1130496974353940492) (lf 5436465223) (lf 5436465223)) (node (lf 1859763) (lf 828755799320117260) (lf 1859763) (lf 1859763))) (node (node (lf 1812111379) (lf 105558888153099) (lf 7674728344649111994430) (lf 1812111379)) (node (lf 1387172460461703204) (lf 8486367067296275890234) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 66526963769417) (lf 1130531060154433562) (lf 66526963769417) (lf 66526963769417)) (node (lf 3547567) (lf 7969786154746709934100) (lf 3547567) (lf 3547567))) (node (node (lf 15944730714125) (lf 1117018061242564708) (lf 15944730714125) (lf 15944730714125)) (node (lf 9445602264933595545760) (lf 8412724209487914467392) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 6913040483) (lf 1130507971886301232) (lf 6913040483) (lf 6913040483)) (node (lf 3522875) (lf 8781695096670051434518) (lf 3522875) (lf 3522875))) (node (node (lf 2617548835) (lf 900814488306352172) (lf 2617548835) (lf 2617548835)) (node (lf 57729796874309) (lf 119852807929940) (lf 57729796874309) (lf 57729796874309)) (node (lf 8121032777) (lf 138003609157712) (lf 8121032777) (lf 8121032777)) (node (lf 3359079) (lf 8560054952304818077732) (lf 3359079) (lf 3359079)))) (node (node (node (lf 81000833945388945089052676) (lf 1008900880973791243) (lf 8781505959779352690736) (lf 81000833945388945089052676)) (node (lf 8707709976289488486540) (lf 1008916274136809524) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1712209) (lf 1130507970007253012) (lf 1712209) (lf 1712209)) (node (lf 141303956300009) (lf 1071957875780075532) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10182836931262867980292) (lf 1008916277022687304) (lf 8781695118660283990078) (lf 10182836931262867980292)) (node (lf 1414164371814563866) (lf 1035930175722389562) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1558295504352788506) (lf 1130517866417356832) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227925) (lf 8560172037099036901396) (lf 3227925) (lf 3227925))) (node (node (lf 6936696433977169445004) (lf 85767678754844) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15235375299) (lf 109956934828104) (lf 15235375299) (lf 15235375299)) (node (lf 13134604253569890156580) (lf 114361558278224) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3260743) (lf 122058139975706) (lf 3260743) (lf 3260743))) (node (node (lf 55528894275619) (lf 864785692227010604) (lf 55528894275619) (lf 55528894275619)) (node (lf 15638012101) (lf 125351439925332) (lf 15638012101) (lf 15638012101)) (node (lf 1630361895557480490) (lf 5903624713299868942348) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3506545) (lf 8781623046772594769956) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1597573) (lf 3506557) (lf 999903582021468198) (lf 1597573)) (node (lf 3288653861) (lf 94563772039212) (lf 3288653861) (lf 3288653861)) (node (lf 981897982089117834) (lf 9150593986731289870426) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7449944145) (lf 6125012663782550487052) (lf 7449944145) (lf 7449944145))) (node (node (lf 1433745) (lf 125351036878859) (lf 1044939579503476798) (lf 1433745)) (node (lf 16040452267) (lf 119852807929908) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 1103489670912180246) (lf 1728595) (lf 1728595)) (node (lf 2105581) (lf 6051225691885624573972) (lf 2105581) (lf 2105581))) (node (node (lf 1515681) (lf 7114227723) (lf 8781587038866296668234) (lf 1515681)) (node (lf 532543) (lf 8412616123096857378880) (lf 532543) (lf 532543)) (node (lf 1008928926708908190) (lf 1130496976098770982) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3277089) (lf 7453250300183650320406) (lf 3277089) (lf 3277089))) (node (node (lf 12819095703) (lf 8412616103305648078876) (lf 12819095703) (lf 12819095703)) (node (lf 918844288368394372) (lf 9150611991234194735176) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 135805726957799) (lf 1130531062570352702) (lf 135805726957799) (lf 135805726957799)) (node (lf 3490133) (lf 891813892027105312) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1220741) (lf 900805696709787676) (lf 855785095679164458) (lf 1220741)) (node (lf 102816082649251) (lf 8412724198492798189612) (lf 102816082649251) (lf 102816082649251)) (node (lf 130305886871693) (lf 137999716098084) (lf 130305886871693) (lf 130305886871693)) (node (lf 2056437) (lf 7231844329804901122060) (lf 2056437) (lf 2056437))) (node (node (lf 1187981) (lf 1008908580441292858) (lf 1071967774337515594) (lf 1187981)) (node (lf 97318457409680) (lf 125351439925300) (lf 97318457409680) (lf 97318457409680)) (node (lf 1540279456911474758) (lf 1130494776270176282) (lf 1540279456911474758) (lf 1540279456911474758)) (node (lf 17248821441) (lf 7674584206371291693076) (lf 17248821441) (lf 17248821441))) (node (node (lf 120409073885339) (lf 119856096428122) (lf 120409073885339) (lf 120409073885339)) (node (lf 175926222913568) (lf 1116998268757901376) (lf 175926222913568) (lf 175926222913568)) (node (lf 141302345490641) (lf 138001058709546) (lf 141302345490641) (lf 141302345490641)) (node (lf 3473717) (lf 8560145016600784257046) (lf 3473717) (lf 3473717))) (node (node (lf 123705863954589) (lf 8486484144393913319452) (lf 123705863954589) (lf 123705863954589)) (node (lf 1035941177416278210) (lf 8412697194487219961932) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 66527500755045) (lf 1103509465343000646) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375457) (lf 7969885240535582031904) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1138699) (lf 1116978478823964700) (lf 891813893100847152) (lf 1138699)) (node (lf 97318390292645) (lf 105558753935412) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731143) (lf 138003608600588) (lf 7449731143) (lf 7449731143)) (node (lf 991349) (lf 999892585160196108) (lf 991349) (lf 991349))) (node (node (lf 10403094675) (lf 1035933476740448320) (lf 999907981678657598) (lf 10403094675)) (node (lf 3422871575) (lf 900822185693216826) (lf 3422871575) (lf 3422871575)) (node (lf 12691900407449987481672) (lf 1130494776672829472) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3244301) (lf 936849887495585812) (lf 3244301) (lf 3244301))) (node (node (lf 1279039888305586188) (lf 136347495776267) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1597507) (lf 8486529200181396406336) (lf 1597507) (lf 1597507)) (node (lf 6913024035) (lf 1130517867491098672) (lf 6913024035) (lf 6913024035)) (node (lf 3473729) (lf 828750302701420570) (lf 3473729) (lf 3473729))) (node (node (lf 6644129827) (lf 1008900880973856812) (lf 6644129827) (lf 6644129827)) (node (lf 119310502125765) (lf 7114244180) (lf 119310502125765) (lf 119310502125765)) (node (lf 136904835899593) (lf 134705074339928) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359083) (lf 855785095276511268) (lf 3359083) (lf 3359083)))) (node (node (node (lf 112711552868493) (lf 1035922481624170540) (lf 7969885249331675054128) (lf 112711552868493)) (node (lf 3288719403) (lf 1117002666804314164) (lf 3288719403) (lf 3288719403)) (node (lf 6510223437) (lf 1103500665894404116) (lf 6510223437) (lf 6510223437)) (node (lf 141303956185305) (lf 7969849200743446724620) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10537312389) (lf 112155958018059) (lf 7969930296323065118788) (lf 10537312389)) (node (lf 102816351084699) (lf 1035930175722405946) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245001371) (lf 1103509462792863776) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211543) (lf 7969930269934786052116) (lf 3211543) (lf 3211543))) (node (node (lf 8117414155484147122316) (lf 7084387479601361141788) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 46734412161093) (lf 1035937872303784008) (lf 46734412161093) (lf 46734412161093)) (node (lf 130307766132933) (lf 16443490488) (lf 130307766132933) (lf 130307766132933)) (node (lf 3244363) (lf 1071978767440527386) (lf 3244363) (lf 3244363))) (node (node (lf 55528894341157) (lf 8486367059599694495788) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638143177) (lf 136347495776340) (lf 15638143177) (lf 15638143177)) (node (lf 130307430383788) (lf 6493920523659648335884) (lf 130307430383788) (lf 130307430383788)) (node (lf 3473779) (lf 8560054953404329705510) (lf 3473779) (lf 3473779)))))))
set_option maxRecDepth 524288 in
private def p34806 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x31240a98c4ca4fb05640aa8c6698d331a465d8157189d49d63329274a4f71a44174832aa4f302ac30c527788a6186293ac2cb2391341604c921d0e51314e6828c5318ad49c605580ad066548fe0d185269a0b094c1278d0499bb087c66e46c5821e083491f926f23e21a3c64986c5030e337c69b916b24e548fe348805f00c6019465f8d1f033648fa937c0b923fb047c66f46c5841a324c02891f124de0a1434880990dce1b1438c927123fa337a939c6231a6149c6348868f06560cd40db85290a3a34da937c68f08ba117c69791a91a5949b605e8098a3930b5c8e482f48e9b20943a6526b8cca0b5c8ea867298a7093462946dd90261b728aac63b0d2645543fc52698cbe499e36c86b6a4cb45043e552639b6a496c6eb52618aea481631d92050f95497e0238088a4bb204c394525b88de490292cc18502aa026403b92578dce204436d525580d200f404452538d22181458a52518d361a64086924f821605ea926c69b0d3200f401f817ea40311849004daf88ba117c6d746d18ef2026436886f0a4971bac04c52498c46351a923c09907661bac922c8030ee9490e02980551a594806034868f240149063478526a47f476c14e8027049148be347845d08be35748d48d5aa3f301ac8fc520ba35236f2106d1f1245e0834905523180824612906c6231af51b260378461015d0836911820d05421a44347920d0666085405180ab0306068c01581d503c2107c9188d6300a2352c6e686c9049a093c629522f854247a4917520b8d361a54348920b032a0d74195523d90061c0291dc70110061baa91cc3e70b5d48de3118cd0a46b018c0328cc0a3e701a40b791f28dfb204437e522fa45e48ce1508214a45f1a6c34b82a100d248bc13991f10d321a3c00e802700564824905809d0156060c0d181950112107c0bd8d4b03aa48cc0288d19246a358a386c7eb0e1948d612686c9023235d2364c28b00ca11742f682350e521b243748099017233f2905c2a1241548ce1508691066648c60d1819f196548be34881e9049148b60fe8c08a457058c90a52298bb6082a913c8130e11488e34d86970d2209dc13d806d053a488a912c27b2447078c124522188d6149a3b8c8110ee1487e384921d90261ba21a3c1950d220a5c1a3832ea4371b1490cc7190361485e0d791f7813247dc38c52158d221a3c909c06b029547d68fa815500d2318a908c69b0d2a1a44195920f86660a5c1ae520d8d2206541a1832ea4171a4419952098336476a903c71b0deb204c37a5205904a1fe2106c69100da0832901c0bb1bb9480621b841aa32701bc8c951ff904e1f8640c87e0a3f31a4434791f8841b0a741224207840e007410651fd86860caa8fdc06b23f303940a751f790221b9a8fac15102a605546438c6323e7011404451f1862e311a8f7c09d23db027c19951eb854247a60f08214a3cf20ac3f9c6290dab1b543f951e58d2e193c31f80410086162a8f1c3690781478600f802b0409477e021916e988f311c8eec6b50db3208c36c8815902a1a4a8edc6910d1e4766035814e865b11bc2a4432b865a02a4195474b89ae12042e8849c8daf1b5c3a551c9a3921d328dcc3130a2e46e28ebc07d08a14756403873b90321cea8e9c3af097d474605685248e7b1a4c298873d102d473e0f3802c8e8b20943a251cd856a45823aec52d0f321cf640c87c08da71cf419d86d30eb9472e41191c9904a1ce28e3c2d9232f1a4c8cb873ca38b18241d791108ffb1ff431d47118e221e6e405879aa3871e5c3d8c8250f6147060e6855285cb1b4c3a482e48f4720943d151bf8d220c0c18282d3048546f6405873ca377145c03e81cb02f946e60e4807d02f946de18986b0a36b0a6c12147c38d66189c41188250fd91276338852d1012202c3e144938926028424e51b3863e0b8a8d8c663098e128425851af803600a41cf51ad83ca078c8d251ab8606469403681e3053a090a8c6c46f2319151e1b78546a35301bc234836f083d469e8d385bd0b922f4a8d3cbcf0b862f32346c6bb0d190c1e348830d060d46963488306a3470c443584005801200140008457079e12ec1d8810723431ddc381c7eb0e05467e0d08108a33b029c016519b8cc215e48ccc6930f9e465e405881a83cf07940f3865aa32b11a41de519388d6107a8c8c6850cd60f128c7c473015d46360cb851ea3171af434651898cd61a2a8c3c51308a146161fe805ca307199c34651818a8245fe232849aa2fb02a40e9517b8bd2178c33586890d2a196a8bcc0c900b945de1fb805ca2eb0a6430d454780de11a420b45458a8e1514358453f8a7e14dc358517388ca126c04e8522a2cf01bc1b59166a2e3118c1ee852186d20efa28ec521015614728b1c46322c545be065916d87e201728b5c1970a821194291516988c60f9c1df51678866118420b516588c60f9c1de516387ce126a8b0c6930672205c40c875aa2bf145c18a86b0a2bb145c358515b880a456627791578d261ec48aac8251029454e14f8244a2a307a4120514f880a17d28a6c65f0ce615d440387cd90321f328a5c6930e6a1fd440e51498a261ac28a3c40509e945162448491015d450e35a880522832094411513f8546085289ec65f0ce943d6159862ea03f43d486f8597203d08760f4829b043944ee25284eea2730acc12b51378426089a338c65f0ce1) (ReplayFast.packedGroup 6 0x14c9ac8d49013202ec6a384651a9535266a7845d1a3e014c37588030eea352c9a3846506ce4d6c6a383b3079e04446a4536ba652352a9acd35905120a1c6945359a6b235029b3d36701424da614c82c2a6cf1a5434d810f06ad1be63f586f8a6cb0a5c19953638a4e37329b0c337035d4d769ae8cb8a5f7357469e85ed1ad14b9697292fb1a794d7e2f68d46a6bb17b464a535b9a9e165c68f5359851a347a9abc14f26ab009c6335353831e32cc8fc8cd2a6a334a4623868f0c9e191c2dc8d8d0b2e3092977c31f25dd482e347920aa45f48bc6b4534f8842125a9a6c77907614c6698c8d4ea697364c2318d8ca6930bbc98e52f78d1e1a446de8d4b1bd646a417892f71b994d1e6a5846f1a854d160c68d98a67b311c694868f0c9e191c1d3933ca6871dcc3bec8130ef94d060368293015d106e037841aa67f347c9688c54a67b16e42cb860518494cee62c92d11a8148ee04c923b020d4ce63478d9322d633aa990c0c31b8d494e347841f80de107a577c60924a52bb634c869700e21094226869115de183c5764dc7852a02ba61fcdc71bba17b461f52e19a9e4b4463141dd8e121ca43be81dc987f0e9c32786470d224c846984c3d85464b8211bc2950c31077e05080ad057d07761788289031a018c34884ed002a17b42068239119608dc210801103b2077c0ee824b025e05440399155187a30fc0238090a66f11cc99ac2a30c314cce23992ce93170cdc4c55319a632351a998c0ad0a4d4cbe2328526a65b119429d8522a6570a0c1468d20a6531a3c993c4730a4d4c962c88b14a64734dc6f5864f0c8e1a446de93218b724c7e2cb8b14a5a30a4c968531d8bd6455298dc6050c12494c09589cea633188c69e531781420b0a98ac0990dd6200c3ba83b30b1e1852989c24f25f94c46348806d053e0924015868f08da107a987c29f0c31368e6808da323ea0bc41258135002208ca986c6f101314c2e65c845d194d4c2640186caa60f4b7c6a0828b1b454c1604e80a9057d4a1e0a5928719b14c0e18c81aea5bf0a2496f4409a5e636640ca8cfc802b0a241788013002a04d420482389b5f36bc6e1845b1b9d4c066cc81a119394bfe3738098a5fb0cdc17889e6a5f74b941418d40a5f34be414782911a514be669d828d1b45482e9058dcca5ef17b458252f599721a3c32786470d2208e458a87290b72204c8d486e9194e117404c52f3832e068c67547fb90321fec31d52f199a6065c65d52ef8d1e1a441908ad0a5db0da41cf52eb81564ba605486189bcf02a4051869103aa076c6f352e79a9e4b1468e52e5851209fc6ab52e3815602a422d845d1b7a37ac970c5ad0c394b7e1488d4ea5bb0cd416152db9aae0b8464b52d9a47a1c2a90ec31f15b11ef600b8099243a1b1a396c7bd0e594b160f192c4a5af02b424d476b90061daa96ac1e304ed1de63ac8778a5a70d0416152d180d21a441308244a59f0a6430c5257a4ae0262966c1e304094b2e40992c98dd2026290fc2f10132487c09752c79a7a0bc46ab467580da19d2962c69100da097c12352958c9e191c94a52c385e208ca960c4a509e14afe14b832ea56702a495952bd80ca08ca95dc727101919ce32f8672a573476c06f81808ceb1a4433a52b7904e1d3e40c874ea56b48f438e52b3813a0b0a958c6990d1e1a5428e85270912154a957c0cd05854aa63ca87590dc94a86231925f86d20ef2371c72d0f7a1b8a915c2950585484603480c304ce497a8b6c1d10aa519d60f4829b0491052e33a83210295342e13382be98cf0a5410a4b018ce62be634988071032205a574c73f0e4f1fd43934a57803600f40c0814c904747dc0da47b38d361a54089811906ad1b1614c92888ceb1a44465868f160a052c18f9297062e208c1748a571632199457c84a30d8a19d440388190f6613c2411c69b0d1e1a543488cc525520d5a362c69109922c021a3c29523d1052e9508347198e1a3c34888cb0d8a31dc955814f0036052c34d86990d2a208c6cb8af9095e362c5748b0d038e06042a980bf22d92ba634884c51601208e3478d6f104614746cc48238d22295c33284e509c60bac58c8ae90bae208a362c0df2556476a1a3d2a10d22295c195921118ce066c19982a1052e1b141a38d271aaa087c68546c58d224a8452b832b2422319c0cd8333052e0a9415086650c9e191c3628213162a16c42dd88238d220ba44118b1898cf1a4434d8699198a319c1a1817b2447261c0798af8a42331a408c8cc4904719cc402882510461ada8e4c665059607e48e44347a42233140ca8347241248ac013801b24460812908d21103363312956c5d90b614aae0ce8d98a54f01ac3478691029e052c34d8699004e006c06f92a704094aa60c881c502954a9e13381808d8b1b1469052a5904e4a8e40c87b2a5431adc41388190e9e4a2a94fc2b50671202640588088ddf1bbc04c529d998e47e464e529b8f521f1c416479990321e6294cc66505960b626f3c2491a812c463488b1916222c542df8de6a52f1a441908ad8a52b16c42da84710c314a4e16582d6a523363c22e8da2a51f01ac3488247048a009c05491daa51b064491551f9833247e2945c2cf06420bd28f9c0c123e54a262338618a50f33042f68ccca50b11cc30c528388ce02ba940c19b066549fe05f9254a4fb0a9430c4c6981be4822624cc6924fa)) (q (ReplayFast.packedGroup 6 0x325401e808d25ce111c2d88ca786d20f8c1df4c959b26363c34d86990d2e3164226817d084a05544d34b15834a2bb608f8d6e881310246978ca719e210266818193025a02a4051864f0c8e1a442048249005634e4348812d0152028c204824900561a6c34c91fd032e4b440be92c5045e191c6e18d03032602ac31f864f0d2a1a5c22693470b62161c1df83eb0d0a32541908b1505c234c4576933e992b37746318df1084a469a204c12d23fa065c6e18d030326027420483e724c6325265cc5ed2439325634d86990d2205f46a382f1197217b418f898715b21ecc6244409832e32542044d39a68e16c48b44d2d86ae0b0a681d2eb025932de0928c9d8aa6147264ac197013a1a643478695007a147402e8c4b89c6154a204c69b0d321a5c348844d02fa351c1788b1505c234c466f840918a92c563488c8d1956102462546c78d22317c67e8dd70813055421289808327018c09681830156490c9678daf25f2064c6c78d29188e36346f38367160a327406c8b150bda350499d92c51a1a00cc00b86c710261ba404c80b308112c563238d2901564b3c6238d8d0b2e193c2dc869b0d321a449a88b15025636644e78d6f032e324608c817a960b040c9804193825a2c140c9812d01564b3c323864f0b72490c031809d0152028c3488dc323fa065c65c8c95045e4b141228249049607546488d2d1926337c99f8d0306ce03640aa80330166005c928807499230b8464891e5044232da64ac6470c9e16e434891e5192a34b468f8d3905e217b499251fda416370e09681a11913043c6c04193825a064c582cd2f194e06846e64193825a02ac96792f90c8e193c2dc8daf2486018c0c1868f0d22064c64481971b8601c49688cb9192a4cfc6988cdf05e217b405d92cb16093256170931d05e232526e1c6470c9e16e465c92e11a62495c62a4cb99a760b8465c4c89832604b405592cf2486018c05480a30d224c8c6a592c525a209141248cb30496075497a4193825a02ac96792f91b5e490c031819303424c8c6a592c51a32375c67e92d118be109405b803324b104b60968cbf198e4c24644412da5ee1a44096806d052609246e18c47019202bc8fe83a7268e4d2c30f8d9ea3fb04b41178dc326764b1468680331a52014c97b92911b1e018c97c869100da0a4c12481d51b1a0d9c9848c9d01b2062c00b86c710261ba404c80b701664ce46cc4dc3a5ee1a44096806d052609246e1925b23fa4c249a38cb326c60b84698861f1a714d1e064801d25cf0fb402e51fd81a2118c0574dc3a5ee4be4096806d05264c249a39333267a4b4403692c505261a44122824b0492018c323864f0b7236bc92181d5045e370c970933f1a62340c21280b70066349c92c91fca5c30b846558c4b24af0c845764dc380c632e46ee92e125ce370c06c9256a68f4c24905533381a2119405753098d2204b403682931b46092297bc691025a01b4149824925ee331c65f8da319114bde096930908e211cc97b8d98a6130a4c30c52f7825a01b414986910492368c99e93332486018c96886c50d2201b4149824903aa091412592c519664bd606c8dd71b7a346462f925786ce00cc21280b700f2005c928d3090dbd368e0138108990f495c03c412d8c9e191c3488c871b464a1c0c693451b1e34a46a08c4724b617b42dc8d8d26a2165c0968b149b47368c663933326a5368e9999344990f48d43478c8724a24a1c6d192f5268e35bc08f92f70a4e366297bc46f25ed4d1e9a3935aa6c70b8469d535b8d1e149c905534788de482a97acda324a24a1c323864f0d2216e497a8d8f1a52363462380c90b2e17b49a88b15025636646b789cf249a0174092811f25614bd664392f5267b34bc653c2e1194d4bd66d19251250e321c9ac92352646490423292f4a63f0c7c4bf52f585e24bd4323864f0b721a4498e8d3b0bda0c7c693834d15b14c7634882e1194a32e49ae931ea5eb0bc43478691263a2c142f692f51a754c761788daf24864bd469d8d3126d6337a97ad24303b60b846528c8d195632e49ae859701764bd26d1cc871b45498e01e805c85df0bbc276931c99130b846445251990e4ccc6cc9333241732cc8fac2e11a6d368e6a08d479a3e0b8464a4c87821a351c9ad9287190e368c92d93591b32496c1d39287246a47d490582f124b60e9c347869108ba17b44638b0503ba33f440986e9013202cc05d8c5f24c60f9c9a351f5a4b637aa6d1c10d0c8e193c2dc869b0d321a446d18d8f1a523634623933d0b2e17b458a812b249e273a6d1c68f26c61a3c2939322990f04346438cf1821e35d2643c64726b6193c91a8d4725ee496c2dc846526b21a446438d291b1a311c2cb85ed26a22c540959251139d321e921845301421a3c34882f119e2321c58285ed1a0202ec04c86e910261c243948da3026533c661f9262990f0bc4323864f0b72490c2298691190e17b40ee8b1510261ba404c80bb19be165c6784c8788a6028469d8d0103b602ec04c86e910261c243948233049647d409780d70216321a97bd367074e118c6e6845326b2366469b8deb19fa375c97b805326d702ec965d2cb03b94d9e6e68d99264737ac17885ed264547961fe85e323ca01729adc10d26ce4b3a6a4cd93017633aa6a3c10d26d648d46a38d48a68f00f48bc4d498d1e149c6a54d4799c635146a7845d1a3e) (q (ReplayFast.packedGroup 6 0x1a5434d83590e121a64347805d193a1a3c271851c8e13352c1788d6319fa0cdc1534015825a0a8c94480148dd31a6434786970d2200fc01e924d008631242278983130e10144c04015825a184415181dd0d2a1a6c1ac818d0cea4b9491a9335014211cc4f68d4b187a358c01e8b050dd21bac40988030e121ca43ba80150c2a184461e858f0b46231c1e3805c918f32041d98db50c4a37020eecc8903ba04b464a80c9052a19d434d8697057e0d1c4638278996f480c6804c9581920a5434d86990d1e1a541618cb706ad32260ee812d052a4a12640c45b08aa36d211cc3d1248d07766cc8dcd025a07740649345052a19d491a869b0d2e0d1c11c88c7189f09e415f48c781920a543278647007a01741fe83e70b5e086a11ccdd719fa02ec22a92df0d2234646f58d4b05e217b40ec88c71a0a08e20eec12d0cea1b146448c810c2230f462781dc99130a246a54c81852a49da627cdd7017633f261ec0551b7918462388c3c83bb4d1433a923501321ba4409872901920a5433a9235057e092c63381d52586352a0c9c11f198904b60c98cbf025a330c627861103ba336491b8cc298b301b48a94c4f8326334a0eec0cb043e088c65e923119ad064e0c98aed032604b46c7806319d606140ee9291190235bc6ab8ceb017234a4029828101321ba44098729188e30fc06583fd18b201746a08019189d3166140869b0d32076c2f682350496093c62c8c9124a932066238d5718c718846cf4c4f81961a6c34b869107fa48c402e801d007a09ec1234c3f988e355c3118d9292ff0a7c30e482380820172308c47325d249020eec601188647720c9c193025a1a3c0ee882322d625fc61f8611241930fe08f8d54962b1a441788cb892ff047c6c444ed89da4552411cc8103b9184608f81dd832604b434d869506b207746ae8dcf19e60cdc61f41dd83ba02a405186950d3604b41ac81930d222c540d08611048a08cc131882319be3374672482390460cdc4bf8c3f8c0a4a5a4bfcc3f1a75208e96d8d208c231a5434d83591912184466f82e11919184619b929708134d749b185ed05c2347a153c69115b217b46f541dd8d2a1a6c096835903264cac0c6868f03ba34bc6ae8dcf19e6014c19b82a71b9a318c6ae8cf30172018c34d86990d1e316c0be823302aa02b44cb85230c2214a441142a79aba33cc19b8dcf0d2a1a6c1ac86911a8a0bc43028ad883bb04b40c981dd081225fc153868f189e149c69d846524e5313e3478c4f18c7149c0368691015a119412282630c46087c6894c4f8d1e313c2934c5f8a5206da627c06d0d2202b41228263187f087c68e497f825a064c61f8cfd1a6e02fc01e86950d360d6434783371bd625fc622c60516a525fe34a869b06b20cdc6228c5512fd31162768c450c9e191c34885b91b7a165c56b934916c530fe34a869b06b21a640be8cfd0d1e1a4419b8deb188a0bbc62f497f9bd6188c6eb4409a6560634031868f1a4248bc6b48d63054e00f405f852700a611942378d5f1ab61b1c1b385970dd6200c3ba805d078e0eca153c68f266208ce036869b0d2e1a44912824483bb1a5434d812d06b2064c995818d00c60a9c6448b15081201a405f80af08a61194237924312fe0bc461f89e90dd2204c3848729046600440ed813503ba34ea119c0bf007a01a434c8697046608e412585ed011a111c8bb86251be125fe9248d4e881304b40c986950d360d6464486990d2e1a4413b817d12fe313c58a868f265e04b40c986950d360d64644869902fa25fc178869704ee102458a868f0a4e076c02982f126560634031845308de318c40986e90d8e30fe61f8db498c70bc4031872903ba08cc1278c6292ff1a3c3488d4f1882338c62b833705df05544c7897f05de265a644c69125f64b1c90e4c81823e36020c9c12d03260a7c93c86970d3601b414f8691048a09240f1827b190211cc05f80ae9903358c69b821f1a31064e975819298ab0f9c02e4c4f99be4c4c62a419383261a3c9938dcc989b17143e141938326119c347852716291bb63768098962b322490549ed8d361a5c34882771a96358c67e931318bd1026347869115a227b419b824f189d064e0c9868f264e34da0c9c12d03264ca420449e988aa49b2204c053265606342048d4b05e2076c6eb8455018e018c6b180bd01321ba440987090e5208cc125925523e6054464080d7025d102634d86990d2e09dc2268d4b05e2317c6eb8691084a27a41278d62832704b4995868f03264c9c05f8053031a018c6a582f103b62c1437488130e121ca4119824b24aa10240a8812f01b232ca582cdd70d8f115404c80bd01763392204c0bf0d361a64927925483271a6c34c868f0d2e11340be93271a960bc4363412d8d2204b405180a90306064c6638ccd197e019c029828d25d64a1c66c92c525a20914124845d197a3134125801d0066102464380b325e110262138425199245bc6684193825a02a40518691032610246948b051a824b141248d0d268e08846cf4b058812340c9488c4725f204b46948de71b1e064c0c1809d0bda2c1458a92f3192a0f9c931805300c6316405980990dd2204c394805d046a01041288d0c992b04b420481931a52363c6818c470bda2c143238b1525e6065c94892f91bce014c03181830156027405186990c9e1a5c6a480990dd2204c39482350496) (ReplayFast.packedGroup 6 0xc020a4c06b0291051e0358146829b01ac0a6450b8d1e142a29ec36f232912e602091788813032c918440780c6035c0a9812e86b71b0435843538e7e05e63fa873482ef05e43578176854f17f413942378bfa111a0eec53d0327065c292414f86b61a8c1a9414b82961a3c98d8609184904b63ac8782813320443834015813235d400a80991add005600a8099025a0644094814b032619d4347869100d6053c013821505460a9a0c9c01523f202640ee412d802a04b404c91f91ade07740c9867525c9064e00a812d013204a48fc814b0d2a1a6c1aa92ef080e07740c991db0152067411b86c519d1064e20491f90c9e191c01380df042a0864093809f054601741ff88c68133047c00a8193097204640928d9725560054094929d19d604b46ab80b91b1e019c204818700a219d4972806b0d361a6490a8151030217bc05f8d9300ba45bc1f383c70c22362c6c6809906c612ec9a686f08973005425c8119024a1b1c0ce8dcc8d8f102434d8699242a060405f805d2562373225cc12d032619d497280150232049411b84b9015206749718cfd0d8b063c6b180b9066e0144033806b0d1e1a4431f814d02a2485a31fc027042912e600a869b081201ac34c9215030202fc02e861109724ac467e461188a602bc151872907ce36ba25cc015242a0544096867525ca08dc0c7805100ce12e405c8337242d12e600a84090d361a6490a8181017e017409692b11ac508de033812d0cea4b9434a869b06b200548fc8c8d192e0cdc25c823708b64c2c3088ca4897319d402a88e1194a18449ae4193825a00548fc812909724a746c78d57081204640928193255648520c9c6991b2e33ac63b8d290502061c0c9869b0c9e191c0a88181017e01742f78d9322de0ff41f38d8b1b3e36342da84af0b2a12ec5ee45ef8172019c4f4852b24361b9a25cc01523f24cf400a91f90d2a1a6c096835925de4cac094814b0326019c2038237031e17bc04e80b1097202622f7c015025a191c34a869b06b24bbc094814b080e0494204863f00ba17bc1fe868505d517be8fc81932656019c11b818f0bde12e40ce91f4897348540a884b88bdf019c36380991abe02e467b44b9831e1b9c408871905c2348466f926f26c108de8fc8c8d192e062405c833701321b9c4088719035e0544659819d242904b6096801500d61a3c348823703224d5a1d1c0c3058508de0968295002a193c3238c6704360074013802b23b6027402e823722ca1b141fe85ae846f00540968c67004e476c0ce8129029602740c180ab0d2201ac347814d1b9a054414a867523f208dc983935d00a20b0c19a84b90e52019c1d192168973338c2f68d00874732dc05d935e85bf00a41d1412d802a04b457691f9023e0772096c015025a363c035869b0d321a3c34882df25a20a4c1248027029a060408c8d6e85bf019c6758129253a061c69491f90326052c9ac8d410bda17bc62386c51b26352422a80990dd6200c3808d6f030e310c08c812518ee365c06a810705be12e48aa42a79a7e17b46c4412d802a0324035869b0d321a3c348812d25a20a4c1248027029a06043d982c2825b005409682a6881300fc035869b0d321a3c3488a56854f47e4094814b08124cf2096c299002a47e4035869b0d321a3c348812d25a20924013814d030204640eec2a7193504b614c801501921a6c34a812d03ba34b2153c2e11a4d07768fc933d01920a640ee82bf019200f402e812502321b1414c91f90c3218540559295242a0fdc04382a70dd20b8469884231a551ba634a86990aa60b846988c6f1a6a34ac2578ba90a56337a177c1fd22990a9e34a86990aa632ac6468c65195e328429584af08462ea20eec0c905321a6c34b8c4e825b04b400a419380a2014c649412da54e02ac9674015825a19d400a928703260a8c8f48cc3054632f430a82250b46335a0c9c015199a04b433a92870c22332c1b3845b0546331c6608289246a1b141538cd119ae0f440ee81931975077602a818901764c5200ac1dd1ade047c00a41dd83ba005409682ef023e260c3748d8893070a8c9428d80918f0fac2d7470983c244fa374cb151ae90bbe00a811f0d1e074428e8d80854f0a542d1861483bb04b400a8675023e34fa00ac12d0cea1a6c34b81dd002a363c6ab8d41054e311c2f682ef01961ba402e803f008200f4926827318a631244b746e9988e355c1fe8c6285df005409681dd187e0a9e99a84731b31005634a869b03ba0d6409686750d2200546ae8cf31a8a0cdc1788ad91b9a4cdc3028dce802b077409680150e12032c17782f10dd2315409681dd0d2a1a6c1ac80150e120bbc17886e9118e01a417886e9019619d434d863f0d1e193c323869722de01741fe83fb0b5e1614153898104e60234245851c9303078410542a78c8e1a5431f868505e20a9c58892fb0bda0cdc68048c78d3619d434b827705e2032c31f864f0c8e45bc02e83fd0b5e16144638aef0d361a5c13b86911ad2340462992fc918f078410442ef81961a5434d83590cea4b9469e8d4f19c60cdc46383e724c6338c620869b0d321a3c348817d05de315a463c6751a7a338c19b8d4b017211740c692350d1e350c02a80990dce204438c8c5f0a391ca622a845d1bb91c2609681dd0d2a1a6c1ac8675002a4c6417886e90e121ca43478775813a028429347298cea)))) (q (q (ReplayFast.packedGroup 6 0x1af40e8835706ba0a5c15c83330156068c90d921d89ca1a3290dc1d10d7a19ec2a6854b0a260ff424b5219862e34e290bcc9d0aa548560d3852ea41b155c2ba520b8942131425952038b361eb43e551f3894247ca8fec55724c147e635b852f23eb1f1441651f3898a1adc259879b1051479627285150a9946e635e86b0a36b181435a51ab862e0d5a8d3c7d71b85256614e8330923b019c03289591b861f5c48e91958cc61c1a8c8c0c50931463e35e918b85d217ba8c4c71702b946162b987c70fc50e963328706873b0e7400f83a4a3031c1c36a862ea2ef1fa439b9138a2df0314046516b809210ec8b1c36b073d454e34286490b0d4546164874305ad3a463cf87349d0f1e643e685730c6a12c26f8c4a10f3212c26f3c31b05ed377603080651ac5375e09f817e8beb20543d785f49b5f36bc6e14dcf8f3612c26e6c7070fae17da1b6c6550b0e1614027836d073d370e30285f49b8307341ab4dbd862e0c0a6dac5111b3136be3d787849b3f1f042964d99827e14126cbc5670059364e30f86b29b1f128c3da8d8d8f3612ca6c5c29d065d36262b385650059360626984b3096203bc1bc818108a2069c23b85329aeb19242c54d6f861a1ac26b4c1cb037e02ba6b1c2b304b1357e079815c9abb132469f4d5b8fae1c1a6abc81505961d3417c4d5595f219c26a7c2cb05f135260f182429a8f019c0308d3c9a87019c0328d349a8311cc30b4d3f95f244f269ec47f085934ee0318061035a056a69bcd370f6934e60d383569a6f202489e4d358ab217da698c4a309e934be14e82fd250134b63c487129a57019c22e877a9a5301a406080ae9a43006c1024d1f8a2e46e418980af00d205f268ec50f0a1134661b483df07791bc62cd87d10de1321e0d78c8700e9344e024808a9a1b1b743b94d058dfa1b6a681c15900e93406334820a8ff302d421380350ff133f628a818099ef143428981490036022a679c03d011533c614c8ceb88ce185a674c5fd089d1546271854b8aa21a842a54ce580ea321c0d84ce38d8e1a340e94cdf81923376021917690270a1c0ed881299af02dc01a842900f1334e02083ff00b9334604e82be999313ac28f45ab88ca14922d4c02901c2038c1e285a90b56196a663c37306e2196a662c0650512487a661c297068232da65ec463077d32ee23283fb093532e6134817524fd09d61358274996f03441614cb3833e02ba1a5c34b0d6132be37e921885770a6415d4cab87fe049a652c2970585328619380ae993b0a5c0d193329937068c63b4c978a56120a64ac3610761324e06e8108991b00a41de4c89836201dc643c6dd0e35320623783c498ef0a948c74c6f88de0f0a632c6f70dbd318e37a80f898bf0da462ac46f0779314e2148076989f027c04e83289887032c8c24c419d0e16547484c3f8056082a61ec46307792c5616b873b0eb60ce2588c52b03612c1608386cd8e061b32136c26f04da1ac2577c5a10c352bb63a6881495b31da4210838a94af1dec90c49ed854a186a4f4c4af01f1261e8d682049307068c28f48e18df21b32463c6cf0e7120961b083b284eb110c046427184ea1ab413848218f1a120a40fc171011120768cc8576903703640c286db0dc2026438f812f035e0bb419a832890330314220808c902f0da41d0481380ea1b8c11a48118d261d8c19d480b854a0cc2401c6d90d65200639a87ff8f8a14b23fec3ed10451fe60308c868feb02cc92c47eb80ca4b0a3f2c66723211f7e34891aa8fbb012c10245778cc215da097c063025d01e60308078846b019411a413180c604c209ac06302690ed602a83b4876701541d9407580c201d2206c06708190ec602a83b0877301541dc43b780aa0eda099c0630265041e02881068817019c205407780c201da16dc66505b50b6633282d885bb199416e44b78cc612da25ac663096912ce33184b285af199416b440f80ce103a258c663096115e633085788ae719842b945758cc215d23edc80b0ff91f3e40587da8f4f202c3d3474990161d22392c80b0e491f1e40587ce8e532064394473390321cca365c8030d951bde40186f68ef7204497f46c390221b0a3b2c8110ef51d8e3b287628eaf1d943ab47438eca1d0a39bc7650e6d1c5e3b287168f8b1f1c3e247b98f8e1ee23d4c7c70f511e7e3e3879e8f171f1c3c547158f8e1c523ebc7f50fc91f463fa87dc8f131fd43c447b38fea1f42367c8250d9d1ebe41287de8f5b20943eb47598eb21eba3cac7590f291dbe3ac876e8f071fac3d6471f8fd61c7a3b4c8130ed11a4e41086928e6b207c3494729902e1a4a383c81d0d251c0640d86928c77200431d46f18ffe18ea367c7f90c75005e36780168d9b1b3400b46cb8d96005a361c6c3002d101e0c284068dd7199494946e980da46d2346c6670d191b9e33391888d8f199c8c546c58196458a345c0cf2301105e0378416812301a4048408d80d202322c3c6690b0d10660378418883b01bc20e424980da0922120c06d0481090e0368242848b01b4122468980da4542123c06d048d0c0e34883028d0b199c34245058d1e1412283c68f0a0d142634785088a071a3c281408b80d2022a044c0690111023e034808e8b0b19a42c2458d8cd216322c4c6690b11162e334858a8d0f199c34346118cce1a2a2f7c6670d110c263488308860b1a4418243018d22) (ReplayFast.packedGroup 6 0x434241ac4e506863a5c7ad802100320744080812687f30d0c1fc86bf106a216c27285ef1106029c05280a30cd621fc30e83330c1e0c84850485b86863a5c05280a300da217c42d823106660c8481f485f8686029c051806b10be13ac09585271eed217e1a186bf0642217c118806f00d64cbc49f485f814a028c0368333207d20d699280a7014a028c036888706661864825896087f34c941fc8887124a20d44b0484b8bb61612421c8a901e6217a41ac663264d1e961298e5687f320d43d2884b0f4a0d0c1fc80a7014601ac494851f10850fe61a186bd00d2009400c889310e6245c34385ef10da23c41fc890100e60dfc1cf8e6e87f3143c1fc46f184261bc2437c06f00d6144428347a58f4a20d618983430d7a0294051833325f51e961a187a5106a214405380a30a3e21ba438c3791b9d21be7ad887110de4052438c06d00d63c3479082311d4121be05280a305c20ccc84e4851814a211e0118214906b029c051851f00d620d443a884382563dda3d2c6bd068601bc03588930d0e17bc26188430a12127c1fc87a510f221c44378663107f11fc40047a58d7a1a1c2f783f9014e026c034806d10da12543d28847123623f4477807308f6225c72e47a587f220fc3d243f980de01a442883f907e61122428c0a7013601bc03480250032241c053809b00de01a42fc93008f4b198c26182cf09ce23dc4288921128e474c3d287fb0ab6252a490c0a7013601bc034802500321764483c49b07421122428c8f70cc6241c1bf92ee90870d0c4498069004a0064036850f10da0e7c42188f710f2214448d890706fe01cc72c8231129521b635e84e70bdd210e28783430d7a224c2f784c3108621c4437866309421cd43cf84b106fe139c43648438a1e0d0c35e88930bde01a40368843107e211c49080730462395a41fc6631d2220fa421c50f11fa198c39a879f1086482a44bc2311241224e05380a300de01ac32585250a15210e287884301e6225a41fc4a1098a482c25884e7112603cc421837f107d224e44b837f11254cc6939852ea65f1434284864b265713942f7532983a2049a993c2cf05e70c841795325864249a2991c48b0aa54c768a086b4a0970c84825531b8c764c663cf84b09d6b145c2264ea59d663a940aa8e0086870ba457c83429c2b38e475a82f11c294bf6034806d04ee09c42fd930aa3131ecc39f504785920b6274bc31300d201ac74b4ffd81de05fa7eaceaf02aa37e27b5d1890d253856034806b1c2a3ad2758d1970dd53a8e2ac85749c7301b47518e3902aa055c7584e399d4601a40368dfd02a638e27b0c0a5014601bc199801495f3197c57c8f1f8ba619ca750cf6110b53a5e28a81cd02f938f62698d3e928717342ba47dd894612ca1a1c8cf1eb63a5c1a1885f059e029405180691266249497e88a901e60b643a0879f2416253c0e88333064238f21a1c0a500463a8410a8f6b06260b3c034806d00d61aac49286630686221c13b834d02ee03bc8e388a8868714444a18517122201bc034806d004601ac12587dd02ee0d0c4b08231080a3c7c8234ea19d42221c7b585170a2224444a1806f00da22a44b081f9046210147ea4f1f9e3e0b847fe527585b247263a187a09ed70c4c034806b038a05f2750c31300d201b4035827104f20d34355817c9d2f3a5c75091c911513a5e75080a5004601ac7b582151d2e07e44544f6b84963c2e00c802304093a8616780a50046221c1889275042a22a43328ea103e63c268cb82d69d4301a4036806b04f217ec4ab81fd1d2f3dac1708f0a9c2b3a841708e971e12056470a5275862201a403688a924ea07cc0fe82790bf6255a7adc0a300420422750c06900d63d6c75081591c3d4c5638386d50c4d4c4e680827885f308c417c85f30fae1d4a3f9c7f30e0d3d7638387b30ae53a8e034806d00d638847ae81591d454c2e00c802304154c266ad85f2a5cb1c1c36a862c9ec304ac49f4eb580d201ac753cea71c7b4b9475a81571c790b9617288289d4f3a9c7b0480f8e86203a983c4b906b94c0624d844ca5ff0b2c8e352fd8042006408052fb838a0d5a97cc1c702f94bde0ac81531c594bd63ed8828a5e7029404d82bea5e31b543834d8d9b1a1c02977ce9109614ba6357835c901f203c3394ea79d4e056471252e582a6055470152e382ae3912970c04901194b7e30791dc85e708c440a874d05e507b60f681ef0cb51bbe032827f0ddd4b6e0f08216a5b345bc18a808aa5a31494967c09d093144169a1840e83af014c0eb86c29f7344142958fb8a597030c130808ca58f065405752c5832e02ba961c47107854ac614982bea55739d40188ee2a54f128c278529d8ab215da94bc4250846381294ac2b322c14a4e31492918daa2032943d2a509e11b8e12780750dc64af2940c5ed081949e638686e100ed49de251915aa4e71f1439a49e9807227a2937c06d053a02ba936c0d501b237d2931c0eb23b148ee028923aa4c3062c09792d9020d496e050809f0c3102462c585f90bf6024292cc27f03b2093411a525788be16441d95255815a028410b9251803a0172927c19901ca0422924c5f3062e08bc18052438f7220b4920c6050d6548de13582c58186023215ec2c5013e0af2825c2310c0a412a91ac517010e0602918c5d30b9a2b02917d21706b94896211852ca43f12043e1521b85d2)) (q (ReplayFast.packedGroup 6 0x370a9d6d14b04b11f8e3f1866512a24eae6ad8d4380ce01946e147e3a756350c2fe87e312194eae032806103fe096c39b86650d25350e44087e39a8615643f187c7128707f44a148a38c5e069c154835c8beb4eac2fa88950bfa4eba2fac5f52762227c0338061085a1e143d793ac8beb4ec444f93ab0c46198403380650bea228a9d8d3ab0bf64ebe1588860a75b350c45147f78f161fda9d5c8a30c0a4eac430806700c2019412c87310f5e370a9d5c5fb113e228c6a185cd0fc21fbc31453a98b8207ec90653a7852a086a9d2c4af01f54e8e013801b0415207e060881ea743078410c539f8cae16d29cec36107694b8e062808e92ff11b44bf498388e6260a025c04b02013da61c2929c9c5f38bc9718f68a7370344066854aa733172c2e285d1186d4e5e304860517414e5606482c2a72717542e98b9ea72316f42e585c917452e765cf85c3173921d643a862898ef02fc63b538f807a0ff47504cf3817e33ca2b5c56b00594e361b1842308154e2e1998331061646927edc5a11fb51ba60f486e892d700ec1eb85710715148e23584ff0a45258e9c5896303fa25aa9c5c1f903f625e230ac19f0661184e30980ad0c294e2630486b510521d243e782e30c6e166a901c557241a18249015387859245529c2c51703014dc60ac9370a707058c0455381894612c2644c03119114dfe210839ea4e749cc299537d89fe05229bdc187017248ea9bcc2050b154dde33384e88ddf4af439686ee990f05640598c869c5f05640a98e2ea6eb0cfc29987c50ec14dce219839ea6e3094c03a417182e21ac29b7c159016601da644c15919114db6213807698cb00c40598c64a5234a44313536b84a601e29b3c5630b090d2e1a7834aa6c718249afc31f0d694d761878148a6b71d0c16e5359a31215e29abc187036d4d4e3bb92450e06492c00681069ecb158c2c347f58bd2179c2b1858a8b6f018c3fa45b38b6e19242d94c6582b23192720d3531eca055c720535382b2054c71453518bfa021c228534d861e0cba9a5c36708154d2640393478e760b5a9a2c1ff0af1319603b8c6501f14cfe0fc8f08a30b0c3c8c251d38942474a99ecd0d00ed4cee2fd86b0a6731e7c99bc4a109612c561648b14a26b231c16b511ba41a44668c482d6a06b1ffc3fb5029a23240d48148591206d446689a91190b26446a89ac5950b2e44d299ad0b30b2e4342999c6190b6d4c9699286b6a65f182435953278d664c963ff882ca6270c7c91ac6b724370ce48eac763105d468e18a9234a30b144409f817aa2bb0c2c1ac50438a221ac280ec5fb0b19401e2b185b491ef23dc6cf50038d524c4a7ffc30d06053fe61b083cb07613f9622a842308160e243b5877e9fb711c41df4f7788763dbe1b584169e4302240468f19861e4572371c27f0dc53c361bb865a9d63026c1b5804d005903a607481089d4302fc02e4e5d9ad2153a72cc7070fae17c272bc7d70f6d373e3d7873892971a4418586b0928f1afc8d1493f870624be2ac85728a9f14542a749298b9224a43d985750c6e19cc8ea82da925320343394921832a49ba48dc8fd0c6a245e2f88907a3fe1aca480d1f1054a185247ed24309dd23e60fe82db0e7e1d043d9879f0aea18d425948f789a2172c1c18e8691e318d4256857691df1fbc31748bf8d5a1aac0be817b008a0232425c563109522ee2c38585009e458a45ac7070f1210c2458c605114315648c285f0912f180c2ad85f091170c542fe808704ed21ce1c8839900590b7e00d82de90b70c7c19d43f986aa0aa4314434384120fe4188806900da216c1a185fb04f222840f987278cca3ac21a1c727014a0fe410483110686029c051887324360ccc29283212139216e1a182090e4e1af4188809b00d201b4109888b0bf6216c13c862b19a617ba445c21306861c9c439885b814e029430b83f910b61c9c01182151eb6028c01283c50666222c33d83211e32408c80d901d0c0612ec497488b80da01ac7ff8f6f05e24082439c6bd0c5617bc27385e28e4f216c05283f904120c441a180a700d201b443985e10bf6185c13b8279055207cc39348839ff6403c2f690188e4f029401182150e4e25744b0821310f3180c80c47278ce6201c406873b0e4e1bac89b88a090e7216c1a180a7014a01bc0368873208642f430b895b0bda434a439c85b06860294011821510e521d63e387f090e7084c80b486d8b8e257242dc5d310b616ec1a185d50b8e257447c84e70d8d216e1fc8343014e0294051885b0cd60ccc2e9832112c2186430290a090b7174c1a185bb0c560fe4104831100d201b416785cd12ae17ec13c88a903e6199478448358cd618ae35e868687f30824188834300de01a4036888b07f209c413c82a90bfa17ec45a88cb118617342ac81fd0aea3f947238fd30f9a10942f687ef0c550fe6436834307f2230c053809b004a1af441a88bf1176216c2ef85d91162126c1de88c509020ebc857485b90b61a1a1fcc019004615bc105420987f20824436caf9119d217e791900105c2416a428d0431cea093c834420987f20d0c35e8851106a216c3438209118a219405380a5013601bc03682bf0562084c8018ff91196185c2f69006841322fc43280a7014a026c00c80230bba176445882bf0936230c10482b103f612047ed485b814e029433588930a3a2314465861d0c1e) (q (ReplayFast.packedGroup 6 0x1f4aa56c4a1180d475e28b91d6a957198c39454a982da09e28ccd199125d505e331941714752f0e33194171785529e3319417184152963318d372835528e1c292ee896313441c184b09e331a4478c54978f621ebca4b54a18c1e1acaa4fc4a325dd52760fd914ca93723c48aa541d835a50727e8c2131fa1526631e86410b5d525e44b93fb155d52561178d34a4eb49d425b5493843e37ea4a8c701237a2542a48c01d18cd508626384a12841365e2c685870736365aa47d43717d952368c482dca7f3486c9af47a98f8a1ea43cf84a127f1522e187850f082204fc8a585050caa19643ef83030b1610ec0be947f1241522632b87dea90f07cc2c353dda7ba482aa42c4a1290750848235481899213545c352ef8cc64bba9a4d349227951ae348830f027e51aaa3fc07d038605f2a3ec66318661c043cd947ba416306aa3cd20b146551de3078ab6a8eb1994394880728b619cc26185bb080151ce0ff8f6b85920b5a7b4c3850cc61cd43808f6b0f161f1c21782511ed1452e288830f22953c361ba8f0ca6b74d6c3495471a2021c1aa37c30b237151b626484d3181125460ff82dc848f25440378247061e04fc0be80ad015646fc0e28330a8d7141432186b0a2a34544349546980e61cd43c5842ea8cf011c0454811863e2042a30c7d30faa1d0c3cf946105b551962648aa0a83b0c7ca0e546381e6465e39a919705b21e7ca30c639096915b61bb856ca8bf07cc16b545da416304aa2dc6651a7d3a4674884b6a86b50d4616545986de11a420c5457815a0cc2a2ac559233215d29a4c2c9269139662ac8e589adf1a446b7545388c2126aa28c0a1083d513e20f846108a151360558330a89700a420f5449862246e2a23c293049151160138029049202b420f542b815202aca154d9fa546367aa21c0cb00b9510607792989a9f04a46a7543f92362cdaa1ec4810baa189aa1dc3951999123624680aea873199c35d86b0a86f13345ed5435898a3052a19c63905ad50c60dd80aea85f34c4077812902fd50b609b817c9b03128c28b93fb0f6a4a8c3cd87c11b014bfe33292fea7671e7c3e94dcd9b9a18c431985f71cae13d26e6c8151b9a1ec49d941ef83de078c2c3542b849200ac20f54299526246c54d4d3789a634dc9fd53d3a7a620a2a13c4c9181950961ca884aa847066407281489f73201c39d87991f7150868e484b2a83f033c24d541d8da6411aa0dd417185150662ec856328114eee9dd84b2a6cf17649b35417a2ae4feaa0ac7e128271fbc31354118902189aa05c5d92815503e2ac8942a81b332c314821f0b35502e10a85b2a81319ac2d754078c122d8a772cee50c463b7aa02c60917f5500e18f8a5aa80344ec5ef53ff890244aa9fec4cd09ae2dda9fdc4a309dd4fe625884bf079214b29fbd3b5098e2a828e1c4a31a62470c25853f5a2823302177c5cf05dd4fce00f820aa7e318f4358492983fa24a28dcc66723714fbe1d78598a7db131418d81ad23f14fae1c191b0a7d316e42d885dd07794f9e24584e10a914f962ee85b0a7c7013c22853e189a213145c653df872e11429e4c66527914f763d08743208d4f6e6e193d98c0a4f5e3eb882b0d694f561cd82030b154f4e4048672a7a303cc25089b8a79f197c3318a9ca79b182435a53cb832202ba9e4c701237a411a9e3c39b08a14f162e48b00a787131460d53c189a2134c5d253bf856a46029dec29305854eee8e482dca77319847b553b78b9624fa9dac4d1098a29ca9d8c1e9053609229d2c3e50b7217829c6c0df02014dc626884d3098a2e3a8e2ca7d15862a9c24091c499f7377c2958cfaa6df0c5c1ac51018fae225a7dcc4b30c720b627b5c5591b993c0633180f31ed53af62618f010a563ee42578ebc9e033c04880536b89a613145544f01895e3c0288dc5bd22353c863488f2099cb02cc6724cc5831a33129a8c0392749480e2de9202a62302e49b84c8981663222801c6a520053f961b18fe48dc702d437152d188ca4b422d4c4710b5131de0348c76a5cf00cc9b5491b8c0a246a8f2c1c723c9314e05b8c52a4c303649304cf78a2a33da681c0311a054b6625284f68fd70a243f552138a224ec20f5c1eb0431483622a938c8a4706742914f61833a4df266cc03126dd333628b9350999716f49064cc1863e1ada405c1a3101532fe06292d884eb031413a488181924b9a33ac0630d1e019c66691a9199601946608675197e4c4466c864f0c8e22020a6c68f0d22053401492130156107c0cd80149d4300f4750468985361a226ccc6911ec125464a893b50119091e20d841900560dd46cc8246a76b007400f8243015a10629d9c63509e94ec609f8506a29704fc28286592349356e03180651a9d254604f80a1048600ac20c493d88e60a7c05748818b2e16e448e47e388de34620adc5f52762056a3c3c15d01e6247a0adcd5b00c6019c44087e30cca1aac34f80611a8e10b44a484770f0e154c0d381cd10b21a4c38b815a9103356c3f1866500ce018444089510e0e1e242178385123d220649e8d5b0cca22046eed14b1bb924f66ad88e2925b019c496913b12794ec63c483a491f707fc12d47879ab61f8c48f878709c623ea3c3c06700c211f41bf842d0f0e1e6c8d8892c92a317ec4a84d5b80ce01946e186651ab54ebe383878908591f8e332806700ca1f8c2fc890d1ab6) (ReplayFast.packedGroup 6 0x303a9bcd4cf0bf24de49d7866d0a2e17e4a1f94df00d2020ca0090e8a9d72f842658b82a9bf0c3c32a86590956162c09d87dea99f17e4a6793798056007c2b29378a99f17e428b8ea1287d531623f848114dd529e2ad86030be552964ee8ab114c629d455782b30902180c845548988d6149247ec40511f951f618794cd02f605fc00e81c9011951ee2e88a7ca8f30c0c182806d28d151d6035806d060943a61879469005a04eca664fafa1d214ac7d7546985a60b54016546380d601a40bf51c78cca471aa2ec8150f624b0427a8b27080a2d22a27c2b3149950fea27844ea85f0a4c121542581f2481c0d854178c0a4c9aa05c36b08315006334869105a6159c32d53ff880a246a6cfcd9f22754f862ad860f24921ad29e8c5d90c214f060948302a29f1814202914f236a17c411783170c6a0c140949146a5274d7c59552918b0a52242c65101a52619ca7fed14129412de62da85b1146711c41de480d8152068c8df415f82be100ca72880d12362882406c15f101a46a41878665080613bc3028dbd166e1af44e38a33083600ac056846d28161c1c8808be6901b057c406830f0cca100c2778beb0c0a3ff42b1929116f2176c9d78a330056007c1b582050b114ebe2fc9424a52312042e892910ce53ff65f385c31601271e33485f91e31203618786650d22100c30289c70bf2145c40691b9287e36f61598c2ba6be0c7c90d49c78c0a2f8c037840308362ea40568707102a1f5c8a087b10be246d431a8317299e451a406cbf30c0a19942fc82c928e22fbca128b7b0ba219cc403880d0e761f8436a82d71b86093431444ef902a1ec438387d709e613bc09486350bee499c11794c491fb129447e495183ce08120afc37502be36f44a889c70cca25bc07987010f3651e24e3c15f06ea36f44a8866529b219944e580f30e021e6ca2e49518cca290c4e38c2b01e625426dec665144e53645fb4bc38cca1c0438391bd02f20b6c5e1825a9b0305e43af8338978701c47fe4baf867e269e07781a702f50dd60af89a71b0228cc1ba8db502be100c5d794a7070a2f0a6c0c517061e360409f914b0822141432c830328fe24840bd80ef27913606201815f134e505c33294d9294d355627386e6975f057c20194170806529c0ff85cd23352e0632c8dbd0d6d269e3328a2717ee07fc5c085112296269c1234b81880650045f449a78a2e289c187813f22961044282822f0cb20c0c18b86b728fe209c9378733064e44e459e474b8cd6145c09f914b0826104428286e9261e19549f4415f8e96057c1bc866508062e044d38a43138e51a45e54b818e96057c1bc85f908720e545d78b8127c21994380879b06f24bbc9e884b69703199434889af1702120439a87c51aaa2ffca7781ad0a61355626b85d11aa92ebe3328bf128c6271a4dcc1f91ed51d2e0af836b146617e4a4589b906d6107c23691a90cd217e478c843b072a0c3c33284030e962ebc35e93c1283636046aa85d117252ebe1b5841f08da46a433485f91e3210cc1ca84030d8250649d78baf282d4ebe591940727fd2ebe21d83790cca100c1598baf01de1c0440a879b0f6212dc9fd84d117252ebe1879385034e1994394875b067d1d2e5c0874b29d926e60af836b146619944dc4a33883a1444123914a93732fc41878379080617e421c843b291630742518701102a1e6c3d8942f0969057ea528665080653ac0af89a79466199438091bd29ae1cd43e289a708fe26e4262852c9467289c5d789af08fe01cc9d7415fa94a51d4a75850f0bf2537ca7886650d221c043cd815f061646e44e980f328f5057ea7594a528ea143ca6f94f10cca1ca43f787350e2a20548a087010f3617e4a3e936729e6482c4dc8b49035a057c0388451182e28cc23b8609056618b2a79c0f3265e273aa3ec9d301e651f2a78c5f90cca2ffc9b3881517f6450499754efa8de2cf2a75d4a517e2271ca74c6650e0246f4a6bc0f3208d51d6a5294d708361074050846d0052007c044810129d651d4a7454eb97e2290c4e38bcb01e601cc70754d78bf2535c20194df0cca53bca75941aa9df53ac5ff5401902a1ec4a0054a5a94a5396288914b048e17e4a4554a5a9ca529420d846d29d153b633286d929d953a68d484030cca20548a094ed28365064a7454ed97fe5064a7354a5a9ae0c3c33486910bf2145c358840329da1af45ff94a5185153b620186c129d74d9ca74c665102a45043d894e727f64cbc61254e7a65e2feaa72d4d729be51d68d4866528ea106aa6fc6650bf22c0469f85c329be134ca128bfaa8eb1184a3a8d3ea9af199420194d71839538e18781c5298605eaa70c5c92299537e2dd85d10b8616142b18ba0a9af535c60654dd8f4e1ed2a6bc4a522b151d6a3a94d6a68f2d4c51d8c21162b0acc0ff8b14a29b19cc8a688070c6e4d1aa6dc045011153660ff9150a9af133426b8b8ca8e751cc51e54d5863e2d52a69c1ff297553469eb8abca99f04a48df54cda34a0c0c14e8242a997193418154c98cbe3552a63c129298b0c5c18250f987b60f641e990f8a98703bc82354c1835a216aa5fc4cd17bd52f635b81291b7952ee3329150a9730c7c8b053d78c1e4f5c44b54b78cca1ca2a5ac4a5143d52ce89d8be0a96312945f054afa2762a428ffc89723fe528298cc1fd16291f4e3e9892e927f0e0c49f87d3a632))))) (q (q (q (ReplayFast.packedGroup 6 0x5f24acd1a512b20c0a1a8cb3b280201f42ef8517061e0d4259dc15f280201f428b85df0bf20d2ca0d85d90b760c3c0948b3b0cae0b4c102858b072651a259dc66516761ca439a87ef0f7249249539379141549263329248a87b180ca1e5451856643d43148481272d492640a87af0e6a1ee439487ef254e541430293709677199439487ef167627d430282b50c512cee40a87af0e521fbc924860526e22cea949c6652525506e03e8665280f1764949c729104e3304a0386b297331824a1e4a138cca53e20afc30f00fa057c5098b99252618143328729104e0ba435a862b062e532a949c66529f2290a5e5c7ad0fd92e6603e85df0b76284c35e89c70cca1ca43f78b990c0a18a43138bcb08fa0ac45064bcb8562285a5ccca4317960ac45cc42d985923dac19f82d903e6069c07785870d5605ea509c66527f64a4a1b6d30114260db2520c07d0b76176430287290fde209ca508b5914824dc61578628a52719945ad91478e52209c6604b998b76177c8c0847d17310e6e28b85f9061e4a441ca839b0696514260ec2b117530ad44fd4a37855e4c4a0afc07d061e04a409f815f146e1af43328729104e0ba430286b5062e4bea0afc13f025219940af87350f7228dc5d486650d261d0c3948747183a2d34164831f1ed646cc10f9160983b199439a87b90e52209c2518d31228e17ac9494ba997c62ea48a384a517b128de33287350f722fc49538c1c82bf04fc03e89c702be506c3028a370c0a199409f830f0bf21ca4413940100d643a435a8587062e4dc251bc6650e6a1ee439487ef025228dc6988403295d23863028517056643a447054af8a2e17e42dd85df0c4e11dc9c3cea1089917ae2f59386a83704fc094866522ae30729e1c7350f7213c2470c5f90c5a18a423b85bb089a161c03881f304b9057e3328a2317e22ce40af82b30c0a4bc44704a37946e2d3415985d90d020af4309906a91c3145c2fc88e0a4d34f0c3f648e18c5a18a423b8447072a17545bd407d80fa28749e788e1151e2a7455d847f26d620025aec30f206222fc599c0a10a4928762768511027e28743328701237a538a50ec66500fa13b4187813f0a2223845ae9269143a2ccc5a58baf88fe13144004a1d80fa0c3c276813f11c22d74288866524d2287423f87290eb620042628a3505660b2419f89a7238d28763328baf143949a63328a29175e2cfa912c331237d2d76470866509da04fc288830f148a2ebc5ae515b88d610625d7c2c905661ca48e3875b175d38f61bf91b091c313b445d88e11abb0c5c93448e1861e04fc818830500da47448df48bb827e1444a72850686db22ec1b6850889db13b49e788e115662a4c6ae8a9e91c313b44708a9d00fa2a3c9e784a322b62b1a470c07d09da4f3c91288e11c7a2a0420287350f7252ba470ce3d15350b4616888e101ed4fee3028802a78745043595225952a35745504a13a9024a4416982d510e513b603e8a1309da1994a7c8a3c89db1994a5984a309da48948ad86650e0246f44dc8a1ca44b4f0c61944eda966199439a881522821ee41879225254e4fec2765225a93e1cd43e28c3317aa4894a0d54b38cca1cd43dc8bff17621014a594a13942653f4a789502aa0f1a7c2c65505a4922d42a17c1e3285d540e33294f9144153f65f186651aba3002509c07d29fa284aa80c6c30ece0e2aa7ed4f129f953fe2b18588a9fb53fca7e866524ed53f633294fca9ff509ca2d54fd8e0246f44dc8a16a4934b7c307855b2491284e50994ff080a53f2a7fc66529f2289aa7ec665061e13baa7dd2c117bd284e3328a1329f31c048de89b8a9ef0a4c1ac54f58f121e72a76c4d129d913b63328bd509de0b2427694f38bd61acaa78c4d328b5455e8ab92a6a7f710149fd54ed86fe527aa75ca81152650a654d84052851533e0bd817f01820232a45c01d00560e7aa40d3010fbe161a874c5670aca43a2a28c30f260217e42c28587072646b48745411952a504453853c78a2e17e404193c6a803145c2fc801f01060e6ca1f53798c0a50f29b8d2cd040a0b4c180415f8a46057a980c6570ace533219cc2af067101f6187807d027e347c81885170bf21494053841108de11cc7fa8d1d07260e541cd864b0caa1964254802d234a1ba40f785b90bcd40c6051880c9feb119420884469a3f17e4a459212869701a4037809b014e4c021a2c4a125dd01f69bc834529da01f40e2834b00d6028c05280a71a3d0d2e1cd8395072617e4a3490e9004e365ca67945110450d1628e9379072a2e6c274839b0726271c28b85f9061e19a434885810d823fd4864834506964dc4a79908d043e40c29fec51d21914dc6035947897372e6c9b893fd29d519b630286268b3f18143e1457ba9be43a21a8d47f00b901f62fc937907260e6c187851728c601f41a894ed138e15ec1a283010cae0b4c10285868af7145c18794f086a307bc874407d861e145ca3194ed0a3a4de41cd83950726271c2bd858129ea0d441a2817b030253cc09b807d22d61104a00864d0cda167c2d28475290243a2a7ad379061e145ca7694f1872a13a4a785401a1d2009c2559400a9e71ba4a77d469060152060f8823f015d2e6ea779481173553c60e2817b249e049aa77cbd917e6133c5bd54ed8d82271aa6fc06b00465332a67c5170bf20c3c3ef816923be11325cdcb9b098e) (ReplayFast.packedGroup 6 0x33048e58f6a94d70c3c849831706060b1c18f866114c629ac53091b98ab2490425292f4a12719849334bc383fe2f0a68ec6610e51248630282b3212520362ac85f28e97156430285f286eb07f48984247848e04fc1878d1d0cb246e4187813f1a3a1964288947f06060c5c8d2822f093e203403e850708061d2c208897f093624840bd80ef06ea49a490f91c509a213145c452698a2204fc28384032771487ea6886651b1a47169eb8bf486eb14f41ba91c4901b2034123c13f061e462432c91a5048e46e68188958848f144409f82470a0d4626288813f061e36d4284903129112036187813f1a3a19641818317101a3f363329266970319648ab425b83fe4d1412d87370fa9203603e880d152e198c3948827027e0c3c5c08d1c93b703fc041817e901b01f4187851109ce198409f8d1d0c96195432c84a729be46941818959045e1ba414e8317015606ec406861902f605f428393e901de01c420191891f9a46e48f989daa3730acc9d6518995364f5c54c51578a2204fc18794df12b206ec40691569a3b04fc1878d1d1b6a10448188524a2af141c8a7c43f02f9450e3318a96a2633dac8c48ea2a233446475148f7890223da880c477089143d61c185cb09461f4a874c55b0c063ff6109859a9f9b081c4ea8a6914c2299c10981fb098a3f32784d4dd0981147e235851e891b12142464e579a62395c2f84d6783fe3c2268fd0f5254d10ae202842a97a32844a6c8a7c934f0e0ca4f48bf870629ba45dc405070a4e048e1879d02521f5ca4a91a48af307f4164911a868b0e141a244ef8d2253348d28027005612ac0f6439b8cc251520afd3b30af1048e1c287d280fb13bc0af813f024601f454d88bb073618142dd85d90bbe504454c8ffd0fd913be0af813f0246198c277807d157222ec4e3839b0d7a176453289a7156d13be331815f027e13bc03e88bf138e0e6c35e940693c711fc59844ef82be04fc091807d117e271c35e839b0b761a042ec867f0bbe184c27784d10c0a433245fc15f11770c3c09f8511117640c468f88bb00fa1444348830f237204fc81885250142071445f44eda28644f20afc9e309da057c2ef8b7302462ac654d86631483451c53549e382be278c1ca94010bf213b418785df2522161403590e893c7048ca7589dd8cc64fea4ecc46b0835057e0af84ec91c30ac431447df88c2106a16cc6052201057e091815f0b76176416c86bd138e124ca7587df150e2ae45558a77080a51dc23e94970fda189a3efc7df151a29f4a768ab08fbf184c3ef8a8514ea2774557847b0c0a0ac4109908b274e40ba3efc605243e4ffc53742d982be17642dd812305b2271c33f87df1572299454a89df28ee198c451c2b30fe51f7e15e86130fbe297c4ec8a9b14e2181424082b31ace46023efc2bd0c261f7c4f18a7d14d62b0c26882b30c1242423efc6130c0a13bc268913122e6120489344ef8cc6275c52d92f128a10b660af85d90b76048c18782d915722a543318a4085b3124c15e8613294a228c52e8a81151a198c16c415f824613bc0af8517280217e41a587df1572299454a89df1556198c1cd88150e521a4c09487b10fde1cdc698840311c11f7e27781230fbe276454d8a7114be120430282b324d218b23efc4ef02be048c33187df1562277453a8a630902181450ec2b325c91f7e331839b0252455a0afc15f02462a04331815f09de048c8a38a5c82bf048c187815e86db13441b6415f8fbe2ae454a815f15551f7e3ef88a3a85253b40af8a7c8fbf2a4c53a866309a21cd43d48a9e89df048c18786bd138e13bc53b8a87152a2aac1bf93f715724e043ce87970fae45043d8914e89df13bc5378a81151a1344240941689df13bc3ef94ed28511f7e9ff8a7c89df2a4c53a837f08f6134454f836d8eba46c20afc4050cc613ba091c30f143a048c45186bd138e057c09f836d16e61f7a1b6c64d1409057e50e81231146057c9498b730d7a271c5e8812906d92f463328bd117d220543d894fa97a319948ab8bd0a1eb1ed43cd938097a319945c984d10e6a1ea46024b99a28249025b9c4e705d21b1a5aec66b140b0ba431548a380fa048c0af86bd138e177c2ec85bb061e199439487ef104e28144518a1b88fe19b2451c6650e52209c3f786bd29ce11fc313939709a20ba44514a05a4822812451c7290fde228c9394a0596e62e645e8436d8cca1a4c3a1830f26021f7c16391c705ae03bc0f985870b121aaca678351809205fa16cc7290fde0b641a88a05287a286a1a8c2b321ea18a4240860316e10b6623f93be824701f4187835105b2144409f88bb20620e6c4ac86590c9a1424037836d0d3e2d7434381230d090b6694982d8966f288459b8dbd8c0a36f2949c66527f51f7e98094cd0fbe0074015839f0b114926302935e934f0c7c96f42d986a2057c03e92930cca1cd43dc86930e861ca4413875b0cd6158c187924926f204a44d38b5305b228ea4d3c6650e021e6c3498743061e128ca0d869f0d561a1426184b3134e4cc2a0dd4810b0e0b1ca2f42d985660b629bcd249254e33045a9524999822cf268fc9590cb22ceea44850886a301f41a8941b0bb2177c2dd815f0cca1ca43f786050c4e11fc2408b1b28a228121a8c07d0bbe0c3c2fc851706960d4409f8d1f260240c459d89870b160e4ca3489589677145c04193c70d16)) (q (ReplayFast.packedGroup 6 0x1f4a5f4c3830b961f4a5c9c6bb09c228ee2ee868494430c3c510866b0c0a28e450f824717b928e650586b30252209ca0391a4944313ac03e86bb0cce0c3c27781290c0a282c50f837d0b76172c34284e116ed282e25292870d65166603e8515147607348c4929d0cd64c8c5058b93180a2fa461283830b960ebc2ab86091d0e1f642cc4a0b94424c045158a39141612842de893ea6471aec270932294434c04510529d80fa487e35d84e523154626187813f06060c941938d5c9acf0c7c36c93cc947701f418785150d2250e48ab86611ace462451d831f2529462603e8691061e1454a1c91571ace198439488272491359e5a9930113f1357618794df00fa04fc8dd80af08221464909474b8cc21d2a5bac38316e9231e33088c728e534de0e38552948f04742a94a4597fe528c5ea4345980e0d145e24a43a6721d02452c30f00fa145434885ff2871201633087070f664bbc94e8bfe8fb7122c62546e9894652d22b5c4a32961091e2de860306f904162478487015d01f6374856b00fa04141238c2d28da2fb2374c56b00fa04141238c2d28b62ad2082c56b048e01f40828c390dd2133460946e980fa091c2b581051872291c55f81f9269104162b5807d148619648c481050dd222941638a450fb6128432f913d1a6e201c40287fb228253ca522d45b152d290e2b5807d1aba041437488a528b60c3c54b8aa309425042452d45b15591ba6a3694368ad715ac3748a4315711ba69f281050ad61ba44ef456ba43e041452282c70ad62294a2d456b8cc2359a2b4c5690ad54a6e30291348e6b129439a92670f720c5c9e084f0948b4a6c52293f71487290c0ff94e102094fde94d93e5a7ca041294dca45157229144ef86e9148a091c55d44c1a5361302522c10527ee487c522830f114a19840ff92670e021cd418b91bd0f720c0c16b8129283718e42785411a27a201c40292a3228252f42785407845e1f8440646e98ab21ba290fc10527ee091c90f53f79a7e0412522c1051aba291469fc6611a7d3576082830f027e357418153e58ab20bba90fc4cd26d62a42522c4cd09a62f5a452c4cd09a6287a3a5c1ff17851ba62e7949c820b091c03e8105093f2fe43318729104e490461c4105848e041452294d31575041612388a50cc204144f28a4d0ab2127c32c9189147a128c939449f848e0c3c24f8a3d09461ba409492a725be1ed2374c303062e0b2497a86b6893f0c3c09f9189093e1ba2082c8a5020a0b1c32c86611ace091c3308ac70ab2462455984a3243d041645282470cc20c3c9f2810518521ca440a88270f6252f495341058ab2198408281ff0d261c1c3a187b30592526c16d4105848e0c3c0a8874b025204129f2c661061e04fc9bc8302a7af198425192a58ab2455268fd2a50d6d229612388a5153928b60ff91c4914b534c51447dba8b62a8a377c37908910e1e3b286da86fb1984394881528aa1fbc3d78629049a2032168c27f0ddd04163308aa91566229c4528ac726d6128496085591a3e28b43da837d070e04143cd87db05a2482a9d6c9db0a113c268e484b4886353d42184a2d9e1213c2123ca2d048e01f45f68a2d048e01f49d68a3ea63b4c743f653ad8cc61c048de89b915694e0618f860527f128b61238a2d1572534c5215379862e499a9a2c317212544d63308a1d1cb12f8e2e682b510ea3a8a5e1c2c9226928b65e185590cc2091c5f19301145a277a980c1fb23712f8e2ac8aab18020b24330915509422f8a516d3011459424e25292870d6d1cce2ac882710561f3439987e10daa4a7412e85f1212618b2980c4a524e5231e16488c6a37f020c9c2513980de02ba4edc511027e0c3c20989db28d11f1e3e38cca978704fc18791890cb21d2a374c729104e1adc8aa83172271091e123807d061e1ba48df93010cca4d146108bc318254d16187807d048e1ba494993018d7a0ba40e28357152e0c5c934c66324cd46fe374926897871ca441386b7062e20543d886bd25822f0c094806d237e0a4c1748354a5cb0c3c09f874b8cc220543d791a5045e1d2a96fc2c90fb51ba612386610d7a0c3c93383170dd14a46094817a91f3173447c52738592487a47bc4d111ed49a603e82470d7a0c3c09f85112312127c325865906060c5c17481c50bde05ec26184e701de1adc413882d0f321f14259852d09022df290fd2f5248146e630285cd0d6629ae9328ea28dd30ba497d4247848e01f453586e92372487c93491470cca4ffc55f5269a3962a2290fcaad239719948a351b996c22cb49ff8b4ea2730b1c1814f69880a3da2374ca6b048e450c3744bc3a582531c35b49e3904e4d7a374c30f0cc22f0c3308b351692278c252872928ba499c3e0882702520c5c296932f0d660c0c18284cb16c6180432686570dd24f9459151018cc6200a59ac66127f5287620182b30cc21a4c39b825d00e244e438387b3253a17b41bc9101143929ae59a824714d604a48dc807d2396304c9498aa2a3974b043dc882d0e6a1acc3328605157d46e603e8c2125262ab259aca6b0252091c59a91438cc2451a849c07106f2100c8804b358cc22f0c40a87b125824a9c59a4bc38db249045a94a6b80fa29ac5e18665228e4fec5b04bc3957e1814359882722861ca2535c24714d60c3c28b9093062e0c0c18282c7045e0c7c3308bc313ee27e48dc8a00a38b) (q (ReplayFast.packedGroup 6 0x5f40c0806b16da037c634804d002a2f461b5802c95bf2b7c57184d515e52b7e2698ade977710742b2836b0b152e4e06a810697030a741244b758bda08d25b6c02b004e1a3c8ec920901562cde92980148da71b4c16b4b358cca4f3a19dc31b06751f4e28884a9027a1f4c8ad85088fa714443e98505083204f48ce456b8ad652b45f54a4f863e293a58ac1f9044d2b7e26b8ade959b07e437548198092206230ec09f01421872536c4650929293e1908ada948f0c6c35b92b705ed291609c81bb02f528b69da8a91099629c2515c18102fe06ec8ec4a21823605da50ec0871d6927d63328d5693b7071c2a549a786422b32463c749105122ee28a9438914b0384071865a90e3139c34241c3838650c2402c51719d11f4e28885028e6b084c8d946e9856a4c4a2ffc683214d01ee03d817c8b330c84527454583460cc228dcae9226d13be240847f16d9121e15a87f2886b4f4c35941bf864a32820b1c163098606fc03e85150d7e07342a687d30aa6121c247830f0a4e04fc28d817d0c8a020c2218f20837f06fc1a2c661278906fe0b184ef098601f41878691068a10d434f869d037e14fc2a288050cb236d221ac34500fa1454187869110e2166432c86450e9610d4358459980fa455c2cc43458bfe15641878345114a0b2437443458cc22aa45598345058e1cd20dfc07d0a2a0c3c09f81bf12b2196446341bf80fa0c3c81881bf0a9521c6261887100f913be03e86bb061e1454348943923ca071c3e984ef1702269a438c5151a6d201603e8515061e1a4409f915702fa14fc21b92128e9704fc2844733a0ca430431190cc8bff2d9c18f85fe8c77027c04e83308bff29345638b1516cd150e23691388a3704fc8c488ba89e30a5c19841639a7e058a160c38516e9058e0b182c10c8a0b1c330807d0a2a0c3c34884f10bfe1ac435f851b0e66150c31d84a3293e0e149528bd48a872a3c56389e51ed22aca28dc07d0d7e196428a830f027e36d4284851b0a32150c037841902fa489400f809f01191cce59a8bfe8c772d5451e94d5162913c632282c70cb201f428a830f0d221d2c0e686bf0d62276c43889a709e2293460d81ff094220141c187db174913c603e81cd0cc2145418785590e6615ac367863b0f2e1ee425980ef02f604a427849a7861e04fc8a7850890e301f474b851517fe269c5f5856b10e1269e32c89a693b71afc0e686610a2a2a745638aa90ab2128436787cb276e1f6c53f474b858e1d2c45289db0dd215645268a3716cd1ba633086e90ad645524edc65900fa1454463c13f0a1201bc4ed48a5945228b459f474b8cc229b454e8ac71552156430284a114891ba660384a1118d0d163308ab3158e15ac95242c1914a01f4326921f058201f4377874b0dd228841a28b53063e4d1a4d3c13f27591d2e59e8a27145a2a6a1a2c4a306891ba655384a106890b0603e864d243e01f416386e9143a4f5c16046ef8a2a1bba160c5590cc21d2c16094d31456269c2508b928e970b042ac8661153e29d42509205276d1ba62ac807d0c9a0b1c3308a21166e291c3a586e913ea2e4e96f860510524d7a3a5c6610ab22cdc52386bb172616ec34284e10b961d2a5c9c1ff2261291e5488a5f0c0a1294522d2f526bd28e630193ee8e9715645bb84a50e95288603e8a1d861e145434894390cb204fc284843f25f1282e3e69412934f27e487a89f0868b1984977838317a1058e0b188a5068922ee03e86bf039a145418794cd234a51f40be801d259645bc523835c868b0c3c4d38a0b068a15ac3308a1d1176291250ec7351775282e4d392e51836128452249a78cc20c3c5f089a70e6a2faa4d3d2e517fd09663a1943282c7058c12c47d3861e04dc818425984b24624330830f0fa6306c39a8c288fa7096403e86bf039a14543e9856b134e2f845f487db171d269e330830f0e6921c62ac866124e62a723e9d1890e674c0451e44c189821aca12cc661061e1ccc60d8b670e6a30a4a278a4d00fa1454187813f060653348d28317047e08bc6ae81bf02fa01c46c082588e6701f428a830f0fa621c4399856b0c0a28e451a89a716951cce03e8515061e2d5451e82b30c0a2acc0ff87330d6a0c5c180822f22ee20324d3d13525de15c41be487180fa0c3c09f8303234a0c5c117829d1aba146c909840327b234d23e9c07d0a2a28a459f81fb2535166628a830f027e51ac18191a52376146428d926e8583181435d851527ce4c8c0cb852708de11cc2358453091613841e384210a520b048909127222e02f41b3848308161df43c742c18d76145427093e72646065c0e58527015a11cc1609090848f19ac5c9416380fa16642758163039a091c09b84ef8d7614548f284e50a4e121c2a9424780fa073435d830f0a2a1a44a1c817d088613942a941638b32091c187866100fa13bc0b18661134e1cd45c644ef8e6a2f7a123c2470b31058e25184eb0d761454187848b27ce4c8c0cb89590a4e04a40b1846b09e2112443887b4848f288425184eb00fa1aec187851517d213bc33586130c0a28e412389f7141213849f39323063e065c87994570a4d091e3308247228e2d1a377c1c7264513be51084a317d21564275866700fa145418784ef025204dc37786051cae282c58e8a09143a0df42b8949e8ddf1aec28a84e109164f9c99186850a4e058c2dd846b0dde) (ReplayFast.packedGroup 6 0x199c1758a91155212bc26a8a731ae20fdc6c14c61a6d62a8261fcac103f627925eccab503f6277a5cdc04f187e0e8251fc1fd03f228fa403c1fd23351b3631b82d68ce719cc403873b05de3daa00bd35109861a9c34e8017095e1b345cd8d831b5a043c8ef8cb50aa6376489a81870a5648f438e949f16212e6e9a88017095e1b3426186a70d3a1bd41fb83fd1ae2369c2a9810f0a56327c89a81871542244e91e80f30e3a2c4237ac6690cce17a2366c4c30d4e1a743338cff19da0fdc8ef85531735005e00b82ef8cd22f6c0fe8a90802f31849a8801705de346c684810f191e035489a86ff0e0a1bd43ac86cd1d423144018815901f11b361e383fd09b214ac68842efa6a21eac1e386cd1b06043c65a80d5226a1bfc38287690dea1de43ac84d90a5637648ef83e71b5a36fc1b082ef07691b363d586690082082c0f181d5040e1024a6586cc8f5719a4020820b03c6081c35486a51d4212e413b46cd878e0fdc366810f1ae235e46b9852b08ae13647fc87710f551b36489891517b214ac6d38db3195200e41b080d50d9a475200bc6690cce339c67f8cdb021e081c2048041191633d4105805101aa07540f18ce100ca532c6778b9b07ee33b401c930106c2005aa65c6a90d4a0fb44408ea104ed31869a884c30d4e1a74294855318c2532c67f840919b5532e06594cd10463a8402e8d0918a200bc08780b302b250946474c6189861a9c34e85530a524d443348667006e532ca668ea10bd2360c630810f01660564a128cb4a99b4d441e383fd09b2360c3d5810f0dfa44d465a54cb8cd2199c67f83fd0bd1531e3348bed03fa2a52a5ec1cd0a9948169028572a9671b7466c4cfb898633eca598cf4a96b1dc43b354b38a563752a58c4411a2552be0798a8ea67b02dc97a8425267952b60c78b929c7f155c7ae4c0d8cd2199c32e8bd9181e30242578e3f1819518e3339462a94b19a4a528aa2a8c72aa43338be101e626ea40bc043102d210e07786a70d52199ca3188431249529607989b4a6a319a433385d30b9a3052177c667095e00e41b0838d26a22f842ab82eea58300e4960549f954203cc5ec549d897636ea535ca6b23692c565748b148f5b1eb439c549b81be3d822ffc5ff21fd525e11e8306a92b17ec2c3548188fa18ba690c19d1a41482610992089473171451c547f8056008c00e830f29dd509606a8187284951de2868515029149f635586af04ed023601e808ca2df011c8b74b37966e0dac00a4f5f88e649f2711d4771ebe388aa3ec5f90b1951de0ac8e22a8e7425c2ca900895af0c8456b51d5897644d28ccc18901764c327b1c46307853aee75d8fed20d2087c80b4ebb9d76089411090009d773f641118fca90b7475442d4e3f8b924662713ce2702ae054c71f4e279c4e05647b14e3b9c76381a75bc01f00b93ab67068ead02aa3aea71dceb702aa3aa2711ce3b02a6388aa35c0290211517e1e584af13353d7e0ab8f5ea8ab174ca2a545d83f207ec560545786423a9a4a8c04112a151562e685c7186d211e42380aea8a30364083544f81b204c2a1ec31302f950de0f682409edf11ac7b741e983d2168c10b543389d60522a18c28d0ef550a61b3845b0765505604e80ab092d03a60d080e8a827477c2a954118ede1b92a06c04104160814a03c5fb0b094fde06583fd09363a842498461089d4fbe35d8552962302ec58853e79f5e43ba9f2c21313894f662b185d90b0d4f5e0f4829b042948ae064922a88d311a41b783c4a4374f3415a921aa2eb0a6498b9174992f0f3c64b53d586d6456a9e9c2a304354f3e18585050a1211ac1b581bf28f14f1634f936686ef1954282850906ee456a9e0c46b082d4ede3028a0b1d450fe618b87ef07f146ee8da831723754ed63e8882aa75b0c441aa53538cbe2c022f8d4150be14d260278bd0a32310dc8c84d938f82209c6c9852ca68f1aec2708684a67351e4072802c8f03165c2c990b485cb0b9435b4191847601f20b9c191028d05c60b981708e5b1cb43c040178ef2005a991c68d09354c4e211896aa6230f140158218a603115c25d8ff8a5f31bfc37a80faa5eb116c1b383b087bb0f7462f52e781ae061409852e581ca3d82960c361079612bc1c44a6d87f6032c29d8a6ca573404c170909aa23707f488d52b788be0edc06a818f0eee1c0c08352a5827e1964181529da3aa0cea94dd0a10b2e425a943c13f24e70c3c181522582564b0206dc0db01aa12ca909c2cb05e9482616782e2a3cb128425f51cfa6be231c8d951bb85520d528c4c557104e20a441587cd0f9e1b54a0651778a264f9a8abc031262120160438804a2ab144c991474b8a221d2a8a7c5fd27a931de0d18c76a27302d497351378d764792681c0b31a0536062fd8d8096db1a445b6444b80a24d4a224c44b0d56112289ac187172544c602091ce9d23198c74850f59d4209c2818c0f325313f4e0d6852e9ed301a4037844e9e4301ac03785089d0f192c32680ec811b02fc0464e578626073467e41959b1606540cd817c9b9f107400a4d818ace08042c34d5d83de09226abc19502ed34fe0ca895884af08c412b45f39b9e17ca69bc06b00da469269ac6a303011e9681d87a51fa52f460378bd09a43068c1814ce98d624ae40be4ca18a4a141a634d05b1cda094c7ef4c53806a314a602c19b23b12fa60138d2097bf)))) (q (q (ReplayFast.packedGroup 6 0x64037809b004a3824708805d07fa382c1f687931c0d38be06480ae9c470624141877a9c2b0194144924a9b330dbc8b24cc98c4a38423c9cd990176015422a80670f2637fc0f48cc9249606240c28e031c1e37d403586231c26496c64d4953861e33f23c9c95319be4a5c06489ed0176015422a80670a56325c3c687930ef61c7c13e92dd036d33264a98cc89b43253c6f94cc983d20154033845501761dec3c68367248a0ecc2c78981017611547068c97252e188c1fb88550c3a384a13fccc9241907a613e827f05020a146fe8dfb03d2384a6ccc3cf13d9365e0c381091be534de6fc82251bfd343e01583bc99eb0ef4050805c99db188c7094cb18c46382a651c6251bfd328608f8e00991f524402e4c7987c621524a9c187030a254c6f94ad7881218847084ad58446087c7088df90c46102470549ed9c1a26060928e0092b713fc8d44957861e4e124a9d24f1be9253e0878e009277388c7524939863e0c8456a4933863e2b5a490c31f0642279a488c32115a521f6186887c92174a5c779490992123bf42138e0a921310a42118e0891d334546478d0f119e31aa472c36124ad237e3348980919f12ec00b48cb808a0402462c04d0201230e00b888f8cce230c44784c5099a2a72447c8c30cce223ca6348c38cd2199c46194c7099207f461648c38cd2199c26284cd195122b625d8cb09127328c6db8c79293a005a447c4c91575221e91d844b00260ec243fc4e50d0921f6183819b060121b6075814690d315c45be412f81b21b6c37080990e3e4c0c097485b81922156021805c89f30f5c8864439887213e47b74847803a00ac1d047e5863645823a2c0f3238d0cbe7178eac804b174c012420990b6330208ac5fb290d009610480a7004a0f1408a89250e8a08243f2894f0cc60cbc9d78933175e24423f2c11512ad028e05380a300de01ac65041158412029c012811507890cbe053802507790456053802504120ef42dd8b730fca19ac3a280a7014a028c04d806f00d2008403585bb09ce1a143088ced065e149435086a31eb6141c42385b10ac6045451581d30b9a215208ac069004200640358101022a05f23f2cced041216ec43480a7004a1a8c27387e490d319ac05380a5004a01b4011806b234a195c10a93e88e8b082405380250e8a0ef412383c490cb198472c48578bfa457a3a2c74510ae0c5c6cb8321119d215e7e688a88e8b258405380a50c32181405280a311d20cc418f935f1b421b62285c64d0cae16ba1a5cfd51d3d0d0e71b8f5902ae3aba159c5f906960e547b442098b76242410480a50136006402e82c30b762dcc43642098a1616ec10482b306851ce67208e3a86870d0c39c80a50146026c00c805d0662008c00c8205014a085c0538b7313da2584454888712ba07e43078fd08e7301a403685fb11850d0e05280a306860ca2159c209014a008c2dd8215014a028c036806b10fa4e2a104c50b121608242dd87390e8a0acc18d80a7014a028c04d801900ba211c27388930d0a460c6768cf50cd6047c08c901f10ad0ace05380a5014601a403680230d3e1a8c35d82770a4a1864a0c821706360acc80f887e85670c6c15990728e7308242dd8745014e0294051806900da232c39c869f0d461aec13b85250c32248443247398b761d1404d801900ba139c2e386850cd62312104c5bb0e8a082439c88ac8e8b01b403583051a6e1ab435187448e7308242dd873910d2239405380a500da1864825474581360064011805d09ce08148a94739859e026c034806d0bf609c413b888f03e6208c35182d710e21ce433587450642482446f490b8412242c474420980d201b46cb82090bf60c4413b490b8cd216ec19a8939119e0c6448549398146029c04d80a5108e3664036806b061234dc17586590c9a254475d490b866a028c053809b014a211c2dd890912ba0baca3949098136028c05380a5108e18642d948c3861a09da285c50b12ad21f6326939e90af01a4035817710ae515c462485580d201ac0bb88551c2a230a285c0a7014a028c04d8069003201b4011806b0b76017442384e716e60cc4161889319ea2424326866b0a160c2408f811902ee082c43e8e3910ae170442a49098b76026c00c805d09ce01bc0349347266624243424893814e028c037806b11264d1c34286a11941224e037806b0c96224c28685088a1701bc325806b0a1619ac03485bb0d1a460c484c9090d3e1a842268f6907e20d2a484c90b127216f448449398b7a254c9ff89389217256c49d93ff1215527e1909266a667029c0529332a8c705540d8423980aa02dc11c5351a48a0eca8a6c779233136ce05380a30a49365e036806b19fd34de036806b061a0c1267fc30b060921f6034806d04e217344a9887d0462230a4abc5cd12ad33d605380a30a4d33be161827099db029c052861899c317e46cb4c8b8bf21612458c451089a0de420188b098c3098493f42ef85de2a72606c6450d521a9403680691a6e09dc10448bf890229ca403c8bf15110bbe1c28a8e802f005c33382ef18c22a42177d35105de12bc3348667100e30540fe86690cce466c60a4807802e134c60642ef8cd2199c1778be08ce7371c2d84017802e322c0e393510ce612bc40394a4995307f45fc46739916005c0e3946326a219ca177cbdb05de4532407c80f1ed5322e00b81d126a2) (ReplayFast.packedGroup 6 0x17f44a341e9a7ae0d1c13c40d391d6034c4a78dfe81a723ac0698e1303d2384401285ad1302382c2338792930307a4664494f81a6384c0f48e11004a16b414c9351015d23ae0f48e110192032c74f4793815e0a8c92b40d383d23844069858f0b22381c7ad83b381963f42069c1e91c22034c6fd8eaf11d6382c0698dfb15ae37fc4a78e011be60b8470182971d6d034e06981e91c224e9c9d08d3681a71e4c703845f03d238444758e0b23be38141e683610766491402a8601194237dc06985ad0b6626040848df3068e4f5c8f581871bfe37f4701915f1c29260630081e90f2616cc9eb898093db0a14925498183d238444758e0b23be37e43c98e0708be38141e6836107661dcc92e80cb004a16b46fe8d3703b2371c14a84611c120afc1258b748f271e4c2318e0b11d707a472c479383d2384401280d30f2637fc11182251bf637e402081e1005a0da41b9940c8f2707a470880250b5a03247178dc7052e37ec4a7920883d3260456a8e1303d2381c1f688eb1fb507a63c98dff03d2253c6f989811c1632846fb929713da114e22b8187079e12ec229800f110d2b563c98dff130232c2229c3cf08a5169e1f685a712d749541e14793994237dc71b87931c2625ac70047939302382c6508df70b5a4a0c4128e070f2638224b5cca11bee38dc4b58cdf1302382c6508df707da381c3c98e0f262638224b5ccdf1c0a253c6f981251c1a2b5425d8e0712d6383a56ac9811c1638341ea8ca11bee14ac22c9297129e37cc0c38b870a9625ac703879306c2328c704846b266526061fe89811c1d209623692d288a7061c25d8ca28537115c1e48824851f125c289849a826b03446cb40d3805233b470381351bea034c229845b25ba383a069cda119860a6c7098e411c1e3d649aa894f1be60a3c069818724750a6e7078cc31eb24d544a78df3051e034c01085ad15aa37fc14d8df7030e38bc2358e0900ce48ea14dccc315aa37fc4a78df305363a946fd4ad585362b546fd4cc3853637ec4a78df31c76384c1708e03052e330a71dc29b1c754d564a78df31c0233b470384bb024a383231fc46b0c7d4b76704863f89fe107a14dc94f1be618fc14a8dff22be0a84701818f05353d6601085ad01624a5c05784651c153a961708e031c020d049574e41826a37d4014802700ca019c6fe8e0908da09240a2841e826b04d470180211d4a16b49aa8e411c2604a4014801b261e3d6209ac1351bf6253c96e53559c824d7a7acc33328d24e2a752ce411c2604d471dcdfb129e37cc1528e3a9c8304d46fd8cc31c82253c7528df29c8304d46fd8cc3129e37cc09a8dfb1c020b8475b8e02826b04d40138218826b009c9198e031c8238442d18ced1c0e384c22f894f1be6062c0318051051e034c01385ad26aa37fc8af821527ae4b240568dfd244e0bc409a84eb0a4e383a720c94f19da04a42dd8e41054618fa720ce870a1616bc32a80ec99db253c6f980271c82380c1708dfb28e608541f38ced1c153906a399457004216b41dd83ed1c82384405782a5052e3d62a39c029003633d2a2bc029078a11bc70753e989d6107a9cfc2491ffe090a147c27d004e085413e80210b5a37ec1408dff1c5e37ec147935f9c264d462398e0ea6273814703836108ae015403783c7252e16b423593131c2632846fb80c91c5e371c9a082971bf637f4701859703124d4470a53138b5a11ac969c2991c5d4a0e23885ad053238bc00c80251102384275bc0c925a5365e14c928299872b546ff4b7585162dd24c0c9ed019611942d689811c2200940578d971d6e0a8c6614eb79bfe38443108e129b2f119406585ad1c2200946e38cc3a62637ea4c0c0cb08ca32846fb85ad130237fc71b8dc71bf6253c6618df29303477c20480cb08ca25ac70385ad1c0a0d841e589811c1201bc0578e0103d232846fb80b91bf2043c6f981870976328c22f8e130546524a651c44b076126064b58e071c0a0f2c0f48ca11bee02e4033845b1c02043c6f981870976221a4b5cc55003e25ac7088c4311d7007c4408dff03d232846fb80b906de382403383691c0a00a42d68e0b0892242422a89811c1a14ac1ea848311d61e346cb877a92d731541b78e0906d238141af8eb71c16242422a89811c160f5c94b8ca11bee383429584830f221dac4b58df90972328a75bcc5501963ada999c5ad04fa0a147178dfea62708841118df9097237fa981c3eb0a794b761708df2a52f02ec6d0526d8792325292bc2231bf516b62d68e0ea41338ec6f945ad8b5a06846f945ad8346380c2d682e11bf545a60f68248a2bf02e46d0cca11bed16b62d68da09c731c143bc83b68b5b02a410a802b003a086c04e805d22be38e42d683e71c223d6c709515fa5d6381c0548215003a027402e83c70436163c0c18e1308be38040928e0d09760edc3bb8703020e49b40ce8e0ea0e7067c084504b831e385280fc45506c610327eac36707653d667ac8e129fa30f9c75b91689eb7187c7054f598c4237fa757c2211bf13ab61b19312853733b4705829b1bfa019414a8dff00a209f43bd8719015a02a470785250a5215046fb8337036d33b614a8dff054633b2752c295052e38ec6fd4e9f9946382a72cc61f1c2139060658e0b019237fc1f68cc89987032c4118df9043e38046ff8cc31c770b847014e3987da169c92a83be9c6f)) (q (ReplayFast.packedGroup 6 0xdac1ca84188ef33d2c08790b4845308a41fa83e323be0f1c0f08f2927ae0d1c10a91eb27420a8c3bc8fc1023e42d23bcc58f00a2413422b87791f8e12ec1db92451f623b4476c8f571dd93ec6a568fb1023e427a7e3cfc7023e432a3bcc4570e0a48f43bc904b09760eda826cf03224a43ac89684bb256d38e622f8e38a0970144847905521e23d5e05e904a9e530fd41f191df1eae07849eb8347042a47ac13e82a31e5241343119132a09b02ec0c380510a56114c82690e1223a019419b845923ee4d5a7abc18704520fd41f191df03c23c0c892910f01aa12ec9eb8347042a4144844827d0546019405c923b08be44b2794d3f7210108a69d4811307ea0f8c8ef81e103e6083c1a3821523d64e84085827d054604640a78d5504523d5c7a886231e5108a685a93cd27ee08a425d90caa7ef4224229908ea79b43ac22990f084530cdc1148b4aa753044c08c8fa8a74b21cc10553998082082a9c8ccb7015a03429c1c0e300954dd62a981970a91231602588c50b1511162228d12a6bf011c105535d875e1ce211ac1db050e08d26fdcdfb06114d5623684189a1b49b46868cd6927b01b449e42fb83360bec436535196e22eb41c18bcca69b0274055849aa6970c2c180494f929e01729a1c0fd02ed4cee8698781202d4cce1959098a64305dc0c08511180946868d08ab881a3034424d531fa5624d0c97a4ae995d208b2929c19d08d6476c01492529eb317347ac531da3921f7298dc05d0192032c8435319856a4c62989d1df27ed4c3e06388228bb7176c7b252e79fd2419410f9012a5bf0bac093432d8d5e1a8c231832c9b170c3418892bf1b154b763029314a5a707cc7b251afa35e1c72967c321263d46be91e8ab89f8b46bc4624d8b9b1609c2797c0b300f13c5679b8f150ae23cba19dc1ad06753e667cc8f950c423f127ccc6250c3e3e6252fc6630cca297a911d09920b6188c8505119859607f488c428da4461272144c28d05123fea963d1c905b54b160739072a5770c8435b4abf830a2afa3d4c4c70f51114e05d84528fa7009c3e94bdf8d222f7a0b1c56f02c54ac622d934aa03f108c80f4aa78c822a9a950c0d122c1462e35e918a8b931afc2e445ad8a2616b2936c45724d9323e0648c8e904b01bc41242bb81a20aea94bc069264146462309190a52311b498751fb82a64b9a8bbc6bb22ed06660cc91fa818b0314a585283a74a17a2940c66326351f4e00d87d297bf1a6c5ef52798cca4b7a3edc5130fb529162888a449feb143c7fa4e058a7a4a842264ac78cbe199455940c181824e0a55fc0b328c52ae60c594509563144c2a9869f088d23961e688e4954f192432b864f1c092a6e1fe83f719992a36150821a94fb06b49ba4a4180fa170e2fe8f18893b2ac45208ab9154e12742668a7d158d127653e8ac7093a2a342e194c894fb2a9c1748a9b14fa2dcc8bf8abe8abf155c2af9500a4d7182498a52658cd6506480387091ec90cfe311833ea2ff177441a4ac3a2fe119404e8524893b290455c847f0ba6127255fc5bb0bbe2b0c8c48abe9537290455c82e924ca20b49978ac3106a176455f88f7153549965208ab909961ea454d4209835a082292bc1c70a2a495a8c4c60923124cba92bc4e527dd290654d866314822a6c57c8ac70d7613948c58ac3265e52ac413522f8d7e1454189922f1b81470628a91c0a4ab03bc94845c98a2a52f22e1d47b0b8617249d78abea31719ac8c54d6f8bfa35ba921c669267535562ee8d54a48329ec7ad8a5aa413411473b824f20d5481e30286091875479e28785f908260e4c227516188ce126a8afc55b0c1e166a43ac2b110e9282e330866316f924be3028a0b125d44f698e8626a07b18249e693b50b353ff69eb821b05420c027ebc5c721d1332ea468cca9fa33fec17890088aff15fc2f14d8d8cc636327adc31f24353d660fe85749e3f1f3c7fe4eb7806a0e24a0880768aeb199438386930f661d0c36685749d5f133489e49078c0a241a74fc31b0d6d260e1fa839c8d73479c35c4333854a068c4c18e9f03460a942398527027e0cca752c18703613a7e0be943d2699260e2888515130539a62d193d29cc30e54a3e45bf8b7e49aa72cc82705eb1d3c951941b05e92b5622e8ad49c8301c412787a4998f331c1de4e3b804e00aca458ce1074138de537838514e138be060808e9c2b4904709d265125d252e35f894a9c232c4490389e89c1f02ac9674e0d8462529a705c5850aca50fa704c0df0291381e022808a9c0b331c1e048bf917e2a824c0d399130116b631e86470b59380e01a80b302aa49e409848758b9a182443a93a89c0319948b042298ba63c7c95d82289bff1a842284dfd862a05ea6fdd35d060137e62308437083537de037846b25892e765ce8e691c9609347304df58916461a6f9c6af06ad370635f83131b81051e189830b028d371e2fe84969b43101492184f28b87170c5614d9784aa0d4c16b4d578bf6162a69bc1fd14a533261878cc89a6b0de4201880486730c7c19c4ced81fa468a664cdb50e963484a444cc383461492658c5fd00f928762fe8a1c99470a9496349ed817227b2650c31306b12e765ce903d04a23f725cec253049e3f5a5c3c6a11a692b5e0cd8d5695ab0d8c9404981a7222e72061c0d301860984958494f813e0852475c3c70a791e4e29d917e8b5b) (q (ReplayFast.packedGroup 6 0x1f5290bc279288e09ea8fbcccd17a228728e0c1fd03f627522aec4810ab939762408bc686134e7c184486f8c1243320a0c0a91cb900860108140868f21bc1a34f998a2e3e6203dc31100f538ee0118e3a992f02ec64b4ce19e42338287bc6bf2381375e2888dd68fa700a43e94bdf8d322f7a790c56521ed276e03189da9457493400d814d0d361a64348868f007a00fc515487f9e424f3a0c6c6bb10fd04be0c6812ea3d7176493251898b9a4622705c5f91c1539061548e409c77007471d4e238172388a64bc457192d46eea3a9338a36f51d4a7751b5803e0214026943e9ad335a40bd51ab8c0a1fbc41391bb0c5136d60e28db4a2fb073428a8e5701be50f28b6d0a52511231e46391b4a2c30e9c8f2514da34601f28a5c69f0d4609ca162c267058944ce27191298d7e45b2893c6bf224b07443ed512189a6519288ac2c92229447e82d86212141447626994be82830c34014801b29de51e411d8141015d445ea36948ea09b0c2c8265091a12209ca88ac0f324e941463379050823b0c2c8d54117822e04741ab510b862a490a87bc3931915401e2b1900706d22de2878c5150d7e46da82bc69f20ad43ae2fd8946a1c70d5c90b854ca14b027c056849895e7496c8b04af195e213345795091a8ce09da847d30f024d074e05080ab03a5422e2029470a11303cc6c650878a1a1ac2842c21d25b609ca841c127007e510a599c09d166537c66f88826883b10741cb8085287d28ce1b48a32a10314940ce8508a0fb09cc9af8276a0ef006c0409320a0af1aac2a95055834602ba6c9c473053202ba651c1cf1945197e32f87291b25414e25080f3258e12ca828ce2b26a541360df94ee9cb30c8435b812b1cb1412e2898552a0470c547eac0870a2e05f27e4c15325153f1e0958fc699431afc0e68ca09f8f20543a6928a9f83073474b922f0b912b2618f832115913d7613b81e726bd20363308f5c8f971f2c3d7880c9ce3027c8be4e6f9f8239c421284231cdd39c685284291ce13f0673990b9084e429a7d8d1d928791f5618a87d49f3335bc0b14e5d8156505472e4f718bfa51225e1c1fd0aae2f0a39bc7371d451f562fe808704f11cde39b87d49eaf0c3c952874a970711cc29242c197060b045cf4dd7861e375a207c12d081d36d609d9342868f452c6da823d068d033606693bc9473156c51c41b981e64f720d9c2130b8e4e22049c1b9012606ca7aac0d91ea9105e27584169eab13ac0984f51a1ee408c2ca90e29e7b1f3439d86cd1285160e2c18f3c9e9b0c5404385fd04f53d2e18a85fb11753cce95c8f328abf157c7f14f3f8cd617ba2afc5971fdd15763018626839315742af407b839201ea1a8c04d06a13cae32d82ff286d2b76240847f15b93ca61ca8c8a9e27177ca8385df1ddb1a1432485889dd3159c0f0858697b34e1428b86ad08a128fe01f805c869728fc5ec434386860d2a768ced102ae055475c4ed181a6054c7214ecd99e649fc28982369c3b01ac9e54343868605640a98e1c9cd738ac6c14e479c8e39cc05e8e629c8f02d405b90629c7339d40ac8fa89beb1a74354835c99eb33d400e8df48e6f1cdc12b4e2b8b9a4e4a6fdcfc90a5644a26fac215015a0ef227cc3e323c509361268e46879b0f3427c4d0da20e44541e4912482cf07840208167129d2b6e214803507920d8414d94b50715276e03080671c55237e6fd91d8910f01940318f708ef30c3418046d18b9a2f3a03cc455084a120c95480788c7f0e1445a4583a1be12ec877457d9872246c6114239897634320b3d3a10472059a285c05508be491a11cc23927410d6e798835b1e4510662578039071908e60208238868f12a41a3435b8c463ce21a3c4a700590b9e866862320c9059e0b381e10082082c2b1940c8473078491442298bfa37d20b3d3a103c24e641f182e707ea07841fb8215054609f405680a923d60d1c9eb858f045200941e3804111be15f443984190b5e18fc0b3861f0e1243cc7aa9057222e4484848818f00a201947ea80bd0da1059e1f184190e120fdc2be85af28320e542c1839123be2cdc1fa858f0a16059c679861f0c4a421483b82391cd5059e07e87d31d0e149c4ed8f9902ca059c0e2835a8473420c795806706ce063c11c450b87c6142a384c45708b21154885463f85ce0fdc31f81191c7118fe1fb863f1d0d142e312861f1e56114c84142e787ee08a41fa83e323be07841078103021a47ac08787090ef24f5c1a382152742053c151850b06120b9c7cc9223066e418c30f906a85cf174c56d8b67059e293c8da88c705cd1de637393a08c7f0f1c8ef863f0e123a6c1f18ef907ea3bfc25d81e127ae0d1c10a91eb1d9a3b5413e82a31dd20194782818f08be221c05c8eb9023e3b7a31fc2290c7e477c3bc811f1c73078411491df068e085415190c70c42418a3bcc1e1068e08541518f988c7f1c2411483f507c6477c1e381e127ae0d1c10a93a104fa0a8c2c787790c423d4c82991272222035403284bb26f6116c895911f06d618fa3bccf25210e41f484591d5097638e2384c229004a07840208ed08453477c11487090ef23d42768c0e527491de68ef810f21891c2638483471da20f1c1f182290ef23bb4834862321a53bb69d0858f03c2085413e91eb08ae015408f810f1e263d3479f8067229a3f52768c1e100820854056820b0833) (ReplayFast.packedGroup 6 0xb8c3148b8f062e0c843f787f115c21f3439d87252696503c4dc82270cae2e2450481f32949231e5668b1d0b76174c5ae8b8e85c7231c1714acd856a29cc33294b885b3174c16c425783f2095c1a98acc994b18ec65254c9856a0ac44fe54c7818e3372a5fc203040200b2a5ec05500ce116c9254dff8d3e37fa8e0d1c114ce07e44fe54b584f209ec1499394a9631a8c34f82bd25664d0413c54a58bb25252122c07d04895276034806f0899520630291dca79f07e4393535b8baa52028b7c21f19be417a81bc6bf197f19a481b47ad8cca4d6a137cfd70f5a411a023c047197e45bc137853ea62f097c10345a18b424b0a983c31f165948be15a922ea5ef02b498b52e9842625b28a4d3d7274e09c269fcd3f1ffd442600d9306a0b30a5c3bc50378bf2452259dc51116753dfe35092e8998f184c28e8cc69ecf1474309939721a13c1e2ec86869da332dc445457da79e15f2755c279019a09ea676cf2119da524a443ced11ece3b4497b8eaa83b714743099207110e44247838f7f20b240dc01c80d700a6076ca8054939b0200b41018ce0a92317ec2b382010b15523e75084488fbb1d743ee4c198d1e143c7b84b6f983211fc5b74e8d88ee167a6c7c0f31b1e3a322aec5c50ab952262e3860925e34bc447054878cc6199453851f58a5a47d49974c4d8c123132a3fc7a9105933a628b85f919d151ee3318665152d51d65e8844ca8e7274c0798bfe92e328a407989709a6b07f40fd89d68be324bc69a85f08f9718143e552a583fa4a92998d2ef0c6a203290cd3312432499aa29c1fd13c143e687c84928e0f19841c1870695030e0c5404e3f8cc238fa709c6050d6a172c709493f8942131c49f544386260714a294df189024c9251ccdf10d65157651c855c9c0b18244014bcb8a7a38142274a39979628e21b6c47b06d94dae55d936b15394d462b79351070a510a6f9c6a11be547f633091fca8e3181424e546d9d42208c0658450a8cf08f4a3f43978d8a1122114c085072e08a2a32d3a300950e6e1cd849ca8c714540e38c4aa8af010c1d053e38e761d3ca2840838a2e020c9f153df8a2e020c9ef5365823604848d1511da23a4d92a25c51706264e14a1e80fd1809483ea2591d89dcb483c1ab4ed39dca3b4a8ebc0cb23ad4fc632393f0a8a703fc8df53f380564fcaa28d29924aa484a0a0c19d028143867b5849c9d1b04ac9534e559caa165c7465021a1c2165c810544d8cc21c02829c2c920a520863b28820a89303cc5ed5447870a12d28d9c21f2365510e1c08b7ea47f032c24b47df8d2a1a64347851d0aa6122c3ef8015091248fa6b4c5151ad1107600f841c8c7f198c31f4f2ba51e3caa83bc31520ed2f0e3328bc29c070614701543f83fa203aa1dd031175534866908524a86f17a46c1425d85620972a1ad2190a5d50be15283588f670c4c3d9539b8eea4e6a945c315251501e605b8078a2fb162c1fb8586954f2a9c8f1858a918b22944624bbb977600527d8c1cd0a2a45f47d84fb9862a05dc13083588ce303cc7dc86709e1303cc78494d69593343456483af1265509e7508cdf04e1507e357827aa837067405754159fbe402410f905aa09b21540638126847f08fc82650878d7e421aa08cbb100e628a2a02ccb70a022872677c06d00d2026c0528cee9c5f38bc9718552a7ef047ca094a03856a280a9e7cbcf1846101461c47cb8f963a8a581cb0f15f6131458153cd8b9a2fe2162c04705891bc616786f0a79710148ff4a038562280a9dec21f05c52c4e2e68b12a7530adc1a693a5a28a154a9c9d43517f138fe1c28e3ea6cb509c5f8535d983630cc2628bfe93cf0ad415889e68ae7172c2b947c78f8e1c0272ec01d0111306623e8e5c85834394160481d8cc22072578cc1917fa131461844d395e213242698afc92230c7c48853538cc238fa6a4cd4906630c0419891a58602066c8d25339898e26c2196c32d07852b2e190831f15954c8635786ad08a2113c9a6930f81961b22881c1d3283d43e6a29844ea0874b3c5648d0d26ba24ca80dc0ad28993a46302940491e3164c2c8901a8f671a3c82147078e0e3a4497787b311e13436190831f159d0f361e690f9261e440c1e790fc879b34341e690ff07a243ea987c3d50796443a872d0e5261e2fe24d3c31f134d4c369868bfea61f0dfc1c18bcea1cb0e041c18bb0a093439482485ed21e5421e3479086a61b0e145ea4cc7a40e434259dcb3b0a092cde34c868f0d2e005459b8cc681a3077c06852f99e62426417090109de301cc12e490b81aa4be45c949099212242c778530780520e8296dc38306d9103e207930c9e7f1af479f52c7a58e164c2ca90b6a58f40342c89018a573007c1e04c6798ce48cc1ac5271a13a3cd41709014998f114420d45a58b4a331a8f6d271269a47b424d52b784be50ba89ec605227940d62ec883497074bac5c1462fa06a18ba067c0cf0931304e5fb84c518254aa60899306a54b0e0c0af93ea8ae7198c38387b3070615cc31a92ee99a30d741ab9365052e3342945c68f0a22490a944c13d0059499626694c8944f122ca1d496f92de03cc513525b9d4209ea926c63509690dde288813f06ed491e7508cdf04f544868908a91099a2a52902c5592409488627f819d24411fd62fc87f528f921ce4398d56a47707f47b5522f856227da914cf4d019a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x131c8e940918c9e453c2fd80910b0a0e54750869b00ba216c04f823304ed024634c85fb012204142c0826301f9041634d86530c9e191c32885fb12ba2e3a048c64f229e1a6c05385fb020a09e40488cdf054d041634c85fb0b0203f42048105014e484434d813d1d42047c9d7890106aa070209ec1670c021a3c34c85810bf6111c8d480a70c9e191c09e41058d36029c90885fb020a01fc20481a506b2052c0e0c6911d424ebc2ef8af90c26293c623414b82ce052a0d2c6990b02111c90881a5041a052c8f841a5854a150a0a5c68f0d32160422391a90c9e191c300813d8b72052a082c5fb0d32160434780ab020a00a420f8409088d04162fd86990b023da4053869b297e0414908813d081206941ac8a09275e24040a5c6050295069609e835f029a1a3c0e081a50b0210842b78ea10216059c1e393af0bbe2be40ed41a5829a0804348832b03490806347851c83830274669904a827b0704347811f15f228249d785df198d04162c086990bf603f62048450814f19a418a8087014e03f48d18fd501be04142e18857251633a46028b6d015202ac59b82491da1041607e91a3062a3f5406f806b020a1f541018201297e47dc2048f20820b041434a80fd23460c547ea80df00d6021c334813d297e0e4c8f388051e1a0bfca159262827b03f48d183151faa037c03580a71e9a0acca008d891aae0e4c016823d02790ace7a68293062a03f47ea81050d2a029c334813f280a45a2082c0fd23460c547ea80df00d619240828f4d19c2337c6ab413da5664762082c13d01fa468c18a8fd501be01ac04394bf0726479c402810528564762082c0fd23460c547ea80df00d652fc7908677010e479c09e80a7026e0414360413d8c92453c32680fd23460c547ea80df00d6029c04387d511160804a5f92b323ee479c65b905923b103f605380870a2e0c542fd81bb05664f1c6668eb5293a0e4c07e817f24520804a5f813b027a250ca2280ad255e222a07ec5fb056633341c98517293a03f450e42b3944e071c0438517062a044c0bf85170566029c04385fb24524c4c8ef94bf027a382a513cf21072615942048d56943b029ca5f92289287483c8f39288814f029c4a18581081233324e8c6912856476a053c943014e0c542fd81c523463f5406f94431b12162c4aec395248d250e4a180a780de026c0538e97143a20141ca849a92870714676440583e6454217acac51f9a101418f8b64825704ac17a45e78cc6465a202cac5080a27441648942880b2f7c5138405056e292c58b823b11162f4c1888305027e309c9ff8c3a880b2f7c5258b17144e0c443098405013a02ac09b81bd192230c47ea8bd3093211fc2f34405987610144ae8b3b0a2a45148994b3b974619642028b3b080637aa5d1c40517be292c58b8a27062225741808303047a04ec2468ba317a512362fe848d27be47da5d1cbdf14962c5c9438c27144e0c4418181291b4110165ef8a4b162e2e8c20280ab026e3244618934d0902185c2f3ca4b162e2f7c09b8cff043a481c81790ed05c23d4c0d0912a880b30ec5d18405144e2cec0e68c370bce468a59dcbdf14962c5c48d8c27250e04fc32c8b3a986f2e8c5e9847d14962c5c3488a2706221afc28a9243186e26049a8892e880b2f7c5258b17144e100c7ab8c3b184e10145e98a1d08ee17542cf4bdf862e481c5ef4deb94962c5c513895d0e96309c9ff8bd317fb123450e4bdf958a19948ee4a4b958a199452542db85b651843a085770f3e493212ec9b903f21cfc0bc825c94970c8490391dc944f292c5098ac492871d145fe45e7987603bc0e686bf0a2a021c4a18c37144e442c94585e717be382a4a1cac50ab207f4562948d128532466e081cd0a2a0c4c6484c3f85d235525c7c6690b161a5c32d4b8da18a4aac85e80791ce92e2e2f48e6a971313fc9e04387870e01da5c2c46520a903b632a865701d92dde330947a96d731dc1994b1d8e36489c06c8131162b13ac28e49e582aa39d24b8c97113c92b867f7906b04a639da566c2071a3629ce539945d149129ce0fe8c3e9413007c4cec6911d42017405080cb23de2cda463c1a324dd203e35d932a8be719ac9e84105847608f4a00810523ed121e3358f0685f34a7474f4227844e29ca171c5c70562084c58a89b8844f26741718acd1412089c5c6807d101d089e28a8487163a073450486bd0626089c5c58609118e2e243328b8d0ab60be457089c716d6422c5c2918501de09ba17cc2cb0be6495417c4acd85c626741138b8b0c12231c5c48acd1e961a443098ae10642311a566c487163a0b8c35e88c7171226749458b85044e2e2c30486690a3a2b345b593ff17192b3635e88570c2637aa4cecb77133a089c5c580f304de2e322f9c2310be64a62243cb8d044e2e2c30186650b8e121a463c1fd044e2e2c1099202844f089c5c48f5914e5203e57082578562095a113c2271412284c5394227844e176417142278bf6158c11394950b0a36040f98a73101e2e3c335913f200d203e2e9880e85b318dc4a14227959a2c745c68a73118e089c1588a0905b20dd45c442d985b20b8e57c8b8e85b317ec2b186bd0cd650642ec94a526ce1a142d891e9015a3462113c8c7171a29cc113860505b218a45c787ef0cd61f34a078b890ac64ab2113c8c7159a2c74539820f27ae0b245c6860505b2) (ReplayFast.packedGroup 6 0x46c1f3810b2026403478b84bb012a01dc36f923d157240542918f6c812b0bfc15986530482150c21b8e4d083e402c1f3900d0236404c0858f17097602540598ff91f121ddc0b087030369090615982410a851bf6890936a8ca700040898f8905fe0acc1f3900d0236404c0858f1709760ff480b854308c2107c24c85d30ca617342e38c15275e2bc2329cd550d8e18443248c8b0ca6171c60581ad136d194e5a385c116890a9e38c82a68a87042c2a140dd81ba232a2a1c11b20263c5c15982ff0a8612ec1f3900c8a873c5c807841f20160acc17f83c707ce403497a87730eee1b743818ab91eda150c0a8816102d23e24726803501664db22a1c2ff078e0acc1f3900d25ea1ddc3818ab91eda107c80585430842109c6798e4c8a870bfc1e3931f09d638240ce9014883f0acc1f882fe8567046c8099011056614ac075436987c60bfa159c1130566402c08d901320220bfc1e38f8901760f8c1fb810b201a405c78b84bb08ae114c0c3827d020e1c649ab8625066a0c669ca9000820f1dc437e83b10026041a159d01501d60acc78b81a119250ace808811b202614ac05d82ff078e0da419983191eda037c0ce8f610566052218cc41f2022046c809852b157e393409480bb26ae0da419982ff078e150c3c88c970906403422c83ed203231dc18c454380020da420f90110236404c2958abf1c9a01a409480bb26ae0bfc9229301201a0fb480b83191936038218cd0170002381c1bc900906320cdc800921118c232e47e5947d060a15c4584441fa0220da419982ff0236404c29580bb078e3494693871d0e361c8492286dd0f2a4c04241900d08b211541f69019201e405c3129001104a4c141258cd71c9a16a44654369830e404408d901302a22c4438d86dd18a639340b48b1d1ed909fe2378523033a09fc807435fa34249b2199c001084210a47038e4c85ff000451f42fb8d82089a168c00100b908de224823724fd098e2958f89231a4052120c00108c212620dacab91ed903ae0898f8881c3187c80c400788523ada000d015000e031c7c481b5017e3934000815502b23db476180eb00f300fc08040018002402c0659011017e393400381b5018e3e243868c530db6026403c92c505f61dd478b8f551ed901e60648007018e150c02d8078800f0544000900b036a031c7c4870d0196404405880c9017e40047268c530dc21c7c311901916d64d848044001836a031c7c4870d0a86032c80880b1019202fc02190011c9a018400090130fc60fd4806805508ae001c070811b1d8605dc018841f00ea1b6c329877b20120a14199901881c3031c7c48043017e39340009013000e0fd406481b50a86032c80880b1013a027c03c92c505f63c5c7b6881b06bd01e68008f892012053c4c5400782a205540ac8f6d271a3b0a000c0bf1c9a032480081b5018e3e24386854301964044058809d0a5603840a8815504c63db4807841f10da115403c82ed05fe000400382d11ff5038605f8e4d036a031c7c4870d0196404458887210f2a0904070836906d640348078425192d09060659011018e3e240da870d16221c6c36e852b017e393406490010162339403b8241084a0dac807470d8312061c80492c51e2d038605f8e4d036a193432c809b1a4a349c01980311f963b0c070913084c705641314241836a027c04d824b04a6093c7e58ffb03ca013ca348240883f06d432b864d0cb2027c692824b049e3cac7fd43e988aa403a131c2631d850ace80784eb08aa208490641b5819640440da900d0192400431186252032405c1f685a0836b02fc7268061018e3e2406490010566404c80a80cb202202c41f4900b083e1084212900f06d63dbc5c484eb1eda05540c281b523f604c476180d90be106d622b80550a561c3404c86ed0e320ab40da441f8196404422b80c71f1202fc72682b3202640542a18c970f221e3c922877d0dba3364761841f00120ec4360c4bb0be3042c78b441f817e39340638f8919b23b0c058809d00ee17c40a8815509d638247b643e9818e3e2405f8e4d019640442148c970f2249143b5930125823c5c0858ec2856740541f4900d017e393420f900b0196404421482b2883f0fd40649001019640441f4900d0c46107c80c42b3818e3e24065901108ae150c0588b330a52120c3c786dd056517c6058809d19b201dc95885f08ca70c5c19b8e23029e23422d2c62520010fa63299015019640446938d2501421b041f485a518dd1b0631290168d37188c80c4699a6aa4062329c0c92001150e065901101420f1c2a1901307aa0f3c805925f201917c67618263201d150e06590110142150c2f8901707ae194a2f8c543078e16842f890188ca73464805464f82b232bc89a45f18196404406485c38c4640022a1c3c701964044058900d019202fc063805508ae0f248008e4d1f12402c030835f0dba107c80c82852592061c1c9441f8192400402a80cb2022115c0638f89017e3934030835f0db6388c8048f5f20290e4e0888f1686bf010c1598421084a458c80742b399b2046c76142a7855a06da13cc5811735098e0a881551eda037c9be42339dd244fa106cc8519061ac2100c559010e22c423b85f083b70c7c30493f883830ac40fd85cd0e6d05fe0bf822f1a9d06960fe91c4829752446c085df291504f610382bd1fb90416335868481fb)) (q (ReplayFast.packedGroup 6 0x404405b80451d8600c4000900f084a01dc36f86f701f201e41e3885480f3001c0228ec300624044809900f084a02dc03b86e50f2a11540008483098a4cf463c900c8027130c003837920220114761804307ea04847c481111e2e004c806845700f2403c1b5827f030e4dfc644427f80de404405b8529202a11ac2918f6d08fe01440228ec30062000403b85b7025e09f482a900880f3115c02880b700620184212836700ee319436f86db0dee48f4365876501ee44d4166840d097a15849404013800e1f8c80a4007a022011476180311a46402c62986df0db61bdc3b28007078e0f241ea83d7201a404c80b80130b4214f407c80f72032403c25685eb203d001e808900b18a61b6c3b286df0dee10a40228ec3006201c41599013000e12b400980f705f640341f580790a7a1124090899902ee09fc80a42fb98a61b7c3b592450db610a4030805506c20a6c1c586c303ee16f416691fc8027011476180d50725001e62986df0dee02dc0188007002603e2159cc530dbe1bdc05b84af13d2004c0034237886606d20e3d42312ae06620cdc421080610cc21b819b2016393436f86e1247a1c7c11b81c71ed908de0228ec3098611dc06b8abf1c06367c55c8392838f40540ce84ff265906d6230800107f6125a0d8c0451d86054c06b901313d205d4805419b808a3b0c210843719b239320c1c0010d9211840228ec30e16101c0c1900126820a5c7e84183808a3b0c06b81850e1604c427580010d92060c80c819b235240320cdc18500c6015422f89ec83070a641529001012a40220bac36b00860fc49b94133834e01142618126812b02e49b04079800231e403c80950306402c2949011008a3b0c1f5853d201e019c22a842302423e2408880bb19123c5c72680511d9a05447528a570e361df480f860725d6406204ac079024201e47c483eb0a7a0e4c8059011201e108c22a8067017614a40228ec3000201440c38c891c9a01a476681511d4a295c38d827d0efa02bc80f84710c0e406203cc0451d86402c01c9011202612bc1ea80791e2e03540998f890a96061c2378e1102a63db40ce80948267071c099900b2022404c1ea80451d8612bc29e900f084640545b48539046d04ce0e881a72016404c0228ec3095e348c1f690170d1a174c4088b3e80f30434805901120260f540228ec3095e00e42a5846f034201e428a85530d4605ec04ac52709d613fc7f2900e80f3152c7c4900b2022404c1ea80451d8612bc03c899b07da405c34685d3136101e60d080451d8600040ac81531c9a3db401e808b19ee4b9411b4047a49e3db2022c045008e40346928d2700f2404404a83ed202e16a40704095808e403404a811b0226152c2378c8c80f30114014804722ca4032022c04500f103762d29016808f01140998e4d008e037478b404782ea000402281331c9a536c2fe80950a26046c809804720160f2c25d822709164044223835f1eda044c06f8f610aa104ce0ba811b2026011c80583cb012a04cc808848b05f505d62f88175201e116c00080451c0e3934023900b084e00d41b0811b20260f2c04a8529097632543b987770ed21e0c1c5834509b905d600080451c0e393409990110236404c04a852902163c5c25d90150a823e240b7949b1ed905be8d78abe8267046c809804720160f2c02280950a52115c19980b709061e44085924526023c5a023c04706d240340b78133201e10e480a416f86d2403408d9013079e03aa099c0450002011c2228e4d012a143408d90130a52116c1b3810b1e2e044c25d8f890762061c05983b50eee112c0aa871f1eda4d5c704831d03364022023c04701d7477c808404786d2403408d9013079e115c23b80950a52042c0898f1722523e2425d8453030e02ec13e81070e324d5c1568318808b06d404a80eb1c9a011c159900b008a40440b78f8902d23db40c2852902a202ec0d8871d0e421e5492283d502ea04cc80686c124d904ce09985470906108c8074175808a40440758e4d02de3e240b48f6d030a02542948151017606c438d922709d6513c2f8413388aa516480740478566402c022901101d639340b78f8902d23db40c280950a52054405d81b10e421e5438d92270842046c809854b15620f5464b8483201a116480c8c77252240247fd82f1026613ac8d4404581d639340ba80951a4a349c022844307d101160758e4d02ea011404a8d251a4e011c13a83e98a7e4052023c0011a4a349c80a804708ca125c1fe8eba8567477c8088241201a115c0758e4d02de3e2404a852902a202ec08d9013079e107a120c00118f10586210843b07d2120a075c0eb0566404404a81612016090408d901302a214a40d3854b05fe40341e78457083f17c41dac1871d4a12ec083871885ff0f8c62f42b382c2093e805800107e22152120c0b3048105860b080b301d505860b081b58236404a0b0c5f102c212ec8068095006a054429481b500ee1b8438f8ea50483071c7c441b58852109c8088d99201d058604a84c31f8200d40a881610eee1b840da8c5300ee4034808842108c600041f3849682c3054404a85290e061c7c55c8ea51eda05847c441b586c20f2c01a852926020ed41d892f5202240542c7809708be403c2a090191f12339412582bb2002093c4bf8ffa812b0bfc159841f2016150c32981510482108421b8e4d006a) (q (ReplayFast.packedGroup 6 0x3b0c0ac80071a0602540d7824b20020cd415d40118022402c0628e4d23be001a062c011201601bc80a80011a4a349c06e83c7012e40442328819018a110407c40dd8022402c03c9009052201bc80990150002349469382ff201a015406e901108ca2064062844107e203e618a8dc70a7e125206ec1890026403c0338001017614ac8cc8a570f2a05440b08d12802301bc8098013201e011476184af0022014400580551e2e40340708e4d01ba03dc211901107ce23b207bc013201e0d8c0228ec300720e243b3876d0eca1be420580f909d605440a994231ed903862138c648023004c807806700f240240c48291008a3b0c00880dd1c9a02cc21394b3259103761e38ea0802301bc80980792012011476184af06f2004405d80b3017240447269001007a4e3c13a901701321d9c3b888e5201a0f9c25c8fcb0b1a21a204cc013201e0d8c0228ec3095e00e420c83890ae210841628fca8023004c807806703120a441b180451d8612bc01c924b259234ac37b876b24ba1c641c48421084e393401e8cf3011a0544125809513d2400400892cb16ea3fea03cc0451d8601bc8098099201612bc80a8013201e000403c901918ee326c726806b084e319406b8f6c80f301147618099201600e480a81a3000201e4232926f1ff6069c009900f0516037464e806b00d23db40bb893b1c9a20c421385b681bb004c8078ffb0bda402c000900101ba0ff42048fcb24b21cbc096934f15a903768008621202d02668ef8079800e3934037901320224054009900f008a3b0c04c900d00f2402c211819901b901e68088001202a001c72680691936406430f901707ee01e206ec423258102660008069193640640d1846f015e0a5c2e14097a0260f1c1ea83cf2016317c806406fa02a01bc04b8079800e01e204bd01500de00043c94007808a3b0c0ac800680f33a84726406f87ea0fec03783ff20164044806901700f23db40ce80250002189430f90011b26406203cc0250026403c80880bb008a3b0c01c836708b60154033800101ae054c0038e4d0c4a187c03c900120323f2c14c8c9b1d5a40243b38cc50d863fec0ea8261048501e600086250c3e400480c82991a1501be1f5846f077a007c1684047a1021472009c0471c9a01e47c480451d8605640038013033606d2023c047201a4c0c009404780f23e2404b8437202210840228ec3008e402c69180dd1eda018c06b818502a6038407b9015013201bc000827d015e068c8048289050640041308e5d048503de0228ec300f23e2406e8f6d02a6061406b8063202a026404b8437202210f42108047201601bc0008d23199a05ec18780e104fa02bc0d1900905220a2462c901881c30f2422b836100aa02ec01c877b24961ef43798767248a03dc1c5829b03ee1f1a06ec099202a067427f8526812f025c04cc46b2029025e80a807900260114679808d012e14d46fe84ff13b1025e0468cf3202a01e402285231bfa144420d40798242004a023c013008a3b0c0238e4d00f2001c0ac808982423e2203cc2370025011e023801322d60fcc1f79011202e11b407040478876502a009d0150262011c726843b201610dc8088421202601147618013201a4b043b3876b0ee21e449808c971e2e04347c440138262011c7268079010a021c0228ec3202610ec80584af007210dc80883d5087e10840098f6d01ae0dbc0448fcb012e27a44cd86fb07da1dbc80b8571071d025e80880451d86054c7c48197012e0fb44408fdb0d36400204bc0451d86054c7c48fcb2026402c2578001202e163467185710ba62fe2044c131008e393403c8087086e404400092110ffa037203cc045008e3934098843b2016000476180131eda035c2108437202200f4044815100f23e2480989e900720f5425786fb0ede0e241b286f30132100c6919159012d04c6098801f22b504c69ea900b08d6011476180131eda035c0238e4d20260004045815113d21bcc04c80791f12106c27580978262062c04b4079808a3b0c80980131eda035c4f486f7030a38448088079034204ca009d0150306054400941838306404480980471c9a405423584ff1eee402c0228ec303623c5c06a89e90de61dc4980895b201906c680a80e5233d06663b58791192d060e0238e4d202a13fc6fc4047a0260114761800100e200c40238f8901660564003901503063db427f819d22ce1b2480584af03323c5ca1285290a45066627f92e5038e06641878cfd2149060e0238f89202a01147618159000e404c09981a100f21bdc0d840798e3a060a023c04706de459402380451d86001c0ab8f6d12b64052023c079008e05d6345901480f3404c1e3804708ee05d41fe900b202e01e404bc10d1e2d01e68068361008a3b0c2578055034e00c403080011a46035425d9015032e01e47fc939d012e4b1c5c9890b160a24f437f8705059a3fec3b4875903b210642df84da80f312bc3bb87830e7a1362023c0451d86001c0a881571eda4054009c4ff1ec200a48c94007808a3b0c00380d51e2e035c0234007800e000463c901100f2001c1b580130842010c1cf83f7202e187c34c4013a022403422b80070026404c03c827f016e01147618031000201dc36f86e5248a1bdc3ca80f90906325c2628f89202a0edc6fb822707ee405c31292c70532400213fc3cf11d6403203cc013000e) (ReplayFast.packedGroup 6 0x3bc665424194a6173ca1f4185830a2c3c56f945b14a506160c28263048106160c2806f15c6093c5698a5303262bf407784c709424eea127c2b51616093c0c28a530a363daa127c5d515c5061657185d514a607cc12081851616158c0fc89ef294a2be4587418594a60614037866304822b8c0fc89ef014e2bac23e926a830b294c0378ae3030a131c57e418580de261407981f3051207cc4c2824f161e090403780f305160a6c9ec818504fe1a0c585824115c62bf41d78aa71df509fe5858ae315fa0ebc0c98edd0b420f0c97b8ed2830b09049ec8b0b15c60614162827f1db90b16571868304fe3bea15dcedf0d063bfa14dc2410bf607e44f7428b83e626141278b0f04820a2c2b185d91eca16242fc8fc4851701bc4c280f3161609bc586428980de0904571828906f20dfca3e8aea851301bc1649274849f01bc56f85d30ce2294a120cb0904820d1458742418512199c127824105d2192c326864922f61b1a144c261161109fe1d78afc84eb4d6491d426184ea098208ac11504c109d6586860504c62c245698b0d1a6e2f8a131c5d902290986585857914a504563358115049f09048c7411595a6244412784c309ce01bc57181150ae62c2208ac06f0cc6158c94a8a5313de04548e2424f8cd61a1434f8a53263247149698b0884832bf403784a114a6130c0c980ef2905077635e891083270ba40c981dd15fa139c571806f14a609045858243951a03aa0eecafd0326139c57182e900de294c0ee82418d7a121c41a8b090b764a920eec19314a601bc1748b0b042600049d3821b029e02b40ee81c51dc203cc4c2419385d2462c585821314a600049d3821b151a053c05681c503262614770823781e601ba100ce551d2907de15a87e483b351c499341058bb204120e3c5131add06de31393150fe218c478f41b5a82201cca5741b181e6179a0d7c37f044d066e7bc89e51f5106660c291e11979062e3578301060a0b54a3b4185997a45c41b9858a83070c9c8ae417fa58e4cea0bad4a1276a457a0b0c97d13a60dd44e6413592c60d2c0d691c0810b0c3413d914b010a08f4016413384761232098c6050a2e17f4100412da8fe330207cc66921d503de185823b064a0c12075c2130001037607989c2817b145c18a808702fe1f5205dd073024d025e289943880f344749ae406f952a0b2403c8bef00de446c5f6407980f22fc2044c5fb009f4d9c9ec91eb009e4bb203cc09716f617540448079152a19ac1ba8bed0bb2281403c409987be47aa04bc089187e01e2044c08917da01be0378a230bf601e45f88a950cca1ca438087d9237a3f5c7b58bef03e64f62044cb39063e2ce498c8a9480f32be45f9406f94262a52024c3e123c500ee024834500de17a41e385e10b1e532410382bd07ee0ff41f682eb1fb24174831905f00762b6c14d83611cc61dcc56c808c80df532403782bd05d641a2037c5d300930af4501820714e60bac7ec40458b9a273201bc5750735004e6fd912e801740b48968597221d001e81785952221001604f82990ce500060008241000e404c00290110002004c80780451d86402c01c836307aa108c25783891fca1db4275878300160fb480b85d309be14a4131400b808a3b0c8058013201e00148088423000e404c25783d5291e2da2003c0070111001600083e7000e05d47c44001800e3e24086900d000e3e2478b800b201a004c807836708b63c5c0028049077200042c7861280034034009900f06ce116c78b800500920ee400086ff0efa21e4206401185fa2e02000c013201e403478b800500924bd41e3836708b6011476180d500aa019c0008ab9295a40547b6900910463f2c01b8011081a1dfc36581d91a5e3fea008c00100d6326c0098010809301147618013201e0d9c22d80010ee61ddc3be8703081a2ae4a5690151eda40240358c9b002334bc44140059e2e004c807900d0842001480584271c9a011476180d50026403c22d80071f1200f467980c1024205447b6901303160f2c25d89e9020e1bca002cf1701d610840228ec301aa004c807900d06ce01540038f8900ce000421284231c9a402c02492e101823db40c58011017a4004090826104ce404c7fd8fcb097600140ec8b048023062c80680071f12004c8078011247a52f413e9015032e34a42399019050a0a2c80082611ff500460c580451d8640340038f891726002e25d81212025001e80a806f0026403c003845b201a115480883e700160684a358c3c801701140d38126800f01bc80a80070016025c808400b849e004480c806f2026001c1e383cb07b240342d09016800f004480c8079201201bc80a81a7008a000405d800b000e0a2404c893c818b1dbc37d400b80de404c80a8013201e011476180510016015478b900d018a404417f900b095e108c07b40c580aa403480980451d860f741f3900b095e23b205dd01500de069c02280bb016602e48088e4d200201a409a80998342049a003d0150022406423980792012062403790130026403c03380451d86000492592c90ef61dac36e8719000e3934034803d013205440a9808b1eda10840ce80af0532400419b81b70a5214ac02e90110d8a0fc480692c1201502660c48013201e019c96486dd0ef61c640038e4d24961dac52b8095162214a4800901125424e3c1f890170132402a003c189008a)))) (q (q (ReplayFast.packedGroup 6 0x74419382431be503c635e80f1081e460c20c85df23122a8a20cc099117e28b48fa440f81e603c4077840f044e1064268833d1365106635e918304260004734886e881f03cc07880ef0d7a460c2dd840f178612b49a9440f8d7a460c2ef833d1369040e08186b281e31284077860901e20264262932f0207130441681030f8a485409340f181de1af48c18f3f01e603c407a833d059216ec35e840f04260b8c9c4800112d20c5c9d393ac881f18242508663098a4cbc1da8a3923ea1304413847f00a21fec2ab81c910a6177c41e440d8b5a02621b3cea1065d0cf618986bd0bde193413081c506ba049c05d82970192493c0cf801b26860afc81192cb271502ee35e80bb06ad0cee64d8358835707e451741a9856a264a0aac2b1056a28020a9c693103a1d0c366412b8dd60452067d49f0256108423f81530c1a182c294833d019e147496884eb02aa06ac0d4833b19860c846c8433b88d611bc6e28db100ce01541b3840e82ab04ac23f85310f7e450495d40cf8256108423f81530c1a182c3048529067a374c24983c702aa33e429880cf0f82118c23092a31b7237249128367220a50a20aac52909260f1c0d581a902aa118c2308db91b920d9c033850a82a714a43598803105a1f14298815306750556065849882a705449688b331bb611cc292819d199e054c0aa8c7b1c0e317219ec60510060cec9688b831bb50cee6f4916d1ba504ae09582c58cc2200c3028f59093904ae09582c517ee304c250908909390b163028b7710050906120812b058a2fd44ee8c34858b1984a4f4241825608fe5bb8e04825709042fc812b072a4ebc11f85df0c263ca432a82c506764cbc413882d0e9e1e643e28419067a2dcc3748b3c867b1824287852923fe1034702433b8a1e177c79485550caa4ebc30983950bf214a419d86b3104e0cf448b8729081b100c6f48ff5008d0cf65fd93ed16e62d8a19dd3af083e3a42162c12b04824ebc1628e59184a27745f342c58a521474120812b275e184c304932f1bd21b6211fc24102564ebc11f82f5265e209c416874f0f321f1420c93af047e0bd499788290f9e3f5c5ff412b84820c8411f86b7104e20b439d874f0fc204ac3e282c51fa64c948fc84810676296c53f8a750d7a0ba460c848713ae12747068a7a8677484c0a99298858b1adc41384c5099652dc538424186760b14120433b886e103419e833b2576209c68e8c3f17990cee176833b15961ada19dc827105e34743b1833b165910362068a6f1eb209fa206c481099614b43e0873b1a3a50ec54442d189962002120c43702a209041688b1b0902132ca0b8b3085a30b442064241886e107c2b783210d6e20bc3b1824106762c9221bc23f1762107ea558827257508fe11f9264867b4cbc4138829105a1d3c3cc88090f8a3abc20c8bb123124cbc413874f0f3220b43e28419105e1d8c1768241164a2eac18d81ad0bbe14c419e832b0c4a366c3944419898a12842598fc90a5d09061208baa881b103420c8b71265e209c39d8a6f20622da220cc40d09020ed4265852d0f821cec5459031175910364d28999076b132c1da43f3862a1aaca5443ef8c0a30ba1f4c66b14750f762628a3887730c8435a43b78e021d2413194b8876b12048fa43b18d3e3aac5c3439fa63a411a1cdcea127090e4e330920483bb1aec0ee4095831202521c7c68f13a108ce734823287134e848a4436d86fe0db21b9c56329490da6348946e869f0d3c9d44365a1c60d7211fc4cd0cbd0296052823e86c70fdc923435f82324aa2199c3f7284d0c9e35d831da43a13949f7854d07fa310c841801b233d0c6617484e51f810bfe2ec94fe84c30ba413042fb8d1e28246e740918d2a024217cc30f0af50b160d682f885131994380427f94f20b2413f899f0e8a2df213fc289172a09fc58f9051173e0b1418b82e91b810b165be8289172a145413f8b1f039a0c4c53c86b7104e1cec95193e315ca530c8c2817b172204a4953428994160a24a4f8ae4851314a413f8b1f20a22e7c35e866714822dbc162828916f90b16505880085131314113427f863e282c8e64263859246cca5d422f863e2d6204cc49d01322be455d409984c60b1455a85fb05121af4117827f05f619ac9b3804f01321a1217dcab70c0609fc1628ab504c608bc0a582130b8e086417d427f858a2ad41178a8700de177c13f8a770fb20dfc3cc91b1154108be037866305120b1455a826318322aac25182ff0b76176413f8ab70fb2156c30182130de21f843fd8115294e0b1c117934b062e40f217fc263058a2ad42fd8d8105fe4d9c55b82190c06084c2e382fa85ff098c1628ab51b020a241ca8a770baa0b4455b82190c06084c17dc61320710b4635e82cd85d2121a13fc2c5156a176413f42c5868a2aec550806f058a29dc1448c3f23122ada162c5cb127d0a261448a6485370ad49c0849c84c72be455d828914ca0a6c33582630b762812131d47113be0ac4131429b956e171ca38849d13be3f5c3e787f111c10a26a3882888517219498a842310190a2603794ab13c509fe7eb8ab684c718a43f794ab00dd098635e92fa849f3c84a49418595d21baa08ac185032604545848af9161e09062ef8b728327064c584824104c22c3a0c9cad3056a2be4587826303b62c2a08ac345161e294c0c281fd022a09842ee81931616) (ReplayFast.packedGroup 6 0x4fc6f388b2802b03f400a8315035d045ea15944523b10056033806100ca1a443478675002a315c1b68c5a802b19d45b6868f0d22021c08b801104920054056841a822f19d403380651a8a494c6a540fd8d76019c030806501fa19d49478c571a8a4a3490092530a9d03f6061815b022e03f4123891d09c2145435d806700c2019445d830f039612240b2854d02e205ac0ce83fd07ce149c27f8e5b2762125a0b8c30f048e023448e806300c2019471089db0d1225fc70f8e350b2e164c71483e51c65059645d86bb0cce018c030854102e2059471841cb91760c3c48e85150d76199c031806100ca4fbc2a49375039605c40b28e2113b624f43448e351c3e165c2348e28822f1bbc07ec0fd111a2184230889881fb13940d786bb00c2019418784a501fa22dc45788b9098e0cb433581050d0a23042dd838304b503f635d806100ca356c3a887530f4e05e447d811711ae237446888d501fa041448e411780c2019408b44a580c6019443384a3948e218a24aca3711550cb618788af1172018c030891d065a0ebc745816b1ef511863318ddc822f356c3a981791ac5030e0618117071f139405d436da88a0e3a163c14d0ce906be0ad88ba822f045c230885c822f257c08b831700ce01949ed4117914e030c28a8065022e233434881af01f225542e681fd0f96257a0d7c117119a030c65082a900c6019c0308065110a07e412a8d970e6218e416387b1250e13dc4a041179ab61d4c3eb806500ce370c4af40c380c6019c0308495095a030c4a089231a621ed43dd91bd0f361c5c4538d5f10ba26e4442811701de482c4984117892a12b406181c500ce018c4a089231a621edc3c48061234634f448740c382b606bc44e80bb1232139c479892705d21af4333806100ca14741b687a912061d544168d5b0d6e22f418b830b1e320d5408b884d01e6030c76741af8176056c27382e909861af4333806300ce018425e87bb0e2e1d5c2528d5b094612c448a91c31abe06bc78c884889630ba435e80bb09ce12f43dd87571ab6128c18592a30f82130c03194352125129625e87b50f4e1e6c44d88911132129425880fd097e227a251c4bd0f6a1e9c3cd88b7117222bc25184b101fa230425fc487123912f603180671a6244ec48a44ad892a018c033894d126a24ac25284ad0132056c27a83690f7604543ab8d5a895b24ac35580bb0986018c03384a525b21ed43cd87a709ce12fc47a806f075e46c49f5891d06f24d9c4a2449580c6018424a86670d7a02ec25684bd0132139c49588f500de056c1b487b30a1e213c4828d5f0e2238f225ec4ad061602ec26186bd02b60da428784bd0cca0ba490c41af835e23fa25ec0bb11322254273889b06da2242256c6bd0cce12b445b888900c60184780815b0f6620e2256c6bd0cce12f42568098897b018c03289f4895b17d444d87b3019e20da24bc06700c23104727449580ce0194453895f092a23346ad91a70ea512564af846110ba0c4c4a6807d027e018c033806100ca181423193db121e0c5c0438f57060a4a4471a446380ce01840328daf1a791186453892300c60184780445982ce0002225c08721f23332224cf5d04e5111696a827a869f0d3c1ac4443805a51a4a4b4441a8ce01f221fcc7318ea1ac2218c431266d02ee17480ba887307849af441f894a2f0a206cd1d0e450fe610d80ad26210ee69eb93a704e50e4e04f92d686fb07f40fc8a1886cf014ca1841eb843a07ac5468778867b0c840d942db83fa0e1416d428da60a060a120c605077106ae0fe81aa81e328ac4ce40bb817603c499788290f9e3f5c24e4123a3ba1ca41fc411d899637c2078c0f1017702ec9e4410385623bc2078c0f11e7e2a62078cf3f154a02ec79f86bd01e20264262920b23e61e6418b83210f822954297830b1a7103c635e81d1063a1af48c185bb1be63dfc18b82a928e21ae205dc0ef067a03c435e80ef1e7e02ec54c828d230625ec08e8a7b020613142578099224e07449948cf307ee493c71341038d7a17bc07780f11e7e02ec8c1811d14f6177c55e8a99051a12842dd849d28e2048c1be8103151610344f0411d81e203bc79f80bb15320a3426383c712f6128408e809928e2040a08ec1d12652493c1b340bb8482199414680f101de1af479f80bb072601bc5d6833d135a11fc067873d15ee499c0d3811c872703cc05d82410cca0a3407880ef1e7e0cf411b8baf134902ee12082c9051a03c407786bd230616ec79f8fc103a20c9c357850d1be63dfc05d939b062e0aa400d805d0bbe107c07984a11392273c4d283850725107e74886b8848303c407786bd1e7e0cf412082370a26074418e42418a52090211bc23713890906077833d051a03c479f824101e6128426281030c0a273a120cf3f01e20a34077833d084226b4120841f15ed10de24082d0883f3cfc078828d0d7a460c7ac8bf50bbe17e45bf83690996143c9fe428d81e23cfc5ee80ef1e7e03c455280f3067a26da078c41f01e21af42f7864d23063cfc0a880eb1cd2087454693a104324e9c207934b003a053c188881f051a183c8508ae1064227aa146c49d051a25bc1908c68883f03c435e8f3f2306107c0758e69043a2a3410c93a7081e00740a78311103e259c4d7860f2411107e35e8f3f06261066075840f951a4e9c1aa42438aba1272078c0f11e7e)) (q (ReplayFast.packedGroup 6 0x1dc71c8d030dc21c7c04a909f022e3cdc093818701f60cd431d4117a18a0444865852b219e317c29e90ab07aa2e32083d0b5005e032c8628457018e3ea4064906901623a8402b8117219614ac1e7812b02163cdc25d8453030e041c153412b9f5214ac8348e751dc601dc71c8d030dc21c7c15a8092822f000c01780570196431422b8055018e3ea4064906901623a8473a811102363cdc7718187219e01dc07d8d03066a0cdc36d909f0ef6202c14290d280ef41a473a803f8496094c42892cd1fd900be867805d003e00bc62a90b4805f208c750885500ba006c00f803f00ee00bc77190ab1fda360c08b90c50256432c0908a6d0a762e1c0bb8517237e29040ce86ad23b213fc227412b895e0f2c53881f903fa281c80e827e80ef3b8c8558e7502a238e40ab8121021a065c7bc90cb1e6e05247b084eb217a109c62a90b5079612ec98f402f80ba007c095802f077a42d2017c05d007e3b8c42a90ab005e006c7508e7506c205047d480b300ee3de40ce81491ec213ac85e845b084e0e1c205407780063a8473a805d003a2154855803f1dc6045c86281411f5202cc1b0812b10463fb401780d702b6432c0888a6d1e6e108403b86db025e075c84f92330001056e26183cb26462be44d141418242517c865412b88de119485a90c5022f000c42a90ab06c2015402e803f1dc6208c7f6802f1d4239d42148c5307921b7c159876b21960e2c0888f1503ea035436540fd888a4e62062c3110d7a18ac32480fd018a0d7415c8b73104652542ea80ff8b9a09fa07ec0bb02222dcc05d824b066a3cdc0628fa9030e03ee750811b1cea4aac6438ee2818b048405d40c382560262041d0cf0b2a42ca033c4652835019630289d280c71c9ca5b93150fde0186112862c80bf073428a86bf287a05047d84015810e395a008c0ef0179003e3318692801b43a43ec87d10fc220ac9f0400395f20034061888d0006219c030825c801b000c0078861001a000c007801101fa21da008c0830d76139415a800f0006020c8e281db03fa2474082887a801f020c00781f303f207ec03385f5113e4f6448e91ff0939003e157806100ca09540bc875f067100360018011018620cc41d84611089000e007800300be0034037893500c6019c0308d310f761c5c6af809880070034031806700ca00543f387b9125a000c6e6800d00ce01949dc89368007003402f80830d7600543f387b9125a1e2c3f487570e2e1f5c00882c70186018c03280c511b2379c00188bd12060c3465f40c5802a1f9c3dc87af00c6019c27a863310290056006806700ca00546e1892c802b1ec46a18015123d017e008806700ca017c3db87d71b86216202fc00d00222134031806725b22122007c00d0022030c007883b00be2132007c00d00c6019c0078d3b0e1e1ec4279889d12320136079941c801f0034061806300ce018444688d909e61eec38b8d5f11a90036007804d00ce01946e187e90eae003406183e4809b030c007801100c6018403288591192238c6f387550e2a1e1c24e400f81060044163830d01fe045c026800d129214340ad9438801b019c032816a8007003c006800300c6019c0308065085e465421683a52772057423e838d018a03ea026c16508c60134420416590b2243469d8d2d1a8d013603380651a761c4c38b87d70099045e07f830d0186238c46980c30022020c16380670c0a118c46d86bb0a1a490c43288dc81ff030c033806501fe238c6e187d7074a223207fc0830a1e0044163830d0bfa50e4008806700ca03fc4838dc281ff21644a480fd835a34ec38787170e2a45043e487610d660cfc29840118022020e061895f1a861f5c4158cc111cd005633188148023030c00a801080bf0c7c03180671a3e13ca008c01100fa018c12d80110106017c24a408380c60194251405f8636018c03282f70ea605e40308d62809b17dc3188692802309240308067002201347474011802201841248065009a397a008c01101fe045c026824900c60184718404d81fe1472008c0ff0492004402f80830a3e0132041c1370376408a026c24900c601847188011009a0bf4278888a809b519c09d824901fe004402f80a70a2e32c4026809f03221f549a4820b083a112a026c13b049203fc00883150cce290465880fd199a47dc041804d076103f602f8cb10866475c364405f9962017c033806100ca3ad472d89db047604dc5fe91731d1d004607e806700c209240328e5b047a276c0088e7b01fe072c18f88da81fb03fc124806300c2276471880ff01fa05c207fc249062a017c031806100ca14440b2813f1bae276c0be8e21047a08ec0c987d3038603fc20a919c8327144418a813f02fa10440e1416582ca029c5bb93ab00c6019446489f5093905962888249062a018c0308065065a064c0d78e21032a38940b2836c835f0cb40d7819380c601940c9806f1bce198c57643e59156356c44641cb80ce072c481891b121909260b8808704910db618d88b2865b018c12dc065115627d444642498492234c23188e28493019c032824902d62432124cd4727ea1e1207ec0fd0397019c0308d3d08c61e143d8892c835f03f409f816482e3019c03288db129205ae6e187d7105649220b2c06300ce01840328d3d0f0a1d3423188c91bce238a07ec06300ce0194469890d1b86246c3f489030eae) (q (ReplayFast.packedGroup 6 0x32646b98d7d097600ba0adc6690cce1bf444781fd222e3052002c0c9000902f62da9454800b068c57c80bd000a05e415b815b044e1864a4c415b95f205e415b80bd02b6086ca4c84731bc9056e57c80bd0c8218f42da815a800b068c57c80bd078e1a9c33486410c7a199ca2a92310b1e16d4a4c800508ce11b423991331b9636ec6ea94290ee61da40dc81671a2d06e633486671d5a36ac1fa8ddf03fa4e4a002c0bd0cce19a4a2a949903462be400282b70c31068e57c81c0817b2be40fa86a7034602f41f39132834719a433383bb037102f60fa80c9000a0adc11380bd034501163348667008902f63348667279a48c41138005056e02bc320863d0c8a1aa430c85b123d24f5c8d28b1305961c9c97f874501de230c022865d0cce19a491886930eae4f3435480bd148a07242be856b2945068e05786410c7a18642d88def049a068c6f2424d8cce19143548d9d27ae46946a6824d05e233540ce8de4849b181458c42278cd2199c0dc40058cd2190431e8667260a077c15f8179000a51520fac0c90381072633486670da1070697b92b30cd2190431e8667015e00140dcd45502b505e633486671599056e3338613240e37ba091c669262d036e3028c34818b09340ad838f01b6048c0628f6b237a0a2406d40c5818a09340f981fd27b209fa081c5150205036e53880db280649a206dc0db14f60934335921f02b709340ad817905d240d413f8f59049a05e417494870176130c35e809903721abc90c41b9818a09341b481f524cd05e60bc81b904fe19844018605164506e60bc8a5b0cca056c062824d080a4f620bcc15b063e093406282b5253e4e043ad873b1a3a09fc9ec81f321c1056e0ad812301b629ec1138b9716fe05e40dc89a082f3093417480c50cce1ecc7b3412381b6048a0adc0db049a1af4091cb21239629ea06dd48701b61ca43ec8fd681b7036c0ad8311049a1af42c7849d0cca4e5c2e382e90245056e2c79241059252dc3a387d90e6a3f5c59140f58b1e106202bc69100ae01f206dcf5b290e036ca4489d681b7056c2c785c701b619949cb92f081b7281c126860910d602ec26184e5044e2834250932f23ea28e42608827105211fc3cc920b01b649e407a81c882b7296c17189f082071a4415640c58206127408180c514b61ab4355869f0d2e056c13f92431b7a275a0adc103018a500c302866123b9040e06291cb1eb209fc356869f0d2e1aac9218a1313e103fe2ac828a818b03142fd810304fd0316062869f049a03fc081827f14220b8c1668ba082073d6407fc49d018b181412682e901fe1ab4355869f0d2e0934062827f2486121c3098d8502060cf407f40c581fe0bb412680bb02b617f406285bb0cf644640fa913d065a0c6a0adc0ff0cc215bc0ad8613020616f42f190d282b7093441a85bb038244644eb4103859e0bcc50740ff82b60ce42e38ae702f2040c2fd80fe82f317e407f4103941e29ec4dc873f02f2093405d8b7102062684272807c8673056c12685bb16b9056e0ad827f0d5a1a7c34b86ab2486181419c89d711c22e643f64339a96e1ab434f824d05d246aa0adc15b0c0a17f469a8ea30f9a1fbc470837513ad056e1ba8a6f02b6167c2118e1482b718140ad88a0865b203c126431ba98a0262126caf914fe4a4c5d2424989aa092201fc1250011002e3d2803f049a398a003c00700150bde154866f0dfa061426940c38696030a16dc299285d0abe2c1817d055e3d42003c0070b26164481242638c2a46ea0e9c30d1ce2074c70e8d3e82fb05f45a38aa504c6003c5ee4263863e380436b8262858f177c9a3417d8566024403b817c81232a9460b82f7058e02441ba8c10858f0b1c5528665267e28c2048cbdd0566302c60b82c7154a1af4188809124860c6c57f82db17721d144db851127fe300a16dc2b3154a02ec26186bd0cce290460c82da86372f7455282b30176130c18d8517183226dc6c78c0286372f7460b8bb9232a1b5450d4091954a19943478091180649dc5dc42f7871e0aca16dc9b7180603cc1cf42c785922a92159caf905e90abe4789020855b0c3ca1c41ff83fe15d2153c5d90cd60632150c2a114be200a150c60516790a1618b945084b7471c31c8d8c8377062414180950e3e06ea12acc4f166d094633488c48493135c03741f586422942001c00306cd076e0018b048393000c0e441d780061ef20e5c00326f5070e00186c28377000c37641af80061dea0d6c0030d9500be0178d7c833711cc6614195a14e16047f3411595ba04520c9c38503fa0b6c31b86390aee4ecca2340638cca11fc0314191a7420ee20bec5d5044d05d61508295029d05c62f080770bc505ae109817482cb17ec0488bba82bb406c661415b9c6e0e0454041578bbe0e5464586490c2105261bc83dc828319942ea8481025d040e0fc8102825f0ac48c0412b890e1a7c9ec4117a9ae03cca10410783e6176a07dcc230b9a0dd4614407789ce02ea02bc30f117500fe3d28e4104a23f62017c01718e500267508e75005e027405080b10196032406390c520d2041c02b80770236042c01f80031f523cdc0c38051219614ac73a80fb02a2066c704853d09d642f422a842500121c6c96482ad26ad00263be86dd0816002479740fb830e339401a925f215501de0178057020e031c7d480c920d2032c7508e751dc6) (ReplayFast.packedGroup 6 0x663348667007600640228e2b1bc1011637a8019802e00ec6f180051ac201141fe8018808b00ec00b8de3000a35843108de0807700ec00b86690cce0114033949900da515405ec017000a02f2066d4551b0502f66f78d650c463762036c0cb0a7632ea033c3ff0de9011601d86a70cd2199c35283eb26ee1f8c29e80c50a76111c0928af921ca35c201dcddf024a35fa00cc6231ba1005e05e8125030a377c05e81250232043c0c281c1002e0fb444983fd023e1a74353854d019a199c67d88ad181d005e00b81851bc9005e05e80170cd2070431e8185023e049434e86a70a9a059c06686410cce16ec01d83e70b6a006403682f4807716ec05e80170cd2081c08c8005023e059c0e080cd0c8218f43339455279a48c42da847107c6019c01d91a3008a03cc636822318e1019e0c280050d4a19a400b82070d52010468084450d4e111c0338cf2830b02f408c811f04920702033c017008202f468081e30d4a047c3548669040e0464353817b000a111405f93a326161914321850325d602bc15288de8077005c0b3863d0c8251642da4017817a04940c281c1019a19a4333803b0372005c1f683e31a3636b42578ca91539005e0c281b9002e033442180ef038202f400286a70cd21aa434e86670d4a047c087805b11d229cc447827b04e6154c245854d053e019c67941b9807603340c28843017a001433486a90cce1a9468a8de114e609ec13980bf021e0a7c6ef8c9b0372168c842403b819a001433486a90cce1a942dd8227049a345400c803b14e5093611381850382033405e827f07e2043c00b80ef11d209346d284bb193d09fe0c282270b7603bc0e080bd08021a9c34e93f702b6043c4744227830a070406683e707c6089c13f8005049a341c3128d1084ff00146ac86251b4d09363348667095e15c45fc4227800a09346b04185817a089c0c2424d8c4a374200ccd331bc2190431e86671b6e16d400c4185824a0612113c1c1017a089c1fe811f0232048c0ad8c6a844f02f400286a70d521a74352811918d631c4112820c8383001435486a50f56496c75080bd023204940e080c5019a1a9c35486670302089c126827f19b6314468a81592672005a13fc0cd0cd2199c539424d800a31ac638825301a5089e0628667145225c463f84c71469070608f80bc819b02f408f80cd038203bc113824980b602f40878125000a1aa434e866725be303419d4227818a175c0e080c5041e02f400286690cce04946b08de10bca1eac2d18d15043e34ca107c4cf002d070605e86a70cd21aa434e86670d4a070406281190ba217a410641c1817a04640e080cd000a1aa434e8667021e016c107802519360d6496f420f8c0210d20e0c1250179061608c8c7e819b06140e080cd07f602f408c8601000a19a4354869d0cce0d14087911725be4dbc27640cd817a049405e81c1030a03341078ddf095e33ec037420f823219a43338c7f19f6089c04c40cd841e33ec03780cd013219a433382279252068a107c0051ac237446d483f70c4a37820e0c185017a031412481251bbd061605e86a70d3a04942a640bd800a354c05e81c1005e360c0e483fb030907260178d83000a354c6be815b04461164684402f87ee35c41ff8d7d07da35cc1fe8d79000a354c35386a90d3a1a940178ce71bea14ac03784af087e042c64c845309760aac5a141c1817a07046c18af3039216846b941c99af203140e483c91ae1072635386690d4a010c1ce83a106d64e1a0e0c0bd0cce03140e48d7307a607020fad1351a0a33620e4c0bd0cce03140cd8d7107b207062748d7c833719a440b40bd8cd202f46bc819b018a07041eb83d11ae2205c6b941c1833619a43339436833702f4353869d0336360c1ff802f0aa5066e0028d53017a06163128d78817b19a4320863d0cce05e41fe83e71b0602f40bc83fd1b0600146a98167044a34220bcc6690cce2e2a0b8c3d50189048e353869d18950336264801680cf11940338d69093101b62de81a280774f5c13940198b2a0bd2002c03b000a323c00286410c7a00640368b79003e45e200cc0cd000a19a433392c30bca36fc75084b919e20062066c005018a19a433380cd0bca2604064885b00ba36b400f83c11b7e0f2c6f081251b05033603680050c8218f42d894990192017400f8cf480db001437a403b800a19a43338e2a8033031435386690d4a37641e48dad073a442471d804328e90016002801900da008c034900325e5001600280cd041e16ec154803b081a08aa01dc6670cd200140668af9007616ec3538c3902463a3489941238cd21a943338c3915820b245fc86a9034630b45098745149227340f48087179e11fca0b40cd819a00ec002866902e1033601d80cd000a1a9c320863d02460fb41fe85b922661aa434e8357033635fa091c00502f200ec06686a70cd2190431e869d0cce048c27191330a9a4a149414123800a0fb401d8341000a16ec322810f07fe04640dc815b030a23a4091934a837332b469982e11b290616154866702b61bf417b81851605068e88b939282f300ec00286690c8218f414a829902f205c201dc1a3052a199c33486a90d4a00ec1d181e883474e5414c863d0c82001433486670bc205e61f685b8819b05e495782970c8a1aa433382eb1ada03341808af9149d05e61a68005005f04341f683ff0226))))) (q (q (q (ReplayFast.packedGroup 6 0x1afc18c81cd0a52092c1898151066a38ac2f48fbb01261c6c36e8ea11cae3a14059807500660d7c7f8405f837a1afc74b85150bf6029c94581631d42017a0dec1cd0a2a138c2e481c1063206f42e985cd093d06f627185c90a2a07340de81c18fbe03e20dec1bd0a2a44cc23b91270632071c57c81c0838f2be424f81fd05dd070624f93b7261906f62718fc10a2a44cc0e6852902a20cd48ef811900b2043c1f38c431dee3d1487e8fbb220e475495a80928373131c06240a58056027c052412d8bfa144c09640ed81da36220d1c2b125d10186355941e801f29840078f591689003e5a48a610cca06e459382a103462d0c23f800f232a4b743a186d50c0a01847b541a3834629843328e05054e05f20dcca61037a06e44c641bd8bf22d240d180a700ae27dc12b8ace837353a415040118dd64a640f9801083472be45a54005800a11220cdc005210d06160028f0c82f300145204165800a35ba0b1c0051295056e00289508297001442b4149800a44c20a0c005114904b60028946823b00140f64105800a09b207dc00503cd024600286b08113001432d404f8a1e006200ac0050a2a073435f83110bfa00ec00a8857010e408c84391b516da082c90b4019809e04b407d80910292031400c8089169a1aec2729257020a11dc6268b5081130524062804f025a2d0404483b516a1022604880fb009e04b40a4801914c6284c4fc80a7011102460028149018a013c0968b4f01f60a841c18091003211f42408b29169a1aec7cc8ad10642384c5a94091809e04b45a7804f025a052406282a1070604b40278149018a172c4978b52809f047402780fb0176130c0a4801906260314048826100de0c5c23d9324812305040a5814901f61af400c8313018a0ba407a84870baa02420a5c04f029203141bf842101f60e74174814a8283013c0a480c501f61af400c83131c7a1e740e282e90daa0d74154814082970474027842102920314249847d214d0506027814926b6031208ec0fb06320062027c0fb00320c6408e804f01f600640a486bd0626071417482610736512c66881692045013e0a480c5177a03ec05d84c3174e2a142b98bbf09de124c2ea8141142a17ec0a5804f04322f0407582130d0640b208ec005003203ec35e8a41177a0c4c0a480c51766098418b811c829303ec03b80fb0292177c0968b410542056c5a684c502c61acc51c932710520de423b84e70f4e45842004163825a31120adc12d01f6052400c82c70c8e3d2c4fc812d1426298a0a4c0fb00ee05240968a63025a07f48dc8b52829304b407d8077169d04b60ad812d23962a7c0a480c501f6450c556866b0bb2063404c851d0baa132c897415ba3963d6c557412da3962a7c0a480c501f6139404c812d152505268e58a9f063e450c55680fb1526177c19a84e70292026428e84c5264a44bc8778625194a42320a4d1cb063e03ec123921b155d00be2e6802f056a23ba098c5c50189045e164831f0da503ee57c8ab301f60014098801902b630a408b8bc50bf61a440b190f1183e11fc2cf8005026200640ad8c290c0a17ec348816321e2307c2e385d505ea03144258c0702922faa0b1cb551852181415a8c2a82b700145838c2915662b1c09885fb00320c5408b8bc5102a1c04393874d237a07cc0fb8b550c0a018c60f8515128e07341428164826328f45098ab2822f045c611815b072a03142ea80050032045c61180a70bf204c4348807d21e22d545f58663185218144518a3c826328f46148131160d056e61486050032045c6119401014e28f40ad85550cae15942b382f917d62c1c33182312611056e0028117184617e42c285bb1852181400c80a7147a056c348807d21e22d549b887ed228249220adcb070032045c61180a7147a30a4098c2571565045e2e68019022e28f40ff8ab282470c3c0de942c822f04c4614406788fa031200cc0192396019a066c7070189006600c8a630592263c3a282a0817b0e0c062406780321ba453140458cc2359a01dc005038d00be0fe8f3c803300640178ab3138200ec00c802f27922aca01dc0f317d500be2e98019158e2c0200cc0bb09ca01dc06282e9003200bc5498a9f09024b6c556903504862aba017c077018a006401780bb0986120401d9417184100ee03b80c5003200bc01d82e90176130c81a80450f520ed43a094d7137d011624091f502f900ee1748be517ae40d41da8be6805f199400c8077018a00bc21b8bd6805f01dc06280bb098615ca00cc077018a02644de806f022e300200bc13102c50016017803b0032130c00b86a70cd2190431e869d0cce001408f8119008a154c03383ed0bc216e40ad816711d1019e002811f0d4e0064261869d023201142a986690cce02f42e681a2808b00bc01d8019002e1a9c33486a90d3a199c35283fd07ce5264a2a8dbf196a233c10640058076005c3348667000a0ff41f394990199001600b80051b0e354c3118d78805f00ec00c84c30d4e1a7402283fd021e04342a9802e808b005c01d8019098619a4320863d0cce043c0868d830392515491c8122807700ec8ef86690cce1bd471581790232031400c86a70cd21aa434e86670d4a36b410683cb041e36fc8728ea1179500ee06280190cd2199c01d819b0dea38ac6d683d51bb100ee00b80c5003219a433386f5293226046df83cf1bb1) (ReplayFast.packedGroup 6 0xc2c35f8325024502960398033002a016402d80f30376004410186bf03a21f6c0da806300f20c2c2448c4307ce0a3405780a505b6319c2d982b30b8e0802096c03303760c2c27181d10d7e0c042a8854d051a0c5c8a28123a9ee062a047c1a106161afc2448491228a06fc1ac8293249e0c1203cc6bf03a21f6c271801525c6023c7178551013a0284160826080c701cc031803301e6048c33183210601018e00a8073006600441018071279e01e2008c07300660934188807300661afc07981d1025a0aa41ac831700c6083419c80110b9a29aa096c12d0267198c380412d81e604ea031c01500e600cc032812d026603e41308063029b23f4008413ba37a01cc01980151ed607cc0de820d0bf6176c15980758b8e1c94109822a80e701941c7814d00e601d40968247049901d61c78075002a080c1588163166a1c040fc8725045901d61c780f700ea05ec25080730276130c977851306f202f410685f928da1fd2039c14d00ea130c00a838f00ce0584101807304ba03dc0bd80ed08610976039825c82c30e3c59a824d0622019c0b181d10d7e1ca438091810e8e46f41548359062e0b249de8f6a829b01d42618015071e017c03184a102c205340994161871e0054038816300ca04b40b082748387070c36d4161871e0c2c81b8160829b03b49774075802a0e3c0a6805f00ea144c09980ed00ce09840b1801108561fdc3364075802a0e3c0b1814d00e22cd4032807529f2080a03ac12d01f201d41068e15002109d603c93cf040505361c78163166a053412680f302a2019c96e8010829b09d41c7814d03a21afc28994130fe909d60f9838f04ea03cc1264275966a454407b414d871e083419a838f041a17a40b18065029a081c096824d00ea09d20a6c16303a23e1c0ac8ea11c95019619e8015029a191c077921f03a2312402f806522010cf600a86bf1d424494679401581de005472b84e31d410cee07b81f9010d005672b90f7002a0cec245808c86773a8472b41538cc2054a19cc20d066b07f4126432d8c76406c24d431981ee284c0434301902a4504a3886b485f30f1c24140c58756031217bc3ad01890bd61d480c485e70dec06242f187920312177c3cf01890bae1ed80c485cb0f4c06242d589020312168c3cb01890b3e1ec80c4859b0ebc06242cb89960312163c4d101890b062758526857f13ac25542b789d6476200cc50500310ab628380188557142400c42a58822006209cc1390031050e0a18018853f140400c429989f6006214ac41300310a2e28c8018851313fc00c428589fa00620a2c145003104fe09f801884ff12a400c426d8a220062130c50d0031095e059864e814b007405241b5849606d20edc05103b5095635f8364849b03dc4ee80108493004459a93fa848f03cc0a842438b96031211bc32100f508c611b8098844f10041e680c4841f0fac63740a385a20312008c011093a472c05141bd95f206f2106caf9093d019657c8064836b2be40da420395f225c20b0caf902c107fe57c8a7283772be4454419b95f224920c9caf917c105ee57c8aa882a32be45d8413b95f22a3a099caf91351048e57c8a5881ef2be454e40a395f22d9a043caf9145101ee57c8afa80f32be44c4407195f225f2031caf91375017e57c89b080232be45ff8af900be2c6400889d30cc61c048de813a8023127457c820d002a30cc02f8b190cca1c0434991bd0eae00440ff8bd480bf2be40318019041a089c00a8c3300e22f5402f80c529da2ffa02fc079004e017a03ccaf9041a089c00a8c3300e22f5423f81c5010e2ffc03c806302a2127416482ed0032258403d80f7062e49cc16a80a281ef4c9417284c524c1028e57c915d24e633fc32b92b71f7221cc0778193093d021e57c807117aa018c1068227002a021c00c407995f2089c0388bd500c6083400a801900f2021e0948bff00f72be4619847f254e4a8c3e081ba80f32be41068227002a30cc0388bd508fe1a840e2806300320c440bd80ef17fe01e43ee405f95f2018c00c820d044e00544b0801d0056110422183170252017a038caf9041a089c00a869112c2145c0a58087024601c46da81c5204604cc15b834908821232038caf9044e0834053849f002a30cc06288f717fd018e24e8af9041e2be4031820d062225842fd819b186601c45ea847f044e04fc1bb87d301ee01eca4894071aae08542dd80a30406129c1a3874b19924a14a2c864d0f8616e4903407b8a2204fc03d831106a221fc2538442844f2be424e9473279101c6106849d27922be4053947280c72be4031849d28e64bfc58c406395f22ffc3318b1900c6083424e8701102a46f43a6801080c72be41068015186614445ff866316322f5423f81c5093a1c048de822700e222d431f8379093e03b457c85fb093a212c9038062844f083418894410301083e7ac849e841b127457c8a13149907fe03c883e837701e429640db8c12036a05cc0b9037503f675084b901f907dea2489b483db0ac415a89fe814714443e980a3297d079e8238a98839b02843488254827740c424e4133826e04ec04383150bfa222c222813283934c2c67741c78c46419a0e0c503003106f60fe897c82c7175406240ed86fe0312049c0ed22f9017e8498c1a8067138405d4015863206f402f8015006601d657c82c08067017c0de8015073a)) (q (ReplayFast.packedGroup 6 0x4ac7f382a9043e000410e90f482630924070812b02fa04c46bb8011277e003a070cfe703060924008812f09ca044408d8ea102423cc476f8fa301aa04d40dd81931306038429190c281c3429c73990b91cde03841be880683272f649c280432212211c3568bd11d69060e7f3815f20c63a8413893d702cb087c000415f802204bc088939524560a5c97c412f849200440af866b0be617bc34f86a31d4203f4a5a82490022057c2f9866b0bde1a7c35180fd1fce203c86082bd069604bc83140fd81fa081a0afc15f12d600040c181651fcd060e0af83c302eb0284411416582ca032410f906282cb057c95c805c82bf42bc86082e505a2429c42a8011218a429c66f90630c3a178c86381950b02087c000821d066618140aa414f805604b20a2c0110c760172096d469047a1de207ac011061a51a419840eb8022530400740e580220a84068820900dd033e15a80ce81a303440088661228e0a82068c24900220a8418f8079152e0a9c0d98a9880f3004403c40cf85aa039205dc01105420694548401184920ba400840a3a74e000203bc2cd23c9004612480cf01460e3c008819b0176130c075817d00ee521403740cf8492004405d8121029d01de12480a300ee02ec26182d5019e1d04068875d241503461248077002202ec261814503cd033e12480bb09861ffa051c249036a0044067838f01460c4435e840f00024f9403b80bb09860b5499394170065033e124807702c60e3c008819b0cca02ec26180f300de0b5496e814517f5028e124807702c60e3c0cd80a301e601bc067830b025a092400886bd01ea2892051c249071e01dc0da819b0176130c05182e3028a25a2067c24900ee058c1c781b5033601bc067812d12cd033e124838f00de01dc0b1819b025a287c06789ea814700440da819b142625b2008c249206a45fc0da815f01a2028c0b2817500220b547f38249206a066c33280bb09861af4103831124310046008819b01bb037403741759eb2066a0b2c24922fe057c06880a302ca0b540c1817482cb092441a9035036a02ec2618fe728ca0aea051c24902be40d40da819b03fa028c0b281838492066c05d84c304b5059657a89ab032601bc0678bda814709240cd81fd02be40d40da8011037a028c079806f019e2bd2051c249036a066c0fe9035002206f48bf86650146270a0afc249206a45fc0da819b0cca02ec26186bd0616057c0fe81650022060c07992191385060e12480bb098601bc16a941717ed0596124815f030605d4124819b03fa40d4348917f0176130c35e82c9208e0e7c93a874101da1e7c25984a103560d2c0b28bc6835709240cd81fd04c206ac7b88bb68307060c3e0873b208e066a0c1c24922fe0b5418588350b7602ec26186bd0a66069c1ae82a9033619948c0415f8492060c8bf82d502be066c05d84c305ba1ffc3a04165809e05920c1c249206a06d40cd80bb0986060c1c7806f1812414c4e1418382be066ca46824902be066c05d84c3030605d61c7806e82bf092441a85bb206a45fc0da819b0176130c008817500de03cc4e189b3017a057c99b41bd83ee066a0bac24922fe0b5418588350b7602ec26186bd264a0c5c1aa82a90c5d034612480bb024203420a7c17504350346124838f04921af49a68ee523da0c44068814e836b071412481b506261af41ae84b904920c4c35e835d037a0ae40da83570176046c750805d0376060483b82fd07e506f6124838f00fa092418986bd19a106ee7508a20836b01dc124419b849201dc12480bb0986064c04c82d503b1064e1c7824881470b54051418b827e49ca0c1c2d911f105ee124866b0d0e1a7c373856326ce0f7c2da823328110586124866b0bb2121c80393c482a7086c10c80a91b4505460d9817c829b131474890d0828f12ec0be414585aa47d2022c24901760cac007817d1a1a4f9c0228c088277170449c4133801e2d5c20f8b58825f0b2c917412d8cca0b5409741239eb225ca083c24901764f9c6868ac9059642c207cc0991eb2270a07bc1fd132503961658a7c816f024c6fb40b5859a42ba052c02d028a01fa049c0a923a1023e33184a10d9d021e83e81e1229501fe155915b003101ee027830d04f6021403f814504fe02bc15282aa80f3472c1504075804e0b4c8d681e3234a50ca039c6650d2609649e140718f5a12bc0a94065861e151418240638b76167a02fc13f04da0ab2019c609139d005605b80b51da9004603980330022066c35f81d109c6018c00a805f061601949d28325069e0c62032c073006600440e886bf0fb60544130814d0325017e039803300222cd411b9266802b018c03986bf03a21f6c27180330022005402f819b01de4ca4679893b01ca51dc0a3825480c701cc019801106320044039803300c601ec00a805f01ee2cd40328f591f8e083413080f880c7005403980330022017c07b8b350d7e07443ed815103060aa416480631eb21c0410691bd00ea17ec16b81070565018e07b8087067626e41a98ef08023005403980330022080c0318071137246f4099406380e600cc0e880630616004433180f3037604b403c81a1011e44cc09d805b024501e60398663002200cc03180f3025a06ec0e880790616138c077805b00b2029489990570276048c0ce8987012607fc1a14123824602ba09dc1d10d7e077c9bc83588247) (q (ReplayFast.packedGroup 6 0x31c050809d013e00ac087827f00260d441df861b0436089ca2b948b1c7617e407d904b0a4a0d7a07dc27f039a028401586a1041a113407d93e905320d7a009c35103de007413f802b004604b4a34810f017e032c06380a1013a027c1df861b0436089ca2b948b1c7617e418880570d461abc1ab904b089a149420182af045e058c00942cf83be03cc0f3422f845e0d2440a41ef8196031c050809d013e00ac0138233045a08840ad83bd0a4a1a7c351864d044e0424a2b81ef059e0d721afc2af20520a9a1aed1ef020e0d1a1acc6650e52209c359860500650cbe197873905de221a1abc6630cca00e21aac6af00ea013a1a9c48f050d0d461008023004e00742b480a1013e00ac1de86190b5d0d3e0ee82c704bd0d360508d0e869345043d7889726c606921a3c1bf05b2160c0a8434584be02f4156434383be02f407681ca8023004460e413b802204ea099c0110265048e008812281ef004407b432d80220cb21a0c011208501960088064839b00440e6433f80222ea20e4c011039107b600881ec84c7004456442498022098a081c1030491015e02b824883a700440e9412b825609220abc15704910cf6008922e82ab00440aa433b87d209220d4c01103510ce600889e6866b0044881418d831a0922193c32704910c7618e824883bb0774124422f802208ba17fc2ff04910cce00884f0812f025c124433186e60922195c01129610ca64078248864b0044a64413d802204f2190c01125ed0c66008930686270044959431180223522185c5f304910bf6776824885eb00449c842e9890e0922172c01114bd0b760088cee85b7004480d42d98022244216bc0111a190b3e00883308587004456542bda4ae092215dcf4b04910ae678982488567004496742b18bfe0922156c01112710a9e0088932854b004449042a180224e5214bc01126d10a4e00891c0851b00448ba4287a7de092213fc0110c7509d6438824884cf4554124425f8022269a12ec01112b10966a0c824884ab45dc124424da26e0922123d153049108de93d824884671a34124422d8dce0922115c4e70491089627282488443460c124421d8d020922108c6bb0491083633c8248840719dc12442018cd609220ffc011132107e60088b5883ef00445b041e7802226520f0c01116c5077e00882a083b3004459541d7802229720e8c011165d072e0088b2c838b00444c941c3802225920dfc011065506f60088b568377004416141b580220ca20d6c01114d106ae0088a66834b00445ad419b8022265a0cac01116bd064e2ec824883071774124417b80220af20bac5df0491057e341824882bb1a1c124415b8c2209220a5c5ef0491052600889d4826b00444fe4131802227fa097c01113f5049600889f281c3004450040d78cfe0922040c315029606040488081246d005606b8f03002a337c76a80d91d8e09e407040d98492337404f8043129e086c2ec884680a73374050925e802b092401a80d71e060aec77982d11df2169c76380d91daa0a0475080d3002a014c33e8125023e01740878eb9013e028474d8187025e0dc41b78efd121204c45778f04826331f4695845d0db61fe489c824b02b63afa097c24901ae3c0c15d8ef300ba028416883bd1df1049612480d91daa035c78182bb1de60b4477c85a71d8e0104070c21f1d7d036612480111de6035c78182bb05a23be4440801f25ee0ef206bc03501c2036406b8ed500224bdc92f40d9806a3be417280d881af00d406b80e19de60b3c06cc1251dfd035e51986211e09031607289aa816b00440ae400f8022003a051c011063e166202cc011063e0a8201cc0e512e900d61248011016a01642ee80351fce00e405190c6807300d47f38039049202d402c85df0bba031406d90c6818b092400880b500b2177401a8fe7014745d4831821f27a6000202cd0c5002200d47f382250442418c9158000806b092405a80590bba1b9c1f58167049202d42ee817b27e64e8c335803500d635ec2da86550291016601a924f049202d402c90c50bbe4e840008f3127e6139c86090c3190242bc25d821302f901660088035249e4e84000822320c64acc27892f8806b092405a8d55006a431402c93a10002028c11190628147092400880b51aaa139c01a805927420004308864d218a0af48ba825f2566431c18392bf0b2624cc84c4059849202d401a90c51aaa3f9c11282210146418a01ac249006a3f9c05a85df1aaa184c86380db007307f4a3840358022092405a85df26164e8c9f98059005a0784000805303c641040ea82070886092c7ba83f707da429c8578361018a00d40d6872b0fd64cca01ac2491eea02d4062828709ce430401a80391ce63b7c133810b0226418c7988fa309760b840e590992186117c63b90c6818b036406b8f3102163b7a02cc059016b02d40ba812f01c204c40b083c3215e0004029811102363a84090815f1e623b7c7398e471f46418c06a8031030e0a040c1813505ea03140e5418381c20844000413583ae0bdc0ed413181c2000402980b5025e2e6c9f98207214e0ef412590af06c2044408d8ea1024201047988edf1ce63e8c10580d50072340c0ea81c281c3092405a812f03c2139410a80a9015a149486140b5816a057c83140b58492004409880e102563f9c112821f026a431400081ed0b4e02d209ac24901c2) (ReplayFast.packedGroup 6 0x1560c1822c80a7429467590b707fa188485a4015a0be001c3128623216a42dc0c18612800f026c0038493006a0bac177800900aa531c029801520be14ac03382b503b1015604d8007092600d4175800905de05c4851905d0b42188c02a40079d42026c00380d301720bbc0618ac30069034e29e839681870b4485440b98136417c0e682b5001d001e04d91df10aa00d405080c716660bbc92f80150a5607340038b9b013248b47f1409b81360804116814b0d3e1a8405c80c305ce4c4c01a40c3813608b40c18201029602ee19080c909723a8419540b98172032414b40b9813608b42d180010402052c351869f03060c2c83280fd043e3fa204dd0c91666024c01381bb01361cca058c17501b5026e59980931b6616ac5c281a104363cca04ac0bb17b501ce108854c80bf0b348584055a19a05c4856404b8a563e9a021c2d503f1009e0498d40804708840ee82d7054e097c26290cd21621644865400780863a8442a885b000e0c2c2c080a10a42009c04f821700a200d400080230afe215405085211d42031c04e83631b160c54186810706ba0b649f2810b249e3a9a003c0270442056c34f8649028a161c10282210d461a7c13b815b0c92161c0f9864d061602842908027013e085c30e809b00a235749cf8129249e423c06f804b1d62093c02f800700e60c6a003c00702fa073489140518422152c2a486ab023e00ce06382110466052ca6388231ae900ae0ef80e5243626b2013c01324a1008e011905f05de4192011c33d039a432200acfa505de3e7a009c0130192032c063802b00a20d3400a8fc31f7a3e541688fb528ae160406c8f83043e3e3200ac34d019600cc05c8051002a0154018801d013e02740638da3004e00ac0119469022a0bb405881d5025a056404a90e726363d3c371904f03c634bc7f98f7d1036455a04ac055019600cc05c8051002a05641a68031003a004c04e80c71b46009c015802328d2045406481cd012a06d40c380d5226a095c37f82c718c502560ac8035043a00ac00e802328d2009ca2b948b0b0203646c481930842271c0f881f5047a3c740d18f2480ab00ac05083bd0196014405f80c71c8600cc17680b9002a009c04e802b003a008ca3481151d2607346d18e19226a1bfc91384071c5a004c74482d11d02515c2c080d91b1207c40ed8d2f1cf9014604e80c7017e032c01980b91b46009c015801d004651a408a834d00a20254069805505de14ac0e68e17013201bc0c38913226902e6013809d018e032c015801d004651a408a810104fe1102028c095004e027406380cb006600ac00e802328d2045402880550a5607341778171002602fc05c9457291616046c481930842036482681f1043a271c0618e991e3605649f240c3830e05bc0fa80fb1a5e3aa205ccf411dde061c12b409580a2032c04a827f018502560288055004e027406380cb006600ac00e802328d2045400980bf019202c4050809f28ae522c2c08d890326108406c81f10c2e08f403e8101012a3b5c8388e671e4e056466c8d2f10363dca04ac0951c92087c7294095812a188c7fb409584a60b5419f405580260324063802b00aa3efc7cb82f11f6e515c2c080d91f0a087c7c74055805605c41778fb31f26515c2c08f8101b2087c7c54051818e004c064805100aa05c41778fb301b207ba02ac013017e032406380b100563efc7cb8f111c8a015417884570506063c7db81af28ae522c2c086db084244e47c24051819202fc013809d018e032c019802b003a008ca348115062e11040808013012a0144178812701b2043a028cf491d163bec83f805102b20cdc05c847903fd02560b882ef0a56025208ac2870d5e51dc12e409583120c5c013801d039a0264037844102020454106809501b23bba106c06f0312045404a82e11d8902560c4825701e652b473292b5012904567a08e171d32522c2108c88821f043c74e8e1b1e920454793410f80a20b848028ec91ca6043c81341ef82e20bbc7d98f931f1609e410f8f8083b702fc065812d1ca20b8470c412d8196005400e8159025a0734886931b05ee015405c41cd83720b2c037412d806205640c480c9019607540968421291606d4a5680d503b648f4179871d012a41e20dacf4f1e8e0b447a1412d831207d46448f4f1e4a0b1c19b81de81f703ec09681b51f560bbc7d641b583ea32242958f3a825b3bac1778ee681f739e41778e7e8067027404f81b5002602fc06480cb018e028401580fb023200cc0c99457077a030c12f8345024e06e416b4127a1fe3bd487d907b1f6e3a0c08ac055021f115c0ac80b88187030c86e90e705e24362061c12721b60b4486b4033803a03ec0878013004e0464061809d013e06d405f80cb018e02840158023077e186c2f18d89022a412c1439057057a522ca3b82610b160cbc20b81e3056600cc093801521b6517c86b412782e20bbc86a4033a1e641240194115813e028404e81b50a4a0d1c9f3825f04c60b1c88940fb803a030c06580c701420274015802702960ef40848201024e040415e852506b9030e00980bf0192032c34f86a304220874222803501f60c2c5bb86930e860b5406140fb8196004c10e8035019202fc04e809f036a178c10d80fb04f24b9c1a7941481f7007401180271b12084434f858b1bfe07cc18d87270229004e0f780bf0196)))) (q (q (ReplayFast.packedGroup 6 0xa00cc211017e00f4a31808a802b00cc01183fd006a0fdc1f681750056006402980150806012c05f803d0116016c0228047162a09b41554047813642a479a8423008d01160198023009600f400c80bf0116016c18a83fd07ee05d4043810b021a37f4350826d008a052a025c033004605d400c83ed00a6100c015809b07fa00d41fb800500c20194085924f021a05dc155893b162a012c07c406580a6100c7378015010e184c04d835b008f12ec5db8f5915050066019802307ee0ff4002801900c202ea00cc033004617f4015809b07fa0fdc1f68175000a0b740348001010e00f4023807104ca01d4032823b00fe006403d8099239604ca03dc14d266a05f200cc6910bfa013c00c84470122050c14a807a80ff2c5405a804f088e148c14a947880cb026c0df806480eb021c30940718bfa026c0438273061a184c0df808700cb02c408740478056026c019802307fa00d41fb8175000a01a4085810d249e011c326820300ca0c1c0df941505b203ec12f40658c8e17f404382650122013c022cb152152184c58a864d249e026c032819f06060112032cb150c9a026c12e80459dc20114257814d00dd011e2fe808702961a54350914b088e047494880470ada0222023c09b01ce04240d090a91dc212bc037814d012900ae04d803300460ff41fb800505ba021c034864b0ca2195432c814b0d3e1a84351827b017e00f4023844715360614032807100ea03a40154075837e32ac05b927080e305040804065a2961a8c34f86590476021411e81d30492038c6554047800a192c0a5869f0d4609ec01e80bf2296196404d803300460ff41fb83ed05ba01a404380150116011c11d823d0c26016c184831705b632cc1ad84bb02a1016e92780c102d232aa023c015013606fc325814b0c2602c4a0a810b01d204340ee8ebd04bd008e00280691d7500160198087000a08840ad82330d3e1a84351864b0c9a192402d83b323be032ca0681e3088a01c44459191090a01940238613037e008c84e405b800a0884351815b0c9a192c350869f046601040198087006e13e402d83950416078c222888b0876184c03281bf0046447c84f406583c61de403a80b50381016e0438005006e13e401a80410066016c03881e304160e4403f861300c901fe11982210d464bf40ad864b0d42021c0528613162a071c868407182b6193411086a30d3e021c03490910c2605fc0be8065060e1de40949345027d019601181bf1ad6499a01bc2330136056c32482210d3e07cc04382270b0a184c9f98c8121a2036ca3880711d2100160208033010e05d41f683fd07ee07249f993a30416078c01b869f0d2a1a84351821104060014222809b017e01942238a9b27060afc14f8299088600aa032c03500d2021c125805301160afc30980b9215a108c86880df01260a140324037808200cc0ba820b03c60fdc1fe83ed013a00dca31807f0d561abc289909080ff00cc1fe8041013a0fb41fb803728c614a40a586470c9605d410581e303ca075401a93a327e6072412581050aa64dd42a48e470176028405782c104fa01fc176830d060e46dc1448ca31cde1c2417c878f24ba4af48228623207501fe0b9807e8187426c061909681430724056846b08e603d473780de806f052c323803302ea082c0f1803527464fcc0e485bb03e6092c04d80a1015a02ac16d80f5021200dc08280bb00a600542018e6f0586030e736909504723cb201bc2db0136021c93e861301fa0054061803701b503f621e804f162a11d2050c09b006605d410581e327464fcc04380a101fa145c027835502022c54015d0a91dc212bc12f802a81fb49f435786ab006a07240438053212209b40b68b15088642a4309842301bd02860a586470c9600cc0ba820b03c607949d193f303e6041405d80530806011c73781c1014206fc161909c814302ec1868307236e21f409483170142424c0d3800f022e2a0a06fc1bf0586488a05dc5fd08a1028604d8033006a04242928cab1f4e03bc29593c90131027602d8033810e3a8405d8007042208cc2f185fb00660c7413080611046102404e80a10582014205dc0bb0972216c0a582210c92355c2f14087840208b40c1814b0176037a034c08727ae03f403482010616052c21c914a80d3021c07e93d700d2086454693a107f24f4c0a9801d2296053c110810f016243347f481072135043e85b8fe3212e041ea3881fd055a05d475040b1818651c40838fdf03fa02c475041078c120a9a061d0a101863ce207ec31306424a5a043d3d707120804185814b0d3e1a8c0f4808681f714ac7ce84af1d65037e100822d0306052c06ac211000d034e17782d1006a477c82e40c389760b5a02ac055013608840ad86a10c96011c2378781018502e6000800700aa026c05c83e1002a165c061c17d07de131474840b98172188c81d905d0bda08d43968ad48173108c311905c80a7014c96890a51c1e4c3c85d40538136001c02a801500a600d406180d300020a0406a8b33004e42fc05b846b0172149422981a11e71035630990d081a7034c04982a321a1034e02a821a818700d404d800700aa0054311805281733e9c7d0809308d6330c2928f9b03423c3c10d82e10001014e830906708d62ccc96880b7004e330c29280351f2241ac82d81a10522114c7914015800e417c00a803500a6) (ReplayFast.packedGroup 6 0xa624e86050fe5008e0798022804f258c09e401f85aa019c0ec401b88ca0b02000d3f70001006611b8000802b04640004013843a0002008c15f0001002e07289668013284c0974007823e0002001c0f703fa06a49c089ca800300040888002800b1d7499b4001800608ac00280010012001c001801105d2158c0c9800b02c21a7c2c280ad0546346412c4011800601bc04c84c300220054249803500ce2ed40098bc6802b4d94001401182f6081c1a580111fb1004e05e8a432475002e09591e902c100160048007002a000c16a803509260e4c0908ea10236477c01340018006001c004822b023604847508b87000a027c06480cb043600d4000800b02f247bc30e803505aa0b64911400b80ce0b541098bc8800b3a840bb885500ba007c1e0800b015202ac9a68ad7026e04e40138035082e39bc002400b80ba28ac00f801b10aa208c7508b8702ee004c00c80ad004e002c18a80610301002e122800a804f4c849c2400b892600d4033800b004d00661e0817700d602bc24d803517b200640c08315061e019c013800b053a00161618004804f0b5450b40198d5609b40308057056d004e190817b26820fcc04040098006046c0098007002a058c01380290006130c00c8009000200d416a809900de4f940158edd05e24452015c003041e3b82014c20105d2158c0c9869f0d2a09447714027802600540b18003004e064c01f402781de001c00a816300320004004803505aa026403780f327c900260038013002a006417a8335269a124c7b185f91d42002498991df0196102462186af051e013c2c5801b05b650cc32b941506060d02009c007002600540138029007203940628579135900a600184c304b6000c2618099005202f425b87970f4245043d18763005603ac4bb402b8006130c6608077035900a64bc82090355009e00a8013000e00640008213046200840d6820912f500868e582ce8033086c10c809f24a1005611580028027000c1158003000e004c06b801901320054121803e8033001c00c82430041006600184c3018a096c07986e90389004e10080070006130c0ae85bb0306004c00c802104b60312011d3dd009a003a010c02100de077c16a802e804307f405e919a8033060c00184c3013200e400a80bd096e1e6ca264013800e08040ae81830026026401c8015017a16ec00184c3266100564bc81ab019e2a8a009c0070026005401a82d501b90056001800705ea01b406584091886126c00e832d015a085442f81651fd5004e001800703fa004c01a806d08123faa009c00309860b54066806e800f08940014005a12a0bc484b4003800e004c1198175000a2ddc2dd847700064c52009c007000a0ff40094003802a021c0028477000618240f68d512301004e0038087000a08840ad86a30c9a00841d380130002008c23280b50b56009c69081a10031008e00a80870006020c0f690668027004c04d80210976021c10d815301263cd2010c15b0c9a0884351869f010e000c01081ed0046086c10c8a8d07f23ff40498ee921be04ec85a40238042000401182232169008e04383b30009008600a808700420012009c015010e0014001817d067a41a400980218766417a009c015010e16542c8800127a641aa003c0150026001a00ac00302f5004e009800302f6021c00a802100460b340f6402380060cf2010c0d320c9005600280871ec642ca009c0050a8214dc193400580060014100822d0306052c0bd80d4800b0014001801302f6001a009c005000600544118f0b23c22fa402080130059005600282330bc6000c0bd801520ca4b9c19e81ed07f2017a00ac035000a005417781710042428c6378050804308cc002804922de036400040159fd20bbc0b88fe323c63f82002c005046605d400a4005800a000c0bd801502ea055c110815b00a61a7c324917d0806059c000861302fe07b4833805520d50056001820702f600541928fd90dd20a4a00ac00302f646240f68fd903f6514a002c00302f60fe400283c523c20fb475d400588de0b6c00281750442056c34f864909f21612002c003040e3fac149831f2139000e019808700d2000c1898321051a03241999341000a005401080190ef21934169814b02b60cac0ba93988043001400180c900660c840438ca707da0ecc1108037065500660008019054e05fc0ba918905590066796929b212e051c84d4015800a000c064832106264d041998087051a0aa403480010496042c927810d021205dc49d802900420acc1e2903f1f364a6c76d8e6d03ce02cc01893811025001600180c900660c84189934106660a84043828d00d200f4134826b000a432400a80190216043492781091dc20c1401483c500460ff41fb90a9095e01bc12f8fae804705fc153909c8033000c1898321054209a41358005066601a49384015849a0954045400581260b04108832904c24fc2001c03300d2001416e802307fa0fdc00a82110296191c32686490006095413385130bfa025c1149187021a044c0cb844704ca488423581f11d0e0b0414a802c8007005410885290066008c1fe803507ee0fb40ba800504960064723806104e2154c9ba8549018e24f40158003021a030a001c035006601a400080451bee1c2473782f900061e32022c0690002021c11d82a701460ab40fe855e80570b6c46340038646)) (q (ReplayFast.packedGroup 5 0x4405385fb00120c540ef858f0426064407882bb2216007c249826d20560b1c0ec93cb0349003e00a800b000a3d6c30480030022002410981df0b1e004c0f58613001e40ca009c1df0c12000c2dd8009042606cc15994b701e6535c3ec91c9002500561628f5b000a077c0e280f304de07da009c59b0b3a18d425982d10969002e00282e30026002c0028f5b038603cc13780e0801f06e400740138c120b1400282c90426473c00982e30269004e00282e3001a000c2dd8009000a06cc30482c90426473c15289c7024a019c0db400d8026000a004c1750007000c0f994bb000b00ac14d82e48007000c00282b52469001617292670007000c006831f002a001400481df062e00940b185c704560ae4730839907220a9c0f0800f06f20744a3484a11e1223f40c581e68013171c0ca400580060c7c00a81df001a19941008007031a001415681bd001e008c9ee84c5038a03bc41f914d06310016100818d03be3d9417f83310d3e0de40048275058e0b54002800e802b1734001400d863e058c2e685c7045606ac0d68f650d3e0cea001c017042206341008003002a0164051801b001a38fc18f81d710ea00ec0a4400d802e06341008003002a006c051864d044a084400e81ab048e1274356800c803b000c00a80590cc60ad4014401b863e06b200ac003002e063410081b30dd206b2001cfcd0042005c0c6820100060ab42bc82a680073f3418b8021002e0634326821100060b7401d8fff0ef208ec00a801b044a001c67982a100c201ca00dc225033a006c145846508de50cc16f82268037089410880af0582073c13093a5247e154a00ac2bd049a062c09b801a8007008400b801d000e005404689530042005c00e817b031a080400a808d00064f5c5ce800b279203cc1ac400382f606341008003004e034200ec18d040208942898007002a099c1a9805d003a0864017802d01ca000a017c30f237d00b6289817b031a08041128007002a099c1a9805d003a0864001802781e63b2c760821f1db1000e001802703463f3a010c017044a084412382fd0d56000200bc02d002e1994164802106625254017831f03be155440a808f001d00be33281b3239652040f04021802e472c9498f5903ed005e00b802f16ee0c0200bc02f16ee0084051831f03561274302801701fe075a017c02d0662184ca388ded100500b6010802d00fa12740df80a30c0a366c8ee402d8cca05ec0108729104e01f40df8a13054a41d419c824102a900860108099005a472c0ff402d80de53a404c4021805a01e401691cb005a008c091800f142607149ee81c3066200840b5819a805b0d5c015d3fb0939) (q (ReplayFast.packedGroup 3 0x64c002800b0dd2077c164800f00021d140f34001801a144c00385f90006064c00580a702060af40f6817b054e06fc0cc8000801f001c00181930016003437481df000a003c0e880ed142606c409882bb03cd00060068003002241c483782d1000241b2006c0070006064c2dd80050cca002c1db80430b3e0782003c6e9000d00060068000800f0b14006800b032a001c0028013000616ec0088183002a412c23b859f03ed005633281bd05aa4b740fb401383be072c164800303061d141a1839d00ce071400981bd09260b1c158400b801608fa009c2bd08ee07dc0318002801f006417d400b9eb6002c007800d0006) (ReplayFast.packedGroup 0 0x1c00480070006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34806 : (runProg 6 (evenMask 217) (s34806,get4 s34806 0) p34806).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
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
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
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
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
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
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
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
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h27 h28 h30 h46 h47 h54 h56 h63 h64 h68 h76 h84 h90 h91 h106 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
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
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s34806 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3840,(R Z7578 u28 28),(R u1 Z3 1)⟩,⟨Z897,(R Z5243 u117 117),Z897,Z897⟩,⟨Z1865,(R Z5789 u107 107),Z1865,Z1865⟩,⟨Z2825,(R Z6891 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z290,(R Z4239 u117 117),Z7716,Z290⟩,⟨(R u7 Z1135 7),(R (R Z5363 u90 90) u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u56 Z2047 56),(R Z6160 u47 47),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3115,Z7011,Z3115,Z3115⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4520 u107 107),(R Z7809 u47 47),(R (R Z491 u90 90) u106 106)⟩,⟨Z1495,(R (R Z5555 u107 107) u117 117),Z1495,Z1495⟩,⟨Z2339,Z6348,Z2339,Z2339⟩,⟨Z3425,(R Z7164 u47 47),Z3425,Z3425⟩⟩,⟨⟨Z704,Z4968,Z704,Z704⟩,⟨Z1724,(R (R Z5668 u106 106) u117 117),Z1724,Z1724⟩,⟨Z2602,(R (R Z6560 u28 28) u47 47),Z2602,Z2602⟩,⟨Z3668,Z7404,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3879,Z7603,(R u65 Z28 65)⟩,⟨(R u20 Z974 20),(R Z5269 u106 106),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1924,(R Z5824 u117 117),Z1924,Z1924⟩,⟨(R u56 Z2885 56),Z6920,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4296 u90 90),(R Z7740 u28 28),(R u71 Z322 71)⟩,⟨(R u71 Z1172 71),(R (R Z5383 u90 90) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2086 57),Z6204,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3202 126),Z7055,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u76 (R u68 Z590 68) 76),(R (R Z4576 u106 106) u117 117),Z7839,(R u76 (R u68 Z590 68) 76)⟩,⟨(R u63 (R u27 Z1566 27) 63),Z5593,(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6408,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3475,(R Z7235 u47 47),Z3475,Z3475⟩⟩,⟨⟨(R u71 Z749 71),Z4997,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1762 u106 106),(R Z5698 u117 117),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2645,Z6597,Z2645,Z2645⟩,⟨Z3715,(R Z7447 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4079,(R Z7647 u28 28),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1070,Z5293,Z1070,Z1070⟩,⟨Z1963,Z5906,Z1963,Z1963⟩,⟨(R u121 Z2951 121),Z6939,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4399,(R Z7759 u28 28),(R u71 Z362 71)⟩,⟨(R Z1232 u120 120),(R Z5406 u90 90),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R Z2212 u47 47) u59 59),Z6248,(R (R Z2212 u47 47) u59 59),(R (R Z2212 u47 47) u59 59)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7093,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z637,Z4643,Z637,Z637⟩,⟨Z1637,(R Z5617 u107 107),Z1637,Z1637⟩,⟨Z2489,Z6460,Z2489,Z2489⟩,⟨Z3569,Z7265,Z3569,Z3569⟩⟩,⟨⟨(R u76 Z791 76),Z5034,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R (R Z1815 u67 67) u107 107),Z5727,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R u20 Z2670 20),Z6648,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3759,Z7472,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4191 u90 90),(R Z7691 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1105,(R (R Z5343 u90 90) u107 107),Z1105,Z1105⟩,⟨(R u71 Z2007 71),Z6094,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6980,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4453 u117 117),Z7780,(R u65 Z421 65)⟩,⟨(R u27 Z1358 27),(R Z5523 u107 107),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2285,Z6302,Z2285,Z2285⟩,⟨Z3376,(R (R Z7134 u28 28) u47 47),Z3376,Z3376⟩⟩,⟨⟨Z679,(R Z4716 u117 117),Z679,Z679⟩,⟨(R u1 Z1663 1),(R Z5639 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2525 57),Z6518,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3618,Z7298,Z3618,Z3618⟩⟩,⟨⟨(R u65 Z840 65),(R Z5203 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1847,(R (R Z5759 u106 106) u107 107),Z1847,Z1847⟩,⟨(R (R Z2714 u84 84) u120 120),Z6694,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3803,(R Z7523 u28 28),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3860,(R Z7588 u28 28),(R u1 Z7 1)⟩,⟨(R Z913 u84 84),(R Z5249 u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1888,(R Z5796 u107 107),Z1888,Z1888⟩,⟨(R u63 (R u56 Z2830 56) 63),Z6895,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨Z294,(R Z4259 u90 90),Z7725,Z294⟩,⟨(R u7 Z1143 7),(R Z5367 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2061,Z6172,Z2061,Z2061⟩,⟨Z3120,Z7017,Z3120,Z3120⟩⟩,⟨⟨(R (R (R Z545 u67 67) u91 91) u107 107),Z4532,(R Z7816 u47 47),(R (R (R Z545 u67 67) u91 91) u107 107)⟩,⟨Z1499,Z5566,Z1499,Z1499⟩,⟨Z2346,(R Z6362 u28 28),Z2346,Z2346⟩,⟨Z3443,Z7173,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z713 7),Z4977,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1734,(R Z5674 u107 107),Z1734,Z1734⟩,⟨Z2610,(R Z6568 u28 28),Z2610,Z2610⟩,⟨Z3675,(R Z7413 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3883,(R Z7615 u47 47),(R u65 Z32 65)⟩,⟨(R (R u20 (R Z994 u4 4) 20) u28 28),(R Z5275 u106 106),(R (R u20 (R Z994 u4 4) 20) u28 28),(R (R u20 (R Z994 u4 4) 20) u28 28)⟩,⟨Z1937,(R Z5833 u117 117),Z1937,Z1937⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),Z6925,(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4308 u90 90),(R (R Z7745 u28 28) u47 47),(R u71 Z330 71)⟩,⟨Z1182,(R (R Z5388 u90 90) u107 107),Z1182,Z1182⟩,⟨(R u121 Z2128 121),Z6214,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3206 126),Z7061,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z599,(R Z4592 u107 107),(R Z7846 u47 47),Z599⟩,⟨(R Z1600 u91 91),Z5600,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2454,Z6416,Z2454,Z2454⟩,⟨Z3519,Z7246,Z3519,Z3519⟩⟩,⟨⟨Z762,Z5010,Z762,Z762⟩,⟨Z1766,(R Z5710 u106 106),Z1766,Z1766⟩,⟨Z2651,Z6614,Z2651,Z2651⟩,⟨Z3722,(R Z7451 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4087 u107 107),Z7656,(R u65 Z68 65)⟩,⟨(R Z1075 u117 117),Z5301,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1972,Z6032,Z1972,Z1972⟩,⟨(R u121 Z2955 121),Z6955,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R Z4407 u117 117),(R (R Z7763 u28 28) u47 47),(R u71 (R u68 Z366 68) 71)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5509,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2245,Z6264,Z2245,Z2245⟩,⟨Z3320,Z7103,Z3320,Z3320⟩⟩,⟨⟨Z647,(R Z4659 u117 117),Z647,Z647⟩,⟨Z1641,(R (R Z5621 u107 107) u117 117),Z1641,Z1641⟩,⟨Z2501,Z6480,Z2501,Z2501⟩,⟨Z3575,Z7274,Z3575,Z3575⟩⟩,⟨⟨Z798,Z5042,Z798,Z798⟩,⟨Z1819,Z5733,Z1819,Z1819⟩,⟨(R u56 Z2677 56),(R Z6661 u47 47),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3764,(R Z7486 u47 47),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4204,(R Z7695 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1116,(R Z5347 u90 90),Z1116,Z1116⟩,⟨(R u71 Z2016 71),Z6112,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6990,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4464,(R Z7788 u47 47),(R u65 Z428 65)⟩,⟨(R u76 Z1439 76),(R Z5528 u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2289 u106 106) u107 107),(R Z6312 u28 28),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3384,Z7140,Z3384,Z3384⟩⟩,⟨⟨Z683,Z4930,Z683,Z683⟩,⟨(R u65 Z1689 65),(R Z5653 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2547 121),Z6532,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3633,Z7303,Z3633,Z3633⟩⟩,⟨⟨(R u65 Z849 65),Z5224,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1852,(R (R Z5764 u106 106) u117 117),Z1852,Z1852⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6705 u47 47),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3809,(R Z7527 u28 28),Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3866,(R Z7592 u28 28),(R u1 Z15 1)⟩,⟨(R u27 (R u20 Z919 20) 27),(R Z5254 u117 117),(R u27 (R u20 Z919 20) 27),(R u27 (R u20 Z919 20) 27)⟩,⟨Z1899,(R Z5802 u107 107),Z1899,Z1899⟩,⟨(R u63 Z2839 63),Z6899,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z298,(R Z4267 u90 90),Z7729,Z298⟩,⟨(R u7 Z1149 7),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2074,Z6180,Z2074,Z2074⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7025,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u76 (R u68 Z581 68) 76),Z4548,Z7826,(R u76 (R u68 Z581 68) 76)⟩,⟨(R u126 Z1541 126),(R Z5573 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2384 126),Z6382,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3454,Z7198,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z733 71),Z4984,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1741,Z5681,Z1741,Z1741⟩,⟨Z2619,Z6581,Z2619,Z2619⟩,⟨Z3691,(R Z7434 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3898,(R Z7627 u47 47),(R u1 Z40 1)⟩,⟨Z1032,(R Z5280 u107 107),Z1032,Z1032⟩,⟨(R (R Z1950 u46 46) u54 54),Z5845,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z2935 57),(R Z6929 u47 47),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z334,Z4376,(R Z7750 u28 28),Z334⟩,⟨(R u56 (R u20 Z1195 20) 56),(R (R Z5393 u90 90) u117 117),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R Z2157 u46 46),(R Z6222 u47 47),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u126 Z3210 126),Z7070,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z621,(R Z4615 u107 107),(R Z7850 u47 47),Z621⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5604 u117 117),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6432,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3527,(R Z7252 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R Z780 u12 12),(R Z5019 u106 106),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1787,(R Z5715 u106 106),Z1787,Z1787⟩,⟨Z2661,Z6633,Z2661,Z2661⟩,⟨Z3733,Z7459,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4096,Z7680,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1082,(R Z5328 u90 90),Z1082,Z1082⟩,⟨Z1976,Z6046,Z1976,Z1976⟩,⟨(R u121 Z2959 121),Z6966,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4423,(R (R Z7767 u28 28) u47 47),(R u71 Z370 71)⟩,⟨(R u57 (R u27 Z1250 27) 57),Z5513,(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨Z2253,Z6276,Z2253,Z2253⟩,⟨Z3328,Z7116,Z3328,Z3328⟩⟩,⟨⟨Z652,(R Z4679 u117 117),Z652,Z652⟩,⟨Z1651,Z5627,Z1651,Z1651⟩,⟨Z2505,(R Z6493 u28 28),Z2505,Z2505⟩,⟨Z3593,Z7285,Z3593,Z3593⟩⟩,⟨⟨(R u76 Z803 76),Z5049,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1824,(R Z5743 u117 117),Z1824,Z1824⟩,⟨(R u56 Z2683 56),Z6674,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3780,Z7500,Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z247,(R Z4216 u106 106),Z7701,Z247⟩,⟨Z1123,(R (R Z5353 u90 90) u106 106),Z1123,Z1123⟩,⟨(R u71 Z2022 71),Z6126,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3092 u59 59) u64 64),(R Z6995 u28 28),(R (R Z3092 u59 59) u64 64),(R (R Z3092 u59 59) u64 64)⟩⟩,⟨⟨Z450,(R Z4480 u107 107),Z7792,Z450⟩,⟨Z1461,(R (R Z5542 u106 106) u107 107),Z1461,Z1461⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6324,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3390,Z7146,Z3390,Z3390⟩⟩,⟨⟨Z692,Z4935,Z692,Z692⟩,⟨(R u65 Z1700 65),Z5658,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2576,(R Z6538 u28 28),Z2576,Z2576⟩,⟨Z3642,Z7342,Z3642,Z3642⟩⟩,⟨⟨Z859,Z5235,Z859,Z859⟩,⟨(R u68 Z1857 68),(R (R Z5770 u106 106) u117 117),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6712,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3828,Z7544,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3875,(R Z7596 u28 28),(R u65 Z20 65)⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),Z5262,(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨(R Z1920 u117 117),(R Z5809 u107 107),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6912,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4275 u90 90) u106 106),(R Z7736 u28 28),(R u7 Z317 7)⟩,⟨(R u71 Z1165 71),(R (R Z5377 u90 90) u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2080 u120 120),(R Z6194 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3198 126),Z7046,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 (R u68 Z586 68) 76),(R Z4559 u106 106),(R Z7830 u47 47),(R u76 (R u68 Z586 68) 76)⟩,⟨(R u27 Z1554 27),(R Z5582 u117 117),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2429,(R Z6392 u47 47),Z2429,Z2429⟩,⟨Z3469,Z7218,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z742 71),Z4991,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1754,(R Z5689 u117 117),Z1754,Z1754⟩,⟨(R Z2634 u59 59),(R Z6592 u47 47),(R Z2634 u59 59),(R Z2634 u59 59)⟩,⟨Z3708,Z7443,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4067,Z7632,(R u1 Z44 1)⟩,⟨Z1049,Z5287,Z1049,Z1049⟩,⟨Z1955,(R Z5858 u117 117),Z1955,Z1955⟩,⟨(R u57 Z2947 57),Z6934,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4387 u107 107),(R Z7754 u28 28),(R u7 Z342 7)⟩,⟨Z1222,(R (R Z5399 u90 90) u117 117),Z1222,Z1222⟩,⟨Z2193,Z6232,Z2193,Z2193⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),Z7077,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z629,Z4628,Z629,Z629⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5610 u106 106),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2484,Z6444,Z2484,Z2484⟩,⟨Z3563,(R Z7256 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R Z784 u12 12),(R (R Z5025 u107 107) u117 117),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1791,(R Z5720 u107 107),Z1791,Z1791⟩,⟨Z2665,(R Z6641 u47 47),Z2665,Z2665⟩,⟨Z3739,(R Z7465 u47 47),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),(R Z4107 u117 117),(R Z7686 u47 47),(R u76 (R u68 Z182 68) 76)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5338 u90 90),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1987 7),Z6068,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2963 121),Z6974,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4439,Z7772,(R u1 Z398 1)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5517 u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2264 u12 12),Z6292,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3341,Z7126,Z3341,Z3341⟩⟩,⟨⟨Z663,(R Z4695 u117 117),Z663,Z663⟩,⟨Z1656,Z5633,Z1656,Z1656⟩,⟨(R u57 Z2512 57),Z6502,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3613,Z7293,Z3613,Z3613⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5198 u90 90) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1832,(R (R Z5754 u106 106) u107 107),Z1832,Z1832⟩,⟨Z2694,Z6682,Z2694,Z2694⟩,⟨Z3786,(R Z7512 u28 28),Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z270,Z4228,Z7707,Z270⟩,⟨Z1127,(R Z5357 u90 90),Z1127,Z1127⟩,⟨(R u56 Z2038 56),Z6142,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3104,Z7002,Z3104,Z3104⟩⟩,⟨⟨(R Z462 u12 12),Z4496,Z7798,(R Z462 u12 12)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5547 u106 106) u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2323,(R Z6337 u47 47),Z2323,Z2323⟩,⟨Z3417,Z7153,Z3417,Z3417⟩⟩,⟨⟨Z700,(R Z4946 u90 90),Z700,Z700⟩,⟨Z1712,(R Z5664 u106 106),Z1712,Z1712⟩,⟨(R Z2586 u54 54),(R Z6550 u28 28),(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3651,(R Z7360 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u20 Z875 20),Z5239,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1861,(R Z5777 u106 106),Z1861,Z1861⟩,⟨(R u126 Z2815 126),Z6887,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3833,Z7567,Z3833,Z3833⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3854,Z7582,(R u1 Z4 1)⟩,⟨Z909,Z5245,Z909,Z909⟩,⟨Z1871,(R Z5791 u107 107),Z1871,Z1871⟩,⟨(R u56 Z2826 56),Z6892,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨Z291,(R Z4240 u117 117),Z7717,Z291⟩,⟨(R u7 Z1137 7),(R (R Z5364 u90 90) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2052,Z6162,Z2052,Z2052⟩,⟨Z3117,Z7012,Z3117,Z3117⟩⟩,⟨⟨Z493,Z4523,Z7810,Z493⟩,⟨Z1496,(R Z5557 u107 107),Z1496,Z1496⟩,⟨Z2342,Z6352,Z2342,Z2342⟩,⟨Z3427,Z7165,Z3427,Z3427⟩⟩,⟨⟨Z705,Z4971,Z705,Z705⟩,⟨Z1726,(R Z5670 u106 106),Z1726,Z1726⟩,⟨Z2605,(R Z6562 u28 28),Z2605,Z2605⟩,⟨Z3670,Z7406,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3880,Z7604,(R u65 Z29 65)⟩,⟨(R u20 Z977 20),(R Z5270 u106 106),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1925,Z5826,Z1925,Z1925⟩,⟨(R u56 Z2888 56),(R Z6922 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4299 u90 90) u117 117),(R Z7741 u28 28),(R u71 Z324 71)⟩,⟨(R u71 Z1174 71),(R (R Z5384 u90 90) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2089 57),Z6206,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3203 126),Z7056,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u76 Z591 76),(R Z4583 u106 106),(R Z7843 u47 47),(R u76 Z591 76)⟩,⟨(R u63 (R u27 Z1572 27) 63),(R Z5594 u117 117),(R u63 (R u27 Z1572 27) 63),(R u63 (R u27 Z1572 27) 63)⟩,⟨(R Z2451 u127 127),(R Z6409 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3509,(R Z7238 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R u71 Z751 71),Z5000,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1763 u106 106),Z5700,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2646,Z6600,Z2646,Z2646⟩,⟨Z3716,(R Z7448 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4080,(R Z7650 u28 28),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1072 u117 117),(R Z5294 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1966,Z5918,Z1966,Z1966⟩,⟨(R u121 Z2952 121),Z6941,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4400,(R (R Z7760 u28 28) u47 47),(R u71 Z363 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5408 u90 90) u117 117),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2242,Z6252,Z2242,Z2242⟩,⟨Z3317,(R Z7097 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z641,Z4644,Z641,Z641⟩,⟨Z1638,(R Z5618 u107 107),Z1638,Z1638⟩,⟨Z2490,Z6468,Z2490,Z2490⟩,⟨Z3570,Z7267,Z3570,Z3570⟩⟩,⟨⟨(R u76 Z795 76),Z5036,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R (R Z1816 u67 67) u107 107),(R Z5728 u117 117),(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨(R u56 Z2671 56),Z6652,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3760,Z7479,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4199,(R Z7692 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1108,(R Z5344 u90 90),Z1108,Z1108⟩,⟨(R u71 Z2010 71),Z6100,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6982 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4455 u117 117),Z7781,(R u65 Z422 65)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),Z5525,(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩,⟨(R u76 Z2286 76),Z6304,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3378,(R Z7135 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z680,(R Z4921 u90 90),Z680,Z680⟩,⟨(R u1 Z1666 1),(R Z5643 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2535 121),(R Z6524 u47 47),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3619,Z7299,Z3619,Z3619⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5204 u90 90) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1848 68),(R Z5761 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6698,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3805,(R Z7524 u28 28),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3861,(R Z7589 u28 28),(R u1 Z9 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z5250,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1893,(R Z5797 u107 107),Z1893,Z1893⟩,⟨(R u63 (R u56 Z2833 56) 63),Z6896,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨Z295,(R Z4260 u90 90),Z7726,Z295⟩,⟨(R u7 Z1145 7),(R Z5368 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2067,Z6174,Z2067,Z2067⟩,⟨Z3121,Z7018,Z3121,Z3121⟩⟩,⟨⟨(R u76 (R u68 Z574 68) 76),Z4536,Z7822,(R u76 (R u68 Z574 68) 76)⟩,⟨(R u126 Z1530 126),Z5567,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2347,(R Z6364 u28 28),Z2347,Z2347⟩,⟨Z3445,Z7174,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z716 7),Z4979,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1735,(R Z5675 u107 107),Z1735,Z1735⟩,⟨Z2611,Z6572,Z2611,Z2611⟩,⟨Z3677,Z7416,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3884,Z7623,(R u65 Z33 65)⟩,⟨(R (R u20 (R Z995 u4 4) 20) u28 28),(R Z5277 u107 107),(R (R u20 (R Z995 u4 4) 20) u28 28),(R (R u20 (R Z995 u4 4) 20) u28 28)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5839 u117 117),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u56 (R Z2901 u54 54) 56),Z6926,(R u56 (R Z2901 u54 54) 56),(R u56 (R Z2901 u54 54) 56)⟩⟩,⟨⟨(R u71 Z331 71),Z4371,(R Z7746 u28 28),(R u71 Z331 71)⟩,⟨(R u20 Z1187 20),(R Z5390 u90 90),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6216,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u126 Z3207 126),Z7063,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z609,(R Z4595 u107 107),(R Z7847 u47 47),Z609⟩,⟨(R (R Z1601 u91 91) u127 127),Z5601,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2472,Z6420,Z2472,Z2472⟩,⟨Z3521,Z7247,Z3521,Z3521⟩⟩,⟨⟨Z773,(R Z5015 u106 106),Z773,Z773⟩,⟨Z1767,(R Z5711 u106 106),Z1767,Z1767⟩,⟨Z2656,(R Z6618 u47 47),Z2656,Z2656⟩,⟨Z3725,Z7454,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4088 u107 107),Z7659,(R u65 Z69 65)⟩,⟨Z1076,Z5305,Z1076,Z1076⟩,⟨Z1973,Z6036,Z1973,Z1973⟩,⟨(R u121 Z2956 121),Z6957,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R Z4408 u117 117),(R Z7764 u28 28),(R u71 (R u68 Z367 68) 71)⟩,⟨(R u57 Z1242 57),Z5510,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2247,Z6268,Z2247,Z2247⟩,⟨Z3321,Z7105,Z3321,Z3321⟩⟩,⟨⟨Z649,(R Z4660 u117 117),Z649,Z649⟩,⟨Z1643,(R Z5623 u107 107),Z1643,Z1643⟩,⟨Z2502,(R Z6484 u47 47),Z2502,Z2502⟩,⟨Z3579,Z7276,Z3579,Z3579⟩⟩,⟨⟨Z799,(R Z5043 u117 117),Z799,Z799⟩,⟨Z1820,(R Z5734 u117 117),Z1820,Z1820⟩,⟨(R u56 Z2678 56),(R Z6662 u47 47),(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3775,(R Z7491 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4205,(R Z7696 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1118,(R (R Z5348 u90 90) u117 117),Z1118,Z1118⟩,⟨(R u71 Z2018 71),Z6114,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3046 121),Z6991,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4469,Z7789,(R u65 Z430 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z5535,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2295,Z6316,Z2295,Z2295⟩,⟨Z3385,Z7141,Z3385,Z3385⟩⟩,⟨⟨Z686,Z4931,Z686,Z686⟩,⟨(R u65 Z1692 65),(R Z5654 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2548 121),(R Z6533 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3635,Z7307,Z3635,Z3635⟩⟩,⟨⟨(R u65 Z851 65),(R Z5225 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1853 68),(R Z5766 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2731,(R Z6708 u47 47),Z2731,Z2731⟩,⟨Z3823,(R (R Z7528 u28 28) u47 47),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3868,(R Z7593 u28 28),(R u1 Z16 1)⟩,⟨(R u27 (R u20 Z926 20) 27),(R Z5258 u106 106),(R u27 (R u20 Z926 20) 27),(R u27 (R u20 Z926 20) 27)⟩,⟨Z1902,(R (R Z5803 u107 107) u117 117),Z1902,Z1902⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6900,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4268 u90 90),(R Z7731 u47 47),(R u7 Z304 7)⟩,⟨(R u71 Z1158 71),(R (R Z5374 u90 90) u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2077 u120 120),Z6184,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z7027,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u76 (R u68 Z583 68) 76),(R (R Z4553 u106 106) u107 107),(R Z7827 u47 47),(R u76 (R u68 Z583 68) 76)⟩,⟨(R u126 Z1542 126),Z5575,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2388 126),Z6384,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3455,Z7200,Z3455,Z3455⟩⟩,⟨⟨(R u71 Z736 71),Z4985,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1744,(R Z5683 u117 117),Z1744,Z1744⟩,⟨Z2620,Z6584,Z2620,Z2620⟩,⟨Z3692,Z7437,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4055,Z7629,(R u1 Z41 1)⟩,⟨Z1044,(R (R Z5281 u107 107) u117 117),Z1044,Z1044⟩,⟨Z1951,(R Z5848 u117 117),Z1951,Z1951⟩,⟨(R u57 Z2936 57),Z6930,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4379,(R (R Z7751 u28 28) u47 47),(R u7 Z336 7)⟩,⟨(R u56 Z1197 56),(R Z5395 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z2159 u46 46),(R Z6224 u47 47),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R u63 (R (R (R Z3232 u47 47) u59 59) u61 61) 63) u64 64),(R Z7072 u28 28),(R (R u63 (R (R (R Z3232 u47 47) u59 59) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3232 u47 47) u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨Z623,(R Z4616 u107 107),Z7851,Z623⟩,⟨(R (R Z1605 u91 91) u127 127),Z5606,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6434,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3528,(R Z7253 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R Z781 u12 12),(R Z5022 u107 107),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1788,(R Z5717 u107 107),Z1788,Z1788⟩,⟨Z2662,Z6634,Z2662,Z2662⟩,⟨Z3735,Z7461,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4099,Z7681,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1088,(R Z5333 u90 90),Z1088,Z1088⟩,⟨Z1977,Z6048,Z1977,Z1977⟩,⟨(R u121 Z2960 121),Z6967,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z387,Z4427,(R Z7768 u28 28),Z387⟩,⟨(R u121 Z1279 121),Z5514,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2254,(R Z6284 u47 47),Z2254,Z2254⟩,⟨Z3333,(R Z7118 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z653,(R Z4680 u117 117),Z653,Z653⟩,⟨Z1653,(R Z5628 u117 117),Z1653,Z1653⟩,⟨Z2506,(R Z6494 u28 28),Z2506,Z2506⟩,⟨Z3594,Z7286,Z3594,Z3594⟩⟩,⟨⟨Z808,(R Z5052 u117 117),Z808,Z808⟩,⟨Z1826,Z5745,Z1826,Z1826⟩,⟨(R u56 (R u20 Z2684 20) 56),(R Z6677 u47 47),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,⟨Z3782,(R Z7502 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z267,(R Z4220 u107 107),(R Z7702 u47 47),Z267⟩,⟨Z1124,(R (R Z5354 u90 90) u107 107),Z1124,Z1124⟩,⟨(R u71 Z2023 71),(R Z6130 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z3093 u28 28) u59 59) u64 64),(R Z6996 u28 28),(R (R (R Z3093 u28 28) u59 59) u64 64),(R (R (R Z3093 u28 28) u59 59) u64 64)⟩⟩,⟨⟨Z459,Z4483,Z7793,Z459⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5544 u106 106),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z6328,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3412,Z7147,Z3412,Z3412⟩⟩,⟨⟨Z693,(R Z4939 u90 90),Z693,Z693⟩,⟨(R u65 Z1701 65),(R Z5659 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2581 u54 54),(R Z6542 u28 28),(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3644,Z7349,Z3644,Z3644⟩⟩,⟨⟨Z864,Z5236,Z864,Z864⟩,⟨Z1858,(R Z5772 u106 106),Z1858,Z1858⟩,⟨(R (R Z2741 u54 54) u61 61),Z6884,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3829,Z7557,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3876,Z7598,(R u65 Z21 65)⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),Z5263,(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨(R Z1921 u117 117),(R (R Z5812 u107 107) u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6913,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4279 u90 90) u107 107),(R Z7737 u28 28),(R u71 Z318 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5378 u90 90) u106 106) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2081 u120 120),(R Z6196 u28 28),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3199 126),Z7048,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u76 (R u68 Z587 68) 76),(R Z4564 u106 106),(R Z7831 u47 47),(R u76 (R u68 Z587 68) 76)⟩,⟨(R u63 Z1557 63),Z5587,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2431,Z6394,Z2431,Z2431⟩,⟨Z3470,Z7220,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z745 71),(R Z4992 u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1757,Z5691,Z1757,Z1757⟩,⟨(R Z2635 u59 59),Z6593,(R Z2635 u59 59),(R Z2635 u59 59)⟩,⟨Z3710,(R Z7444 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4071,(R Z7633 u28 28),(R u1 Z45 1)⟩,⟨Z1051,(R Z5288 u117 117),Z1051,Z1051⟩,⟨Z1957,(R Z5864 u117 117),Z1957,Z1957⟩,⟨(R (R (R u57 Z2948 57) u59 59) u61 61),(R Z6936 u28 28),(R (R (R u57 Z2948 57) u59 59) u61 61),(R (R (R u57 Z2948 57) u59 59) u61 61)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4388 u107 107),(R (R Z7756 u28 28) u47 47),(R u7 Z343 7)⟩,⟨(R Z1229 u84 84),(R Z5401 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2198,Z6236,Z2198,Z2198⟩,⟨(R u126 Z3302 126),Z7078,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z631,Z4632,Z631,Z631⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5612 u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2485,Z6448,Z2485,Z2485⟩,⟨Z3564,Z7261,Z3564,Z3564⟩⟩,⟨⟨(R u76 Z785 76),(R Z5027 u107 107),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1797,(R Z5723 u107 107),Z1797,Z1797⟩,⟨Z2666,(R Z6642 u47 47),Z2666,Z2666⟩,⟨Z3741,Z7466,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z185 68) 76),(R Z4108 u117 117),(R Z7688 u28 28),(R u76 (R u68 Z185 68) 76)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5340 u90 90),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),Z6080,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2964 121),Z6976,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4443,Z7777,(R u1 Z402 1)⟩,⟨(R Z1312 u28 28),Z5519,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2266 u12 12),Z6294,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3372,(R Z7128 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4696 u117 117),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1657,(R Z5634 u117 117),Z1657,Z1657⟩,⟨(R u57 Z2518 57),Z6508,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3615,Z7294,Z3615,Z3615⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5199 u90 90) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1835,(R (R Z5755 u106 106) u107 107),Z1835,Z1835⟩,⟨Z2695,Z6685,Z2695,Z2695⟩,⟨Z3787,Z7517,Z3787,Z3787⟩⟩⟩,⟨⟨⟨Z287,Z4231,Z7708,Z287⟩,⟨Z1128,(R Z5358 u90 90),Z1128,Z1128⟩,⟨Z2041,Z6149,Z2041,Z2041⟩,⟨Z3105,Z7003,Z3105,Z3105⟩⟩,⟨⟨(R Z464 u12 12),(R Z4499 u117 117),Z7799,(R Z464 u12 12)⟩,⟨Z1485,(R Z5549 u106 106),Z1485,Z1485⟩,⟨Z2332,(R Z6338 u47 47),Z2332,Z2332⟩,⟨Z3420,Z7154,Z3420,Z3420⟩⟩,⟨⟨Z701,(R Z4947 u90 90),Z701,Z701⟩,⟨Z1713,(R Z5665 u106 106),Z1713,Z1713⟩,⟨Z2589,(R Z6552 u28 28),Z2589,Z2589⟩,⟨Z3661,Z7379,Z3661,Z3661⟩⟩,⟨⟨(R u20 Z877 20),Z5240,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u68 Z1862 68),(R (R Z5779 u106 106) u117 117),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u126 Z2816 126),Z6888,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3835,(R Z7568 u28 28),Z3835,Z3835⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3858,Z7584,(R u1 Z5 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z5247,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1879,(R (R Z5792 u107 107) u117 117),Z1879,Z1879⟩,⟨(R u63 (R u56 Z2827 56) 63),Z6893,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩⟩,⟨⟨Z292,Z4247,Z7722,Z292⟩,⟨(R u7 Z1139 7),(R Z5365 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2057,Z6164,Z2057,Z2057⟩,⟨Z3118,Z7014,Z3118,Z3118⟩⟩,⟨⟨(R u27 Z509 27),Z4527,(R Z7812 u47 47),(R u27 Z509 27)⟩,⟨Z1497,(R Z5562 u117 117),Z1497,Z1497⟩,⟨Z2344,Z6356,Z2344,Z2344⟩,⟨Z3430,Z7166,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z707 7),Z4972,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1729,(R Z5672 u107 107),Z1729,Z1729⟩,⟨Z2607,(R Z6565 u28 28),Z2607,Z2607⟩,⟨Z3671,Z7407,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3881,Z7613,(R u65 Z30 65)⟩,⟨(R u20 Z983 20),(R Z5272 u106 106),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1928,(R Z5828 u117 117),Z1928,Z1928⟩,⟨(R u56 Z2897 56),Z6923,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4305 u90 90),(R Z7742 u28 28),(R u71 Z325 71)⟩,⟨(R u71 Z1175 71),(R (R Z5385 u90 90) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2095 57),Z6208,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3204 126),(R Z7058 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 (R u68 Z592 68) 76),(R Z4584 u106 106),Z7844,(R u76 (R u68 Z592 68) 76)⟩,⟨Z1581,(R Z5598 u106 106),Z1581,Z1581⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6410 u28 28),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3510,Z7243,Z3510,Z3510⟩⟩,⟨⟨Z754,Z5007,Z754,Z754⟩,⟨(R Z1764 u106 106),(R Z5703 u117 117),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2647,Z6602,Z2647,Z2647⟩,⟨Z3718,(R Z7449 u28 28),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4083 u106 106),(R Z7651 u28 28),(R u65 Z66 65)⟩,⟨(R Z1073 u117 117),Z5296,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1968,(R Z5942 u47 47),Z1968,Z1968⟩,⟨(R u121 Z2953 121),Z6942,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4404,(R Z7761 u28 28),(R u71 Z364 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5410 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2243,(R Z6256 u28 28),Z2243,Z2243⟩,⟨Z3318,Z7100,Z3318,Z3318⟩⟩,⟨⟨Z644,Z4651,Z644,Z644⟩,⟨Z1639,(R Z5619 u107 107),Z1639,Z1639⟩,⟨Z2495,Z6472,Z2495,Z2495⟩,⟨Z3572,Z7270,Z3572,Z3572⟩⟩,⟨⟨(R u76 Z796 76),Z5037,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R Z1817 u67 67) u107 107),Z5730,(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨(R u56 Z2672 56),Z6653,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3762,Z7482,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4200,(R Z7693 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1110,(R Z5345 u90 90),Z1110,Z1110⟩,⟨(R u71 Z2012 71),Z6104,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6985,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4456 u117 117),Z7783,(R u65 Z424 65)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),Z5526,(R (R (R u27 Z1364 27) u28 28) u59 59),(R (R (R u27 Z1364 27) u28 28) u59 59)⟩,⟨(R u76 Z2287 76),Z6308,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3380,(R Z7136 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z681,Z4924,Z681,Z681⟩,⟨(R u1 Z1668 1),Z5645,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2541 121),Z6526,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3620,Z7300,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z845 65),(R Z5206 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1850,(R Z5762 u106 106),Z1850,Z1850⟩,⟨(R Z2716 u84 84),(R Z6702 u47 47),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3806,(R Z7525 u28 28),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3862,(R Z7590 u28 28),(R u1 Z12 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z5251,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1894,(R (R Z5798 u107 107) u117 117),Z1894,Z1894⟩,⟨(R u63 (R u56 Z2834 56) 63),Z6897,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨Z296,(R Z4263 u90 90),(R Z7727 u47 47),Z296⟩,⟨(R u7 Z1146 7),(R (R Z5369 u90 90) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2069,Z6176,Z2069,Z2069⟩,⟨Z3123,Z7020,Z3123,Z3123⟩⟩,⟨⟨(R u76 (R u68 Z577 68) 76),(R Z4539 u117 117),Z7823,(R u76 (R u68 Z577 68) 76)⟩,⟨(R u126 Z1535 126),(R Z5568 u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2377 126),Z6368,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3446,(R Z7185 u47 47),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z719 7),(R Z4982 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1736,(R (R Z5676 u107 107) u117 117),Z1736,Z1736⟩,⟨Z2612,Z6576,Z2612,Z2612⟩,⟨Z3689,Z7418,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3885,Z7625,(R (R u65 Z34 65) u67 67)⟩,⟨(R (R u20 (R Z996 u4 4) 20) u28 28),(R Z5278 u107 107),(R (R u20 (R Z996 u4 4) 20) u28 28),(R (R u20 (R Z996 u4 4) 20) u28 28)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5841,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),Z6927,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),Z4372,(R Z7747 u28 28),(R u71 Z332 71)⟩,⟨(R u56 Z1191 56),(R Z5391 u90 90),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2145,Z6218,Z2145,Z2145⟩,⟨(R u126 Z3208 126),Z7064,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z615,(R (R Z4607 u107 107) u117 117),Z7848,Z615⟩,⟨(R (R Z1602 u91 91) u127 127),Z5602,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6424,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3524,(R Z7248 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z774,(R Z5016 u106 106),Z774,Z774⟩,⟨Z1770,(R Z5712 u106 106),Z1770,Z1770⟩,⟨Z2658,Z6622,Z2658,Z2658⟩,⟨Z3729,Z7457,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4091,Z7671,(R u65 Z70 65)⟩,⟨Z1077,(R Z5308 u117 117),Z1077,Z1077⟩,⟨Z1974,Z6040,Z1974,Z1974⟩,⟨(R u121 Z2957 121),(R Z6961 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4415,(R Z7765 u28 28),(R u71 Z368 71)⟩,⟨(R u57 Z1244 57),(R Z5511 u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2248,Z6272,Z2248,Z2248⟩,⟨Z3323,Z7113,Z3323,Z3323⟩⟩,⟨⟨Z650,Z4667,Z650,Z650⟩,⟨Z1649,Z5625,Z1649,Z1649⟩,⟨Z2503,Z6486,Z2503,Z2503⟩,⟨Z3589,Z7281,Z3589,Z3589⟩⟩,⟨⟨Z800,Z5045,Z800,Z800⟩,⟨Z1821,Z5738,Z1821,Z1821⟩,⟨(R u56 (R u20 Z2679 20) 56),(R Z6664 u47 47),(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,⟨Z3776,Z7497,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4208,Z7697,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1119,(R Z5350 u90 90),Z1119,Z1119⟩,⟨(R u71 Z2019 71),Z6118,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),(R Z6992 u28 28),(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨Z436,(R Z4473 u106 106),Z7790,Z436⟩,⟨Z1447,Z5537,Z1447,Z1447⟩,⟨Z2313,Z6318,Z2313,Z2313⟩,⟨Z3386,Z7143,Z3386,Z3386⟩⟩,⟨⟨Z687,Z4932,Z687,Z687⟩,⟨(R u65 Z1694 65),Z5655,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2556 u117 117),(R Z6534 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3637,(R Z7322 u28 28),Z3637,Z3637⟩⟩,⟨⟨(R u65 Z854 65),Z5227,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1854 68),(R Z5768 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2735,Z6709,Z2735,Z2735⟩,⟨Z3826,(R Z7529 u28 28),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3873,(R (R Z7594 u28 28) u47 47),(R u1 Z17 1)⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),Z5260,(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨Z1908,(R Z5805 u107 107),Z1908,Z1908⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6901,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4271 u90 90),(R Z7733 u28 28),(R u7 Z306 7)⟩,⟨(R u71 Z1161 71),(R (R Z5375 u90 90) u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2078,Z6188,Z2078,Z2078⟩,⟨(R u126 Z3195 126),Z7036,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z4555 u106 106) u107 107),Z7828,(R u76 Z584 76)⟩,⟨(R u126 Z1546 126),(R Z5577 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2390 126),Z6386,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3456,(R Z7205 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z739 71),Z4986,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1750,Z5687,Z1750,Z1750⟩,⟨Z2623,Z6586,Z2623,Z2623⟩,⟨Z3696,Z7439,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4056,(R Z7630 u47 47),(R u1 Z42 1)⟩,⟨Z1046,(R Z5283 u107 107),Z1046,Z1046⟩,⟨Z1953,(R Z5853 u117 117),Z1953,Z1953⟩,⟨(R u57 Z2945 57),Z6931,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4380,(R Z7752 u28 28),(R u7 Z337 7)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z5397 u90 90),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R Z2161 u46 46),Z6226,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z7073,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨Z625,Z4623,(R Z7852 u47 47),Z625⟩,⟨Z1606,(R (R Z5608 u106 106) u107 107),Z1606,Z1606⟩,⟨Z2481,Z6436,Z2481,Z2481⟩,⟨Z3531,(R (R Z7254 u28 28) u47 47),Z3531,Z3531⟩⟩,⟨⟨Z782,(R Z5023 u107 107),Z782,Z782⟩,⟨Z1789,(R Z5718 u107 107),Z1789,Z1789⟩,⟨Z2663,Z6636,Z2663,Z2663⟩,⟨Z3737,Z7463,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4100,Z7683,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1097 u30 30),(R Z5335 u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1981 7),Z6052,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2961 121),Z6969,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4431 u106 106),Z7769,(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),Z5515,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2256,Z6286,Z2256,Z2256⟩,⟨Z3335,Z7123,Z3335,Z3335⟩⟩,⟨⟨Z654,Z4687,Z654,Z654⟩,⟨Z1654,Z5630,Z1654,Z1654⟩,⟨Z2507,(R Z6496 u28 28),Z2507,Z2507⟩,⟨Z3595,Z7289,Z3595,Z3595⟩⟩,⟨⟨Z811,(R Z5195 u90 90),Z811,Z811⟩,⟨Z1829,(R Z5748 u117 117),Z1829,Z1829⟩,⟨(R u56 (R u20 Z2685 20) 56),(R Z6678 u47 47),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,⟨Z3783,Z7506,Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z268,Z4224,Z7703,Z268⟩,⟨Z1125,(R Z5355 u90 90),Z1125,Z1125⟩,⟨Z2024,(R Z6132 u28 28),Z2024,Z2024⟩,⟨(R (R (R Z3094 u28 28) u59 59) u64 64),(R Z6999 u28 28),(R (R (R Z3094 u28 28) u59 59) u64 64),(R (R (R Z3094 u28 28) u59 59) u64 64)⟩⟩,⟨⟨Z460,Z4487,(R Z7795 u47 47),Z460⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5545 u106 106),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6330,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3413,Z7148,Z3413,Z3413⟩⟩,⟨⟨Z695,(R (R Z4942 u90 90) u106 106),Z695,Z695⟩,⟨(R u65 Z1703 65),Z5661,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2582 u54 54),(R Z6548 u28 28),(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3645,(R Z7357 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u20 Z868 20),(R Z5237 u106 106),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R u68 Z1859 68),(R Z5774 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6885,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3830,(R Z7561 u47 47),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3877,Z7601,(R u65 Z22 65)⟩,⟨(R (R Z969 u67 67) u91 91),Z5266,(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨(R Z1922 u117 117),(R Z5819 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6918,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4283 u90 90),(R (R Z7738 u28 28) u47 47),(R u71 Z320 71)⟩,⟨(R u71 Z1169 71),(R (R Z5380 u90 90) u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2082 u120 120),Z6200,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3200 126),Z7049,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4571 u106 106),Z7832,(R u76 Z588 76)⟩,⟨(R u27 Z1558 27),(R Z5589 u107 107),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6400,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3471,Z7222,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z746 71),(R Z4993 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1759 u106 106),Z5693,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2638 u59 59),Z6594,(R Z2638 u59 59),(R Z2638 u59 59)⟩,⟨Z3712,(R Z7445 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4075,Z7641,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1054,Z5290,Z1054,Z1054⟩,⟨Z1959,Z5878,Z1959,Z1959⟩,⟨(R u121 Z2949 121),Z6937,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4391,(R Z7757 u28 28),(R u7 Z344 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5403 u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2204,Z6240,Z2204,Z2204⟩,⟨(R u126 Z3303 126),(R Z7079 u47 47),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z632,(R Z4635 u117 117),Z632,Z632⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5613 u106 106) u117 117),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2487,Z6452,Z2487,Z2487⟩,⟨Z3566,(R Z7262 u47 47),Z3566,Z3566⟩⟩,⟨⟨Z787,Z5029,Z787,Z787⟩,⟨(R (R Z1813 u67 67) u107 107),Z5725,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨(R u56 Z2667 56),(R Z6644 u47 47),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3756,Z7469,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),Z4115,(R Z7689 u28 28),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5341 u90 90),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),Z6081,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2965,Z6977,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z415 65),Z4447,Z7778,(R u65 Z415 65)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5521,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2267 u12 12),Z6296,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3373,(R Z7130 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4704,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1658,Z5636,Z1658,Z1658⟩,⟨(R u57 Z2521 57),Z6512,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3616,Z7295,Z3616,Z3616⟩⟩,⟨⟨(R u1 Z828 1),(R Z5200 u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1845,(R (R Z5756 u106 106) u107 107),Z1845,Z1845⟩,⟨Z2700,Z6688,Z2700,Z2700⟩,⟨Z3789,Z7520,Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z288,Z4232,Z7713,Z288⟩,⟨Z1129,(R (R Z5359 u90 90) u117 117),Z1129,Z1129⟩,⟨(R u56 Z2042 56),Z6152,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3106,Z7004,Z3106,Z3106⟩⟩,⟨⟨(R u76 Z467 76),(R Z4516 u106 106),Z7801,(R u76 Z467 76)⟩,⟨Z1487,(R Z5552 u107 107),Z1487,Z1487⟩,⟨Z2334,(R Z6340 u47 47),Z2334,Z2334⟩,⟨Z3422,Z7158,Z3422,Z3422⟩⟩,⟨⟨Z702,(R Z4950 u90 90),Z702,Z702⟩,⟨Z1720,(R Z5666 u106 106),Z1720,Z1720⟩,⟨Z2596,(R Z6554 u28 28),Z2596,Z2596⟩,⟨Z3663,Z7388,Z3663,Z3663⟩⟩,⟨⟨(R u20 Z879 20),Z5241,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u68 Z1863 68),(R Z5781 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u126 Z2818 126),Z6889,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3837,Z7572,Z3837,Z3837⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3859,Z7587,(R u1 Z6 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5248 u106 106),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1885,(R Z5794 u107 107),Z1885,Z1885⟩,⟨(R u56 Z2829 56),Z6894,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨Z293,Z4248,Z7723,Z293⟩,⟨(R u7 Z1141 7),(R Z5366 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2058,Z6168,Z2058,Z2058⟩,⟨Z3119,Z7016,Z3119,Z3119⟩⟩,⟨⟨(R Z515 u12 12),Z4528,Z7813,(R Z515 u12 12)⟩,⟨Z1498,Z5564,Z1498,Z1498⟩,⟨Z2345,Z6358,Z2345,Z2345⟩,⟨Z3441,(R Z7171 u47 47),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z710 7),(R Z4975 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1732,(R Z5673 u107 107),Z1732,Z1732⟩,⟨Z2608,(R Z6566 u28 28),Z2608,Z2608⟩,⟨Z3674,Z7409,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3882,Z7614,(R u65 Z31 65)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R Z5273 u106 106) u117 117),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1931,Z5830,Z1931,Z1931⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),Z6924,(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4307 u90 90),(R Z7743 u28 28),(R u71 Z326 71)⟩,⟨Z1177,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1177,Z1177⟩,⟨(R u121 Z2126 121),Z6212,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3205 126),Z7059,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4591 u107 107),Z7845,(R u76 Z595 76)⟩,⟨Z1582,(R Z5599 u107 107),Z1582,Z1582⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6412 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3512,Z7244,Z3512,Z3512⟩⟩,⟨⟨Z758,(R Z5008 u117 117),Z758,Z758⟩,⟨Z1765,(R Z5709 u106 106),Z1765,Z1765⟩,⟨Z2649,Z6610,Z2649,Z2649⟩,⟨Z3719,(R (R Z7450 u28 28) u47 47),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4084 u106 106),Z7654,(R u65 Z67 65)⟩,⟨(R Z1074 u117 117),(R Z5299 u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1971,Z5950,Z1971,Z1971⟩,⟨(R u121 Z2954 121),(R Z6949 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R Z4405 u117 117),(R Z7762 u28 28),(R u71 (R u68 Z365 68) 71)⟩,⟨Z1235,(R (R Z5413 u90 90) u117 117),Z1235,Z1235⟩,⟨Z2244,Z6260,Z2244,Z2244⟩,⟨Z3319,Z7102,Z3319,Z3319⟩⟩,⟨⟨Z646,Z4656,Z646,Z646⟩,⟨Z1640,(R Z5620 u107 107),Z1640,Z1640⟩,⟨Z2500,Z6476,Z2500,Z2500⟩,⟨Z3574,Z7273,Z3574,Z3574⟩⟩,⟨⟨(R u76 Z797 76),(R Z5038 u117 117),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1818,Z5732,Z1818,Z1818⟩,⟨(R u56 (R u20 Z2673 20) 56),Z6656,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,⟨Z3763,Z7484,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4203,(R (R Z7694 u28 28) u47 47),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1114,(R Z5346 u90 90),Z1114,Z1114⟩,⟨(R u71 Z2013 71),Z6108,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6988,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4463,Z7787,(R u65 Z427 65)⟩,⟨(R (R u27 Z1367 27) u59 59),Z5527,(R (R u27 Z1367 27) u59 59),(R (R u27 Z1367 27) u59 59)⟩,⟨(R u76 Z2288 76),(R Z6310 u28 28),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3382,Z7138,Z3382,Z3382⟩⟩,⟨⟨Z682,(R Z4927 u106 106),Z682,Z682⟩,⟨(R u1 Z1672 1),(R Z5648 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2542 121),Z6529,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3632,Z7302,Z3632,Z3632⟩⟩,⟨⟨(R u65 Z847 65),Z5222,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u68 Z1851 68),(R Z5763 u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6704 u47 47),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3808,(R Z7526 u28 28),Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3864,(R Z7591 u28 28),(R u1 Z14 1)⟩,⟨Z917,Z5253,Z917,Z917⟩,⟨Z1897,(R Z5800 u107 107),Z1897,Z1897⟩,⟨(R u63 Z2836 63),(R Z6898 u47 47),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z297,(R Z4264 u90 90),Z7728,Z297⟩,⟨(R u7 Z1148 7),(R Z5371 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2071,Z6178,Z2071,Z2071⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7024 u47 47),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u76 (R u68 Z580 68) 76),Z4547,Z7825,(R u76 (R u68 Z580 68) 76)⟩,⟨(R u126 Z1536 126),Z5570,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2382 126),Z6374,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3451,(R Z7192 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u7 Z722 7),Z4983,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1738,(R Z5678 u107 107),Z1738,Z1738⟩,⟨Z2613,Z6580,Z2613,Z2613⟩,⟨Z3690,Z7419,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z35,Z3886,Z7626,Z35⟩,⟨Z1023,(R Z5279 u107 107),Z1023,Z1023⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5843 u117 117),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R u56 (R Z2904 u54 54) 56) u64 64),Z6928,(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R u56 (R Z2904 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4375,(R Z7749 u28 28),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u20 Z1193 20),(R Z5392 u90 90),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2151,Z6220,Z2151,Z2151⟩,⟨(R u126 Z3209 126),Z7068,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z620,(R (R Z4608 u107 107) u117 117),(R Z7849 u47 47),Z620⟩,⟨(R Z1603 u127 127),Z5603,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6428,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3525,(R Z7249 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5017 u106 106) u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1773,(R (R Z5713 u106 106) u117 117),Z1773,Z1773⟩,⟨Z2660,Z6632,Z2660,Z2660⟩,⟨Z3732,(R Z7458 u47 47),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4095,Z7678,(R u65 Z71 65)⟩,⟨Z1079,(R Z5327 u90 90),Z1079,Z1079⟩,⟨Z1975,Z6044,Z1975,Z1975⟩,⟨(R u121 Z2958 121),Z6965,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4416,(R (R Z7766 u28 28) u47 47),(R u71 Z369 71)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z5512 u107 107),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2250,Z6273,Z2250,Z2250⟩,⟨Z3327,(R Z7115 u47 47),Z3327,Z3327⟩⟩,⟨⟨Z651,Z4668,Z651,Z651⟩,⟨Z1650,Z5626,Z1650,Z1650⟩,⟨Z2504,Z6492,Z2504,Z2504⟩,⟨Z3591,Z7283,Z3591,Z3591⟩⟩,⟨⟨(R u76 Z802 76),(R Z5047 u117 117),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1823,Z5741,Z1823,Z1823⟩,⟨(R u20 Z2681 20),Z6672,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3778,Z7499,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4212,Z7698,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1121,(R Z5352 u90 90),Z1121,Z1121⟩,⟨(R u71 Z2021 71),Z6120,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3071,(R Z6993 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z440,(R Z4476 u106 106),(R Z7791 u47 47),Z440⟩,⟨Z1459,(R Z5538 u117 117),Z1459,Z1459⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z6322,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3388,Z7145,Z3388,Z3388⟩⟩,⟨⟨Z689,(R Z4933 u117 117),Z689,Z689⟩,⟨(R u65 Z1698 65),Z5657,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2560,(R Z6536 u28 28),Z2560,Z2560⟩,⟨Z3641,Z7330,Z3641,Z3641⟩⟩,⟨⟨(R u65 Z856 65),Z5228,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1855,(R Z5769 u106 106),Z1855,Z1855⟩,⟨Z2738,Z6710,Z2738,Z2738⟩,⟨Z3827,(R Z7530 u28 28),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3874,(R Z7595 u28 28),(R u1 Z18 1)⟩,⟨(R (R Z966 u67 67) u84 84),Z5261,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1919,(R (R Z5807 u107 107) u117 117),Z1919,Z1919⟩,⟨(R (R Z2874 u117 117) u120 120),Z6910,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4272 u90 90),(R Z7734 u28 28),(R u7 Z315 7)⟩,⟨(R u71 Z1163 71),(R (R Z5376 u90 90) u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2079 u120 120),Z6192,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3197 126),Z7037,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z4556 u106 106) u107 107),Z7829,(R u76 Z585 76)⟩,⟨Z1553,Z5579,Z1553,Z1553⟩,⟨(R u126 Z2394 126),(R Z6390 u47 47),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3458,(R Z7217 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z740 71),(R Z4987 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1751,Z5688,Z1751,Z1751⟩,⟨Z2632,Z6588,Z2632,Z2632⟩,⟨Z3707,Z7440,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4059 u90 90),(R Z7631 u47 47),(R u1 Z43 1)⟩,⟨Z1047,Z5285,Z1047,Z1047⟩,⟨Z1954,Z5855,Z1954,Z1954⟩,⟨(R u57 Z2946 57),Z6932,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4383 u106 106),(R Z7753 u28 28),(R u7 Z338 7)⟩,⟨Z1210,(R Z5398 u90 90),Z1210,Z1210⟩,⟨(R Z2162 u46 46),Z6228,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R u63 (R (R (R Z3234 u47 47) u59 59) u61 61) 63) u64 64),Z7075,(R (R u63 (R (R (R Z3234 u47 47) u59 59) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3234 u47 47) u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨Z628,Z4627,Z628,Z628⟩,⟨Z1614,(R Z5609 u106 106),Z1614,Z1614⟩,⟨Z2482,(R Z6440 u47 47),Z2482,Z2482⟩,⟨Z3534,(R Z7255 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R Z783 u12 12),(R Z5024 u107 107),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1790,(R Z5719 u107 107),Z1790,Z1790⟩,⟨Z2664,Z6638,Z2664,Z2664⟩,⟨Z3738,Z7464,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z178 68) 76),Z4104,Z7684,(R u76 (R u68 Z178 68) 76)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5336 u90 90) u117 117),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1984 7),Z6056,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2962 121),(R Z6972 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4435 u107 107),Z7771,(R u1 Z392 1)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5516,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2259,Z6288,Z2259,Z2259⟩,⟨Z3339,Z7124,Z3339,Z3339⟩⟩,⟨⟨Z657,Z4688,Z657,Z657⟩,⟨Z1655,Z5632,Z1655,Z1655⟩,⟨(R u57 Z2509 57),Z6500,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3596,Z7292,Z3596,Z3596⟩⟩,⟨⟨(R u1 Z814 1),(R Z5196 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1830,(R (R Z5753 u106 106) u107 107),Z1830,Z1830⟩,⟨(R u20 Z2686 20),(R Z6680 u47 47),(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3784,Z7510,Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z269,Z4227,Z7704,Z269⟩,⟨Z1126,(R Z5356 u90 90),Z1126,Z1126⟩,⟨Z2030,Z6136,Z2030,Z2030⟩,⟨Z3102,(R Z7000 u28 28),Z3102,Z3102⟩⟩,⟨⟨(R Z461 u12 12),Z4488,Z7796,(R Z461 u12 12)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5546 u106 106),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2321 u47 47) u61 61),Z6332,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3415,Z7150,Z3415,Z3415⟩⟩,⟨⟨Z699,(R (R Z4943 u90 90) u107 107),Z699,Z699⟩,⟨(R u65 Z1704 65),(R (R Z5663 u106 106) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2585 u54 54),(R Z6549 u28 28),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3647,(R (R Z7359 u28 28) u47 47),Z3647,Z3647⟩⟩,⟨⟨Z873,(R Z5238 u107 107),Z873,Z873⟩,⟨(R u68 Z1860 68),(R (R Z5775 u106 106) u117 117),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6886,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3831,Z7563,Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3878,(R Z7602 u47 47),(R u65 Z23 65)⟩,⟨(R u20 Z971 20),(R (R Z5268 u106 106) u107 107),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1923 u117 117),Z5821,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u56 Z2884 56),Z6919,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4291 u90 90),(R Z7739 u28 28),(R u71 Z321 71)⟩,⟨(R u71 Z1171 71),(R (R Z5382 u90 90) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2083,Z6202,Z2083,Z2083⟩,⟨(R u126 Z3201 126),Z7054,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 (R u68 Z589 68) 76),(R (R Z4575 u106 106) u117 117),Z7836,(R u76 (R u68 Z589 68) 76)⟩,⟨(R u63 (R u27 Z1560 27) 63),Z5592,(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩,⟨(R Z2449 u107 107),Z6404,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3472,Z7232,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z748 71),Z4996,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1760 u106 106),Z5696,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2644,Z6596,Z2644,Z2644⟩,⟨Z3713,(R Z7446 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4076,(R Z7643 u28 28),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1060,Z5292,Z1060,Z1060⟩,⟨Z1960,Z5898,Z1960,Z1960⟩,⟨(R u121 Z2950 121),Z6938,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),Z4396,(R Z7758 u28 28),(R u71 (R u68 Z361 68) 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5404 u90 90) u117 117),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R Z2210 u47 47) u59 59),Z6244,(R (R Z2210 u47 47) u59 59),(R (R Z2210 u47 47) u59 59)⟩,⟨(R u126 Z3306 126),Z7090,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z635,(R Z4636 u117 117),Z635,Z635⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5615 u106 106),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2488,(R Z6456 u28 28),Z2488,Z2488⟩,⟨Z3568,Z7263,Z3568,Z3568⟩⟩,⟨⟨Z788,Z5031,Z788,Z788⟩,⟨(R Z1814 u67 67),Z5726,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2668,Z6646,Z2668,Z2668⟩,⟨Z3758,Z7470,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z194,Z4116,(R Z7690 u28 28),Z194⟩,⟨Z1103,(R (R Z5342 u90 90) u106 106),Z1103,Z1103⟩,⟨(R u7 Z1996 7),(R Z6092 u47 47),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6979 u47 47),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),Z4452,(R Z7779 u47 47),(R u65 Z418 65)⟩,⟨(R u27 Z1355 27),(R Z5522 u106 106),(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨(R Z2268 u12 12),Z6300,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3375,(R Z7132 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4715 u117 117),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1659,Z5638,Z1659,Z1659⟩,⟨(R u57 Z2522 57),Z6516,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3617,(R Z7297 u28 28),Z3617,Z3617⟩⟩,⟨⟨(R u1 Z830 1),(R Z5201 u90 90),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1846,(R (R (R Z5757 u106 106) u107 107) u117 117),Z1846,Z1846⟩,⟨Z2706,(R Z6690 u47 47),Z2706,Z2706⟩,⟨Z3801,(R Z7522 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z289,Z4236,Z7714,Z289⟩,⟨(R u7 Z1132 7),(R Z5361 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u56 Z2044 56),Z6154,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3114,Z7005,Z3114,Z3114⟩⟩,⟨⟨(R u76 Z477 76),(R Z4519 u107 107),Z7808,(R u76 Z477 76)⟩,⟨Z1490,(R Z5554 u107 107),Z1490,Z1490⟩,⟨Z2336,Z6342,Z2336,Z2336⟩,⟨Z3424,Z7163,Z3424,Z3424⟩⟩,⟨⟨Z703,Z4966,Z703,Z703⟩,⟨Z1723,(R Z5667 u106 106),Z1723,Z1723⟩,⟨Z2598,(R (R Z6558 u28 28) u47 47),Z2598,Z2598⟩,⟨Z3665,(R Z7396 u47 47),Z3665,Z3665⟩⟩,⟨⟨Z882,Z5242,Z882,Z882⟩,⟨(R u68 Z1864 68),(R (R Z5784 u106 106) u117 117),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R (R Z2821 u117 117) u120 120),Z6890,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3839,Z7576,Z3839,Z3839⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34806 ok34806)
