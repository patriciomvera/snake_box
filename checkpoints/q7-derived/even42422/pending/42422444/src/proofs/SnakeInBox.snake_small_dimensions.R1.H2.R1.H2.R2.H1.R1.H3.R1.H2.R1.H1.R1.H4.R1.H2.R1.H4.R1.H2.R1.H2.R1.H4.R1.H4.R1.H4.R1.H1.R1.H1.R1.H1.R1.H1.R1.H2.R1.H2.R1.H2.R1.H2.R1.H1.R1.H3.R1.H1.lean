import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s35713 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457387) (lf 90117) (lf 90117)) (node (lf 55528894341157) (lf 8043618171436002656284) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933703852103) (lf 8634058121173113978952) (lf 48933703852103) (lf 48933703852103)) (node (lf 135805324288199) (lf 7305793441184017317910) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 112710479126669) (lf 1053928081825431563) (lf 112710479126669) (lf 112710479126669)) (node (lf 95119232770189) (lf 8265060173910305767468) (lf 95119232770189) (lf 95119232770189)) (node (lf 936861435992506508) (lf 9150612001129799385178) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 24696717360) (lf 7231916400593078714404) (lf 24696717360) (lf 24696717360))) (node (node (lf 14161207443) (lf 1117019159478976523) (lf 14161207443) (lf 14161207443)) (node (lf 1387137825643986964) (lf 1026940568519524404) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232775721031) (lf 7231844329804901122060) (lf 52232775721031) (lf 52232775721031)) (node (lf 3449251) (lf 1044943977012838448) (lf 3449251) (lf 3449251))) (node (node (lf 846764701413228692) (lf 13422477384) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 106115557105825) (lf 9150503897146556252218) (lf 106115557105825) (lf 106115557105825)) (node (lf 15101321423) (lf 7969741118750436147220) (lf 15101321423) (lf 15101321423)) (lf 3473717))) (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (node (lf 10847144912193109418018) (lf 8265060165114212745244) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 128107668971721) (lf 1008918473160179788) (lf 128107668971721) (lf 128107668971721)) (node (lf 1117020816129425608) (lf 7305631313796454940698) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 647199) (lf 1116987274916986924) (lf 647199) (lf 647199)) (node (lf 8707709976289488437388) (lf 8634058105779951190060) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027448519) (lf 1103490771363348516) (lf 14027448519) (lf 14027448519)) (node (lf 1728691) (lf 7969930278730879074340) (lf 1728691) (lf 1728691))) (node (node (lf 1252030385236402194) (lf 100067101294636) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 1107986675685277846) (lf 8043645207327418089526) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 66526963769429) (lf 7453277316283856453644) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162383) (lf 999907981276201030) (lf 3162383) (lf 3162383))) (node (node (lf 10805829783) (lf 15704342612) (lf 10805829783) (lf 10805829783)) (node (lf 13624729795) (lf 9150593969139103825978) (lf 13624729795) (lf 13624729795)) (node (lf 123709622460577) (lf 972878684514615316) (lf 123709622460577) (lf 123709622460577)) (lf 3473729))) (node (node (node (lf 2483134469) (lf 11543085067) (lf 2483134469) (lf 2483134469)) (node (lf 32438747504683) (lf 8486511165991677591580) (lf 32438747504683) (lf 32438747504683)) (node (lf 120410282221763) (lf 126450683002964) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407411765419) (lf 7231871362397781671968) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1695919) (lf 105562176667712) (lf 1695919) (lf 1695919)) (node (lf 16040452263) (lf 900822184887795764) (lf 16040452263) (lf 16040452263)) (node (lf 114912858317001) (lf 5534689831825006821388) (lf 114912858317001) (lf 114912858317001)) (node (lf 16577781943) (lf 972878685722574886) (lf 16577781943) (lf 16577781943))) (node (node (lf 120407194837147) (lf 13422362676) (lf 120407194837147) (lf 120407194837147)) (node (lf 1414162721943142426) (lf 1053942375477051446) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6107586635) (lf 6124994653782087483412) (lf 6107586635) (lf 6107586635)) (node (lf 3326231) (lf 127557845057598) (lf 3326231) (lf 3326231))) (node (node (lf 106113677893777) (lf 136354877866086) (lf 106113677893777) (lf 106113677893777)) (node (lf 112713432342723) (lf 1053947873035190336) (lf 112713432342723) (lf 112713432342723)) (node (lf 15504007363) (lf 7969930269934786052116) (lf 15504007363) (lf 15504007363)) (lf 3260747))) (node (node (node (lf 1138699) (lf 14630838362) (lf 1138699) (lf 1138699)) (node (lf 1417261) (lf 837764094328520748) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 1117021358502264916) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449960527) (lf 1044942876427452448) (lf 7449960527) (lf 7449960527))) (node (node (lf 11879587985) (lf 136347495596043) (lf 11879587985) (lf 11879587985)) (node (lf 105564995960976) (lf 112155823800372) (lf 105564995960976) (lf 105564995960976)) (node (lf 5704933395) (lf 8781316788803793485836) (lf 5704933395) (lf 5704933395)) (node (lf 1941693) (lf 101166478770218) (lf 1941693) (lf 1941693))) (node (node (lf 1946378261) (lf 125356540198966) (lf 1946378261) (lf 1946378261)) (node (lf 35738356244527) (lf 8634103147273783115830) (lf 35738356244527) (lf 35738356244527)) (node (lf 794709) (lf 7305631310497920057364) (lf 794709) (lf 794709)) (lf 3408169)) (node (node (lf 11476967587) (lf 918820090991247388) (lf 11476967587) (lf 11476967587)) (node (lf 12027736546106405347394) (lf 8412634141893413404744) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 9003074085041039229124) (lf 7231871356900223533078) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3162463)))) (node (node (node (node (lf 155659) (lf 3285391) (lf 155659) (lf 155659)) (node (lf 125905692565637) (lf 8043645193033766928412) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436416069) (lf 9150593976835685220424) (lf 5436416069) (lf 5436416069)) (node (lf 131407143526567) (lf 7674737329858134196246) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 112711552835717) (lf 864785695783780396) (lf 112711552835717) (lf 112711552835717)) (node (lf 103915728511141) (lf 1008900880974118956) (lf 103915728511141) (lf 103915728511141)) (node (lf 1695823) (lf 8634103170363527299168) (lf 1695823) (lf 1695823)) (node (lf 811059) (lf 1044931881579446308) (lf 811059) (lf 811059))) (node (node (lf 1220629) (lf 105563585773596) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503578662) (lf 1026943867054456884) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 65427317907527) (lf 7453223273088327909388) (lf 65427317907527) (lf 65427317907527)) (node (lf 3383707) (lf 1071984266475061296) (lf 3383707) (lf 3383707))) (node (node (lf 1302559) (lf 128656283091016) (lf 1302559) (lf 1302559)) (node (lf 106115489988768) (lf 1026922976333430842) (lf 106115489988768) (lf 106115489988768)) (node (lf 1008928926708908190) (lf 828755799856988180) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3359035))) (node (node (node (lf 1335435) (lf 3449251) (lf 1335435) (lf 1335435)) (node (lf 127005875364007) (lf 981870486714220572) (lf 127005875364007) (lf 127005875364007)) (node (lf 1044953874766045382) (lf 8486484170782192386124) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 136355080077512) (lf 828753601236353050) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1187975) (lf 125351036878859) (lf 1187975) (lf 1187975)) (node (lf 7449485359) (lf 8634085127377715462188) (lf 7449485359) (lf 7449485359)) (node (lf 14966972619) (lf 1103489672657010736) (lf 14966972619) (lf 14966972619)) (node (lf 2023543) (lf 828755801064947750) (lf 2023543) (lf 2023543))) (node (node (lf 100615985488019) (lf 112161729380396) (lf 100615985488019) (lf 100615985488019)) (node (lf 136902151184567) (lf 8043681236124437119030) (lf 136902151184567) (lf 136902151184567)) (node (lf 12691792317210438565960) (lf 891813890684928012) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3293455) (lf 972891881070067792) (lf 3293455) (lf 3293455))) (node (node (lf 14966579351) (lf 15301640278) (lf 14966579351) (lf 14966579351)) (node (lf 15235375299) (lf 8043681241621995257920) (lf 15235375299) (lf 15235375299)) (node (lf 123709957996704) (lf 127553281441812) (lf 123709957996704) (lf 123709957996704)) (lf 3195205))) (node (node (node (lf 10000375941) (lf 12214255627) (lf 10000375941) (lf 10000375941)) (node (lf 90068884532267569981440010) (lf 864785690750517292) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129207314800843) (lf 1026940568519524436) (lf 129207314800843) (lf 129207314800843)) (node (lf 1071986469458493610) (lf 7305676353091263610912) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 2214731789) (lf 1008916277022687304) (lf 2214731789) (lf 2214731789)) (node (lf 401455) (lf 1116994970222805044) (lf 401455) (lf 401455)) (node (lf 114912724066449) (lf 6124985642184786214924) (lf 114912724066449) (lf 114912724066449)) (node (lf 206716307161176) (lf 7305793449980110340134) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 102815008776339) (lf 14630469684) (lf 102815008776339) (lf 102815008776339)) (node (lf 103366643826842) (lf 1026920777310191670) (lf 103366643826842) (lf 103366643826842)) (node (lf 122610245066955) (lf 7305586274501646270484) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277083) (lf 1044943978355015748) (lf 3277083) (lf 3277083))) (node (node (lf 864779649745649808) (lf 7379472334386467536924) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 112713432342661) (lf 8265123235300205346880) (lf 112713432342661) (lf 112713432342661)) (node (lf 8634112179769926238370) (lf 7305604289999667413014) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3211601))) (node (node (node (lf 614411) (lf 15301640203) (lf 614411) (lf 614411)) (node (lf 26941055082509) (lf 8043645201829859950636) (lf 26941055082509) (lf 26941055082509)) (node (lf 5167947789) (lf 1053962166686400598) (lf 5167947789) (lf 5167947789)) (node (lf 61030076833839) (lf 1044953871543894048) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1204243) (lf 128649974693899) (lf 1204243) (lf 1204243)) (node (lf 3959857203) (lf 5772050484) (lf 3959857203) (lf 3959857203)) (node (lf 102157552558725185994768402) (lf 7305586270103599759372) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2015470) (lf 7969885246033140170794) (lf 2015470) (lf 2015470))) (node (node (lf 1946329101) (lf 12482953274) (lf 1946329101) (lf 1946329101)) (node (lf 34638576148527) (lf 8043645209526441345082) (lf 34638576148527) (lf 34638576148527)) (node (lf 696349) (lf 6272631656766815633428) (lf 696349) (lf 696349)) (lf 3195179)) (node (node (lf 12013854883) (lf 1008892084880834588) (lf 12013854883) (lf 12013854883)) (node (lf 113812943986883) (lf 981894675970031688) (lf 113812943986883) (lf 113812943986883)) (node (lf 9003074085041038983332) (lf 7305676347593705472022) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3342687)))) (node (node (node (node (lf 548883) (lf 3441009) (lf 548883) (lf 548883)) (node (lf 125355399856260) (lf 900805693153017884) (lf 125355399856260) (lf 125355399856260)) (node (lf 119310502125765) (lf 112155958083660) (lf 119310502125765) (lf 119310502125765)) (node (lf 9076870068535266394310) (lf 7969930271034297679894) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7527046280383705464964) (lf 94567328809004) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130304007577741) (lf 1116987273641623596) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449747535) (lf 9150621013826612281444) (lf 7449747535) (lf 7449747535)) (node (lf 2007267) (lf 972878685588357156) (lf 2007267) (lf 2007267))) (node (node (lf 10182981046450943836164) (lf 10469687324) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 101717107957911) (lf 1117018059967332404) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777753) (lf 7305658327697637818380) (lf 1777753) (lf 1777753)) (node (lf 3260681) (lf 891820490707484740) (lf 3260681) (lf 3260681))) (node (node (lf 6375612447) (lf 123158993305676) (lf 6375612447) (lf 6375612447)) (node (lf 4765294659) (lf 981886979388653626) (lf 4765294659) (lf 4765294659)) (node (lf 53332689952801) (lf 7674638249566820237332) (lf 53332689952801) (lf 53332689952801)) (lf 3162431))) (node (node (node (lf 1597603) (lf 3187075) (lf 1597603) (lf 1597603)) (node (lf 1035927981531652230) (lf 1053928081825890332) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 58829174317131) (lf 8486511192379956658252) (lf 58829174317131) (lf 58829174317131)) (node (lf 1630363545429098570) (lf 7674737332057157451802) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1302667) (lf 918836583665713163) (lf 1302667) (lf 1302667)) (node (lf 4228243495) (lf 9150611975841031946284) (lf 4228243495) (lf 4228243495)) (node (lf 16040845519) (lf 16443572408) (lf 16040845519) (lf 16040845519)) (node (lf 7986798679) (lf 7453277330577507614758) (lf 7986798679) (lf 7986798679))) (node (node (lf 100066162565254) (lf 123156845821996) (lf 100066162565254) (lf 100066162565254)) (node (lf 16644513974) (lf 918834385179476022) (lf 16644513974) (lf 16644513974)) (node (lf 136904298930377) (lf 999900281742016524) (lf 136904298930377) (lf 136904298930377)) (node (lf 3227925) (lf 1071975470918910040) (lf 3227925) (lf 3227925))) (node (node (lf 53330676293661) (lf 123159932829786) (lf 53330676293661) (lf 53330676293661)) (node (lf 55531042021443) (lf 918839882737614912) (lf 55531042021443) (lf 55531042021443)) (node (lf 7181475939) (lf 8191237155624174780436) (lf 7181475939) (lf 7181475939)) (lf 3211591))) (node (node (node (lf 13221666949) (lf 12885426187) (lf 13221666949) (lf 13221666949)) (node (lf 129205167038635) (lf 1008900880973856812) (lf 129205167038635) (lf 129205167038635)) (node (lf 8634058124478226456714) (lf 1026943867054456916) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 15906726093) (lf 7305703374689027883040) (lf 15906726093) (lf 15906726093))) (node (node (lf 401425) (lf 1026932871938015243) (lf 401425) (lf 401425)) (node (lf 4362477613) (lf 1008911876090232884) (lf 4362477613) (lf 4362477613)) (node (lf 8265082710607389065360) (lf 666609714825691148) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 136904835801273) (lf 7674737338654227218470) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 8043618172539944263818) (lf 15704342580) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953559227) (lf 8412697182392592056374) (lf 12953559227) (lf 12953559227)) (node (lf 122060489244874) (lf 828747003763834900) (lf 122060489244874) (lf 122060489244874)) (node (lf 3211553) (lf 1044953873959813188) (lf 3211553) (lf 3211553))) (node (node (lf 1008911880453079184) (lf 8264916049926136627228) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 918844288368394372) (lf 8412724209487914467392) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1603336999258325028) (lf 1044923084546768918) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3277139))) (node (node (node (lf 1663115) (lf 774704906874748956) (lf 1663115) (lf 1663115)) (node (lf 1351106279510458380) (lf 900814489111822380) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 130305886871749) (lf 1035953265466703958) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943823) (lf 7453232293481722200100) (lf 16040943823) (lf 16040943823))) (node (node (lf 5570207763) (lf 1035947767908483083) (lf 5570207763) (lf 5570207763)) (node (lf 12550856883) (lf 126450682986548) (lf 12550856883) (lf 12550856883)) (node (lf 48933972369429) (lf 6493947545257412608012) (lf 48933972369429) (lf 48933972369429)) (node (lf 3162371) (lf 936849889374634032) (lf 3162371) (lf 3162371))) (node (node (lf 86322065875085) (lf 12885590080) (lf 86322065875085) (lf 86322065875085)) (node (lf 11732412989545260630046) (lf 900822185827434554) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332690001951) (lf 7674584206371291693076) (lf 53332690001951) (lf 53332690001951)) (lf 3375405)) (node (node (lf 8338730055520019054755) (lf 7379517370382741323804) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486430125394151096454) (lf 1053952271081701448) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13208400242012121219110) (lf 8191147084731138834454) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3457381)))) (node (node (node (node (lf 1138821) (lf 3359091) (lf 1138821) (lf 1138821)) (node (lf 3154436131) (lf 8633977032190565351452) (lf 3154436131) (lf 3154436131)) (node (lf 128107668906183) (lf 1035940071327039564) (lf 128107668906183) (lf 128107668906183)) (node (lf 136904835916005) (lf 6051252716781923729434) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 385041) (lf 1008900883859898412) (lf 385041) (lf 385041)) (node (lf 8707709976289488486564) (lf 1035922479141011500) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6375989319) (lf 1103490770289606676) (lf 6375989319) (lf 6375989319)) (node (lf 2023635) (lf 1044942876695887908) (lf 2023635) (lf 2023635))) (node (node (lf 10470203538) (lf 126454307012636) (lf 10470203538) (lf 10470203538)) (node (lf 100617327796375) (lf 8043618185729653817398) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287348809) (lf 1044928581433901068) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244301) (lf 127556503666756) (lf 3244301) (lf 3244301))) (node (node (lf 4228112407) (lf 14630469716) (lf 4228112407) (lf 4228112407)) (node (lf 13356277955) (lf 9150566947541339553850) (lf 13356277955) (lf 13356277955)) (node (lf 53332287299617) (lf 882806691967041556) (lf 53332287299617) (lf 53332287299617)) (lf 3350935))) (node (node (node (lf 172037) (lf 1105931) (lf 172037) (lf 172037)) (node (lf 401447) (lf 8412697168098940895260) (lf 401447) (lf 401447)) (node (lf 99740291233317385788735498) (lf 9150639015030982262860) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407546245323) (lf 6493992592248802672672) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1433735) (lf 1053944574500093963) (lf 1433735) (lf 1433735)) (node (lf 11879702695) (lf 981884780365135924) (lf 11879702695) (lf 11879702695)) (node (lf 6510223437) (lf 1103500669249847366) (lf 6510223437) (lf 6510223437)) (node (lf 16712130791) (lf 882806693175001126) (lf 16712130791) (lf 16712130791))) (node (node (lf 85231410240267290920763402) (lf 136350985551916) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638576115755) (lf 981884780365381686) (lf 34638576115755) (lf 34638576115755)) (node (lf 16644776136) (lf 7969885229540465754124) (lf 16644776136) (lf 16644776136)) (node (lf 3211543) (lf 999906875724562494) (lf 3211543) (lf 3211543))) (node (node (lf 10625756967207516225552) (lf 136354072559706) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 55531042086981) (lf 981890277923520576) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772459235) (lf 8191246162823429537812) (lf 15772459235) (lf 15772459235)) (lf 3342663))) (node (node (node (lf 1368199) (lf 1106004) (lf 1368199) (lf 1368199)) (node (lf 8633859947400709554314) (lf 819749695953223724) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388921925) (lf 1035953265466703956) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906480301) (lf 936849888300892192) (lf 15906480301) (lf 15906480301))) (node (node (lf 5436219409) (lf 119852807913483) (lf 5436219409) (lf 5436219409)) (node (lf 106114751766673) (lf 109956934729780) (lf 106114751766673) (lf 106114751766673)) (node (lf 1008921229187940496) (lf 7674512144379207122956) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 9187586568371679461560) (lf 8191327237512327004198) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 18143888236565) (lf 12214501430) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953559197) (lf 8486511180285328752694) (lf 12953559197) (lf 12953559197)) (node (lf 794715) (lf 6051252713483388846100) (lf 794715) (lf 794715)) (node (lf 3211559) (lf 8191327260602071187536) (lf 3211559) (lf 3211559))) (node (node (lf 2885984291) (lf 819740897712701468) (lf 2885984291) (lf 2885984291)) (node (lf 1026932878649892996) (lf 9150639008433912496192) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 125909316706469) (lf 7231862349700968775702) (lf 125909316706469) (lf 125909316706469)) (lf 3359063))) (node (node (node (lf 81000833945388945089052676) (lf 85767544340491) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915728511147) (lf 8412616112101741101100) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912724033677) (lf 8634085152666482901082) (lf 114912724033677) (lf 114912724033677)) (node (lf 1076488969238724782) (lf 7969759141945038684196) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 12013707411) (lf 1035951066443415563) (lf 12013707411) (lf 12013707411)) (node (lf 12550824083) (lf 123151745466420) (lf 12550824083) (lf 12550824083)) (node (lf 5973385237) (lf 7969687071156861091852) (lf 5973385237) (lf 5973385237)) (node (lf 3260675) (lf 7674728336952530599984) (lf 3260675) (lf 3260675))) (node (node (lf 103914654638229) (lf 128655746220096) (lf 103914654638229) (lf 103914654638229)) (node (lf 175926223028256) (lf 9150485882748046737466) (lf 175926223028256) (lf 175926223028256)) (node (lf 12913153249393488019486) (lf 6494001592850987663380) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3522861)) (node (node (lf 3557138469) (lf 8264961085922410414108) (lf 3557138469) (lf 3557138469)) (node (lf 1646665) (lf 1117002666804428872) (lf 1646665) (lf 1646665)) (node (lf 128108608643239) (lf 936849887629803542) (lf 128108608643239) (lf 128108608643239)) (lf 3457383))))) (node (node (node (node (node (lf 155653) (lf 3539307) (lf 155653) (lf 155653)) (node (lf 55528357404677) (lf 8264979100320919928860) (lf 55528357404677) (lf 55528357404677)) (node (lf 5436416071) (lf 9150566955237920948296) (lf 5436416071) (lf 5436416071)) (node (lf 135805324288167) (lf 7674728322658879438870) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 112711552868493) (lf 94561490010123) (lf 112711552868493) (lf 112711552868493)) (node (lf 130303739125925) (lf 9150503889449974857772) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062963875027697804) (lf 9150621008329054142554) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 974947) (lf 7305703376888051138596) (lf 974947) (lf 974947))) (node (node (lf 12013756563) (lf 94568469331996) (lf 12013756563) (lf 12013756563)) (node (lf 169328347742228) (lf 1035947767908483124) (lf 169328347742228) (lf 169328347742228)) (node (lf 52232775720983) (lf 7305631306099873546252) (lf 52232775720983) (lf 52232775720983)) (node (lf 3482023) (lf 7969930285327948841008) (lf 3482023) (lf 3482023))) (node (node (lf 846764701413228684) (lf 119860189937736) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 106115288670369) (lf 102260353433658) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101321375) (lf 8191102047635353419796) (lf 15101321375) (lf 15101321375)) (lf 3522869))) (node (node (node (lf 1335431) (lf 3375481) (lf 1335431) (lf 1335431)) (node (lf 100617059360931) (lf 8412634117704157593628) (lf 100617059360931) (lf 100617059360931)) (node (lf 972891882211819716) (lf 1035940071327055948) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 136355080093924) (lf 7969714100451206758426) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 647215) (lf 112155286732811) (lf 647215) (lf 647215)) (node (lf 1433647) (lf 9150566939844758159404) (lf 1433647) (lf 1433647)) (node (lf 14966989007) (lf 134705745002532) (lf 14966989007) (lf 14966989007)) (node (lf 1108019663920054450) (lf 1044949473765752868) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1252047977422446610) (lf 102266124582956) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 9076626847213796245654) (lf 8265006136212335362102) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426865737) (lf 7969786150348663422988) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211535) (lf 127556637884486) (lf 3211535) (lf 3211535))) (node (node (lf 14966595743) (lf 16643981396) (lf 14966595743) (lf 14966595743)) (node (lf 14161600707) (lf 9150639005135377612858) (lf 14161600707) (lf 14161600707)) (node (lf 123709958062288) (lf 999900282278887444) (lf 123709958062288) (lf 123709958062288)) (lf 3522881))) (node (node (node (lf 4630618117) (lf 1105972) (lf 4630618117) (lf 4630618117)) (node (lf 58827831877675) (lf 8634085118581622439964) (lf 58827831877675) (lf 58827831877675)) (node (lf 129206375243971) (lf 128649974693972) (lf 129206375243971) (lf 129206375243971)) (node (lf 129207851638955) (lf 7305658338692754096160) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 7600842271574581133446) (lf 1026926274868150283) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1450033) (lf 102260219002932) (lf 1450033) (lf 1450033)) (node (lf 123709085573325) (lf 5682263784414951669772) (lf 123709085573325) (lf 123709085573325)) (node (lf 2039929) (lf 999900283486847014) (lf 2039929) (lf 2039929))) (node (node (lf 102814874558611) (lf 13690830900) (lf 102814874558611) (lf 102814874558611)) (node (lf 103916399583387) (lf 1116992771199762486) (lf 103916399583387) (lf 103916399583387)) (node (lf 6107521051) (lf 6493929535256949604372) (lf 6107521051) (lf 6107521051)) (node (lf 3162395) (lf 7453376426261984362564) (lf 3162395) (lf 3162395))) (node (node (lf 123705863938193) (lf 774704901304713244) (lf 123705863938193) (lf 123705863938193)) (node (lf 125907571876035) (lf 1116998268757901376) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504007331) (lf 1044949472692011028) (lf 15504007331) (lf 15504007331)) (lf 3293515))) (node (node (node (lf 106507) (lf 14630871130) (lf 106507) (lf 106507)) (node (lf 26941055131685) (lf 8043618180232095678508) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436448837) (lf 1008926169741606998) (lf 5436448837) (lf 5436448837)) (node (lf 7449960495) (lf 7969885240535582031904) (lf 7449960495) (lf 7449960495))) (node (node (lf 14027071633) (lf 119855827861590) (lf 14027071633) (lf 14027071633)) (node (lf 105564995944592) (lf 981896874993221684) (lf 105564995944592) (lf 105564995944592)) (node (lf 6107619411) (lf 6124994649384040972300) (lf 6107619411) (lf 6107619411)) (node (lf 16376496316) (lf 891813892698193962) (lf 16376496316) (lf 16376496316))) (node (node (lf 18143888187405) (lf 128655075131446) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356244511) (lf 9150611981338590085174) (lf 35738356244511) (lf 35738356244511)) (node (lf 794701) (lf 7969714097152671875092) (lf 794701) (lf 794701)) (lf 3457321)) (node (node (lf 12013838499) (lf 85767544537116) (lf 12013838499) (lf 12013838499)) (node (lf 12027736550504451858498) (lf 8486421118188385828936) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 9003074085041039229092) (lf 7674593214670058078230) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3211615)))) (node (node (node (node (lf 286731) (lf 3309935) (lf 286731) (lf 286731)) (node (lf 94569074278532) (lf 8265006121918684200988) (lf 94569074278532) (lf 94569074278532)) (node (lf 5973286981) (lf 9150611991234194735176) (lf 5973286981) (lf 5973286981)) (node (lf 135805726941383) (lf 7969885235038023893014) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 112711552966797) (lf 918828887084204043) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390243469) (lf 1026915279752036396) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465227) (lf 9150612004428334268512) (lf 5436465227) (lf 5436465227)) (node (lf 679987) (lf 882806693040783396) (lf 679987) (lf 679987))) (node (node (lf 29139004465171) (lf 109961632350236) (lf 29139004465171) (lf 29139004465171)) (node (lf 11437512784544503578646) (lf 1035951066443415604) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232641372183) (lf 7969732107153134878732) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178761) (lf 108863999754302) (lf 3178761) (lf 3178761))) (node (node (lf 2214846491) (lf 136352864600136) (lf 2214846491) (lf 2214846491)) (node (lf 106115221553312) (lf 1035930175722389562) (lf 106115221553312) (lf 106115221553312)) (node (lf 1843297) (lf 7453250299084138692628) (lf 1843297) (lf 1843297)) (lf 3391803))) (node (node (node (lf 1597579) (lf 3473785) (lf 1597579) (lf 1597579)) (node (lf 819750800901554310) (lf 1008892084881096732) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1044953874766045380) (lf 8634058123372137234508) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1925227) (lf 7453250302382673575962) (lf 1925227) (lf 1925227))) (node (node (lf 1302673) (lf 128649974415371) (lf 1302673) (lf 1302673)) (node (lf 3154468903) (lf 9150593961442522431532) (lf 3154468903) (lf 3154468903)) (node (lf 16040714443) (lf 134703329247300) (lf 16040714443) (lf 16040714443)) (node (lf 8121147495) (lf 7969759143044550311974) (lf 8121147495) (lf 8121147495))) (node (node (lf 819742003734659206) (lf 11543412780) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12886417590) (lf 8265042165009354391606) (lf 12886417590) (lf 12886417590)) (node (lf 12691900403601495457864) (lf 909828289194442764) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3326223) (lf 999913478834339920) (lf 3326223) (lf 3326223))) (node (node (lf 999887088878043286) (lf 15435874390) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 8338874188302428700867) (lf 8265042170506912530496) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709555343520) (lf 7305793440084505690132) (lf 123709555343520) (lf 123709555343520)) (lf 3227973))) (node (node (node (lf 11074117765) (lf 12483354682) (lf 11074117765) (lf 11074117765)) (node (lf 102816082665643) (lf 94563637559340) (lf 102816082665643) (lf 102816082665643)) (node (lf 129207314768067) (lf 1035947767908483156) (lf 129207314768067) (lf 129207314768067)) (node (lf 1062978719843958954) (lf 7453250305681208459296) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 3288473613) (lf 112155823800331) (lf 3288473613) (lf 3288473613)) (node (lf 4362477615) (lf 918839882200645684) (lf 4362477615) (lf 4362477615)) (node (lf 123709085556881) (lf 6272559594774731063308) (lf 123709085556881) (lf 123709085556881)) (node (lf 25233924184) (lf 7674728331454972461094) (lf 25233924184) (lf 25233924184))) (node (node (lf 120409073868947) (lf 15033172020) (lf 120409073868947) (lf 120409073868947)) (node (lf 103366643761306) (lf 1035927976699150390) (lf 103366643761306) (lf 103366643761306)) (node (lf 122610245066907) (lf 7674521155976508391444) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293467) (lf 7969930296323065118788) (lf 3293467) (lf 3293467))) (node (node (lf 1008894837821505680) (lf 7527046286976412385308) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 125907571875973) (lf 8412697187890150195264) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876069) (lf 6125039690877872898070) (lf 1876069) (lf 1876069)) (lf 3244369))) (node (node (node (lf 1155211) (lf 15436144742) (lf 1155211) (lf 1155211)) (node (lf 11068262641749675245580) (lf 8265006130714777223212) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 114912724082885) (lf 1117012562409111638) (lf 114912724082885) (lf 114912724082885)) (node (lf 13503516619794991923246) (lf 6494001601647080685604) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1543675923) (lf 136347495612427) (lf 1543675923) (lf 1543675923)) (node (lf 3557187619) (lf 119852807913524) (lf 3557187619) (lf 3557187619)) (node (lf 14698569923) (lf 1044917586317459468) (lf 14698569923) (lf 14698569923)) (node (lf 2015454) (lf 1044953872214982698) (lf 2015454) (lf 2015454))) (node (node (lf 88521223397525) (lf 119859250413626) (lf 88521223397525) (lf 88521223397525)) (node (lf 96111964126363120197550110) (lf 8265006138411358617658) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 630813) (lf 6493992585651732906004) (lf 630813) (lf 630813)) (lf 3244331)) (node (node (lf 15235080355) (lf 1026906483658752028) (lf 15235080355) (lf 15235080355)) (node (lf 127007083520195) (lf 1008916274136907848) (lf 127007083520195) (lf 127007083520195)) (node (lf 1892455) (lf 7231916392896497319958) (lf 1892455) (lf 1892455)) (lf 3375461)))) (node (node (node (node (lf 548899) (lf 3457393) (lf 548899) (lf 548899)) (node (lf 1026915284114751620) (lf 8043681221830785957916) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128106595147973) (lf 981896874993287244) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076870068535266394278) (lf 1044949472826228758) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7527046286980976582794) (lf 94567060389932) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 103915460010125) (lf 981879282807259180) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302214727) (lf 9150639028225121796196) (lf 5302214727) (lf 5302214727)) (node (lf 2007251) (lf 127555698196516) (lf 2007251) (lf 2007251))) (node (node (lf 10182981059645083369476) (lf 119857237147676) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 101717107859607) (lf 1117021358502264884) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287348821) (lf 7969741114352389636108) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326217) (lf 909834889216999492) (lf 3326217) (lf 3326217))) (node (node (lf 2080595991) (lf 128656551526476) (lf 2080595991) (lf 2080595991)) (node (lf 5033730115) (lf 1008908577555529786) (lf 5033730115) (lf 5033730115)) (node (lf 6510288977) (lf 7969786154746709934100) (lf 6510288977) (lf 6510288977)) (lf 3244351))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 1116978477548601372) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829979623499) (lf 8634085144969901506636) (lf 58829979623499) (lf 58829979623499)) (node (lf 1630363545429098538) (lf 7969885237237047148570) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1433739) (lf 102260219002891) (lf 1433739) (lf 1433739)) (node (lf 7449468967) (lf 9150638997438796218412) (lf 7449468967) (lf 7449468967)) (node (lf 1712209) (lf 1103490773510832196) (lf 1712209) (lf 1712209)) (node (lf 7986798647) (lf 7969786164642314584102) (lf 7986798647) (lf 7986798647))) (node (node (lf 819742003734659206) (lf 125355869110316) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 136352328261814) (lf 8043699250522946633782) (lf 136352328261814) (lf 136352328261814)) (node (lf 136354476007624) (lf 127555697999884) (lf 136354476007624) (lf 136354476007624)) (node (lf 3277077) (lf 130857454469230) (lf 3277077) (lf 3277077))) (node (node (lf 10625612834976808796176) (lf 125358956118106) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 46734412161093) (lf 8043699256020504772672) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778806339) (lf 1044942875622146068) (lf 6778806339) (lf 6778806339)) (lf 3227975))) (node (node (node (lf 13221798021) (lf 13422878792) (lf 13221798021) (lf 13221798021)) (node (lf 129205167055019) (lf 1035922479140732972) (lf 129205167055019) (lf 129205167055019)) (node (lf 8634058123378647646346) (lf 1035951066443415636) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15906726061) (lf 7969786161343779700768) (lf 15906726061) (lf 15906726061))) (node (node (lf 663569) (lf 1035940071326973963) (lf 663569) (lf 663569)) (node (lf 532529) (lf 1026926274868150324) (lf 532529) (lf 532529)) (node (lf 941365585509941392) (lf 7231790286609372577804) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1121531563521933528) (lf 7969885243834116915238) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 8043618171440365453450) (lf 16643981364) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12685107373) (lf 8634058111277509328950) (lf 12685107373) (lf 12685107373)) (node (lf 122060489244826) (lf 7231817312605183361044) (lf 122060489244826) (lf 122060489244826)) (node (lf 3244321) (lf 7969930297422576746566) (lf 3244321) (lf 3244321))) (node (node (lf 1008911880453062800) (lf 8412490002516081475612) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 8412634141899923931268) (lf 8486511185782886891584) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 195719848296484) (lf 6125057705276382412822) (lf 195719848296484) (lf 195719848296484)) (lf 3473749))) (node (node (node (lf 1155085) (lf 774704900767711243) (lf 1155085) (lf 1155085)) (node (lf 1351104630041640972) (lf 900814489246040108) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 112713566560397) (lf 1053968763756265558) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943791) (lf 7969741127546529169444) (lf 16040943791) (lf 16040943791))) (node (node (lf 1812127763) (lf 1053962166686400523) (lf 1812127763) (lf 1812127763)) (node (lf 12282388643) (lf 128649974677556) (lf 12282388643) (lf 12282388643)) (node (lf 5704933445) (lf 828747003226963980) (lf 5704933445) (lf 5704933445)) (node (lf 3195139) (lf 972878686393663536) (lf 3195139) (lf 3195139))) (node (node (lf 103914386186389) (lf 12885606464) (lf 103914386186389) (lf 103914386186389)) (node (lf 1581121) (lf 8043681238323460374586) (lf 1581121) (lf 1581121)) (node (lf 12913153249393756520526) (lf 7969732111551181389844) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3391789)) (node (node (lf 1351717) (lf 7527091322972686172188) (lf 1351717) (lf 1351717)) (node (lf 1035937878814244998) (lf 1117002666804412488) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13208400238163494748198) (lf 101165136592918) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3539301)))) (node (node (node (node (lf 1204357) (lf 3391859) (lf 1204357) (lf 1204357)) (node (lf 3691307043) (lf 9150485866255372320796) (lf 3691307043) (lf 3691307043)) (node (lf 119311039013061) (lf 1053954470104957004) (lf 119311039013061) (lf 119311039013061)) (node (lf 128108608659657) (lf 6125039693076896153626) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 647185) (lf 1026915282100977708) (lf 647185) (lf 647185)) (node (lf 8707655931444491223180) (lf 8265123224305089069100) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449731143) (lf 1103489670912180246) (lf 7449731143) (lf 7449731143)) (node (lf 2023603) (lf 7674737337554715590692) (lf 2023603) (lf 2023603))) (node (node (lf 10000416900) (lf 128653330300956) (lf 10000416900) (lf 10000416900)) (node (lf 135801968320663) (lf 8264979114614571089974) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526963769431) (lf 828759097855049740) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260685) (lf 909835988728627270) (lf 3260685) (lf 3260685))) (node (node (lf 6375596055) (lf 15033172052) (lf 6375596055) (lf 6375596055)) (node (lf 13624713411) (lf 8412724206189379584058) (lf 13624713411) (lf 13624713411)) (node (lf 123710025179345) (lf 891813891221798932) (lf 123710025179345) (lf 123710025179345)) (lf 3375425))) (node (node (node (lf 303109) (lf 10470088732) (lf 303109) (lf 303109)) (node (lf 401445) (lf 8486484144393913319452) (lf 401445) (lf 401445)) (node (lf 113813212455107) (lf 119852807929940) (lf 113813212455107) (lf 113813212455107)) (node (lf 130307900137643) (lf 7305649331493499338784) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1695879) (lf 1053944576715079738) (lf 1695879) (lf 1695879)) (node (lf 16040468655) (lf 1008906378532012084) (lf 16040468655) (lf 16040468655)) (node (lf 6510223433) (lf 134705745281094) (lf 6510223433) (lf 6510223433)) (node (lf 16712130743) (lf 891813892429758502) (lf 16712130743) (lf 16712130743))) (node (node (lf 85232590831888008332066826) (lf 12214255668) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638576050203) (lf 1008906378532257846) (lf 34638576050203) (lf 34638576050203)) (node (lf 136354476007624) (lf 1044943974596919308) (lf 136354476007624) (lf 136354476007624)) (node (lf 3227927) (lf 936857579513495614) (lf 3227927) (lf 3227927))) (node (node (lf 106113677910173) (lf 125359358771296) (lf 106113677910173) (lf 106113677910173)) (node (lf 97926090784102505085681668) (lf 1008911876090396736) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369789635) (lf 1044943975133790228) (lf 15369789635) (lf 15369789635)) (lf 3162443))) (node (node (node (lf 1630343) (lf 688139) (lf 1630343) (lf 1630343)) (node (lf 8633913991695816810634) (lf 8043600165833586163756) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 5436448843) (lf 1053967664244621396) (lf 5436448843) (lf 5436448843)) (node (lf 1067481769849749676) (lf 127555698163744) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10805715085) (lf 125351037141003) (lf 10805715085) (lf 10805715085)) (node (lf 864788446912544912) (lf 981894675969933364) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1728595) (lf 7969660049559096819724) (lf 1728595) (lf 1728595)) (node (lf 1121530463204868280) (lf 1071984265803972646) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 18143888236557) (lf 12214517814) (lf 18143888236557) (lf 18143888236557)) (node (lf 12684992669) (lf 8634085132875273601078) (lf 12684992669) (lf 12684992669)) (node (lf 745557) (lf 6125039689778361270292) (lf 745557) (lf 745557)) (node (lf 3227943) (lf 1044953874765119568) (lf 3227943) (lf 3227943))) (node (node (lf 2886000675) (lf 837755296490618908) (lf 2886000675) (lf 2886000675)) (node (lf 1630279) (lf 918844280784126024) (lf 1630279) (lf 1630279)) (node (lf 130307766132933) (lf 7674584207470803320854) (lf 130307766132933) (lf 130307766132933)) (lf 3178841))) (node (node (node (lf 81000834017446539126980612) (lf 981870486713761803) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292621) (lf 9150485875051465343020) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323533) (lf 9150593986731289870426) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449747505) (lf 1044928583044513828) (lf 7449747505) (lf 7449747505))) (node (node (lf 14161191059) (lf 1053965465221333003) (lf 14161191059) (lf 14161191059)) (node (lf 837769598262853778) (lf 125351037157428) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 48933972254741) (lf 6051252709085342334988) (lf 48933972254741) (lf 48933972254741)) (node (lf 3318163) (lf 7969876242132420296752) (lf 3318163) (lf 3318163))) (node (node (lf 103914654638221) (lf 136352327729216) (lf 103914654638221) (lf 103914654638221)) (node (lf 175926222913568) (lf 918836584202731578) (lf 175926222913568) (lf 175926222913568)) (node (lf 123710025195727) (lf 828753600833699860) (lf 123710025195727) (lf 123710025195727)) (lf 3375413)) (node (node (lf 6778363941) (lf 8412535038512355262492) (lf 6778363941) (lf 6778363941)) (node (lf 44535120453701) (lf 8265123239698251857992) (lf 44535120453701) (lf 44535120453701)) (node (lf 135805726957799) (lf 972878684648833046) (lf 135805726957799) (lf 135805726957799)) (lf 3359083))))) (node (node (node (node (node (lf 286725) (lf 3162479) (lf 286725) (lf 286725)) (node (lf 55528894275589) (lf 7527136358968959959068) (lf 55528894275589) (lf 55528894275589)) (node (lf 5973286983) (lf 8412724213885960978504) (lf 5973286983) (lf 5973286983)) (node (lf 128108608413863) (lf 7969876227838769135638) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 95118293049477) (lf 819749693805658123) (lf 95118293049477) (lf 95118293049477)) (node (lf 103915460059277) (lf 94563772039212) (lf 103915460059277) (lf 103915460059277)) (node (lf 1062962225558880396) (lf 9150639022727563657306) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 974899) (lf 7453277329477995986980) (lf 974899) (lf 974899))) (node (node (lf 14161240211) (lf 10469408796) (lf 14161240211) (lf 14161240211)) (node (lf 1499191) (lf 1053962166686400564) (lf 1499191) (lf 1499191)) (node (lf 48934106488855) (lf 7969714092754625363980) (lf 48934106488855) (lf 48934106488855)) (node (lf 3514795) (lf 8191327243009885143088) (lf 3514795) (lf 3514795))) (node (node (lf 846763051944411276) (lf 123158724870216) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115490054320) (lf 981886979388637242) (lf 106115490054320) (lf 106115490054320)) (node (lf 14967070927) (lf 1044926382947483668) (lf 14967070927) (lf 14967070927)) (lf 3359031))) (node (node (node (lf 1597575) (lf 3408249) (lf 1597575) (lf 1597575)) (node (lf 127005338427555) (lf 9150503880653881835548) (lf 127005338427555) (lf 127005338427555)) (node (lf 1044949476249747652) (lf 8265123241897275113548) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 128108541542600) (lf 6125057707475405668378) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 9961593105864873607178) (lf 5637570571) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 3288719403) (lf 8412724198492798189612) (lf 3288719403) (lf 3288719403)) (node (lf 16040730831) (lf 134702523793446) (lf 16040730831) (lf 16040730831)) (node (lf 2040053) (lf 1044953871812329508) (lf 2040053) (lf 2040053))) (node (node (lf 1252047979033116695) (lf 105564659515436) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1107986675685179542) (lf 7527172402059630149686) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 66526963769417) (lf 1044931879968833548) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244303) (lf 936859785516154954) (lf 3244303) (lf 3244303))) (node (node (lf 10671579287) (lf 14630469718) (lf 10671579287) (lf 10671579287)) (node (lf 15235342531) (lf 7527172407557188288576) (lf 15235342531) (lf 15235342531)) (node (lf 1013431976446263456) (lf 127555698065428) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3547567))) (node (node (node (lf 2483200005) (lf 1138740) (lf 2483200005) (lf 2483200005)) (node (lf 90067113590792198824411146) (lf 9150593952646429409308) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129207314784459) (lf 136347495612500) (lf 129207314784459) (lf 129207314784459)) (node (lf 1071986469458690250) (lf 7674593220167616217120) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1187857) (lf 918844280247222283) (lf 1187857) (lf 1187857)) (node (lf 3288719405) (lf 981886979388424244) (lf 3288719405) (lf 3288719405)) (node (lf 123709085573321) (lf 5903624713299868942348) (lf 123709085573321) (lf 123709085573321)) (node (lf 206716307161176) (lf 127555698212902) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 120407060603027) (lf 688180) (lf 120407060603027) (lf 120407060603027)) (node (lf 102816351084699) (lf 981884780365398070) (lf 102816351084699) (lf 102816351084699)) (node (lf 52232909840411) (lf 828744804740546580) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195163) (lf 7674737355146901635140) (lf 3195163) (lf 3195163))) (node (node (lf 123708011454621) (lf 6715389547731715719196) (lf 123708011454621) (lf 123708011454621)) (node (lf 125907840311491) (lf 981890277923536960) (lf 125907840311491) (lf 125907840311491)) (node (lf 15772442819) (lf 1044953870738587668) (lf 15772442819) (lf 15772442819)) (lf 3342667))) (node (node (node (lf 221195) (lf 15033491552) (lf 221195) (lf 221195)) (node (lf 26941055131661) (lf 8264979109117012951084) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388872717) (lf 1026940568519524438) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927759) (lf 1044943975939096608) (lf 7449927759) (lf 7449927759))) (node (node (lf 14027202705) (lf 119856096297046) (lf 14027202705) (lf 14027202705)) (node (lf 1466419) (lf 1008918473160097844) (lf 1466419) (lf 1466419)) (node (lf 6107586627) (lf 6493929530858903093260) (lf 6107586627) (lf 6107586627)) (node (lf 16577847519) (lf 127555698245674) (lf 16577847519) (lf 16577847519))) (node (node (lf 2214830101) (lf 136351656640566) (lf 2214830101) (lf 2214830101)) (node (lf 35738356211759) (lf 9150639002936354357302) (lf 35738356211759) (lf 35738356211759)) (node (lf 794653) (lf 1044923084412551188) (lf 794653) (lf 794653)) (lf 3522857)) (node (node (lf 15235063971) (lf 85767678754844) (lf 15235063971) (lf 15235063971)) (node (lf 12027736550504854519879) (lf 9150503904843137646664) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 9003056068993060733092) (lf 7969741119849947774998) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3277151)))) (node (node (node (node (lf 548875) (lf 3375473) (lf 548875) (lf 548875)) (node (lf 125355869642914) (lf 7527172387765978988572) (lf 125355869642914) (lf 125355869642914)) (node (lf 5973352521) (lf 9150620998433449492552) (lf 5973352521) (lf 5973352521)) (node (lf 135805726941351) (lf 8191246163922941165590) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 6346382602072256233604) (lf 94567060373548) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304007577765) (lf 1035922479140995116) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436465223) (lf 8634112177562782056544) (lf 5436465223) (lf 5436465223)) (node (lf 1666396739890462770) (lf 891813892295540772) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 46732801187861) (lf 112160655638556) (lf 46732801187861) (lf 46732801187861)) (node (lf 11437512780695877238806) (lf 1053965465221333044) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 103367511432038939215151174) (lf 1044925282898968588) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211529) (lf 122058139484222) (lf 3211529) (lf 3211529))) (node (node (lf 2214846487) (lf 13690896460) (lf 2214846487) (lf 2214846487)) (node (lf 869298094524989600) (lf 1053944574500307002) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 53332690018385) (lf 828759098391920660) (lf 53332690018385) (lf 53332690018385)) (lf 3440955))) (node (node (node (lf 1335443) (lf 3506553) (lf 1335443) (lf 1335443)) (node (lf 1035923583015338118) (lf 1026906483659014172) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663051) (lf 9150566957436944203852) (lf 1663051) (lf 1663051)) (node (lf 61030076604459) (lf 891813891624452122) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433745) (lf 136347495333899) (lf 1433745) (lf 1433745)) (node (lf 4228243499) (lf 8486529189186280128556) (lf 4228243499) (lf 4228243499)) (node (lf 14966972615) (lf 134703463465030) (lf 14966972615) (lf 14966972615)) (node (lf 8121147479) (lf 828759099599880230) (lf 8121147479) (lf 8121147479))) (node (node (lf 86871553228934) (lf 11543429164) (lf 86871553228934) (lf 86871553228934)) (node (lf 136352328261814) (lf 8412616117599299239990) (lf 136352328261814) (lf 136352328261814)) (node (lf 12691900407449987498056) (lf 936849886958714892) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3178773) (lf 127557308973136) (lf 3178773) (lf 3178773))) (node (node (lf 1318945) (lf 15704342614) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 8412616123096857378880) (lf 1613893) (lf 1613893)) (node (lf 1859683) (lf 7674728321559367811092) (lf 1859683) (lf 1859683)) (lf 3342661))) (node (node (node (lf 13221601413) (lf 12482723851) (lf 13221601413) (lf 13221601413)) (node (lf 129204361732267) (lf 94563771777068) (lf 129204361732267) (lf 129204361732267)) (node (lf 8043708269824413548682) (lf 1053962166686400596) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1071985919098699946) (lf 828759099197227040) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 5435957261) (lf 112159514853452) (lf 5435957261) (lf 5435957261)) (node (lf 4362477613) (lf 105558753935412) (lf 4362477613) (lf 4362477613)) (node (lf 123709085524113) (lf 6493920523659648335884) (lf 123709085524113) (lf 123709085524113)) (node (lf 136905775456441) (lf 7969876236634862157862) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6862900449933387776138) (lf 15301640244) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 846779546229620890) (lf 1116992771199778870) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122610245001371) (lf 6051225691885624573972) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326235) (lf 1044949475913236548) (lf 3326235) (lf 3326235))) (node (node (lf 1008911880453079196) (lf 774704903452196892) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 125907840311429) (lf 8634058116775067467840) (lf 125907840311429) (lf 125907840311429)) (node (lf 195719848542276) (lf 6493974572352735019030) (lf 195719848542276) (lf 195719848542276)) (lf 3260753))) (node (node (node (lf 1269899) (lf 15704342539) (lf 1269899) (lf 1269899)) (node (lf 1351106279510458404) (lf 8412580083304722071596) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 130306155323595) (lf 1053965465221333078) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040943847) (lf 828753601907441700) (lf 16040943847) (lf 16040943847))) (node (node (lf 1812111379) (lf 1026940568519524363) (lf 1812111379) (lf 1812111379)) (node (lf 3557187603) (lf 123151745450036) (lf 3557187603) (lf 3557187603)) (node (lf 14698569875) (lf 6051225687487578062860) (lf 14698569875) (lf 14698569875)) (node (lf 1949918) (lf 882806693846089776) (lf 1949918) (lf 1949918))) (node (node (lf 88521223397517) (lf 126456320278586) (lf 88521223397517) (lf 88521223397517)) (node (lf 11732417495893935505438) (lf 9150449853951027707962) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1826911) (lf 828752501322055700) (lf 1826911) (lf 1826911)) (lf 3260715)) (node (node (lf 12013887651) (lf 1035913683047710748) (lf 12013887651) (lf 12013887651)) (node (lf 127007486189767) (lf 1026930672914825288) (lf 127007486189767) (lf 127007486189767)) (node (lf 61029808136231) (lf 7674638250666331865110) (lf 61029808136231) (lf 61029808136231)) (lf 3391845)))) (node (node (node (node (lf 9518817198302440800260) (lf 3482023) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 125355869642884) (lf 8265042150715703230492) (lf 125355869642884) (lf 125355869642884)) (node (lf 119311039013063) (lf 1008918473160163404) (lf 119311039013063) (lf 119311039013063)) (node (lf 9076843046387410583718) (lf 1044953870872805398) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 7527046286980775231620) (lf 981879282806915083) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130303739076749) (lf 1008900880974135340) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989323) (lf 1103463281961631756) (lf 6375989323) (lf 6375989323)) (node (lf 2007219) (lf 891802890870964260) (lf 2007219) (lf 2007219))) (node (node (lf 85771907383428) (lf 123155772080156) (lf 85771907383428) (lf 85771907383428)) (node (lf 135802102669479) (lf 837769591886659638) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106603593) (lf 7453250294686092181516) (lf 48934106603593) (lf 48934106603593)) (node (lf 3178765) (lf 936856486981271620) (lf 3178765) (lf 3178765))) (node (node (lf 4228112411) (lf 136353133035596) (lf 4228112411) (lf 4228112411)) (node (lf 5570601027) (lf 8265123232001670463546) (lf 5570601027) (lf 5570601027)) (node (lf 6510288929) (lf 1044931880505704468) (lf 6510288929) (lf 6510288929)) (lf 3277119))) (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (node (lf 3288653861) (lf 981870486714236956) (lf 3288653861) (lf 3288653861)) (node (lf 99739700883462732043010058) (lf 9150593979034708475980) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1630363545428901930) (lf 1044953871141240858) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1695883) (lf 981886979388424203) (lf 1695883) (lf 1695883)) (node (lf 7449600047) (lf 100061195714612) (lf 7449600047) (lf 7449600047)) (node (lf 5436465225) (lf 1103496271069052996) (lf 5436465225) (lf 5436465225)) (node (lf 7986667575) (lf 1044931881713664038) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269787) (lf 126455380754476) (lf 1269787) (lf 1269787)) (node (lf 16644571321) (lf 8265060179407863906358) (lf 16644571321) (lf 16644571321)) (node (lf 15034163400) (lf 7305793435686459179020) (lf 15034163400) (lf 15034163400)) (node (lf 3326229) (lf 891820483057057854) (lf 3326229) (lf 3326229))) (node (node (lf 10625756950164884652048) (lf 126458467762266) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 55530505183301) (lf 8265060184905422045248) (lf 55530505183301) (lf 55530505183301)) (node (lf 7181492323) (lf 7674737328758622568468) (lf 7181492323) (lf 7181492323)) (lf 3260743))) (node (node (node (lf 882795696851353733) (lf 13691314252) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 129205167022243) (lf 1116987273641361452) (lf 129205167022243) (lf 129205167022243)) (node (lf 8634058124478159274122) (lf 1053965465221333076) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906676941) (lf 882806692772347936) (lf 15906676941) (lf 15906676941))) (node (node (lf 3288604689) (lf 1053954470104891403) (lf 3288604689) (lf 3288604689)) (node (lf 401425) (lf 1116998268757737524) (lf 401425) (lf 401425)) (node (lf 1008921229322190992) (lf 7305577262904345001996) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1121531563521933496) (lf 1044943976341749798) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8043618172539877081226) (lf 102266795671606) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12685107357) (lf 9150566945342316298294) (lf 12685107357) (lf 12685107357)) (node (lf 122060489179290) (lf 7305604288900155785236) (lf 122060489179290) (lf 122060489179290)) (node (lf 3277089) (lf 1044949476047454278) (lf 3277089) (lf 3277089))) (node (node (lf 1335331) (lf 8486276978811053899804) (lf 1335331) (lf 1335331)) (node (lf 1026930679425286276) (lf 8634085138372831739968) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108474425541) (lf 6493992586751244533782) (lf 128108474425541) (lf 128108474425541)) (lf 3490133))) (node (node (node (lf 42334217805837) (lf 85765396856843) (lf 42334217805837) (lf 42334217805837)) (node (lf 1351106279510409228) (lf 8043681230626878980140) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 130305886871693) (lf 8412724223781565628506) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040911055) (lf 1044926384021225508) (lf 16040911055) (lf 16040911055))) (node (node (lf 10134659219) (lf 1117012562409111563) (lf 10134659219) (lf 10134659219)) (node (lf 12282388627) (lf 136347495596084) (lf 12282388627) (lf 12282388627)) (node (lf 5704933397) (lf 7231817308207136849932) (lf 5704933397) (lf 5704933397)) (node (lf 3219847) (lf 127555698294832) (lf 3219847) (lf 3219847))) (node (node (lf 103914386186381) (lf 119859653066816) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738356162593) (lf 8265042167208377647162) (lf 35738356162593) (lf 35738356162593)) (node (lf 105784551419033653416149022) (lf 8191093040436098662420) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3440941)) (node (node (lf 55528357404707) (lf 819740899725983772) (lf 55528357404707) (lf 55528357404707)) (node (lf 1035941177416278150) (lf 1008916274136924232) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 131407277777123) (lf 882806692101259286) (lf 131407277777123) (lf 131407277777123)) (lf 3359079)))) (node (node (node (node (lf 1335429) (lf 3424627) (lf 1335429) (lf 1335429)) (node (lf 3691372583) (lf 918820091528314908) (lf 3691372583) (lf 3691372583)) (node (lf 128107132035269) (lf 1117004865827668044) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835915977) (lf 828750302701420570) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 253963) (lf 1026915279751708683) (lf 253963) (lf 253963)) (node (lf 8707709976289488486540) (lf 8412697176895033917484) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449862223) (lf 1103490770423824406) (lf 7449862223) (lf 7449862223)) (node (lf 1859795) (lf 7969885242734605287460) (lf 1859795) (lf 1859795))) (node (node (lf 85771907383428) (lf 136349911810076) (lf 85771907383428) (lf 85771907383428)) (node (lf 828762948696850582) (lf 8412553067204515938358) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 66526426882121) (lf 7231916387398939181068) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293453) (lf 936857586492899398) (lf 3293453) (lf 3293453))) (node (node (lf 6375858207) (lf 15301640276) (lf 6375858207) (lf 6375858207)) (node (lf 14161584323) (lf 8486511182484352008250) (lf 14161584323) (lf 14161584323)) (node (lf 123710025179297) (lf 909828289731313684) (lf 123710025179297) (lf 123710025179297)) (lf 3408193))) (node (node (node (lf 565253) (lf 10469212171) (lf 565253) (lf 565253)) (node (lf 162730942447652) (lf 9150566931048665137180) (lf 162730942447652) (lf 162730942447652)) (node (lf 120410416455883) (lf 123151745466452) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407411962059) (lf 6494001599448057430048) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1433759) (lf 918839882200645643) (lf 1433759) (lf 1433759)) (node (lf 11745452199) (lf 1026920777309929524) (lf 11745452199) (lf 11745452199)) (node (lf 5436416017) (lf 134705745363024) (lf 5436416017) (lf 5436416017)) (node (lf 2023655) (lf 909828290939273254) (lf 2023655) (lf 2023655))) (node (node (lf 85232590957989897410068490) (lf 12482723892) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1414164371814629418) (lf 1026920777310175286) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 136354476007624) (lf 1044953870201716748) (lf 136354476007624) (lf 136354476007624)) (node (lf 3277079) (lf 972886377069330494) (lf 3277079) (lf 3277079))) (node (node (lf 123705863954589) (lf 136354475212896) (lf 123705863954589) (lf 123705863954589)) (node (lf 97926681079912863791333380) (lf 1026926274868314176) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369789603) (lf 7674755343157132083220) (lf 15369789603) (lf 15369789603)) (lf 3195211))) (node (node (node (lf 598033) (lf 1138772) (lf 598033) (lf 598033)) (node (lf 8633913990596238000266) (lf 8264961094718503436332) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535388921869) (lf 1117018059967332436) (lf 44535388921869) (lf 44535388921869)) (node (lf 1957999) (lf 891800691847708704) (lf 1957999) (lf 1957999))) (node (node (lf 11879456909) (lf 126450682986507) (lf 11879456909) (lf 11879456909)) (node (lf 105564995961004) (lf 1008916274136809524) (lf 105564995961004) (lf 105564995961004)) (node (lf 5839167571) (lf 8191020978444014092300) (lf 5839167571) (lf 5839167571)) (node (lf 2007277) (lf 7969786166841337839658) (lf 2007277) (lf 2007277))) (node (node (lf 2214830107) (lf 119858981978166) (lf 2214830107) (lf 2214830107)) (node (lf 864795044787617948) (lf 9150593966940080570422) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 745549) (lf 828750302298767380) (lf 745549) (lf 745549)) (lf 3260711)) (node (node (lf 3422871587) (lf 864776894657495068) (lf 3422871587) (lf 3422871587)) (node (lf 56630687899719) (lf 8043699260418551283784) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108474179749) (lf 6494001593950499291158) (lf 128108474179749) (lf 128108474179749)) (lf 3277145))) (node (node (node (lf 112709673787525) (lf 981870490002604060) (lf 112709673787525) (lf 112709673787525)) (node (lf 130304007577771) (lf 918828887621337132) (lf 130304007577771) (lf 130304007577771)) (node (lf 130305886822541) (lf 8486529214475047567450) (lf 130305886822541) (lf 130305886822541)) (node (lf 24696963152) (lf 828759099465662500) (lf 24696963152) (lf 24696963152))) (node (node (lf 10403111059) (lf 1053967664244621323) (lf 10403111059) (lf 10403111059)) (node (lf 169328347856932) (lf 126450683002932) (lf 169328347856932) (lf 169328347856932)) (node (lf 5704818709) (lf 6125039685380314759180) (lf 5704818709) (lf 5704818709)) (node (lf 3326211) (lf 7674737344151785357360) (lf 3326211) (lf 3326211))) (node (node (lf 103914386137229) (lf 112163608428616) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115557171377) (lf 8043699252721969889338) (lf 106115557171377) (lf 106115557171377)) (node (lf 15101321435) (lf 7305658332095684329492) (lf 15101321435) (lf 15101321435)) (lf 3391797)) (node (node (lf 6778429477) (lf 7527109337371195686940) (lf 6778429477) (lf 6778429477)) (node (lf 48933166964805) (lf 8412697192288196706376) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407277777095) (lf 999900282413105174) (lf 131407277777095) (lf 131407277777095)) (lf 3391851))))) (node (node (node (node (node (lf 548869) (lf 3260783) (lf 548869) (lf 548869)) (node (lf 125905692565667) (lf 864776895999770652) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933703852101) (lf 8634085142770878251080) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407143526599) (lf 1044942875756363798) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 112710479093893) (lf 837764092583575563) (lf 112710479093893) (lf 112710479093893)) (node (lf 130303739125901) (lf 981879282807242796) (lf 130303739125901) (lf 130303739125901)) (node (lf 1062963875027648652) (lf 8486529217773582450784) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 811091) (lf 7969786163542802956324) (lf 811091) (lf 811091))) (node (node (lf 7748434236364146507923) (lf 100066027552796) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307581975) (lf 1117012562409111604) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232641470535) (lf 7305649320498383061004) (lf 52232641470535) (lf 52232641470535)) (node (lf 3547567) (lf 1044953872617635888) (lf 3547567) (lf 3547567))) (node (node (lf 846764701413179532) (lf 125357748158536) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 106115490054304) (lf 1008908577555513402) (lf 106115490054304) (lf 106115490054304)) (node (lf 14967070879) (lf 6494019607249497178132) (lf 14967070879) (lf 14967070879)) (lf 3522871))) (node (node (node (lf 1204363) (lf 3424633) (lf 1204363) (lf 1204363)) (node (lf 127005875298467) (lf 85767679016988) (lf 127005875298467) (lf 127005875298467)) (node (lf 1044953874296258756) (lf 8412697194487219961932) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 136355080093896) (lf 6493992588950267789338) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1187979) (lf 119852807651339) (lf 1187979) (lf 1187979)) (node (lf 4228259887) (lf 8486511174787770613804) (lf 4228259887) (lf 4228259887)) (node (lf 13893198023) (lf 1103490771497566246) (lf 13893198023) (lf 13893198023)) (node (lf 2007269) (lf 1071984265669754916) (lf 2007269) (lf 2007269))) (node (node (lf 10256777044239291965458) (lf 109962706092076) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1107986125593821334) (lf 900819986669961270) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 103972048137830297584173128) (lf 882806691430170636) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 3260687) (lf 127556906319946) (lf 3260687) (lf 3260687))) (node (node (lf 14966579355) (lf 15033172054) (lf 14966579355) (lf 14966579355)) (node (lf 14161633475) (lf 900825484228100160) (lf 14161633475) (lf 14161633475)) (node (lf 123709958062240) (lf 1071957876316946452) (lf 123709958062240) (lf 123709958062240)) (lf 3178821))) (node (node (node (lf 4630683653) (lf 12214919222) (lf 4630683653) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 819749693805723692) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120410416439491) (lf 1008926169741606996) (lf 120410416439491) (lf 120410416439491)) (node (lf 1071986469458690218) (lf 7969741125347505913888) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 139277) (lf 109956800512011) (lf 139277) (lf 139277)) (node (lf 4362477615) (lf 1008908577555300404) (lf 4362477615) (lf 4362477615)) (node (lf 123709085556937) (lf 6051198665889813790732) (lf 123709085556937) (lf 123709085556937)) (node (lf 25233924214) (lf 1071957877524906022) (lf 25233924214) (lf 25233924214))) (node (node (lf 120409073885339) (lf 704564) (lf 120409073885339) (lf 120409073885339)) (node (lf 103366643826858) (lf 1008906378532274230) (lf 103366643826858) (lf 103366643826858)) (node (lf 12765570287405265141786) (lf 7231799298206673846292) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3244315) (lf 7969885260326791331908) (lf 3244315) (lf 3244315))) (node (node (lf 123708011454609) (lf 6862963500321660567580) (lf 123708011454609) (lf 123708011454609)) (node (lf 125907840344261) (lf 1008911876090413120) (lf 125907840344261) (lf 125907840344261)) (node (lf 15772442787) (lf 1044957169273520148) (lf 15772442787) (lf 15772442787)) (lf 3178833))) (node (node (node (lf 352267) (lf 15301927012) (lf 352267) (lf 352267)) (node (lf 24741897609229) (lf 864785692092792876) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436448781) (lf 1035947767908483158) (lf 5436448781) (lf 5436448781)) (node (lf 7449927727) (lf 1044949473497317408) (lf 7449927727) (lf 7449927727))) (node (node (lf 936845490254913676) (lf 126450683002891) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 3691421747) (lf 1117004865827602484) (lf 3691421747) (lf 3691421747)) (node (lf 6107586579) (lf 828744804203675660) (lf 6107586579) (lf 6107586579)) (node (lf 16510730462) (lf 7674737340853250474026) (lf 16510730462) (lf 16510730462))) (node (node (lf 2214830093) (lf 12482936890) (lf 2214830093) (lf 2214830093)) (node (lf 35738356211743) (lf 864793388674187322) (lf 35738356211743) (lf 35738356211743)) (node (lf 696397) (lf 6125057704176870785044) (lf 696397) (lf 696397)) (lf 3162411)) (node (node (lf 11476983971) (lf 981870486713958428) (lf 11476983971) (lf 11476983971)) (node (lf 12027736550504854511682) (lf 109956934828104) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9003074083391570215076) (lf 8191102048734865047574) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3318163)))) (node (node (node (node (lf 286739) (lf 3408241) (lf 286739) (lf 286739)) (node (lf 1026915284114751620) (lf 900805693018800156) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912455614661) (lf 9150639012831959007304) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407143297191) (lf 1044943975268007958) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7526974222789667537028) (lf 94563637493771) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 103915728511117) (lf 1053936877918912556) (lf 103915728511117) (lf 103915728511117)) (node (lf 6376005711) (lf 9150639026026098540640) (lf 6376005711) (lf 6376005711)) (node (lf 2023669) (lf 936849888569327652) (lf 2023669) (lf 2023669))) (node (node (lf 46732801122309) (lf 10469670940) (lf 46732801122309) (lf 46732801122309)) (node (lf 101717107957927) (lf 1117015860944044084) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215151126) (lf 828753600296828940) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227913) (lf 15570763838) (lf 3227913) (lf 3227913))) (node (node (lf 4228128799) (lf 13690912844) (lf 4228128799) (lf 4228128799)) (node (lf 1597507) (lf 1116994970223018042) (lf 1597507) (lf 1597507)) (node (lf 53332690018337) (lf 7305703368091958116372) (lf 53332690018337) (lf 53332690018337)) (lf 3473723))) (node (node (node (lf 1597587) (lf 3539321) (lf 1597587) (lf 1597587)) (node (lf 1035927981061849222) (lf 1035913683047972892) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 50033081294923) (lf 8412724216084984234060) (lf 50033081294923) (lf 50033081294923)) (node (lf 58830516477995) (lf 127555698114586) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1695889) (lf 100061329932299) (lf 1695889) (lf 1695889)) (node (lf 7449468971) (lf 8634103141776224976940) (lf 7449468971) (lf 7449468971)) (node (lf 16040714439) (lf 134704134553680) (lf 16040714439) (lf 16040714439)) (node (lf 8121147447) (lf 7305703377987562766374) (lf 8121147447) (lf 8121147447))) (node (node (lf 100065692762246) (lf 119858310889516) (lf 100065692762246) (lf 100065692762246)) (node (lf 136352328261814) (lf 9150485880549023481910) (lf 136352328261814) (lf 136352328261814)) (node (lf 12691900407449987481672) (lf 972878683977744396) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3195157) (lf 127557845844056) (lf 3195157) (lf 3195157))) (node (node (lf 53328528777233) (lf 16643981398) (lf 53328528777233) (lf 53328528777233)) (node (lf 42336097181763) (lf 9150485886046581620800) (lf 42336097181763) (lf 42336097181763)) (node (lf 6913040483) (lf 7969876226739257507860) (lf 6913040483) (lf 6913040483)) (lf 3162439))) (node (node (node (lf 11074183301) (lf 12886007872) (lf 11074183301) (lf 11074183301)) (node (lf 129204227498147) (lf 981879282806980652) (lf 129204227498147) (lf 129204227498147)) (node (lf 8634004080183119200394) (lf 1117012562409111636) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726117) (lf 7231916398394055458848) (lf 15906726117) (lf 15906726117))) (node (node (lf 270353) (lf 981896874993221643) (lf 270353) (lf 270353)) (node (lf 401453) (lf 981890277923356724) (lf 401453) (lf 401453)) (node (lf 1008921229322191048) (lf 828743704692031500) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 136905775325369) (lf 8191237165519779430438) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 8043492070650799079562) (lf 15435874356) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 102816283967642) (lf 8265123229802647207990) (lf 102816283967642) (lf 102816283967642)) (node (lf 120410684874907) (lf 6125012668180596998164) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178785) (lf 8191327254005001420868) (lf 3178785) (lf 3178785))) (node (node (lf 8265006124671624773776) (lf 8043555121041219354652) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1026932878649893058) (lf 9150566950839874437184) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 195719848542244) (lf 7305631311597431685142) (lf 195719848542244) (lf 195719848542244)) (lf 3342673))) (node (node (node (lf 1400971) (lf 16644104312) (lf 1400971) (lf 1400971)) (node (lf 11068262641749675245580) (lf 9150449846254446313516) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 114912724082829) (lf 1117015860944044118) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407411994831) (lf 7305658340891777351716) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 3422724115) (lf 1026940571136852058) (lf 3422724115) (lf 3422724115)) (node (lf 3959873587) (lf 125351037141044) (lf 3959873587) (lf 3959873587)) (node (lf 119860928987282) (lf 6125012663782550487052) (lf 119860928987282) (lf 119860928987282)) (node (lf 16510730462) (lf 891813893100847152) (lf 16510730462) (lf 16510730462))) (node (node (lf 103914654638235) (lf 109964048269376) (lf 103914654638235) (lf 103914654638235)) (node (lf 11732417495893667069982) (lf 900822185693216826) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 53332690034775) (lf 7305649324896429572116) (lf 53332690034775) (lf 53332690034775)) (lf 3309867)) (node (node (lf 15235113123) (lf 1116978477548339228) (lf 15235113123) (lf 15235113123)) (node (lf 927851487757353094) (lf 1035937872303784008) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 13208400242012121219142) (lf 7969786155846221561878) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3424613)))) (node (node (node (node (lf 1106053) (lf 3539313) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 8412616103305648078876) (lf 1368103) (lf 1368103)) (node (lf 128107132035271) (lf 1026932871938080844) (lf 128107132035271) (lf 128107132035271)) (node (lf 9076870067985174806694) (lf 1044957169407737878) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 253969) (lf 1008900883591462956) (lf 253969) (lf 253969)) (node (lf 6936768500368374268044) (lf 1026915279752052780) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449731147) (lf 1103489670777962516) (lf 7449731147) (lf 7449731147)) (node (lf 2023651) (lf 7305793448880598712356) (lf 2023651) (lf 2023651))) (node (node (lf 85771907383428) (lf 125354795368476) (lf 85771907383428) (lf 85771907383428)) (node (lf 135802102669463) (lf 837769592020877366) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526426882133) (lf 7969759128750899150860) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195149) (lf 972885284000301124) (lf 3195149) (lf 3195149))) (node (node (lf 6375596059) (lf 704596) (lf 6375596059) (lf 6375596059)) (node (lf 5033746499) (lf 8412697184591615311930) (lf 5033746499) (lf 5033746499)) (node (lf 6510223393) (lf 101165002375188) (lf 6510223393) (lf 6510223393)) (lf 3309887))) (node (node (node (lf 106501) (lf 3383707) (lf 106501) (lf 106501)) (node (lf 319525) (lf 8265123215508996046876) (lf 319525) (lf 319525)) (node (lf 99740291179273090748661770) (lf 9150621000632472748108) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1630361895557480490) (lf 6125057710773940551712) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1302663) (lf 1026922976333217803) (lf 1302663) (lf 1302663)) (node (lf 11879702699) (lf 100061329932340) (lf 11879702699) (lf 11879702699)) (node (lf 5436448841) (lf 1103500669115629636) (lf 5436448841) (lf 5436448841)) (node (lf 2040055) (lf 101166210334758) (lf 2040055) (lf 2040055))) (node (node (lf 50031738740763) (lf 128654404042796) (lf 50031738740763) (lf 50031738740763)) (node (lf 1531963) (lf 100061330178102) (lf 1531963) (lf 1531963)) (node (lf 16644833497) (lf 7674737324360576057356) (lf 16644833497) (lf 16644833497)) (node (lf 3162391) (lf 972885277557686334) (lf 3162391) (lf 3162391))) (node (node (lf 87046201075363972919820304) (lf 128657491050586) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 55531042054213) (lf 105558888316992) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504023779) (lf 7969885233938512265236) (lf 15504023779) (lf 15504023779)) (lf 3293511))) (node (node (node (lf 1237127) (lf 13690830859) (lf 1237127) (lf 1237127)) (node (lf 6862972516324592599178) (lf 819749695819005996) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1679437) (lf 1117015860944044116) (lf 1679437) (lf 1679437)) (node (lf 15906676909) (lf 891813892027105312) (lf 15906676909) (lf 15906676909))) (node (node (lf 5436088337) (lf 9060401236) (lf 5436088337) (lf 5436088337)) (node (lf 106114751783085) (lf 109956800512052) (lf 106114751783085) (lf 106114751783085)) (node (lf 1008921229322158224) (lf 7453151215494289850380) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1121531563521802424) (lf 7969930279830390702118) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1286173) (lf 105565330604086) (lf 1286173) (lf 1286173)) (node (lf 12953559213) (lf 8412724203990356328502) (lf 12953559213) (lf 12953559213)) (node (lf 120410617757850) (lf 7969687075554907602964) (lf 120410617757850) (lf 120410617757850)) (node (lf 3326241) (lf 1044953874094030918) (lf 3326241) (lf 3326241))) (node (node (lf 2617548835) (lf 9150359765465805717532) (lf 2617548835) (lf 2617548835)) (node (lf 1026932878448541828) (lf 9150593972437638709312) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 128108474425509) (lf 828752501456273430) (lf 128108474425509) (lf 128108474425509)) (lf 3539285))) (node (node (node (lf 80999653353768227677749252) (lf 918820090991050763) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390292645) (lf 8265042159511796252716) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306155323589) (lf 8486511200076538052698) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040911023) (lf 6494019616045590200356) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403094675) (lf 1117012563684425818) (lf 10403094675) (lf 10403094675)) (node (lf 12550824099) (lf 119852807929908) (lf 12550824099) (lf 12550824099)) (node (lf 5973385285) (lf 7305604284502109274124) (lf 5973385285) (lf 5973385285)) (node (lf 3227907) (lf 7305793455477668479024) (lf 3227907) (lf 3227907))) (node (node (lf 88521223348365) (lf 125357211287616) (lf 88521223348365) (lf 88521223348365)) (node (lf 175926223028272) (lf 8412616119798322495546) (lf 175926223028272) (lf 175926223028272)) (node (lf 12913153249393756454942) (lf 1044925283435839508) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3457325)) (node (node (lf 55528894275619) (lf 8043600157037493141532) (lf 55528894275619) (lf 55528894275619)) (node (lf 1035941177349128326) (lf 1053952271081717832) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 128108608643271) (lf 891813891356016662) (lf 128108608643271) (lf 128108608643271)) (lf 3408231)))) (node (node (node (node (lf 1597573) (lf 3473779) (lf 1597573) (lf 1597573)) (node (lf 6912663591) (lf 8043699236229295472668) (lf 6912663591) (lf 6912663591)) (node (lf 128107668906181) (lf 981896874993303628) (lf 128107668906181) (lf 128107668906181)) (node (lf 136904835899593) (lf 7231844337501482516506) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 385055) (lf 1053936877918584843) (lf 385055) (lf 385055)) (node (lf 8707709974640019669132) (lf 8486484153190006341676) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027448523) (lf 1103490771094913056) (lf 14027448523) (lf 14027448523)) (node (lf 1859763) (lf 1044943976207532068) (lf 1859763) (lf 1859763))) (node (node (lf 10470203524) (lf 11543150636) (lf 10470203524) (lf 10470203524)) (node (lf 1107986675685277862) (lf 864791189650931766) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 53332287332425) (lf 7305703363693911605260) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326221) (lf 972886383511928902) (lf 3326221) (lf 3326221))) (node (node (lf 10805829787) (lf 15435874388) (lf 10805829787) (lf 10805829787)) (node (lf 15235326147) (lf 8634085135074296856634) (lf 15235326147) (lf 15235326147)) (node (lf 123710025113761) (lf 936849887495585812) (lf 123710025113761) (lf 123710025113761)) (lf 3440961))) (node (node (node (lf 1409392645) (lf 10470121500) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 8412724189696705167388) (lf 1400875) (lf 1400875)) (node (lf 129206509478091) (lf 125351037157460) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407411962027) (lf 828753601639006240) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1695903) (lf 105562176651328) (lf 1695903) (lf 1695903)) (node (lf 16040452267) (lf 1116992771199516724) (lf 16040452267) (lf 16040452267)) (node (lf 101553310987325458780586000) (lf 134705745428568) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023607) (lf 936849888703545382) (lf 2023607) (lf 2023607))) (node (node (lf 102815008792731) (lf 12885426228) (lf 102815008792731) (lf 102815008792731)) (node (lf 1414164371814629402) (lf 1035927976699134006) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1794139) (lf 6051207677487115059220) (lf 1794139) (lf 1794139)) (node (lf 3293463) (lf 127556636950590) (lf 3293463) (lf 3293463))) (node (node (lf 123708011454623) (lf 126459138850916) (lf 123708011454623) (lf 123708011454623)) (node (lf 97926681115943860034904068) (lf 1035933474257272896) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15772475619) (lf 1044946174157078548) (lf 15772475619) (lf 15772475619)) (lf 3244363))) (node (node (node (lf 145140366835716) (lf 1106006) (lf 145140366835716) (lf 145140366835716)) (node (lf 8633913991695749628042) (lf 8412535047308448284716) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5167996997) (lf 1053968763756265556) (lf 5167996997) (lf 5167996997)) (node (lf 7449960551) (lf 7305793446681575456800) (lf 7449960551) (lf 7449960551))) (node (node (lf 14026940557) (lf 128649974677515) (lf 14026940557) (lf 14026940557)) (node (lf 97318457409680) (lf 1026930672914726964) (lf 97318457409680) (lf 97318457409680)) (node (lf 6107603027) (lf 1044916486805815308) (lf 6107603027) (lf 6107603027)) (node (lf 2007229) (lf 1044931881982099498) (lf 2007229) (lf 2007229))) (node (node (lf 15944730714125) (lf 123157516910646) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356244535) (lf 8486529194683838267446) (lf 35738356244535) (lf 35738356244535)) (node (lf 745501) (lf 7231844334202947633172) (lf 745501) (lf 745501)) (lf 3309863)) (node (node (lf 11208532131) (lf 900805692213329948) (lf 11208532131) (lf 11208532131)) (node (lf 12027664488512367419458) (lf 8265060189303468556360) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 130307497435301) (lf 828753600967917590) (lf 130307497435301) (lf 130307497435301)) (lf 3391835))) (node (node (node (lf 95118293082253) (lf 1008892087498440732) (lf 95118293082253) (lf 95118293082253)) (node (lf 103915460059301) (lf 8043699245025388494892) (lf 103915460059301) (lf 103915460059301)) (node (lf 1062963875027697860) (lf 8634103167064992415834) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 24696963120) (lf 792723698531827748) (lf 24696963120) (lf 24696963120))) (node (node (lf 12013723795) (lf 1053968763756265483) (lf 12013723795) (lf 12013723795)) (node (lf 169328347856916) (lf 1008926169741606964) (lf 169328347856916) (lf 169328347856916)) (node (lf 12544182333624451366932) (lf 828750301761896460) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3350935) (lf 7969885249331675054128) (lf 3350935) (lf 3350935))) (node (node (lf 720662262378037388) (lf 13422461000) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115557171361) (lf 8265060181606887161914) (lf 106115557171361) (lf 106115557171361)) (node (lf 123710025195679) (lf 7674593213570546450452) (lf 123710025195679) (lf 123710025195679)) (lf 3424565)) (node (node (lf 29140078338053) (lf 837755298235498524) (lf 29140078338053) (lf 29140078338053)) (node (lf 4899528773) (lf 8486484168583169130568) (lf 4899528773) (lf 4899528773)) (node (lf 131407277777063) (lf 127555698081814) (lf 131407277777063) (lf 131407277777063)) (lf 3441003))))))
set_option maxRecDepth 524288 in
private def p35713 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x179a36ac6a50da91b5e35286d69ecf01b47b3414f80da053a0a6c06d0299054e036815287e7016c1f943f580b60fd27ccc3a11f31430632a86e28257015c09550bf80ca03b40ac8138a17b171401950bb88f2134a85cc7810eef20543bb50b788f61b8a85ac1a1026142ce1ab8f6ca163196423f4f918b3e3e42857c1a3215b1b8c1ab81c8a15717741e950a980920452853c1a30b3a072a81bc59d03990fde02d83f68e9340dc3a450a581c6134a3cbc7e70f2d1d6e3ad88210f251f163cc87c48e8720c43a150a380c6032c134804100ed42860758120a13f0a7c06e82e0a13b00bc1eb509b80da069c849509983fa3dca84bc1a101853dde01883d68e471c8c12447d580de3dda052c577014a1f543f247278e4e029284ac0e50942030a849c0e50946030a801d00300f5424606180270259423e15d82e08e672024399508d86ea06ca845c067201d42263d7870a8dff01a437f9070a10f205c3d287a306f5421602c84170c0a0fd2841c45709a541a61cb9068822f014408b50818f621ef641987bca0ff01bc15b80c288a301c42284ff9814a3fe4091445580e2115283ec0590572030a83dc409097d41de0ca806520ed41e605780c105bd41de0798307201d41d601b807aa0e702bc170507189160e5c837c40307c141b62d084d68e571cac052506b815602f416f50698c5a10e2833c70f0f951c8639080a4903720d440d868ca0cb105426b506387320f42830c04f0229417e1b982e08f2b20243ca475d814a1d740dc504781e6064c033833b060e04e4823905d8e761d1a3b7c7e70edd04be02b812ea0b7015c0d4812ca0ab015c07a90548f5720843d5505983c20a7282bc05720ab068409647b98f321ee2829cfd92031400e80180a4a0a3012c140904f83c2082a826d02706f5412e063807700be41263878718a08f03cc090424586760912409c059102540d605e9034a08b019c1225043847a1d8c415477d906a1df2820c0f7030d40fe166837aa07b03841c19028a0771e8c36587a5105d1e2e41a878aa073033c0c681b302421cec3a9503790121db281ac0ab05c140ce1748fdaa0630384170502f8f9e1e6438f43ef80b612841cc83eea05b013c08d502b8ede1f9c38e502985720b82803c06b01ba0a2c8035027904e1e7a812c9511342043448d5023857208aa810c7810ec720543b147d590121c9a382c7050fa9204e15c88128fbf20d43ef501f882e134a80ec2d306ed209e41488268e531ca4052479b85d20bfa3c4c3770f361e2280dc1c50711406617482fc8e5f1cbc419870c8e130ba43845017894a030a806c2e920191da61238723814a1c8c3b4476790621d9a80ac1db0bda0882809c8210eb540463a9870f90421c3a098c0570261403e0528ff9024d403617e8fcd067d402e41b8788a0130bf47ec86c68efb1df417e471790661c5a7cbc68d1f2e1faa803c04b011940164198768871b07141c650038e4220c438a46ff8f72029437f872a8e4b1c9405247b390421eca800c3970a160f9a7ffc0711ffb127c0614ffb9ff202927fbcff701491cee410873a9ff31cec41087249fef1c9c7d181208e6f20c439b4fe7814a3f9c3854ff590121d227f9c19302411d1641987448f5f20c43d7472390661c8a37ac13b0e8a1bd47f8c72301493fbe3a781b48ebb3f9c3a7415180da0542095c0f502551cf639e88090eb93fb639b88310e153fae3a88fe990661cba7cbc83710311d7e0388f968df71bec3af47fd906a1ff210ac75f014a1bec394420d841a007410a415580da03f40aa4fe790621c82409c1df04551c0e38188129fcb08e433f4fe380b60e641f94fe1803e00c41054fdf896611fa3c3c06d02a91c1e38387868e130cfc3c4870910461b1a7e6cfcd0f113eee0f481eb0d4520b61ac8fba8e0b1c144164fdd8102121a7edc2ff1fb320947ebc8350ef91c0641387010f3e0dda7eac6b107ba14327e9c6bb0d4a0ca436b4fd19f3600ca3cdc7090f353f3e3cd8785906e1e127e6c8370ef53f2e552856115153f26173821f0611207640e868c9f8f1adc3744fc5838a16aa3ecc8370fb13f0e1a4834b05ee09623bfc8290efd3f06016802f0b913efe04081c303053ef60f782bf04b13eee0e0808103053ee63488f789f6f0af412c47a789be139c378c3bb002a1e9c41886f089b31944222847e899f133c05784d89f6b006c01783d09f070e847c14fb380e2129c1d084549f63045401682109f5f0d4c1a64fad815602bc2c4479190621e427d5c3570dc53ea605780bf03953e9e02d83ee9f4b1ed47d1c8090e793e861f88f9f8bee18043514f9d816a02ec0194f9b83c607943514f9980b6129c1f74f97895211527c2c4011f093e5602d86d30d720fda7c9c6d10a793e462518f8f8346162236cc6b90db11f86017811c83a720c43f041cd83a602ac0e646db8d4a1b6a7c6c6a50d6e1b5a7c5c59f1f13128c26b4f8781c20e0c1704f85891a001c280858d07be12fc3d788310f8d3e0e03884a708993dfe038839b1efd3e06250805b081e0e641f84f7f88d6127c2264f7d86b61b8a7bdc6931ef30d643714f77857e096a7bac1e704ad3dce36385cf1ee320943f6c8350fd93dbe3498f6d8cb21b8a7b5c0fb020a06027b4c4c5099a030a7b3c105029d3d9635786c89ec70b443404f6185de0d7c19e4f5f85a209b27aec21f0479) (ReplayFast.packedGroup 6 0x40c3c351e580a6478e2ee8210a3c3014c01945c18b82477e36086a2a3bb0a940ec8263048d476e0d280fd0265473625391cc9ff706347fd8124a3b30a44171c0dd01210b7617180ad05b9475e3bf879ea3ab0bc41a351d38116061a8e8c5af0b9d473e3f387ea823f16bc37e4119823e006c08c51cd87420fc28e5c5cd23931fbc3ff43d986021a242e843cf879e007c1ec51c781be02428e2c04d08e60e6c1e851c38116051c0c251c18d3a178c2f08053073a0f428dfc7e90ee146f61288faea377020c24151b98b7219128dbc1c5070d46d62228550a33f051c2a948f98b7a00ca478c3c7090d239e35390c091bb16f42dd803291a7467c47c88dd11e215f4473919f11f22374478857d11a546ce34c8550a3630b3c13851af80d2019c31a51ad86a61b8a8d5d02706f146a60e181bd0185234e48091a911a5469616882709203111447fd1a70aa1151e271854691bb156c46e48e791fe1bac35486b711ce240446e85170d9220943fe91a4a353159c46e51a78d321baa8d2c06900ce18d48d1c65d0dd946861288646a33f158446e519d84a20d1a8cdc2e9068146660f08258a32f01a40339192a32b209c3ff51938b6218da8c8c06b01b6030a8c7c01b041546364168359018601ac0c1518b873210447d3468d8be21fd43465189809a023a8c3c33b06e1461622884550736121a8c1c50b10423e940935181807e03248bf88150e6e1c528bfc16300ed45f6153837506d545ee3538210a2f316fc3225177854e0dd4394879706d545d60658461008601ea8b9c0cb08c2010c41b5171807a0ffc1f0916fa112017a8b6cefb1dfe102c77b4efb87fe101477d516b8576129433c516980da16042be80c30042053a8b3c1a501fa05328b2c6590909458e2a58f66a22f01dc88b81b4a2c306641838120a2bf17741eb515d81ee067c0b5814ca2b70334021846500f5443e327910ea2b305340a881050aa1455e16f80c109a54556024811aa17b039416f45c78b8e42f2305c53f0b11181e303860b0d45454e2988334a2a30e941d186a28e47019c156833b0e45453e2d084cea29b05ec371514b89420fc214dc2910535452607282e0a28f104c1f8514582b606ca8a1c48f0e4145062cf81d0a27f1774314513d86fa1b8a89dc305026144e601b840908ca017c89bd04900f144d60d48132a26719443254fcf9f9e0dda898c6710dcd44be2dc85e0a25b0aec16d512b85760b7a84bc057212d44a605e81c8a24f0abc392512585221b8a891c5a11f25448619d81950271447e14790eca23b0e441ef511b8ca60a7a88cc1b500f2445e38b8750a22b0e7c1ea5113895a0fda888c4ad07e9443e2dc864aa21b1cc438c510b873244262568fa6a20f1d0c09d50698e1e1cc439d906900bd44162b181b4a2070ba419e510188ca01e287fc3d50caa120a87ec4dd219943ee2508fa6a1f30bf47eb879d06ed43de2cc81b4a1eb104c7d350f38bfa0fda863c5dd218d43c60918fa30df143be06d81c8a1db036c19250eb8bba1b4431450e9852a0a4c37150e787323e9a872c03107a5438e3688538a1c31a9437150df8a16049a7f7c7211fdd43762cd84d6a1b713ec088505d8246417409d47338e661be286cc39907ed435e011820aa1ab17ac1fb50d3866e04e2868cf9b0425433e257839907e1433637e877aa1970e441f0429b88f6024214bc29b0dc20a5a864c20b03ca192a863c39908260f5285bc7c7097d428602580db052605ec04650958ca21b8a83dc5dd07a941de016811ca0eb037c23c8090a0df194c14e506982221454091439f873e0e74351504b80960a5423e8090a007065c390500181c613427d8c0f502593e863688626864b42dc269431d863a1a6c1924f958e1e1e4a3f0c01f0fc120de03190028e131abc38447a789ca1e9a41ac05b1f411bfe24986fe848b019c122483381a641ea418c06920d120a6158907690431254800481f80c6412a40ec6a51f2920660278fb0902b0634850480b80b64252404c18d02452016246906e9003018c83a413980ca04e203dc06300f5091e03382468277019409d413d80ca04f203bc06300ed10de0348436886b01a421a407980c601e2124c067049110e603484388ff720a440e47ef90521fba3b9c8350ee51bde41086f68e632084398472190621c823ddc83110091e9641887ba8f471e943d147838f4a1e0a3bcc7a50ef11d963d287648ff3205440047f5902a1fe23f8c8150fe11bf641b86fc8fd320dc3fd47e7906e1fd23ccc7990fd11f3e3cc87ce8f5b1e643d647e58fce202a274c80909d11f7640487e48fa320243ee475590121d52379c8330de51ea641987a88d1b207c34646fd90321a32274c7d109d1005637e80148df31be400a46f78dee0052379c6f30029431619d8195055a0daa861c0f31fe542fe0c590bea10b1284842502380b2408a7dec06f1f793ede0378fb68db31a9436c4f8b81c63e2a226c071089902560358094812301ac04845e38d4e178a115c0590455113e038844e88a701c4229423380b208ca117c059045d08b602c822c84630164118425f80de097a12bc06f04ad0966037825884b701bc12d4f7580de3dd212ec06f04b91b4e35286d287e3016c1f8413380ae04ca047c06b011d0236035808c812701ac049412d80ae04b22f0c6a70bc117a635385e88bcb1a9c2f245e78d4e)) (q (ReplayFast.packedGroup 6 0x36b61838f3a9b57016c02c8ed31b0710347684d719eaa10347ab4d6f9ae2016c6c18db51b7636ac02c8d7d07f241ec11b8d6e9b07016c6b88db91aea166c6db885f0a2a21626bac3f925a535c61fc80bb0152100c2028d711b8a370c86e8dc69ae30fe46ba92d307fe100c6d68d8325aa35c26c1c059046e35fa6bac3f907fe101420180591aea360c6bf932d1b59360e2cd8daf00b241ec9854d7580b2360c6d8907b046e35d29a3c0bb0152134a9a2c15b22194d0e36293418dfa208a99fc7b50f663e8c392800902454cf62db85e2a67718a431385b70bcd4ce605c80a90c52195c16f53378f7a1d6299ac5af0b994cce11b8ea0a663135c6e1532f816e02a40e8532da0f608dc6b84c97804a005c35383d5192d4cae79784051e454ca678e932787fe3c5283dc025002e41ea970d2df25c10476010801702e6047296ac5dd25a94436031803700f21c6438a873b0e4208740904e2182c6443267bccf71c42057c6814cf782c6056467b5325888a1912991c28f05b54c8618382b11ff54c7e32c808b090d4c761cb8434a6371df4412531983fa4062819d0330d954c5e10085d2a21b01e48868110a5df0d549775315807a017c1de87a90e193f5626e8fd49b57016c20184091b554c4e20184091e214c4632b8faaa61f1adc36a530d8d760ca436a530b9b0208dc6b9530986563e32432c4bb10c943e617390f8a60f0b4c1bd4dd38a0a374a8b8c39122e13abe02d80591cdf39bc11d8eaea60b433417e530383fa4c068e892ffa4960bf26f7c2391bdd4bf635b86d2a5f708e411b8e869e0b452478252f98f520eea97bc2210e7a049a97ac021002e046a979c37325d54bc600b80230caa196410951d386b6474a977c14703014b7696e83d4a5db0a2496c52eb817202a417052e986a20e22973c35907114b9642c856110c94b8e435885307ba217a970c0591d5a08ec73652df847208dc73e52dd80b6016496dc5b70c294b6614686e2a5af016c11b8e8ca5ab005c0118210a5a702ec05484d6a5a31c443da840307be001c02f517d831e45f2967c69d0d4207c2966c25f04b24b2e17892c986a60d22963c1a502594b161c883fd07bd4b0e3d587bea5833e741f852bf895e0fc295ec60524414aee33785bf0c214ae623992b78736113295ac6bf0dd14ace15480cb0e49152e2a58786a0573eec11540058676099400281390006003c81540058e963fd43b7871b048a001403b52b186aa1b8a957c545027940ae152902aa55b064c0798126a557036c0b6808ca5530ea435152a78152029c1cd805100654a962a68f82a5470aac11052a1838e132c2d4529f818646a406f929d86b64a6e0c1818701ee1e1a94cc4ab0c7a0ea422752978fd21dea94ac12d064d4a4e1a891d4a523253448b810d13394a3e41d928d90b204344214d3f9ade35cc2828d3ea123015c84847d780b208b401480c28fa720943f685cc8d170d4437146878d7a1b9a2e8c6ab0d890f661db83d909fe1a1c34585d124960bfa1ecc7d30fae1fc43c183d8a5170edc944c5b10b994a1e35f86ea86034a1c3f885cf0d061a243638fd906014a1e3c0882b06024a1634286c6a0371b8480d5283888a1212935c5b724d54a062dc824d0c8d472e2d891cb0c6149fe2d887eb0fd218c293ec65f0b6a18c293dc35b0cb2022c14e4fbf899602047df86e1090549e61e183cb0065427600d909ca4ef07ec1668274a4eb3ae41ff8ebaa4e73aa475e862d1d8d49c63f78810a4df1dfc17e526d9dca34cc1328ef4a1ff01c4035802b003243fc240526b8c361782934c1fb0ba5499e014822aa4cb01c403592650842107c2405265816a029c038806b0056006493280b5014e01c403586552465499626b83d50901498e17d86a2a4c3131c2d5525b80e201bc887806b00560064328925aa4bf1624376525d9aba35440ad8ccea4b7121424184c707a949663c1882f0d91495e035801900de00a4108829ea4ab0d5c929c6a70cae1b8a928c06b00de0a7414b86570e0d493e3578f72a49b173c925c7f10f01492617382fea47b0d64035806d2479491e0fc900985ce4022922cd5902b6331a921c8270d8d49062d885cea47f01c4036857d0aa948f60e28182907f20fc1ac885d80d6009c00c806d0236061241fc85d0ad220fa91dc06b004e0064036811b02fd48e62fa86a2a46f0d5c035801900de00a47d5917b053d1fe612183410c661fe43c74707803200a4108430b86161c1c3635235851a0b7a383c707105d48ce26b8482a463009c00c811ca09300dc02f9049100148be05980a705bd34160af8d04a45b0af40f3822ca4573fb4090522985724882913c04d012148960f681ef0d45488e03382a50e5148860ef822ca43f471c1ad808ea28f0e648a3521d80d21254390521b85620674392521988e21b8a90bc38305b9485607092138346030a908cd9f08123662907c4af07e9483615b82dea41712842695209856e09dc903c1e104ad48162e992039ee21b1a900c5b10ba147fe22e845919a547f68ca8632a3f719fc8fcc70310552d862d785b516c145be8b783dea3ef1934328844ca3eb1f1400a46d786561b5a8f9c0e301b633628f8c03708ba01e28f7c545086940ae1328077205641128f6c19301e604e286dc04721b547ae27d85288e5f102c27d872f00bd47a607580f319851cbe3978110a3cf) (q (ReplayFast.packedGroup 6 0x10241e88163019e016c02c80571d9238047a180eb031a1174245910c8687230408e8039068601cc0b188971c1a12ec02c805b1da221c411c90d705123bf21a1c8c110ca0d0c08e810900b6341c0bf8cf71a6e12ec43f4d078dbe1b846c78ca1227a351a438c05b00b23b4411b8e9a8687016c02c8de90686344443882391a3d21c602c805b1a221b7c37080b9015244f416d82370512341a432c8c100b6219478e4343823a058c6f488970dc200e405b805b0042383425d8eaf029a0d4c1a188711b923b9a757c05900b63b4405c80a906b60d6411c82db1df938360c680cf017202a488b887f04c20d64674c2db21ae328244bc11d00b6015c6fb8e0919d212ec44b4de9816e02a4010801702ea4d3c04648978dc202e402d80570046058c43f835506b6095c44b8de91b9309941338eae91830fe405d80a900b6015c460818d031606446e48e0d1e76235c2be84d69e7723040c6805700b6327408e810907f21b8c7718c99030e20ea460c3f9017602a446084d69e371cec075881504361bda757c6df00b6435c79d8e829a8f02e4054932299433d6402d8eae9183047408480a9002e3c6c460928d1942487c41d80b90152016c00b802323a60b7c10592349943016c1fc80591942329c6a34ca187f208dc6a3805b002e008c8bd8ca09183047408488c1030e3c46771883a9183047406780390ea21c5c1fc80bb01523c44460908300f148d67ac8eaf9d5e446611b8e82a1af005c86b4f3b817202a489e82da91831b7c370805b017201646948d110472230468f4f11817202dc054805b00b200840ab816319ee34440a6823906a20d4c7884f1b8b16033c77181b49e230b6c68f4ee3a51a0472710c1631c41395603381db0de5388606480789b73120c1e84db58e621d1a6c8c1632231363e00b802321d2082a6b7c03f019238826a3c6e3193302ec054847b09a5325e36591f90cf9230689e9148823b016c02c8d47023a4bd46be411d9a8e016c08e8c971932366c65686e31182005c011835b04164b5a64cc0b900b64bd46c78c99227a35ba6c7d1491adf08e46c74c979b2210246a3805b25ea36d208ecdb91b2200f42048d47023a325c6b783f9017602e4054805b00ae008c9948df71e7637640cd84d31e36395c22b86590ca211ec24a80cf04b234a477182ab106e099416f8eee9b73351c6dc80b90152016c11c82371e0248d474f4db9992e36442048d4707f2016c368933926c602ec0548db89beb09a403d4dd98b424b4a6c8cd47023a325c1fc805b1e22438c7a44d7f8b6e17826a5c82b0d95351e6b78c97023a0ffc6a593670a22016402b8021002e37d464d8d471bc2381c368886f0d9620947eb811510861e6c42583550dc608dc9788dd89a97100c1ff811d1ade0fe405d80a900ae217c28584d31c0535062d08e54823b0fe4012801707a2008400b811b1ade4d8424c811d192e01649b48d7f1a82142c6a58dc31b0a11ac23c85a11b7e337c6b28069018e4c846d44d4b992e352c08e4d79847233326a5c3f926961b449b683f90c5217746a580591acf08e411d8d669a9701646a1cd79046e35aa6a0c3f9269602e402b8d4b26921b8c6a0934d1a85350602b8059047235026bfd369023a0fe464b933107f24d2c96986d11afe36449b6d33926d744f49754d7f80b208e46bf5331817602a4998536988064d8608e8c9725ea016c6dd8dd78da20fe429c4daf84863d82382c7050d95235e05b80210f0e0d540a7411d87f24d2c64b8d6f017602a402d8057004a005c9b0934907a2115c235847911ae366c6fb8f1b1a52066c24a84d700b6031c02c8ebb00ae37dc2d08e570dc604746d78e2c91af35bc9b083f90ada015c9b48dd71bfe142c46b4dd7a6d24d841fc8d6f0ada016402b907b11ae142c6ef82371bad235e012801707a211ac9a4934b0dc604742aa88d70ab6238a9b4cd6f00ae35149b3c50b10bd4d966cd84031b3d4d869b092f51b3d4d86201805b25ea366a9a2c40508163c426e0c6ad0d9136be0799344992f325c6d7805b1b8236ac9b0840d26c708e477e536180b636ac11c8efe9b83016420284031dae08e47814daf9ade4d8c1fc8c971aea0ffc20293611b5e08e46c94daf87f215b46d78dc11df708e477d53618ada01646c093611d994d8e6b78d750ada0fe402d805926c63b4c6be840b1b5e370476453639ade325c6ba856d07f2016c11c8d8f22da4d866d78dc09dd309947744fdb9fb61b1a9a8cec104723bca6e0d34b26921b8a6d7d3510b4d3526371837f0b4d325e97a8dc107f202e40548d4907fe101464b8daf22924d249afcfab05bd35266b7805b00ae35249ae8db69b83016c6e08db7081a36d26e0c405080637029aec50310bd3d5e7ab840508063ca27abcf1f081a3c7265ccf4908163d5a659ccb9081632ca9adc3ff080a3d429acc40508063d6a9abccb7017602e40548f1722924d4c2695355a496174a9a3c3f9268d32de9a58cb6a69302ec0549348a6a70df47b682de917f0b4445f4f59858608e47574f059e0a3d629a8c021002e05e408a534f86a605329a6c37d2291230601080170229224e46082d111254d2e01280170d4e0f529a4c47709a54cb605c80a905bd4c2e0a390dd85e20d2279dc0bb015211b42694d6fa5ea35ba72cd2590f35371e72c84031cad36e626986550c5136c64128fd72491) (ReplayFast.packedGroup 6 0x110c322487f90fe270c0fe89d290ff07e40fd89ea863701c402b831b06323eec35183a900651f4e3e98bbb0a2e2f5a3e9c5130a362f0a367c1df04650e06128829886871a5c348869d1f760b6e15c822c843b09ec026808c84331aac2d787d30d8d04769a086c68177015c05d805906860b6c2028de507f2100c70883ff1c0a08746f740bb8686086416d811d07f202ec05484d707f20ffc446840300ae01643678de31c264b54368936d1bb608d46f6411d8686086416d811d070221fa446c0572696326a1c0c59b0b420fe402c8057070222340c88e171bce225c11c8df0911b015c02c888c8703168402b83f900b20e04446cdcb1ba2225c11c8dcc87030ffc1fc805900ae22341c08de11c0e225c11c8dea8703015c02c838119d6338c44b823919c9223606780390b16364422b934690ff0fe416d83430d9e015c02c84031c26378c83d82371bb51b3e02b83ff0806380a1a1c34304320b6c1ff84030d9e22347a686d107f221fc02c8ecb04724db477c488d86860fe46ec92e5023a0b6c1ff86cf068603ac10c83f9017201642c5859b1956033c6568ecf0472224c4464cada6ce0b6a655c0591c82398444b82391c9d32a60b6808e994f1b0c29c46cf868608646eb834304320b6c1fc8025002e329c36792dd25c5329e1fc85390685328601f8d90993f44f419a4c9d82ca06d264cc7010d95182e2cd860a91af15340a748c1831a03547fc48bfa08a1dbc9114897817202a43689149267218a416f86a71f5522360c680eb111a1cec3a981b50372058c1b991491a39224e2c5818d019e02e405480170702223439d8753036a06e411b815706e602341708ca921d23a02446c86522c23ce243fd34b1969205627786a28687205416d8403080a21fc10c85ab111a0d0c781488d80b208e476b487f85b60ffc20283f900b2223416d8815023a224c9b3887f07f210141ff8cb7017201641c093490dc6225c45f8e47229208e472948bf917e15f446b48bf821205fc41d889b82c6056467c489786b24a3a43fc3f905b610141ff8cb704323d3c9a48d4910fd224e40a83f905b610141ff8cb70432167c44993491a92217c285887e91270b6c1ff840507f20164446cecd26ae3bea43fc2db0806101405c80591db208e4782481587f202ec05484d705b6100c20283ff1e96016476b935907f241ec9994381817602a485d42198432033c06880c705b6100c1ff83f907023bc47768d1b10fe39321c0c219019e031c16d83ff080a0fe405d80a90702134c26b881508f2350478b481599fe1684697438180b60b6c2018219018e34b40678dc7195e02e405482e105be0e04892421985b6100c02d805904324ca475f8f2d046e4b54747421985b60ffc05c80a900b208646558eb9046e08e47458eed05be45241468faa84330fe410c821d25aa4b8210ed349269602e4054935f229108661fc80bb01520864793821b88d6134a10cc2db023a016476280571bfe03ac02d932b00720fe40348493072e086439c8dd91cb620540c68f1b043a1c9210cc0571bfe016476286f3043608647fb81991e1d21960cd850b02450b6e1fc80bb0152016c16d8865111a224c98988969127016c43288931e45225e8368f1c9127016c43280591d76005c011823723c63a32446c05700b621946fb82db07f23d5c78f92d30b3e4d74790487fa69602ec054801721da11e490f486590ca0b6c1a1887f25aa328243fc34300b60164438ced504723c02432c2db00b60fe44328cb91bb21c72432c05b023a0b6c4328dd7075d21961a1805b07f202ec05c80a9004637648b68d7510ca326426986550cb2194412c8871112621fc44d888d076e14547a3487f80b622fc28a8ee91a7121c60e2928e90cb35d42cf83f900b621c46ec8d4910c921c61fc9123196521961a1805b00b221948b6887104723b4a438c05b00b2102c11c8ec890cb1684997471d9e9210247aa43af875e10342058f44875f3d1c2048f5286870e0c97542db823a016c1a18e5710ca394416d932d0522016c64f936a85b7016c02c8e430072340c06382db075e1c6403b826121ae08dc71d43af80b6015c6e780eb00b2390c39d91611cb90b6e02d8d0300ae373c07580591c8600e405c80b7015200840ab8cf7029a0cdc72e819905620c1c8b0873f046e1e5c71d836b06e60b6c13082771c92016402d8e4303b60aac063806307f2009400b90450ed61dbc37b871d046e200471d8457075e39948558e5e90cb0d0c02d80590472390a1a1c8c10686016c02c886526c63b42432c3f900b601642048ca110ca08e4764907b1da9219602d8ef720f63c021a1c343023a016c08480a900b23c4443f8865195a3aec989818725ae412c371486587f20474771887f08122304438840d10ca03ac979889690e3016c1fc805910e236aa432c05b00ae327470588651c1d225e02d9039060e08dc79a8f3f20f63a5243fcee31182047402d805900ae3b4470480eb25d60dcc6d6903890e3329c76a88658da24db21a1c8c1023a016c1fc80a9002e1b8436f83430b52219443f815702b2225c204887119ee02341498e2d26d6328244bc05b1a6e37a4718487f90760d641ad80b9015233a2438c6e100b6009400b88d71bd215346dc8d3490cb23041a185a90dc2047408483f9016e0094010801700e6058c41d835502fe1e1c2a684831d5e)))) (q (q (ReplayFast.packedGroup 6 0xc9a6edc3471bb61a8a9c2c1111fd606d29c1c39b089d4e0635382f70b7a1a8a9bfc1c107114a561789294a6fb07e417e537b8c2a184c9bcc4af1f4d4dde05e8fc29e8f19547a353758d4e19549584c15988e157460a5205969e157459a4f119e221dd2180c201240a13f41804a4383f2482a518ca3114854dce32e867e946315842b28a30948731542b48a42a6df4dbc9b8c5610ab231329b7cc7918a94db61cd84529c930d447248dc6a62f0b4410090f88efb3dcc41286890ef948161009205262e4da634292fea6cf492c8e853639546487c5aa4c918b6a32429b0c56514794d7e44b8346a6bb4d745da855d17914d762ac856317654d6e34f8346a6b33dc4362535780a20f4a959d2b324014d3e625855d18314d2e59c855916754d26543855915114d1e0fc826ca673138c5425333a66615642af8a2aa667311c2b28a288e031c043635203a4064a22946c2c325194cc62718c44a65f156c601532d89ba31aa991c56926454cae2ad8567184d4ca62ad856715c531e62ad856118f14c8e2ad8561146d4c8602983d4a6370b9c9a152f583f63dca979c55b0ac22bfa978c55b0ace158461252e3805a0962970c0db01194b7666a850b19b943f617390fca5af15844fc52d58fce208a969c5af0d563dca968c2e70d661bf247cc5e90bc60f3447c52c7a4162d02959d24b06054abe3508348a553145c2918bf4a547080488bd1171ec94a3e36488250fda3f5c90084fd060547261aa814723914a360d6837aa5031adc37352358d561b1a90fc20124170b9c17e4dd186aa37428fbc3a7255147262a991c38d261b8a8dcc4ab018546561a890dca30f1a642a95183a306461c50e85631455461e2b2856b1829460e2b385610ad228828bfc04b011d45ee5d8856b140d45a624f85a2a2c7037c047515f8d36379289cc49f089d170617885c0a24b0e84253844e9b8f371c37551199a8e0a6288bc2e72635443622a849f090d44061ab90e0a1db1ffc3f79288a1af135c98f50bba67617a2855c2b704bd41ee016802f04be030422a4f49817a02fc7a4504d8f1640ee09a919aa04f00bc00f811aa02b15645dd4fed8992030a7e6c2c306f53ef682686c89f6f1fa44064f75875211527acc4b30cf904762da86ab02393d5e25582bf1e913d4e35e86169e9f0ea41cd85e083df07bc0f085e29e93097c01884549a5f1aac697927c97ef145c2918bf69e8f0f1c9354f45834a03f40a74f43a6361b2a79fc8250d8d3c6e30c85b71e3535fe30c8d7e9e771ff4407867c9e7316c431a4f1b8d721842788c77f06053c163bd82fc9e0740ec1bd4ed98b623b649454efda3ae0dea77dd0270d8d3be600f82109def1a3c3714ee9833e0e22773c0230172097a771d19b1f9a406276cd1c90c6d17be1ee85ee9da3131c29885a2823f1ac408f4ecf8c3a184a757c3c70bcd3a5602984869cdf13241e484869cc31e0c17f4db19b623d9272fd1ab1ec939761e682090bcd395e0cf80c29ca70f342434915821a2452728c2b705c1393e6cf8d5d0b22368a726c1e7057a097a724c6ed0dd61af46814e478d6e1baa721c51f0a42144c5fc4e418a36265a0e7c19f039d001615380049c77014c8af4e318192445a391c1950e45044e0238112994303246504e2d81a64b42711c0632565388606781b49c2f066c8c14e13855a461a6fac1a722d11bfe06986fe9a831a7c6a0471d89661c721c0c653070101060208df499734d6c65c4e11832e4aba706c0cd22013826072920a9c0f00fc8bf4e0586aa470a701c0cd2271091615682449063124c4184e01855e405240fc037103d34e60f48d38995f014c6574cab891632aa6f8c1a711ad087606e821c9bdf00fc7104ded85763e1a6f5c653250137a607e92c69bcf037c90f429b81be0a6a400c0c7100137961a883489bc7193c8dc454b834e152a1a1c5f9068537860d391629bb718fc7de4dd9857a3dd26ebc1470aa937460a3834d8aa61a841a64dcf80ca019c8cd4dcd89620afc0614dcb846e08e47424dc9895a462a6e3c69b068d36e610082729b5b36b444e864f113d36b632b865311f922b60e285a89157077c115477185e20c7a31ac1fd0b9d09be3b8863504dd1dc64518567114918d632c82cf110509be31a88ab0ca6193c328826f110622a445688a28c6b36b43ff87ef0c6a220c32b86591152228c2d887710b9936b68cb88a90cae18d44414dab8d7a1ba2137c06300ce09ba456c7750fde49a43b8c3b9114909be329864f110622a40fd826e8c6b01a403180670c6a22b413887750ee2209c3f486c70d0618da6c8c67f1b1f197495a463580c6019c31a88030ef209c231ac06900ce18d493e865d11a61ae43744d7583f647426b8c2b90461044e27d81129a8f00b400d82109a830d241a783531f7934e6187822e9a6f077c1174d35889a443a697d1950d91347e2dc864f0bc534768fb86469a231a048fc86ca9a0f3fb402f4d0581be024a681c4ab057e190433c4cf983b64a8a674c55b19d133ae7938f330c5a3b92674c5690ace287a672c90f1216148c48e489b913634147114ce39332157c487471d88061c7265bc6c10b6e184265ad3591ae132ce938867e8a9704142a54caf84ee1774656c1e1041d32ae1c984590869326e2fe92be912f079c7db427f8bba014c107827f05061b8a449ce6f04724462446c6510b8a) (ReplayFast.packedGroup 6 0x50b2a22c5312853187436953d18a6249829ced407273a4f9c60ed3d10ab6157460e53d1989e159c616539d804a4e742ad933128522bd29ced407189e31ac26e8c850b624e1c9b18b06804b501c3e9939d06aa4ef43528349004a0d5435286b727a143362d890cca8833e5c8e8543d86aa04fc1a45439876e49a2a14cc45152231849c385b1219a2d0a9b1cb5528524d8aa1ac53126114f9e1aa865b21c14ce626f9338a663137c99853d19bb61ba2012c13f06aa1a642778025073e0e9c9e89389a7120d1a9e8d377090205b404085a90b02030a9bbc4cb0986030a9b8c56118b52d4e5a992a315414da69b485cea5eb16c497a531b968e173a982c51b0a422a1297fc5b12131480697f9200a5e70b447b1859706f5433610082e721994ace35686af16894a3e3b9879c8fa74f441aa87d3251e31449c5814728654a3e9e887d306aa4e2c0a39416a1fb322c2b08c5ca05f40bc25f4d4ba83a3d7a623c7a50e292d1e3f88d4a961b43b47884af9a8721b2a45fc2a5117d1f4e62383552716051c57c87d30ab6318a3e9c7d3277e2be41aa938b028e311c87e851709ba2c345a38c798ab62d3a5a3cfc30b6231e2586cc470fa60d549c58147277e2be487e8517168e2c3452881fb287543f69bb9232988f0d543e9938b028e2be49df937718aa315c5448c3d188e2cec2d88b4709c64c145764af98ac22be27e1c6af263531b611f865d0c652be61aa938b028e2be49f38fc318da4dc27e1c559187531b6356851b287a15645434af986aa4e2c9bb94448fa71f4c9bb8355288250d457c8c6d21ba051c0fe8c790ab63f0c3568c6298db43f45548c6d16b6080428b9116a1fb2d1c2d88fc304022a5452e851709ba4c6a7e1d28f09ee13e49594af98fa64ddca20835515f243740a392f295f34ddc3e9944115f21374a1a85170d5a2c342d88a5115763d9441290fd1f86206aa1ad37706aa323c5558c6f161e0804a1a8b5d21ba051c919544198aa315c5448aed289230f29cacb6515664e54173820128820bf27e1c2e5280d1f4e2b093770fa6511c7e1855927ce4dc49a48c3b289308042d886ad1ee5511e1aa8a9115ea0804a2282d1288551160a393c0a88743745a1920b28831e041a58777287f08fc13647d397862edc5668a6717821f4c356943d840250ee36294399ee249024d3c517134d50de9bf80c2a86b0b9c2d884dd21993d763f987651eb950ce2ad8c74a8631c9c3ee857499670b4c6599240a85f1fb4407939ea60b08041739304a49b0804926539d86aa4e72866c6b5219a482aa16c6fd0fd64902a15c55b153543f6979855b0402318c5a7920b0d6a43f2a14c6b505ce4332a13c087030d5096195930ea84708047af54218ab215845434f118b6218ca139c2011e2209caa0fc1fd2495507692087790fe5506e2b08aeea83315842ac8be8a82f15842ac8c48a497482c9259240a82b0b9ca09c20127534bfc9205087a10e1a02938d2710d014e7e9b98fc69f870d549cf8147255e4ea48cf82f90b0e3f0c8aa54118b6a1acc32f821f0be1503e7e384b11c8d50362c2843d0aa93f0e0e880ad1f85502e25485889fdb12ac8fb8454898313047f6537786aa4dda926d24d05f94b1e10092c6a813487c53e5407828e4ea2a02c1fd05ce4c02a01d15107ed45560c0915503055006160902aa7ff187c97e53fd8e061e8227fc10909fd4fee06082bf24bd4fe61698d10a7ef12c42c453f5820204ba9f9c65d1f8d3f7e2168fdea7e312a422853ef859e19fa9f6c49f08a14fae1678d10a7d33fa43d84aff95fe4f9e2b0855915d52bfe576855b15fd1b6e29a86daa55f051c1aa92aea7cb4f149f1c04d03094f8693c85e0a7bf0b4c33f53dd85a219fa9edc02d006213ba9bbd38b028e4dda9ecc3cb0bc94f5e3f3880ca70300c49c044ff875a13fa9eac5610ac62b82572caed0ace2b9261ad3d518694f469e88355028e4e2a9eac5610ac6307261acc570ace30d29e9c4a9089d4f469ba8c14a79f197437353cd83f23d7a9e5c1d90dee1dac82253c983c24e329e3c5b70bc94efe1aa93bea5e3145c6104c15a5e230529dfd0dd027e050c9df53c58302061406d8090a787007401883d0a77f4a4c44b86bf2529305660a85630ab2304a8efc6a70b6e477a9dccbdb0ac62faa8fed1fd0d8d4d0635585b526821742729c655010e394a9a3c2cf268d1c16167826c89ff1c1427f53a185ce1abc18452338ac24e825e4c5610ab62f22429c06b00e2029c05a9232817702ec42953a18ab631ea9c0c02d09de4e02954d39b068d390e9548e432742268a954d3bf25524ee29e0c559189d4efe61e8c570a3a2faa9dec06d06914eee0718fdca773302428a8c6ea76f26e42ad89a2a76b04b418e53778d6e1bac7e384b10b1202c49bb53b388a24ec625484ab25014ebe2da865f0c654eb635786ad156d4eae4a5851b128d4ea61aa8348a74f0d241a5806f27354e96036806f06954e8e2588f8ea743146c2928980a73f029c05881d124754e760a18348a70f0d5486e814306aa43749c3813f02594e6e17b82f900654e662de81f0a7170d2c1a4806f0d364e2a8afd15f0dd54e5e25d8f62a72b0b4455953938ac61564599510da21a12129c8c48501be135a9c7c2d106ed4e3615b8258a6ef069c9bb538b9f860d2c9c4c2bf0dd12d1e35686af168d4e1e17886bf26be)) (q (ReplayFast.packedGroup 6 0x46ac3635489887a1542a43c2bb2429521637482bb2035520e2be85a8a9030a8414f82d704bd51fe3238dd90c2d51f6a3282dea8f701ac0388484a8f301b40388556a8ef12542a2931ca8eb1a6434d81069dbb3b745d98567177100160658004a8e717a42f185bb07a151c63a2870c8c1b183435153b986b207140c34bdfa77215842b38bdea8df1b0430a546d8b7a081c2f141ef83de097aa35c19f0f0d51a60c3818301ee40b2a30c2f50f0d050e0198143274d4ca6121826ca52f3a4c69982671dc9475e9948aeb0aba2b8276ec55b0aba2ec273cd2970c65348e0fc91d69a2f098c1bb4d0b80e25182535ca6b1dba348c1338e8694d729ac13182691a2d29ae68582651cf1299e533856114d5519e15b825aa8cb0adc15d86469ca7394c82754358b72178ca1a946380a61782706c0431c19463e016918ea8c30e6c019545f81d6048aa2ec62d048d516e1d3844ca3af4e3c8eb9018a66313b40a2933127a6155a998c5510aa6113c0a28f9ca65b4cc49968c4ea8b305042a954578d324deaa2ac6c127ce1a8a9aac03900bd4b7e9aa92df1cd951460fc823ca89f07e480c43238646511e08086a2a88729dc2908a70a86b16e4325904f0bc54f9e17993e6a0eb013483a541594f62aac28f8a90a6ab08ec9aa53e785ea00ca9dfc2c104594e7e7758f41067638d25fbcec1046e3a424bdcbf712f54e7677a939584723b129c3c08b09054d8e350831e96e3148c5b85355a5be3ab299cc2fb073d4b1e028811aa54705042ab524f81f203ec351524d86561b52900c2f5063d467e0ed8722a1f346a4061807f25393d961af90f89e63194c1ad8c438d4e1b8a600c6a712e7194c7d5496f92e225bc28a897297ef25c428b89729373266428b89a489cb467c6eb84eb089d009601293bf03ea009428887d3038a16ac2658355071226e42724b5385761ba24dcd12b1f8d26b6256842885ef268428b89ac804b07d428882f70049262e4c589a285ef0d5417893bd0fa6475495a943d057e0bda21dc483230a10ec3af4025804a26e40fa4b138a46265a4dcc9b914e724ac28b892c937329cc4dc85b1134126e64dc8ae9166e08049274a738a2e26b44a3941512b526e6356894504023dca4c4c9890a46145c5394989950a1474538480d97ee2fc428e8c42804b009449c80250fa607d4a1a8b53151e292ca0f8a56804b07d41aa8025101a26245898bd9272a051ca2349898fa62624263880d18021a84a2589b898031f4c4c484c7101a501c4dcc55b2401262640687d30a22168c2be855b137120361aa8af5178608041689443028e3002012c7d303ea50d401292c7135a14544c440258fa650d440680250d420b94a25941328a120362d887d3004a1a84172944b10192d4e4968515124d262e4c58515135d2c169aa82fc8c6f08fc31b4af3828e155a55ccef31e5219ec7984637885a18da3d3c33506390bde17b93770de7168c2d585812351139e2d8863089cb1f4c1aa81c504050c06161865d23f61b2a17bc02304b107d63e981f5038a0bdc3618355277e080e198838683eb0bdc18082f103ea080c58284e50ab64932272c55b15e512f62ad8567166507d60fa830105e20b9417b84bd09ce156c27244e7a826156c2d88a5b0d5e3f0c279920289cb16c455c86af1eca480c41284f3103512f618082038d42512c3e941f585ee0c040fa869506aa196c37141f58d420b94178845716a616c43e9944b03ea2a1c5258a5726723f0a0fad2a3282616c44528ab505a21abc7b2943b24063444412882b105e080c0fa881b0e061e8c27284e70f4e19fc1bb86f3096a12f433183671fe130ae2ad856718554a8e57592a316712d4e5668a6725462c7a582cb531609493654792a316810c06a0382f7249a4d8c9c3855b160a0c0455053878b62156c9ce8a4f0d9620943f6928909e63f0c9c38a5aa73b16c4168939d0ab62bdc35686c510561c0c33f865d0cbe36ac5815363a6c62bcc54782011e861a2498d53638b624d8c5438a4b26723f0c9c38a56a6c716c41689363273b080498d536395d21ab4362882b0e0619fc32e865f1b562bc2926c2f7280e4d8c2ad8acf179a49345345363959a2f04533924d84022be2866c6c10c251b5e26f84dd17890bde9ce82f705e21a843e9944b0dae3004a2386d7180216c42ad8c6b09ba4d8a600cc45152231845a190cd189d1b5e583855b15e90bde9f3924d0fa60d5417882f905ee1a7c34d86a12896513c36b92c7273e156c5e68aa11802080416883b728a750bc2e9539f8ab62c12963cbc1151e2bcc16892c70f021c0c9cf524d8fa60d5417882f905ee1a7c34d924d289f07141c383892046513aa28c55b28a1513e9e88fc7281e0aec33c82df0102132c0c385ab02361b4400f937aa49b513c92646d78a621b5aa27c7d305e20b94350944b286a156c2d894531526296ca278a74a8a75144100924b12b951462d88af715722b6ca27c4dd0d6a3e5c945544b8afa467a926c2f105ca512c2d8924d150e4ce45428a4b14ae1ad437e87eb0c69513632f85eea49b16c4406d44d249a2ba45668ab505a2138c35a86fd101a4e7aa26c5b1249a2baa866c4e32199512e3e9835521c20bc434d86a1028e467c2ab84750306167436b54498ab629a2900caa3160e2d54601820105ce0edc90054478ab63212a22c6b9288950b62d8820105ce) (q (ReplayFast.packedGroup 6 0x12bca4c860f00620fdaac3c0672b0d567e02983d6a093031c82455618f921ef421b5559860a3802645cc450d4a322caac85130a362bd2aaccc8b0d4a567caac4c8b8d4e1a94ab095590a2e07f464555618d4e1a94289851b2ac1568625783f6ab3f145c587559da45a48a414f559b8d4a0cb465855999ff24cfcacbc01107bd565674982371d89564e55d8a5d04022d5aac8cd9504723612ac7c1030299272653885691391536e1ea803129b523362b185611199355e35085569137226c6ab558d866a0c82ac5c06b00de41baac4c02b004e13baac3c2ad1fed561613382651ad5491632c8f7c9c3300ac1fb46118d361a7c3084d598486356a6a6d2451a9933ee67d8e1902be3562429c65510a60f1ca3d4d4f85e24ef267ec15f19f933de67b8d4eab07056c0da558180de01b4abe557f80de01b41a9834aaafb0d441a5557b85c20a5a47cc65511f10bee018802f05f555e632a85e09cc34a2490187f30d0a3982773c29f05423b9c83f4a03aaf2280c2b089feaaf315942b48b86aaef00bc27595758aae53e42a85573977615945035359a6b24a22522ca330ac22912ab8c5650ac228b2a1bc35b286d55beab6855f0ab627faab6ca010ad22e12ab5c43d0af615427d7c5b9005e094417c91a1221e3ebc255814b089955a60378071221d0e061288353070232f614f80dd011d0bfe1a286a282170bb408582fe997732ec65e55679276256408689069977100c65d556581a645c2ab1c54d1f1d07760eb81dd05f955860fe8c5ca0131abc804555f961207ec5284aa583fa07e45524c4589f23112aaec68905f93116aae8ae90d4e30fc352877d188955763538c3f03fa2ba2aadc7af0fb555663538c5103fa2bb2aabc147232950dea4b9436a1134224a5d4f97838a169a2e6cf970b9955562c584d4aaa711e48c455518e2e01e2aa7c0d31c5946ae35791aaaa9b251c488810d132d552e3608326aa93094412a820eaa8f4a1ca4392b49e9f3d3c22755459d8a37fc1838f0ea3fb16d432f91fca0434084a28515f8346067c8af5543868a37846ed55418b7e54fe3368646a83b5074994553d85a250ba6a5c2431a9554ee0fd9240874f0e9c2a48454aa731974374553784021df274dc4051d35439600e90e4aa6b07f43be55338cda4ad2a98c6570bc554be2b4899aa90f12c4a43552d8cda4a02938d2710ba554ae0d383489d6b1af433686129ceb39d411c82371d1139d673a823b1d6906de2c881b6aa5303441528726aa4f1b840c14023806200a4011801d06aa4aa29c2c0eb031a4e12961c393086e4b0c1de55258096471aa90c6af0d8d33ce329825106960d1c34f81031be2192a588d521162233caa91c6550bd154860b18cf2aa3f058c0ac8ceea6c71a649b151f98cf212c43754e1f857e097a70ec6b3043e52726b1c4a107e9356e7b0835f0f1134062d180e30b4d33d667a815f02b2340267accf502c6387a6a7cd4f19a933fe67f8cc89aaf336c6ab815b1ac535566a9815b1abd353e6b0815b1aa933fe6a7815b1ab533ce67f815919e52c460af8e1c957b07e40fd8b1094bf47e43404a47948e2af40fc8a5e948f07f40fd8a46a4cf499c061551d8076017aa8dc231045a0c547dd5519806e01daa8bc0f3024554569278114aa2703cc09d551186b2060aa87d22504ad5436254854d256d542e28e86ad0d8a3f649be55099b86100c6dd550789524adaa82c6c30c511d76153875caa07103c1f75501872e124c1f054ff806e017aa7ec49f27050cfe177833ea9f741fc9498330a9f3069c0a654f7835204c2a7ac5d929b54ce6018802f26713c2e75d83071e1553ce3d6871ea9e3195c2f054ef86b653b632990e0a1ef035c87b54eb8b6e18642f154e983ce0af411554e7894e0e841fb54e588ce09d27d0c41f1f41538e1cd93d2a95f193ca5754e1893a19aaa6fc4450aad53762be8552a6d30b0411851698af645a42a8477d8efa1a0c9b4477d8efa1b1a7bbc0531eee084aa6dc05304255366113820aa9af2a04a6ac56114f9534e34e85530aae0ea49e954d189521132498d3051261533e53989388fc715d409d87450fc5533632890e083ff07fc80c4f3b9e7618c2a65c0531a15532629886d29ffb067c03680e31ff9531e0cf814ca98b196416e54c38c0a451aa38c03901da0564067813b28e2017aa60cd3907ee500c0188315045d52fe0cd850328bd4b1624c92c4a97b123428292c4a977124c1cb83dea973103c88554b781da062c09d54b58b1e064471054b381fa37c2397c0390e5d437e0cd90dea963037c24f846f011e007c22654af8b72191aa53d4a70f3939663568e58a80f1a6ca0354ad8c82113aa53c78b294d52ae0869248a9531a647248550a94f0ba419f54a5819e06cca51d01100bd52861ff8f4ca3f347e4363549f80b6016475d850b1d855276177835f061146761a9919ca9374684128935aa343194c8d054998c1e4efa709c1951c254cce0459164a6474c8c9994e5d8cb239727abc6411ead0e061a983808083032c02052838ca24a0a704c4171c11381e0648e06a8db195ca365177831e45da8b7c18d28bd38b6204803d00bd202671684031f462024008800322dd3bf677e879aa92f0b6416b80c2a92b19641ad90e0a9273ed496354918d7a19dc374548fa2d61bb2a46c5830b51522e37482bf27120d2c081814ea357) (ReplayFast.packedGroup 6 0x17a81ec3fd007a4b6481e8cc4a5b3033c02f5217992a332411b8ccf198e4bb490b511ba23645860ce8cd0a237100c069849b055e019c393872b1f461ee488d91610bda33246b883052bee3304285959721bd458603382af0936446c06987290df61cac3dc840300ba582c66095f719925564098511b81a61cac3dc840300ba17acb058cc1025a04c417a81012ba6477c6a38cc68f2b0abca2e47238bd61c8c66482b91ae20b8416f83572b3a195c3118329199d1c8e2f5848d01a601742f68ce109620aec33c862b19a21e4c83f80c3199601b40ed872319851e4e15880571982066418392eb06e60dbc3c987950e7656ec3934d07a67e0f7a2bcc6fb19f1017602e92d919b215e466a80bf081a102488d8cda80bb4b6466c80d30af2335402e8cc91a0e1244247848b19c2337466b81a9034e0e846608cd119860c1c8618fa319be1c44ad690eb9c5a334a683d2d919b2034c02e8cc921d601940008009198606946608cd11a0e4582875ccdf00ba3324875961585623342875c0bf0af233548758ce10bfa451c66992d919b2034c0c490f58e4a1c3c71650eba5b23364069857919aa01746648189017e0acc392870f1c5a334c1cc90f49053106466f4579a5b2336402e8cc9031212344148cc1034a06a40d08cd11986337466282b100ca164406b87250e4e1c843d987950f8e100c25f857921d6140466d961519c2585c2f58cdf083e334c6de8d03043e384ab0bc3e10722337c20f8cd2ac2b4b6466c840300ba33244148cc10342331406b848d034a330c032818919a20ac4392870f0f6617b4b04c05f000e0f82875c05d199220a46608cd1056206240d28cc300ca4b6466c81a1198a035c201848d0e4a1eccb04961507c208dc1c88cc7199e337c8758cd2ac2b20a466081a90bd6337c72386268af301746648829198233441588189034a330c03292d919b2068466280d70352337424687270fba16442bc561387f64472b04d2d919b220a466081a1198a06a466e859119b61694200850117e920a696c8cd9091a017466481891052331406b96130a1633740d38cd1198647a415883072c11584e96c8cd910523314b08c48d01ae2022414d2d919b2123402e8cc9033e068c6618cdd19a2034c2858828ac07126466a849d092a338466b83a119354d3611c8cc8a5b3017466480bd192a08e411b8ccd199e331c85e934d25b1579613b90bca237462c6694319a44a097a094c5bf0c82184a092c605045902de24d8ce080bb062405e805d244248b41188cc72236332c182823b2ba6338403382af199a3304b0891492c06336466295e501a6067c8f48ff680bb337c0c480ab017a17ac2ff86050c06338466a849b00ba33040d281a119a2330c66282b500ca033c8b88ff119a6401405b822b29d20754665824504c20b3c16f8ccc816f02dc0588c95044e574c18c812923c2331a02eccdf0bfe33843028cd50936584c02e8cdd03460492b09c0ab017a08ac0ef8cc7047633341709611999e08ec6668383024b580c662405d99aa142c67085eb03120c1409287410f72582c1f3805d001a00447fb960f856a334288dccc70476337c88d8cccac1b10547cc560b8a160f92709ce131995581e210906cac07337c0678cd1031202ac05e8c952c060c14455822b29d208c46678cc7003a00c40f581e9199617ac30286030bfe08ec3518cd519c2333424d95d522e21c3c669951d07f2100c66c934d07a23dbc16f560399be033c66880bf192a580c663823b199a333c88d8ce12c0e335430294c0a23702fc05580bd0bfe44ac1708679245a0d5c88d560783120ad424d96070a1633740d38cc323d258260328ff6ac0f4cfc7fd80672c0b003466583e70bd648b2b01ccdf019e02f40ef92bd244233542f585ff19c2126c8b891e519a5580613b82deabff0c1411555fd99b20394afdc23b19990e9e2a48d1d074d57e615382b5199a338407284a520f957de15c92290462574c66355f581c2425aaf9c48b072610daaddc0090241488e2f595f319b20af466582b9199a0b0467082a3018202b491195d50fca1ecc335862d19be335c3028cd507ca0f9c1fc83912b76134aaf9c2b9199a0b04ae155f1867604f297bc199060e002c392900f2026003c110400b8012002c97b55ef85460ae46648cd103b60c1c956c2210e7a4ab2af6c3750e421d3c3948797060a0c4c8be90c519820cdc6618ff72b5203a4aec55eb831e3342af4c5ff19bd511e07f9446abcf039466c95e5046e332405695e919aa579c11655e981c233140c680e519b20314201951d0e1e575466855e7806202bc1fb55e589161234af1ccd729ce3352af0ccd92bbf105c66f55dd8806101466c859b19b5576e19b95d982ae0532aebc18f054e1c82aeac067055a1c92ae9c237199e0c4c66451e1873e478282fd05f037157466f48cc2ab9f19ec66655cd83d2079cae5c353068d57260998cc0ab8f40c4ae2c383199d570e33d8ce0ab8319ec66c55bf8626333aadec4a9074d53f623594fcab7711ac66955b98a9a3ecaadbcf9919ad56d61aa8186ab6748b466555b18476331aad7c189026148e62fd9238ab5b104c64d525d86b601fc0c34f4b87fe100c7a54b1196224972ad5c23b1d4956a606781b2ab4f24c449c55a59256240c086891e9b7b56946de846119b15696232845919ad568e22c92c2a933))))) (q (q (q (ReplayFast.packedGroup 6 0x140c66d860710520fca303c09b095a33740d78cc10912066c2508cd901a603a430684a719ae01a4807850319b60fb466790e319bd026e0178fa70c0e3e8c388809b199220d466695df19b203447168cd32986337a41ac02d00ba20d415c90d48137181c7d18711047225b4666809b106925b666f8417082643ac66c4607835e33044b680a10326330c08181052bc220d4666802f192a0fdc30395c292db06bc66080e9024120d60d78cc10c1a00bc41a82b9056e33246688ccb0332019c4b6872501a63364aef8fa68e7b1cf467c4835835e330430680e9005e0084013805d192a030c06280e1198a06340908ff71f46019400087111986017c081810507f220d466f50d5abca3384307822c9c230ae401695fe92db404c86a8cf88f83403c18bc305045d06be0d7831719c20b0466482bb1af10c5e18b81af01fa330c032810101fe183464a87c1199a0ae4708896d19be44ec7cf8cd4a277126c7f880cf242e33124b6c1af0f82333415c8cc901fa330c66882b719960cec07f834f227633542f6896ca27706bc060802f07ed384607e8cc3035e1f046668cd1056e332c19d82b91992076c18b80c10c1a03a401790050e8a092409e862b0c5a14fc22a8cd68f8308e46648ccf0626586a18bc0fd1986065466841af99a203f4661806501fe1834074802d032a06bc0eb87c11fea44ec24484af096212ac3958cd519ba335c3e285451c220e5c19d8317087144ee0d7810101fe325489d923919bd44ee3e08ff5035e075c07e8cc3032a56fc664810101fe03a4017802d227648248cf8cd72a924b243af8ccb0a7e57c28cfc02f035e48240eb80fd19860654adf8cc901fe040489d87c11fea03a4016919f2592332c19d85430279467e64a862b0dca1a8c31f919ea41306bc0eb80fd1986019430681952b7e332401780ff020244ec39587c50f823fd4074802d19ba578c66b85451c220cec66592c90c5610e41cb9208abc7330caa4855308a955263158641233f467c665513ba276337424c9209ab42335289dcc952b42335489d849319ad1f060d781d701fa330c0ca8065020203fc3068c950e4e1f04246848b19aa335c30394e68f8300bc07f8101035e03f4661819500ca1834adf8cc903ae1c9c013802100ba1f0466e8cd9212635e289dc6791f5318f4403c6e50d451f0664a848f0932335430395e1257d075e010802700ba031406980c3094a33620d7c0fd19860654adf8cc901fe18340748021004e00b402e8ce103ae031406980c319b21284251849f19aa337466b85ed0a8a06bc40387c129c220c418bc62b2592332a0d7c0d319b2128c66e849f19ae151404d8ff50fba04ec2bb81570b1606bc7d48cc483af3384af480fd1986019430681952b7e3324af1872b0f8a1ca43f286fb005e075c66e83170bda335466f94e707e657dc66b841319b215146558cd2862f56fc66480ff01fa1834016805d29c218ac9648ccb227633e20ebd5e3005e444c66a8ccf29ee56fc66485ed01fa330c032860d032a1ca437d810101fe006c0168c95060a0c5c67c82210d46332c0eb8239259a331c66685b92a924822af1c49b092e578aaf4c05d2bd21b0409855e999c203f466181952b7e3324032810101fe1834074802f005a325435185bf2592332c0ed833b2bd209243168cd72c3a1c9c7fa813d0a7e587e3af86eeac3b00bc010802700ba1224248849b089e336466a84c121f557a6032860d01d21db48028ff51fe204f424d84970a7e33547d98cd6a593097c9648258ab7f56fcaf4561b80ba04c2b07c02d045957a6016822a8c1b1834b078ce09f4b049c7d294ba8c1b585c151802d2bd208b2304c6090c1958669648897069d585eb0a8cc8ac1708dc66350f5891e034c87a5561825a330299fc4910966335c6de933f0c5a0e4cab051ff80620fdca7395a107e612242568cd719c23374b058cc903ce332c3168cdf0832104c66d8cd323fe16341c995611065582e2568cdd0912337c20c841319b6334c8ff858d072620cc3e482370f7a331c21b81e10c5a332aafbc41721f5579e3118cdea55b0acc28585ed25595796248849b092e336466a8cd700e2202aae8c2bb018612c494355c7999a0b0466f85ff244256c2ad9c19901a65744ae9870b0e1e1ebc39b812100120044ae38ce12932335424688052baa17acad955d381a632547168cd3073e017c1fc840319aa337c30283f2aba306640698001000e000c01d8121198e1d0439d92290f7217ac4028cd50c1e3384ae3c491056a1c92addcccb00ce1c2c390955999a2066466081952ba1395602e812c874f1c2c3d7870d07f2105c20e8cd119aa334c1588391074e332c0ed8e5501d2556415d8ce1093617b41f05559874e332c66887110eaa1c2c3b3805d229242f47c3837304c233148228245031e0cdc66195d903650e9e15b95e4863701c4254955919c2335466984b300ba325421295bb0bd617b46649229057241f41a18cc700aa48b46b8822d199600b401895e7074e0c6c66055bb891a5592aacccd519a60aecaac95c71989556624680d32ab217ac8b85559891a034c6818ccb19a2019c0c782ad21e951762fe94e6a67f034c2598cd71b7a122c25f50178576405a81ec39109360ff42f583e10f721c4c01e92d9198a40f466492171af140f601e839109360ff42f583e10f721c4c81e8ccd01a2) (ReplayFast.packedGroup 6 0x3ea422a400b827a330c0d78cc10c1a03a4010802700ba002c66e8215024e0b6c670814b0962030c0eb8cd923e6426c66288c11999075e16d8ce1063633240058cdd0042009c0eb8cc5290e35e20ebc127001633740eb8215013633540d7880919810b6e093800b19ba08540d78cc1063633240eb860d01360b6c66a4127842a0c6c664809b19aa06bc660860d024e17e467082db8bda0b6a093c0c1042a0c6c664809b19aa06bc66080e9012e034c0688cd9199a20a415d82b7024e3384665873f0bda15e22fcc215063633240d78cc10c1a03a415f8cd119960664183908a842b0c6c664800b19ba026c66a81af198201742828cdb042a034c06881d719b23334060859b10520aec15b858919c2332c2f68cf9266e17e210ac1af198208541b5c19919a1085666881af19820c6c664860d01d20c1c10a836b19c2052c7fb436b842a0c6c664800b19ba04f4661809b19aa183401085ed06d61c943d9901304720884666801321360f842018cd886d7026c66a831b199217b432e800b19ba04f4661802f00ce01a44698ccb19ae12a42a684550c863d4a10ac215199a0c6c9a642158636332404d8cd50c1a0aec15b8ce1199617b4033821519f10c6e0058cdd013633540d78cc10c1a017418d80c1057a0ae41608ccb19a2333467080670332034439587c50bf2182c662836b0a0a16242ce8cda86d70dac0d78cc106360ae466680d119a20664911460b8636002c66e82bd19960b0467080670c1a0ae466680d1035e330466881990e561f142fc87210e9e030402e860a86d7002c66e831b057a332c1608ce100ce183415c8ccd01a206bc6608cd103321cac3e285f90e421d3c060805d06d63314305c375033216242c581b88bf304f4661809b19aa14fc2a6883119ad0dae18d82bd1996019c30682b9199a03440d78cc119a2066439587c505823384060800b19ba04f4661809b19aa0dac2828cdb0b3a0c5c7c78cd70a7e20c21b5c31b0572333406881af198233440cc82bd1996019c30680e9005a1f0218dc13d19860414017801b0042009c0168c95045608b4a2a85f919bd0c5e254956283af0084013805d018a034c06184a319b1002e0058cc9005a33440eb831b01a2333415c83170bd608b218dccd10636026c66a80e9035e33040eb90df0e821ee439d800b1992066c285813d1986040c306802d201e57540068ccb07ce0af42f582330d7e0c8218dc09b19aa03a40d78cc103ae437c3a087b90e76002c664819b0a16183418d900f2baa581218dc13d1986041464a80d1199a0ae4a8d85eb062d075e0058cc91c2233340688305035e33040cd809b19aa142c016822f244608aa005c1af198220d411c8ccd013633540eb8ce10bda0c6c0d78cc10336142c30680e9062e002c807431b813633540d78cc101d20adc6658cd1060e1cf486f42dba5ee33420ebc239199a06bc660819b01363354285860d01d20aec0eb814b106a403a0a5c13d198600bc016806700d2332c66b84ab0c82097c0a58454827b0c6c09e8ce105b633240d78cc10326019404d8cd50c1a03a4010802700ba0aec0eb836b0186039466c848d106a3fda1b5c13d19c206bc660819300ca026c66a860d091212ac25884a50e56335c66e8cd90f720e5c285840307bd0c6e66682db269904f616d8cc9035e330409e8ccd01a20daa09ece130182026c66a82db199217b40d78cc1032603a402e82b7199633440ed95ef06760c1c95685051c020c6c66e8cdb0eb2034c3a28cd90c1604f2709c09b19aa0b6c66485ed035e33047098835062d384e0d78cc105b633241b5c8350637026c66a849b035e33040c9860d00ca03a47fb4317813633540d78cc101d20084013805d018a034c0618cd90946127c66e8e1719ad0b6e016831b062e034416d8ccc862f0c6c1b5802d1c260af415c8ccb19a2333418b90d49c270c6cb07496d8946166c2c4436b81363354010802700ba126c24c848d19c2337466c82c12126571a18dc1af026a51d4016831b01a6034466c8ccd20460ae48a482f506420e0c0678cc4863717ac6688cdf0bf217fc4b6809b19aa338424d81af026a51d4660819300ca18340748021004e00b402e87290e56403c3cb87b90a16141466e8cdb1c260dac66690932046336417a83210da241c429c8cd7083e0c6a1b5c1af198217ac6688cdf0bfe33842fc896d0136335424d81930c1a019439487e521aa332c1b583371c9a18ac335436b813633540d78cc100ca064c074860d201e141466d850b19ba1ca43cb8ff10e8a45dc1b58139198a0dcc0ab9036a1ab026c66a81af198201940c980e90c1a403c2828cdb0a16337439487971fe21d14890833b218a055c8bb8373206e3312709c2bd1c2525b604d8cd519c2126c0d78cc10326019430680e9005e00b41828e11199a034411594e91fe21ca40608ccb0e8a1f9419d813d0a7e347422a8cd70c5a19aa303c4a119b1026e04d81af1982181c6648835860e3342303c6070c0a337a414c1af1982009c02e88288c0f00bc30383f690530394668907d060e3322303c1af198218340748489095a129c2508cdd19ae33640cd806901a63fe42508cd901a606bc6608489095a33740cd860d094e335c03487210e1600bc28183f319b61044875409b835e330430680e9005e026c24484ad094e128466e8cd719b2066c03480d3201e)) (q (ReplayFast.packedGroup 6 0x4963028124848b085466c8ccd026e016c02e8343048a12442458ce119ae0aec03880c2848b33341f4824519960aac10a8cd901a655640338725202633e4182800b00ba182c6684343848a332c0ed82ab042a33640698ccd026e030424484ad094e12bc66e8cd719c2458403387290ede190a122c23710110856666805d19be04dc25082451992085402d907f1996076c20b809b19c238241f482dd298a09841a18759200a1e54adb434385ba08dc67c8cc7060a0a2466790e10659091615c86050fad085666f81370942026c670805d00b641fc66582af1c12115c1f483f108da11dc66b8cd3092e18b41c984370f861f94335413787d2337c64a8cd5048a04dc04d8ce10686085426985ed074e115c24d82b719960fc4236847719ae334c31683ff086e42041f045ed872e0e4466b836b19a5085620e8cd307221074669803d07f2126c1f087b90e260852284d0b309a50d0e1a1868c86d7107410d4343992a08dc16e92ed198d04de1228cd507d2017466c850919ae04dc665806f20fe41f4664805719820dacb0a86fe826f33541f48cd90a12335c83887b70df604dc66482ab19f217b437f83052b5e330209bc607047e33541f48cd90a12335c83887b10f7a091466f805d00b20d0c15c92670bf241f4326929319c201b4157862d1062330c37f81371175181e2848cd719aa3364303868da0523322303c3e90556556437f450999aa336424680d3048a002c02e807120fa332428486071996423c6708cd12ab257548098e01060a182e18395c88c0f0174975907e8a13091402e807120fa332466a848d01a6142467082bb01861e4c66845ed891a034c6689559060e57548098cf88a13123420180d307d20acc11b8cc7199e0e0c6628cd1031e1a3466595bb2baa1eccb04424581820b7c24480c10016017413085ed0dc209f41468ccb198e019c0ec82371992333c7c38cc5030e3344067818f006a0ab439490230ede573412285088bdb030417083f1992a44f466743e98c0e33242f58cdf07d2423c67085ed19aa0fc48e6860b19b238247c0916505b9182e1f48e5119be0fa48478ce10c0e33242f68cd50bd60fc48e68cd71996182c7f18cd28c1718b42598497007a10246de92c30b9618921f8c3f90c0e332466f83e9211e338415984170832104c66c8cd307e2017402d907f1996336c2f594e719b2017499f858b0b32074466243f1895a129c66e8cd700d21c8a1f4c607199217ac66f83e922560b7c67080c105460adc2f68cd5228e334c01e83f11f8e189a1f8ccdf07f2105c66c80d3092256ec10ad2d904290fa63038cc90bd6337c02e82d7101633641f8860b19aa016c1f48ccb00ce0aac3918cdd095a386406147238826334c8b090f487d3337c209805b0016017413b907f00aa0fa48ff8f9c8c170fc43038cc905ae202c66c85eb19be1c8c66e860b1c8e579a305ccd9091a0fe40698cdf0016017411b8cc70bba09dc6698ccb0722019c668921b0f66182c1ef43f18c0e332416b880b19b217ac66f862707e233543918e4687e317ac3038cc91016336402e91cd07e212b441a84af19c120d666e8cd7091601a40698373056633440ce87290f2e087c1b743f180b60fc4061480b8bd6337c02e809b19c217b466a84a11016105c1f8c02b07e1181e2f58cdf057248a49168d710c0e33648a482df06ae0a7c32b86252bce10847e946078bd6337c9168ccb00ba20d467082b90fae181c66a911b0e46337241ac2b90fae02d46b880592ba1181e15c81250c0d20a67dd822c90133334663868d856e5802321c2df04c21e52317c835029914260a68cc28a0f12341fd90ca867333842558cd709623374201839700d207540698489042e077c0f38cc719960a9413191610e521c9445f876f0f6647741ef83e10c5e1424283868d06723342092ccdf23fe049209ec05d095a04f415c87c10fad04f62568ccd07ee00c49df95c2806b333c01a8ccd05720ab403395eb019e0c1402c805d0626190c6608cd9027a3fecac391e900da426c40592dc827b039415c805d0912579483e813d19c100d615680672bd6033c18280590016017411d8ccf19be331caf681df0912202401a805f1052334c02988c0806b122402c800b006a00f466988c19a16530c66b849319a920261ba870b10121e4441ac33722f920a61fc83ff2c06335466e860522212026005805d0e161c443c88755218a56a4aec8cc28f8335c40728cd90e7b333c321c30506260c541878cc12b663342306c49b055203443068ccb00ce4d3466d84051a6e33441898cc10a0a0664acc460da45a4d321d2c5b90bcd0b6e2fe9147193619e431083a50c9e179a04dc2db0135182e28595608297063c0a545f9858217fc3eb457981c61294b03431b873256b216dccdf094a325407282bb05b60c6c26983a7999e03949a99148863717fc66483f9083a334c01e8ccf1bda331406792d9074e582a16dc2bb01ca32548b5914912e60b7a10ad5c51989075e0058e54835f064490e414b86ea06e2093c0e5202d02e60a58127199a01646648ccf017202a464a8237198e0b7c146936a829704f402e809b0576424a09ec00b00520064015807119ae337c2498cd50bfa105c960412780b24d3204dcccd0472571c664400b992a00bc04d8cd5027a330c08181050016122424d84990926338466e8cd70a9a) (q (ReplayFast.packedGroup 6 0x3ada66ac2d31de9334e38193728a33158428c4ccf9f764efa28fc65125611466667851f0a3229c430f861d15162a342d78cd30b261a02669c80f0fda18d45254cd18aca2732667d30512710e1e1c386ea874b193c1d2451f8a3224ac28f8521127133361a88384924f0bbc40d451f8a22249c30f861d126624d416989251fa62484a02891e8a33147c28c8a849997010c1dd94f300f1332610087ed1fae331eaae85ce998b0c5434e94de998715342414cc18842133a657c18d03692c161748b0483d316e418a8655074a4a0c0f0804b050207a264ac5ff26d131a635e85810cea1b9a633c3c72a450e1e1c38385290e1ba222ac4a908a9054e0a68153034e1542631d1511f4d307e00e9076978b02b48944b45805a00c49e188f907a92cd648c899f021a253a581c0db01252bde24c858f0a020f7caad852895271af43754a45893e11324dec40b296a404496c49afa1ee3fac86d49a781da1cba4cdc49523dd26560c180490301239612193ae91c7194c88048c181ee053a45fc04922c522ee06d8049011d223606082bb056e347241ac64b053e12ac95c48318afe5162410c6512649204e34790b2901700c412b825d057e2232404c809047608dc71e48099c7208e471b47e591ba17923e1c65304a20d4c14f47c19db608dc75347b79602293c6ba8b028f2b465494980fd245a0c9a3c9c6c705a6410a3b7c5b70c364f62341c6830d521ba2346c35b03011a0e356868d0e461a0c631473f8cb20a5c15083531eae120a394c487090611561cd84548d07197433b86750d0626e4365882b0e064f7a341c6ad0d5e2d1447188e518d22f1494385830186071c39f89b90d5a2e4447288e30d5e2d14943858301861aa43658af7104a3f5c341944f0e511cfe1a8919525260bc41c494971bd21cf644b954a8e531bac2c188e311ca2a4c9bb929f183e15ac51a46838d5a1a0c365882510561ff438186310c6619f4216824308b62a4c60f865923751c8e35686ab18cd1bee2b48a128d1b1ab4355866d18cd19ae0388059058246e2326c49f08de1142321c0710952484a01dc03b1a4a34341318d188c17131c24345138c1626f44d18513135d18be0d3940a8c5b069c3c3460d85e25182305c60b134e266a305c5211c81181e4c689910a422652301d3bf0c8d17e61ac91b68bdb16fc2dc862087e31aec6f4832087d3196426943a78cae179a1b5c65d295d0d0e079905c86732cd42b38b3a862f194c128864a862b111489941e9811a02b406f84d904b1075e52285690aca315a09ec6510cb21f4a05cd2332782315a05bc0df011902a632c938680bb123c0ce8720807700ec76f82671d1100ee13482651cf500d606b9142801f0134685400b8006002606e827b2419000e00196170006028c01a80a700ba334415395f9199a336439e800e8007000c0058cd5006a02bc0048cc9007612442458ce119ae0e848798cde807700d466c80e51af1002601a8009198e57f40058cd5091e124466e8ce10c1e04f2005c48d0936126466c8ce101723372004c1df006a02b41168cdf257a17fc05b8cd48007075c6608035018a02bc6688199001633340728cd900123324183823719be000c6634009801633340048cd1001f204c663803b006a1f040eb8cc101ca33640cc80c5204653a466f81e91996180caea870f2ba5002e004823b0472002c66381df1991002e01a80ad047208ac664400999a200d4054800b001e332418a806700d2332c66b81e70012334ca658cc72bfa002c0338ccb03ce01a466b80350152532c663873d2bf508562ce831680130c540048001060a075c6608199006a031410a8ccd01ca3364204922b00bd085618a80651986019c6658009060a075c6608199006a002c02e821523e633141ba812120721cfc0ab87970c5d085666f821524590c5618281d71982066401a80c5015a1c84392874f0f661cec19c873d062a3334669823b19be331c95e922119aa17ac283433983ae33040cc8035018a002c02e8cd923e603946628ccd21860dd48bb8cc32bb656a218ac0350152029c0058c950e7a3334667830f062a56c40ef91e0801f0c140eb8cc119a2066401a80c5015e08dc11c8cc719be33340728cd900070ce439087251fee1c2c8098003001e38b402f822119a6100c2f5914719a90ce601a80e519b2075c66080c500ce00246658121195e3e8c66987111c59091628d8521176d08961fc8f98826f127c1b5409b8b363e2201ac137269a04dc04d82c119c2570404d82c119c204dc01a823b198e337c66784170842107466a8cdb19a640f430641258b3e0c5a01accdf006a421466a4035824a04dc01a8d372b6100d6092809b0582338415e8ccb19a204dc01a8cc50476331c66791230c19049604d82c119c20af4665806719a20a8c0608137044a091466b836b19a60e44092424599c2332c0338397024b17ac24d80d10016017411d8cc723ca334c1ff83e10f6604b439281991981026e02c813701a201740928cd91ffe335c034824519aa124c1cb823b19be026c6638ccf19c248844558313055217ac6688cc103321c943d983e110420fe42028cdd19b657747c94245824a336402c805d0942030c0158cdf0c0a105c8a5412599be04dc09282158bfe570a092c12519aa04dc161805d2b9e08b419c87d6826f333466f8137042a33641228cc90572) (ReplayFast.packedGroup 6 0x16bc374865d0cfe203c3f686351085368635b883880174b9400580bb1b424ffc19a4da18016454c05d4d178cbe4f72437c3552615217e24683de908f14fc09d4839866a002a287c35f1a2e3d821bcc6c30669043e355865f1c21016e173912280b30d6c04586590541015e1ad865721c1008604b805e802f07f42d7942f0b9d002e42c88430176488c427800b25ca043c08683f900b2015c2c580170a2221bc42f86ad1b82137441787a3004215b4423805b293e377a02dc05f0e221d5441c805b00ae143c0508499036a37dc6d08378908f033c0688fbc8a1f017c388870f0eaa486c1bc850d832206d2010c5111b8220bc3d188230fb21ab42c5850d0a1e211c1bc8377031a035401048479072162c02c80570332368418e949f108e16742cd83651c7e3afc067848d1fdd005e2c583f910de005c42f4da180b2015c183831d108d005e02b86ad0a2e37ec00b818d1097033c010d4a30369005e02c8fbd05864d42005c0bb2446008400b800b1096217c08d85171b41212e911886e8017144402c8021002e21bc2b4855b0ace4b9442f811b1076218442a8e591af6131c425800b0b3a4bba911d223017548a62ce86eaa4473e3429892e4a43b13749a152178cbe19f2909c5bf0cda3d4a904c8210d3a46d28ffc05127c546f632991bd0d2a1b8a8fed16701fa476c0d29294a3f71a8c1a2950e9eab0d449d283868e3b1ad45fc46158e3a52847aa46118d3e1a6c3508615280218428f7d4f71c8d47a61e39578a0df04149e25003a8224f5c33f4ef1a3d219f22dec5bd03be178a72bc5211495353622e88009a37061c3708486954b2a94aaf40d981b2353267dc06d1cad036667d816302b233b2065c0cb1a5a036468d40cb819603347784d0787aa0f4432a933c97cb159c5f2400dab32003468345498a9212a4a2d4fa58b2247ba7c2c06700c601a468a44e389c62ee26e6c6a31b4f13b427580328c1719643054a1d99d228726cec1930a0a3e926cdc5ab0346168a08bd061022e179a636c6e123aa31b4374445f8fda1ff4944845f24f9366635591fc9b2f076c15582469abb0d4c128906e9aa312aca5642b380de3732005cd5d1b46367c159800a8deb019480142b3856610646d242b381a6123c1fc8da10b1a12fc3e5870f1b4a104caa78d988017367c1fc8d9b1f0a002c0e5c2391b19002e069848f07f20acc25f81cb23f61ecc005921b1b2d002e0338063001636220e5c58b01c2142c2b8856f1a8a415c0d080e901fa072c6cb8d5102ae0ac403286f485671f2c3e487c70f661ef48fd850b1a8a415c01380fd1aa201940cb872105460accafa8da7095651dc6ce51fb87f244746cc841f1b493e16069848f1b4216347c284bf0f9647ce387805e9abb35741588d969c9f140c7c04d5d9b3e393c6d1848f07f2357406b84bf0f8e1f2c38781910e4200041fc92d8a3df122c06b81af216d44ae072912b094a142484751e988b218c2829d0530d8947861a88346a377416c19351b98a46148453b51b78ad6159c50749658ad626324acc95912ca145c4ad519fab0a000a8bec6e9290e1baa8bbc067054a1c928b5d367263145962ad8a3ca2c707f4582516189564ada8a1c6bf228315f4375513b8ce6191a897cc630c2d43d609a90f49f9f347c1e386269c3b0d7c7e78e1c8e531b843945129834e0542891c6af1fb544863369178a237186c99e50f5a94e0de2875c3c70749438e255844ca1bf01ac14b50d9845a48b415c8296a18f014c863400582be001286ac999021a25224d1cd010392169a48ec9a3123a04344a9433f86be0cfa4f4c56113d1432e17490c583fa4ea2845c2e92751282eab985690ac2282a842c69f05ea4f82840c6e10bce0e94a6942ad85620ab4754507d8d3e1a6c35092251c9a387c30950778d361ba27c3c18b1f0d38e628f8e388f2b0bd43ca5071831651c24dec03d137941a6220957699e70d4c679505d86b24dfa821c0672a5140f60d191409f3b00b47ce4f938d3a3e4a81bc65511e100962e5802483eb172c0fa5029817a4fea002c1950009408e249931ca02f1164af94cdf81ca337a809c48d2c2540462c58682a01f03948964eb58b7e3ad20f2c1e529e9401606394fea00314049624ffb82b252da45dc17711753fde327912e82ab06940aa4feb81be554a13fc1e104fd3f46075906882870d540a1432385ea0c8a7d4c35729013e7600d93309f2713aca2b498b9626262a737c351271501f603e8e6e87df3e641f784829f1f036c8c44ca981b632a2317c54d0c5d3e260278fd09f0f0324ac14f818326545a7abc2652a31086e24f821a9e9715343af4edf857e19048cc4edb8aee074c3a743af875e10147a54e89a6263c7273dc655098e0f1c23f4e5f8596199c33f4e55858612cc3404e418aae05d42414e399c721f4a71ec6b507ba16bc10f85f29c7319649584e3785863842716c22d245216f42f14e1983c2387a70bc6b91e364b6c99e82c11155384e21590d9085107c611381f09c2347ec3634e098cb246b2700c35f067e056472f4dbd810610ea6bcc21f1da9349630c930c9a33340426985a29a1b08049804ce18caa11041e2848499bf129426b46ef8b0e154434c86ee9627337c28e8b1299bf25fc28b89808ed3019c3b44cdd8b42400266dc05107a9074607081d099b30bec8a84cd78d4a1a2a19dcea90676)))) (q (q (ReplayFast.packedGroup 6 0x3ffa007c00b001d2dd600594ca824f002c0934b2f80165742596c00b286d2cae005945491bb002c46e4adf801653ea56ec00b2a8d2b5e00592a89583002ca4b4a7b80163ff20a1c00b028529e60058d0a9437002c9bb4a1980164f9a50ac00b21f1130600584c09423002c9cd4a0d80164e9a47cc00b11f127c6005927893bf002c83f49c980164852464c00b2321203600591a88e3b002c8c645098016426a272c00b2125030e00580c289bb002c7b44033801600ca19ec7fd0fed00964bf833d004a28520d8c1b1207d009619e802516f21bea1a6c10d12810cf6012834d0d4a0cf471c8bde869b009419e86a50e3a285c1a68a0d0afa37421a6c6a5142e0d34506438d877225f21a6c57d1bae4ec42724025869a28541a6880d069a2f7c53c8e43067a04f41aa855b0ac22fec60481470d5a50341c68025180e022c9ac8183075a4eec86b438d8a12537c8ff84eb07a90d3619e88c9069a0e3450889c914f613742b486fb143628642be85170b624a1c4f88fc313bd27261a985691392286ca9b89de94f7194437186930df615f48da438d871a0d3600588c9067a0d541a68a170d2a1a3c9de943d27124ddc29c86f380161bca50bce090a3e00921a6c33d06aa28342be9407028e512c6eb8eb1069928362ad856717b9232638e8569142d1c7619e855b17fa4abca2547099f32185a1c6c56914190e1e8d98e70867b2b0438e833d071a0e1c5f6870916f22fac53d926714e24ab45f8824315ae0ba4100926f0eea1c12384c38717da0e3419e8ac10e3a1c245f588c914f7159450748c9974e1a949228a7105a223245f88ad704025072464d24514e21114328909522422f9c5f78ad70b5e0ba41008add0b9e136c3f68e41101e12cc7b143878e3a0cf45bc8387142914263288445272213621c3c00b071a0cf453d92ad06b21c745bc86b70ac2301446483870652142253dc70914f628562b48561142929ee3848a7b0ac22eaa56ec5af0d62510253dc709067a0e34352924514f2158453b8fc70cba4f7456e8cc9101d28462b48a108e131c745bc833c8a134a54595445fa2b215521c6cb75067a2b0438e8bdf0afa0e345ed91b715ae0ba422f94ef2a5a29c46868bee88bf43145f8438d8ace25f219ecac10e3a1c241c6845f17e60cf4284857d165914265f98b2d250e2cbc17792a116ee2a4c6068adf0b5e130c37585090dda1a6453d865d29ba46d409a87f9181d0cf65f9833d165b1584604433d97e60cf42b48a1a867b2fcc8a18baf165e0d7c5968a7b1202303c19e84dd17f124062be8900867b16c4121833c965b15f49228b278d1e1baa592c377047e0b0c93d49278b62249a22fc70908be48e42b0953515b920362b08bf488bf1c2438e838d0afa2b7c22f86eb101e204434c86a90dda1ff441391b50aa21974362842d09ce203256fc57d0a72168a22fc4b3234619f21c6cbdf071a2fcc5ed845f0e3a15f456f92870a222c9c35786c510561c0c8db8359038a22b4259868105860e221c6cbdf0e3a2b7c288857d250e1c245608be50ace2c94357838d15262f8a56fc57d1659117e384871d15be2f7c2be845f0a222cb68a08d190d3245a222fcbdb17e646dc2be8ad72a6e1b2c538882510560d6c3f6870315262fbc22f933517e2118c329867d0dc619743478e7095bf2f7c38e857d0e122b045f28567174a2b7c8a18b2495bf1abc1af91ab035a169c5498511071a2f8a384c71d17da1c2453c8bed0afa15a450b85391f2d1c265f6870914f31584602470995822b7c38e8bed0ad2285c8a18c0b175a2cb41af86af05d23f6c38487012356042409a82d1035a1a3453c4b7597da159c5f04ac195822dbc38e8b790ac22dd25bcc57d1c8d2dde347914095832ddc5608b789e0b07f42d782e725a23c12560d5351581406e70f86e88ff716fca3f471da37a1c7491587fb16de2fb456b8be924ce29c480d941917d5406e80d855f141d406e10082e906b243849568bf124de1dd499482c320354ab61ac94cca53f1944a9f529595ba507c60352678cb24402915c71d0d4a46f43fd8be916de2fb45d38ad705d2157c507924514e2080480c878104024c045f793a917e2194433692948ff7156c4c1478d8ca2448237dc55b0df51c76933922b265d0cf6177833d0f1a1c743fd522ba456156ca9a8adaa4cf499c5f652958eee1fc47af85cf047e16b4323526797e648e6a9a8ad6a4671964045829ea457156c5fe522380160e1a898c69928b6152489851c9a36e472208fc4dd023d486e06f84d2a37b46f48e4cbdd0ab62f6a8dec55d0ace2fa2506c5671419454e1a991bca24709449ad8316a19b203c9ee4dd19bae472431d8dd09df71a8c2e3c00b0b8d3ac62758d511ce12b6656c851715ad39c62be86e69cb319cc3744e51a07e4ff49ee436b847e0daa6fdd4a90dd537de2228651236a15547bd84ed0299377677d903e9b9715f42d34da18ca61b8a435d46b030d219e0708e5090c3089c8664859a88e04b2279c5b528990e362d785d1104a1fb449384f3266902ee1ac838c8017002c05d485589723442427c6530c8d002e00592e490870714973483b9b9639c411d8eb08017210c42c800b109e07142b4883a909f21642d484c70ace2152421c8590afa156c43048399baa08dc6ee400b907202ec9728da1299202ec005883910ce213c30e886b05a6) (ReplayFast.packedGroup 6 0x31529bbc4bb242d4dce2b08bb488b749f422d9216989b306c2ae8c4ca6d754dc52b5359978a2322674d43b0b624d640f983ad0c6d28a62b48ce8943f035c9c241499452287a013c027029141f634a907c9eaf031c7ab4b4580522d120dbc0d7036d23e697588f890c3170c430512386a6448a81ec0e320793e760178f9ca5d716ec9754835906a191a1f8c32907e10b6e25782da9fa302f4a4547e3832e1f8a716c0391fa1385e30c8e1685730ae47164b45803a2d129b3c0d52bad00d60c880348703194c1c0535ba47227020dbc191036d46e632794348a4b1494a0a4ad7a74a2b5a279c6b109e518de5fc86372665396e08c8da509fa278c0b2816902c2396c6998e2f178a3c4c0cf88c88a4b510c8dc852515114d2e32a85e2a37b259c28b89689ed31a645f9498d876e0ed44c64a27944e157c61d4ddd8ab2159451c4b39967215a42ad89f696732ce42af89f49b5f2d5c36349fb93f6157c5a84b5790561c0c4dbd53927b925ee59e856116ad249e35e91410d5e25ec36288251bba156c4b589b7125e1e2c6d786d7124e2f2a6eec6af0d8a20943fe878b1256259c8de89a105de36bc12183411ed22ee24bdc6af0d8614444bd8a730b5606b46ee4b85970a15645c34c79a696158463c4c51a82e31429a9c5371e5d2ede52b85691389138e2718bb6a67f07149dc80f72a2141be351924f20dd4cae0a392ef22aa03e41a44917933a15a448b52958ace4a52578cb0b0ac22bc2609c6bd18250b8e14582e29ed7386c7b5948309dd33a62b3890c982719dc3094a418d7a450228dc95f0a42146c59b4a1d99d228742b5855f182528be51785610ad22902517cc530aca28ba514c5591441278651489e30ace2782514c5690ad62b8250ecce91452287298ed48f0711386e5498583292213725afc6ad0d5e2d2258ec6af0d562d7a506d01924162c720a4c353005e006c56b8a0d0496052406146118d2a184267fc5b50ff133f667f951f19fa386a90ad32b182f305c2ae8c4897a34c7459e4b5b97a215845de4a2394462d6a8decb3d18b62a2c6d78bbca1371aac99f4c2fa13646f4617517ba24a53f42134b5ba42a28b2572d3d515c90ce68bd833896832d6c2b08b40a2f7158c2b08b30940b45ec2b4856714094b5e96b8b3b967615944fa4a238ad2159c511457f837e15fa9a6c01f01194d261a88ad6a6874d0c598856b13e94d0e2b4856713e54216ab8908518a14cfe35686af16954cde19885f8a6630d4435e8e6f17ca1bac37482f9834e0be268ac433048601d468a4b338ad6157c5994dfba28237ea997cfc520ea4ee2992cb390aba2cc296bc56925ad4c762ad8b50a63337a430683268b4b3c4c2d2530b8ace4c162ae8a86a5ef0d6c92952f1a84250ac9a452edab42444c37352eb878a55e2972d4af221e19c422652a9a45a4aa2149c6570d4e0f1c37182930c154b768c78fe1041613bc7cd52db8d7e46ec94352d19582071c964c35707114b16025804f030d4b062db92db07324dea95ed221064d27a64f489e30aca2bb295dc6bf1e4a1ba4160832698632f6c2a84c19983230c42b38c5281f703ec96352af815a4622954c22d05720a62950c2b9217915fe2bf85a8a52b14849784603a45a180a5e3cb830a362e1a122c245178e145c5dd528d8572546a8acc6bf23aa225c8ac5279987e156c632526f8d7e376a89cd139135148e64cf85171355312e2ac8561189530662b08563183148ce4dd8521133948ae018801f041d48562b58c16a3ff006c04851bd8ace31428dbc995012254428d4c03104ad46461ac81868e7b0bc439e518d8d8614ea39ed19525263d1439e517d87324de25cac55b0ac22e52514c55d145145e64a28517128d35066f48d4093d315a44f44beb89ba2fac0615169a50e12c495a515985e24a1c19385831bd204b41a7802d259944e628b899c8af715a42ad8a388893156c5cb44478af61544ab588ad088e112489c512f9bd20c9a87cc22728dd435e2588b2ca13f19dc33a80c2a137158c2b08c1680bb0a9c02e509380fa2862842d5710ad228fa83fc35329353ffe11a93a0941f022c0c1415d82ba46aa37dc6fb141e15a42af8be88cdf19bc95d84a722f11c2638491789ffb489412e4fb785e206a40d39619064d3d767ae8d749f130d4435f9287256a550c9494f698a86464a7aac24312a13c968fc86e89e231fac3f48f109e2b1af45d74f13815e02fc0e44eb182be207a696c13f158131b635f8c6c85230a4414392e702da55f2695c2e92825349e6968d2b08ba11646934d2b9e2611946954d2d9a5a3c942308f149cab0aec1c44e418b0619e43764dfb8f0e376e2c186ea90d721ac0c24dd78dd64e8c3744dd18f0e54426e6c3310175369e72a931e9a33482c92481f31a1704246044cfb85e243746f4958c981f08045824c0d8486197c9d78fb727b9302e99c83d28f1b11143c64c09a3a64a3402c4c05858601625fec77d17f72be44a84bf986b648ca5fad09f05312fce34e86a1225d2fc632e82d31c210d361a6890a97df02342404bed8dd64fdc3744beb838e16aa17ccde1029e0be46ed4be79f2e1bcc2c184e497cb15f46fd42b381ba024a005c00b05652f8e0058cfa97c3002c6e64bdb8016369a5d7c00b1ea92eb60058f889757002c8be4ba7801642123f2c00b0fc9190e0058642968b002c5a24ba58016)) (q (ReplayFast.packedGroup 6 0x62c079813b0e92365a99dc9cd0ab6273a63bc56117352d9e5b5856116cd314e2b38b869897312c63b855b18a54c9e11f813519894c962ad8a7e906320c40614cfd8ca233f24c3c6e30b3611b42a8438d92fe0e344c3531b883a16aa79acd9b039216aa1ffcf3508160ffa989ca7909053cde2ad856914693cd679a84051e6d433e435809101561e1a7a8c14709d6112c2ab43ab8d420eaa79ec53d1969202e2e2880b1e9932f665e829898a33144599cc4f0abe28ca36bc6d716653aae32891331d561912671c4c70ca2121a612c56518490ffe1ff8f3c9923338c2b4855b1225139e2738c910c613d3622191329a3b0fb42df8d1c9e8318a47324ecda19e32d2765c3b5076e29f2733c62119c9399629e93129ac33b2c7664d5f8b56169c07284a309a5354e73384031cc900167838e351dd63d046e280051a79246610f891899ef33dc1ff8cf50006357c0ad8d529abf357c1ff8d60930b2614205840d1e9933f623f91cd0c29264601783d4930b3d442048f5a92fb25f425c898481b3036411b8cfc896f12ec25b8990a627390c79752fba9d23254a57527f84863662902c05307a530ce9a28c32a3270e9453c910e9d9710342058ecaa2cb3aec2018ebe9d673e642fe8de29d570afc12b4e73a5f63acc11d8e729d430144a8a4e9d9d42100c74e4d13846e39cc68982671d553b5e307920e9d1f3a342018e8e9d9b3b342048ed6a2af1774a6d4ed39cda343c1338ea89b0710146c14dfd9da6100c76b43079e1a37f41838ec29fff18046314f1f9d9a0ffc769427784ee4f2278bd27f24813bb601c803700053a5e06781b89d131444205840522da08ec74b4e5b8946169a68cc0e522ad33a67449313264d339679684031e450eae34f83aa98eb44449079280986730cc78b4c518ad24592626c2bb0cf130ce1ff8f1e98574b543634a378ac615742b58a3698434ddc2798c20983727342b58a7c976b366c8774b83925e15744944b6f94c6156c5304b4f969e279c2ad89e2969f15a42af8aea9667281c2af8bb8964715ec624855f145928862af855d144127ce59989f30aba27da4e2d537138912f625e932495b30b043744a5d94ae158452e49f993f2157c5a74ad3831e3fba565d01916312b0e9c9920494a330ac6264a3f9836159c2b08c32941301bc035829e8daf15a436b49bf937e2ec42b18bba937f15842b38bb493773144a0b9432855f465c2739193055e4f2a4c9c35f203925e663a855f147d147656c85230a3a2ba24b0cb6f0a3a2e0a4afcb5714952566361862692af15842b38a80924f292c2b08a509237158c5bd4849a8362c22399cac30ac22b1a37cc35f067e05648d546d78ab62822331d34d090113c6a73842289c71b5c27141f58caa4ceca914015802a0bdc0fa401583ea1b0c4ac81f5002a1b0ca67917909d31abc923437b904a3f5c521410ba61629f2022c5652a5d005633181f522f21abc363882b0fea20947eb86c305ce402492481f3002a4a4432b80452956262c88d9411133d01163618ce5121e446c278811d1231005635786c7104a3f5c9249009008a0b9c3fe85b1232e480c0fb837b0ad2206c085856b0abe0e5437c801509d21eb428e83ba8cc707d48bc81f50d5e1b1c4128fd72492055c173920b06f64bdc27c899c86f7011436388250ffa16c48cb920303ee206c07883950e66436a0fac1f512c607d435786c5104a3f5c331837b126d198e0fa89790cc6246c35786c5104a3f5c4d094ab12a1198e4a889a10d5e1b1441787a3104a3f5c68c856713250dee521895086cf07f490541f583ea255c3658825105e1dcc3d1836712420b3481f837b120e059c13a81f912750dee0fa89570d9620bc3d1836712424e3c81f818f10561c0c424815727f24f7406b85970cc50d9e0fa89570d9620bc3d182d327f212cc1b389070aca0dec2af895f035a520c4ae436786b60d9c929896086cf0d9c49d466189664fe231bcb230ac22c7a1b3c5b103fa4c6a1b2c65d1b5507d60fa86610d5e1b1441787a310461e1441587030fea20947eb836505a6504433f837b0cba05949248dab129d0d96482883d260e26ec16993f90b2e035c1b383650c6e19fa330c9090ad225c20fac1f50d5e1b1441587030fea1b0c199892725ee0b74169941127f2335433f8ef30cba19844df8dab0c4d26fe20c841f1dde559477649278d5e1b144128fd7124e2494521893e93771abc9058fff0e01249e97b81f490cf01644338bf883eb07d4493891692ef24142b48944924f07d449386af0d8a20943f6924103fa4a2441587030d860ccc169867f0cba1b0c72d8dab0c45249e35786c5104a1fb492081f503fa4dfa0fac9bb0d5e1b1441587f503ea2674a0889bf1482156c4d946638cc618de3308fee83eb1abc36288250fda490431b89bb10561fd43fe9535282207d4674939083eb4fe4259953503f607d44938a528c6f25dc35786c5104a1fb494483ad248207cc2d887fd1fae2b4c31b81fd159542ae14f90ab054126ee4dd90852a6a27a24ddd39b0d5e1b1441787a3104a1ff44dd92f52a6a4e8448f49bb93764fe42cb9306a74354d46748ae4a7371abc36288250fda25dc79c893ea72325149c5c56712854e1e4a5856112894dfe4ee856915992b4e9bf8a6d14862b4a9bfd24103fa07ec5244acb9596159c5664da79b4e016260dcc1b0ac6) (q (ReplayFast.packedGroup 6 0x14e42d54255838a0d648db41ef80aa2fac09481ef0b6e095432b835705b20b5c1d39189053e01bc9e1825f256a4a1c59782f12a55095612a9182822f493c08b425582522fac0f78959228649bc0a89491256a0154a3382b30d8648bc68c8add023214e4481826711360b6c2ff890b1a263a720f7c05517d604a436182550cae0d5c16b87950c4e0a7cace953103de1a7c34b919523fa0c9a133c1191dd63a9469e8dc504ce5692466c5391abd226635f92b5057647e22e0c6bf1e4909565f58055025241e462692b480ab2fac09486a700aa16dc12a83591132195c14c82a1074e02141cec6c127860f441ce83990b82393470f86169133015412a81290d864ad494391692922210c973905d0a7a06ec00588c9018629ac466889897e70ebc5ef4b038a7a268a12ac12900aa16dc5f586a704aa195c1ab829905420e9c02693c307a23ea41ce85c084ab460c09481190d4e2fac02a89590d86096c29c93c904a907c617981f084b71b0444b825b0faa3ff40608bf292b31b041789293232a225c8fe954a9207226c48147e5947e2f7c60c845b1841015602a86c30a7a133c31384b71eb51e5631390bb009a51ca18ed20120b60c7202ac84300a917a60e2933f1ba101563618129188617a408c80550cae2fac353862727fa1a7434b8ffd0a7237149e48a6b2b49015637086571a9e0e24581862727fa1a5c02a87950fc917a662189590bd1310e42186c31886176c7834c43943a2fac7da86a70d861b8c1a8862728e6178c8e0801f2795095653595a51b2608ec6b9414384aa050a5f5cbeb14fb0d6453e4beb97d6460a616d2b522d249bc96893b097d7193c3538fab074a55a468f812914fa0d4495a916924de450c8c98673083e2faa53ec64f188527d635f92229397107c98d412993960ce44e584bd025229f400a83590d86494c616414387960f0c0a14263821e366422d82629397272c97b81289397373460a8dcd02523bcc00a89f50d5e491c35789cb0a223f142598a5f0586210a4e5d2fb260a272a97dd30b264937364fa86af248e37344abc95726b5373636181291de60054616c3591b9a15f46164ef38d8604a432786a71ef23bca554ca8f0ac22aa24fac12914fa005497d865713e94bee5728a7d002a04a41ac92fb185a15f48eb52fb82521b0c8eb8dcd838a520c68c8dcc94fb29f436181290c9e1a9c7be8ef3a6e6347a53ec64f025227d63538f7893973bcc53e4129a68604a44f086af05ce1b1c4128fd7139627d42b5937d24aa29f24fac9cb02521abc36388251fae1a9c98889f493971abc36388251fae2784173812929561a9c2b3937d2622272a60dcc690cda1af48908e71256d29be60d856914dd3f6630d93c69de71abc92c8a4295033f6491a49a39d2208ec779426384c62a02094c0151a3e1b0c1d289a325f60f1c0948626906b0d4c1288834a55f11144108315049e00cc5ed8557236a040c4034bf78b06030a4d1c015074a4e9c1c0864f17ee1444957911b143a426c363882f0f46268c29082451326146a5fbc0150d862fdc9574381870201343e14bf79a3e0e9420f8bf6a55f005499392aea7f7256468f49f593c6273452189f4a74f005468f86c326e70cb497d93fa97ef0cb497d8bf6a55f1b0c9d38014a327193c1d285b927863ed49fc867326e6095c8c94bf5a45a088c5fa4fa99f524abc12f5401a45a0d1a783c539131656ac78353fd8c4e17929fdc2dd25bd27fe2b589fea7f352bc6f1825701824ada7d0c8591bd2416c05f844f0aa92fc630a8425004902d668f864f05ba30647d086ab245a26fc5f88646816302c405380b3016a1f5c73a53e78982121a7ddd3db1f754f8e05380b305c2562a12ed37704b94f86037806b014e02ccabd53df805200ac2e453d98d7e02f479253d794364e8c46485aaa7ab166c37553cba9a655d40a680bf089d4f265818d050b5532e631380251972452c4c28024a78b129425186ec94df27342b389ca8e130b4c53741298b72193c35e866d02521c22920d3b10c913c467889240a783094c06153bd878a07d29ddc82d018547d61cb91f520454ec6339867101854d6e544856314f9386e2b194d4985b48f40e288ad1c36133498e88430dda19cc16f42e380960b8a185c6af05de0c2a537c2cf14dd28966168a3d0aba2892616c56b0abe30b296aca910ad2275a094d4af1bc6186ca7481289d67186c7594d1d87d6347293fd52125aa504226ec2d7070613742d54fcf9f9e0e92732c3331cc946f6a67935b237a49fc17b53a78c4e347a7d0c3a51f4239ca720c2cf1c21377605e80bf1c8125e66ee8978a747286c24144c98992336a9d0c8150bcd4e6e00e808c934745042be8dcb0d32268c0cf8552935b26b47094e679cce0092840c6e12102179c03688dca72712ac3734d558c961914339920699eb1afc190905b0dd52b66972839b221d22fe67a8d55000508ce56c8232917722ec45f85aaa6ff1f5437453779cb2095a9b9c01f003a19cc3388257089a192a9a7c151034e1baa4bec58728b112de25b897c9ad3467c6b44815873e205290bc6ad0d5631c2614d34f0ab6159c6144fdfa42e3f7c697534d8b5e17c29a2c3ad096613624e3c9c70ad2298299dd33b0ad2157c54344f189e211fa993c66d1b552f1e19f93271ec12e4e11f8cc48a432f1c28b852117252ec69b98bb08e93) (ReplayFast.packedGroup 6 0x1fd2418c8130dd63f442c1858112c11fd60788be5169d03c654087f5283e03c496b47f593d203c6a9a80f1070a204c8a08b4e872b2a042d8883081e32a0407883950de31bc4a9b85650ad22a22378c9c505ce504c4e8856113990e564f480f1950216c41c284570b962764a9b8a230d962be499d8825105608140fb857d138e1fb43c587f515262edc6d88fc31b9e4a241ca84f501e22a1437884f31519276654085b10c56172c51186cb169e20942be87fd1526377422f842d234618c2418d3ad13b627644f189e505de20c2540d53512a227a45408384843b0d4484a868f0d2a19446f291e127121bac37481a71bea190450d81c7274611fc10e8388950324045a749f9888a448a4fbc9f90aca15644fb4a6b948e2d3a529c02f029d29465ab8a9c94530bc48ce49eda4de4ec495a41b193da294c0d88b0a931b2d5c527496594522594487438d931a0e32523d5372675288e53991392a6e45e20a4ca37029107c62e181f0944316fc94f49fd8ab2288232dc5c51e9917a635e92228603029c96842b39f12465214fd23d17cd080e1798ba683df3b2c10c4129825227f402a87e5053e080c16c92b505761b0c0f78359250e0acc2f48513060117a68b4923d24de2852159c58710ba2cba101d2b50cda0aec94386c305be196c83582b301ba17a495a866d22863de410185370a2617fc65f429f82524ad44fe82bb22d201543f283590d86188c6268a230ca6291c56e81bb119201bc14f4a47a56a0aec8b49287060a055c1b9923b165a30b40d381a90a6e144c70a8e351cd203cc81c4a23825227f495a82bb0fca4a1c16f906b01ba288c52385e98bd23eb2523c6bf06b20bc48ca94012631288e09480550fca0d644fe92b505760b7c06e80e503824a1c36191432322060c0a286230a6e409c96389ad197127f609487e522d20d64973905d037627f4a48885d018527f602a87e50252417495a92e7037645a436186230162030c4f0c2c11ce9080e7ce8f790d2a4b6a094c6c30fca278414c82d7040604a44fe9337182927f61ac89fd152619d42c3885d165927f633c91f9095612c48d941298d861f9414c89e105ae27f40948c1493fb1ba434c86ed0b0e1614a3c8b2c825348f4094420393c21b0c3f2829905b20d644fe883f276206ec10149fd8ca627f24f0c0550fca278432d8f79107e1a3c1ac86c30662488a4f0c7e513c21b0c339835905320b7c0e0820293fb0d6477b86e893c31b0c02a87e505321ba437686bd0c4635c419894f71d26551452349a3a30e1b9a0c4c1890b11258696880c282530d5c37685810b062b04094493184a233cc6e347e58fca2782418c5172439111e91e844710611f9602a9535144512de12891232afa41fc2558d2c88c71a144078fd726f90e9e23180d319950e761678274870b54d44f042fb954a07ec0fe8e5685330d64094c331070903ee617953515c902d617d91f680ab02d42db845b074e015432b911b02521a9c36187e5073a0a641ad80fa873b195c88d85b7074e306c29983351c86133c25b8f2885334f0c36090ab009a0e741e88cbd05320e6403f82e1211e08a430b490392c2145c5b848cd96f615a44fe47e5816a16dc22d83a70cae446c7da81290fca0bc436085b70d4e4e823f2c86f01f5116e05a87e516261b0c02a8335016a0b74094845b0d862c0a3f2c61b00aa1b0c16e83350a7b3a4c11d8ef48a431574608445b8d961b045208edd16ae2e0a15ec35523a9050e53c8c30816b02d436182bd0a2502d629e80b506b6195c02a81290d861afc0a183a7119a1a7c19a831e82871b0c02a82bd0a7a02d41ad87e50252240c19a9352816b015415e80b5074a050a05ac055057a02d40a1c45b028624c222dc6cb104a20ac3fe8703147e306422d8bb11a2e535a0a1ca3f18320b3c08740b582521afc3f283cb07860af429e86a72ad216e450c86a3016a148456c814327b64dda0a1d5690285148643789310a422b9460c8a81289d02d63f285b900aa0b7468f841f057a02d44d147e5a7f60af43618e430d96209441587fd0fea1c0c3f249599f5a002a16dc6ab20a50af629e82bd25ee04a493786a70d86256416d91bc92b314f497b82bd00aa1b2c415870312b23b745288c291a2e2e0a4acd1430251242e178912f0691240e32b841f066a3a4411b8ec1119b2fd49544899866a0b7455c42638a72098a15ec53d00aa04a43618d1f0c4e1afc1d295691a3e107c20e83c307960cd48a186f314320c7c15e8ad88b83396c2d542db8d7e0bc495a92bb1a822162131c627066a3cba07dc2db230501560948beb00aa14f413185b71fb2186c3b795310b821f4c1e186c10b6e0d64353885d1656286407d906f27ca433c4f88fa1044e0c9a2e0cfd907861dbc2db83590d4e071491e8f6b1655098e1318beb0252226416b85c09133098c32b853d06b21a9c150914d0711098e5f58129113214f41ac8beb02521b0c421928722d20e240d185130b123e74365905b104a20ac95d8fd70ffa1c0c1728ae5147e30649be82fd1c36098a3cad28722d24f642c4453da30604a416dd14314390156361898b0d4e4c4402a41efa2d21afc8ca813f15be2eba02ac12917d607bc02a92b505761b0c16d8cdf250e0b7c0e080dd1f5a1b0c29e92b51f3a464481392c726f22fca16dc1c511990ace1ac91590fa5099e8ff85e884bf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4f6c7cd4b71859e0b4c49248399072224c11d82391ba52cee8a892ec9073224c2828838965b108c2d184ad280524a67238fc70b064ec248cc0c120e510ce4978929086624da483c919120d169688883f51ac61692589d4e91ae20a5a4c8c01b13212c3e81e86ea96074da47e34759818e55443ac4af9a222483c3734af3894a4a0256fc6bf063a4a1a3b4cebb09323b0a155c6190da9076e0ed82ab0ed10a16179820701060a14061822327312b769df8fc6958f1a9c2dc8e5d255d2b1628d931e91f3023400d804b11f12ae688894e707e60e8c2a84a83a9ce358c7f1847e95032b9c5c08c37150630e41748cfe94d719542dc83a5088a3552523c6c510561c0c7ef4a3786b227d2511c65d105316e441046038e064fba0efc1df0c0508b611693db10510f161e283cd143127f61d6928293cb31842b08c8e93af2a4408689d68ff719b43fd49e3896649c24eec08301cd27465df856117a51be637c8a890ad227424edc1fb03fa249a4ecc1fd03f6293a4eac003233e09a46c349c783f607f448f49c5805a0bcc67a4321a9be46d48b381a72b1e0c824e1c8591f8204b21f8c2f107e24652229d1f708a525862c39286810f0f2404392828763202c1ac8651088a00740438eab2506120c34e83b11f1646d2435c4b3085a42c2418cb0f0ac22bd23facbc30ac22f5a242c2f114520d4c9c48f24816f012c05b43ef9f320fbc24247c38d7e1dc20a4ca3702911db62b0894a89b3111426c92831d56007405b46f98ac233420a4c14913fa309230bcbc90c2d196e5e0856117a918a632c828d0fc917a635f93d48a7b1a5492244e181120f243054443803200ac1ea947a887f01bc86f43b187aa336ca13413f8176005432880a30d86172c09f83b106b610fc26386292b361b8a21fc24f06b64f8c328931f015214f421f84431a8e171c045835b0ca24c84a3481bd101a5194270453d810e3a5228dc08b06b6474c32d818289830d6ca3443b18d8602ec19982dd002a172c106853d264e188a17dc21303c243220e8cf51101504fe05d801501461b0c2e582fb049e07cc1d8813f2756402428d413f81160cbc09f844525061304054413f849e351c045835b28d240b40c2886b027e07446ae424f81160d6c328886717f201648e98183049a093c8a480f705c2120c95384868983106c20e8f2e876318a473242fb85f602ec00a86510982111489080bb0d861b2c412878b0b96083419680150146188c7498aa50ac2137c1d885e91495185e80a8bb88bd320bc3d1882b0e062b349798aec89bf19441aa91c309bd0ec6a9b80bb14ce005431580a302ae172c2f485612b260ec453245e9817600545308bc726d51306978953715fd0e5630b84190c250abe2c294888237190c9c940bb814602ec1ac86c30b960abc1ca8659216648dc77b86950a6e046c26084e58cb248dc1ac8ef721661a5429b808b23a6544407b84e5071114de1ac943d27121bac86b86e882370d6432c8ef7246e05745d5811a82bb49ec0ae805882370d6432c808b23a6544407b811a872b028c2e582af072a1b0c198835910ba14dc79785e90c451bc62c286750d0d0bee2e5851b27560bec80446ef830e196e07b92c68c9354dc0fd8bfa89cb3bdc37586e9034e0aec2728cc30f0d181e3118cb089830d6442e81bb06623d0427082d71582130421f80a889c31964045927b00b2093c126821107924f9a25bc4b71ab9046ea34811b003a42aa264c4450ca202048c892830992120a26fc44515e50e5636195a72a6e4eaa1c2c44502821552157c0a30d864cda14fca93263902ee09481f301760a7c3be93aa853f1b2c4128fd7025207cc14f87ed198d0a7e57280bb8146172c07881290d8602ea133c84305ae0a7a12ac0311df102ee0e28359066251a414580ba840b1b0c30341b184aa099c3c3415d83c2406a078c20d0251028e1c280a3002a03c40ae81b1072a1abc3639537201207cc1028a6b10561c0c41287ed0ca2240422282af22420eb499a8565154d0e5635786c72a6e4024412882b03e61fb4381820514d6194422282af22420eb499a89d4836306c40ae80f10d5e028c00a83850d8e016c412878b09be0e5437c956e89bf1abc36388250f16016c086890114161be42b28b86836303c40518015070a06c4991815d014654dc00a862b01e20e140d883950b1655bc1d8c6af0d8e208c3c288250f160d7ca4e8f61061646ac3808d9701aa1db43aa8cae872b028c36b41b18d5e1b1c412878b1202282c5e38a0282bb03c435780a30d8e0e1400a815d03622d3c4158703104a1fb43288901088a448415783ad266a159458542af888a194426c928328f612cc06f867d0cba482437786490b0a4f020d8c15d01e21abc05186c7105e1e8c4158703070a00544ee8b4f0ca2240422289f92242270c0d88f63268a08620aec0a301e200541c283950d5e1b1c412878b055e157c5628acf06be057419f42af8d5e1b1c412878b120215945638bc715a108161a982510f8602240fbc65b15ad03c659c80a3070a005448092d681472a0407887f50de220c405185b116761abc84c40a384c20cdc2d8838508ae4b5c35782e70d8e3dcc9018825040a07dc1d887fd1036465c26f84e10dee0abc3b587bf086a028c24b90450c651bc63fa8a810de220c64f487f581e20d441c28be5274a20c40788be5148e) (ReplayFast.packedGroup 6 0xd9c9058fcb03e61954a7546bb8aae0b74533836f124e0b4c35d81f313b63f2c4ab865529d607fc37c861f15721fe42b08519150a29c41ee87968ff32a2453b8a9515720f7428a87979dde1d2e3688efe8df34bf463385348d771aec169804512ae16f40eb90190f021c0c5154633828a13b4a6f45bd89be1f4a2abc045292a155a2c2c08b049e111494181f301520eb44f14557808a0d6c3528da124a628fc61785b1137e0b4ca17863515c9144ea0f8ae489b313646298b7e89b3158448d436f808a3054a4a92f0864307cc60242ed80b2386493d4285972a2e120ffcaa70ac22a320ebca610ac22992022c9e9008a4b5c8c1932305ce075c8429303283e28bc3c68a3083af011496b932323061a9c32a86e303ae282c1ab83510df2280c67f8cbf145e28c4336882883af1a9c99191830caa011496b86e305a607fc0eb86b7050a280c1a986f9073a33fc0398a2f19c253ac30c94910b6e3d1c455937a850b460c32a804525ae3d9470e81f329d628ba0ffc2d306e61abc00a8a231c2101160ff81d7008a460c4f4953511ce42120ffc1ff210a1a940229183050a0ca484a89e9141628c479c82d3285d0a1614281ff210a0bb41f884d913d10bb637c82cf03fe42140fd82dd041a39f2142c6a5008a3db48c141ff8d4a0114860918283cf195435d86a51afe3d1c2db83cd078a1a8c5f085bd1f2501164f4804505a6079a022c1ff0df20bb40f981fd210a4c8c35f86eb0b0e161495a865d23060d4c8348045145e214c33f8ac7101e28c47928c4d0ffa49f415f82c1052e10b40448285143200cc2ab80fd064d0bb60ff86f906a6280c80c87810e0636420ffc045145e07fc0f3427183f20b3417641ff83f20b348c1845704e242140ff82ed901e205c16dc7731fae1e8c13a937d06064e3c81f82ed031e35bc2b08ca084e30b346ba9535285e075a0ffd1832646345c9ee8a231461079e505835114060d5c37c8d85008a28bc0f3832903ae144c0fc82da83cf282c95a865d0d7e0d4450183570df236140228a2f2306115c991853f03fe28c422283210d3a4d8c18a81e71d5507fe35f82e9060a18ac12185b526fe3b8467a86330ff2058407687ff1006065409d877f0ef21d2c7fa81ff0f2e1c6c1b78099054e01e41384045808a282c1ab83511b0a1be45019533197e28c226cca0305d21be48c19323040240643c087f124d2173ca0983ad0b5a136451840458dc24c8c8c18045122a28c2022cd6b0dc24c8c02286f913d20d4c50182e9230641a436086df218a42147a385b7055653ac30c8e5d26f60c3c103885317c135ae4f486c12306075ca9a90851e8e390c365882b0e060b4c515d5390cfd24562229120808b09846fe820d008a15844f481f9059a09841b98119122a0b746b5404593d237f48428045145633243ce880f25e537f613086c123063d1c65e86191c86075c5ab86ca9b0b0d644f44d77959a158456846d58d721b4a1a6c34d12fd0ae632b86a70dc60ae45ec95310d2e1a7432b933d1a3e51b435383571aee1b5429c898b1e5d35de59a90250cbe1f0494693bf12333a9c11d8f088f831f0448c8e74820f3c4c5e28be3212e041a15ccbd90232195c99e8d77047608dc6ca82b91b0937de28b8523130137d628a8fd49bcf01a48fa45578aae4b3c5ed4de58cbe2d926e9c00b0dd137469b390b697b31a9c9224509815214242a84b65802a2f645b2835f1745373635390b29a1707cc3d18d0a964b3734084879b0ef63f5c805879d164a440a6e6c08b06b6474c0c281ad21e933ce8918cf31c910e7652181f90f021ddc1ce4dc588d60f3a6cbc0cf1fdd364e948813f1239361e7a38f4e9b0717741e74d739d9a261256dcbe915b604345094839907239ca6b8c54d29a1311e1c984611336311c03c4d698d3a1a7c0834d5d9c1e1b4470549ad8a623b4426389ac93ab27546b44d5780ce449a6a7cd831bf935063e98d3daa661afc6654abda58a082a004c00901ca120a558cab1157a07f452a4d2da0d63ba2558cabd156120d636193bd00a918ee1a583490c76355a155c6b905550e0632b85b91e6209441d28835062a0e0268cc5b70c321ae49bd88ab01820b047d38f1a923324646264a37865228da689d1d1046a19fa301c603289d332e1a88cca9a0f07cc0944cff859e087c8108a4299eb090c73c879a99bf0b3464a4cd18d4e46b2665c2f12802242a663c5cb0049180e30187809987332486644639c82118c9f74cbf859e325265ec6c10b6e4bacabc83cd26f6536468347ef83fa1c143ba877f0fde4df4344863499734d2c02a4687895a1a1a64ac1f919074ca485c944e9887100c55a4a6d85a629b261bce9d081a3a6a536c2cf14d930c674184051d0d30a6634926f2922030a612d5071efe168a55dc209040e00ca55aceed00bd184655d856115691826160951b0c1217fc1878610984301a4249872498371864a984c11992a3f1a5fdca8b03f22bba5fac0bb00292fce035807109052fae641821f16a912de1a984b7126129ae26f8445266629aa5aecb5d0ac22d0a5f3c6551d5d07de1a985b904a239740fb4bd786b2239a435c67d10d618c25e4c3851bed17ce2d785f2852b012c6f39525052a1b8a5dbd0e523c92ec62fe920e9067122c22c8832975f1e946554ba78e6e1ebc28584992b2e21925c3c03d00be553c0678e449703)) (q (ReplayFast.packedGroup 6 0x30d42de81d1088a0adc04382fb008a0d64004820105ae328c3714087810e0ec216bc045027a0d648708c350c660bac03782d7104217b404385c685d718cc18a8cc50d3a1a7c34886970bda01b40438efa85af011409e835921c230d403793b10b0e0e1215bc1c109910abe646856118bd075e5c58561173903be0048201027a098402280ef186a16f432881ff21162792077c13d008a0d6407781d7028e18ea0ebc045255a002410084d905d2332458293010ec2203c60c82cf27de1ae42df8681047a197420482171d9e2f7a077c0090402098402287d301de28fc84584d881df011400482610fa603bc0eb82af00120804a0f82cf283a0572157c009040206ec5a082af0ac2323435c8a43059e1e0458287f10ec61c0c1d683b70b9e08f49f78681180e16b410b865d096618741ca842a855f06ec0048201008a055c62a8a43059e0e743c08b050fe21c0c2e786810b6612ec1d341d7808a3f4c9869265146d06ee022800904c21f4c5c68561173d03be22b8045001209843e98201027a14fc2f591d10fd61fcc3f48783041a06ec0eb830b056e0abc7e9930d05fa0c0c20c841f01de0bac7468e8b24fa011c6f342b794860022157c00911ca05720ebc00904020ca480c921f02b906ee00481bb0652487c5a041bb808a0024100930f1f1a499451b920b1681057658a8561163504f609e804506b2057487080b882bb305402282b717ae26ea09ecc15001201143288655027a4dbc4dd8285023f0b3c0fd941c8013075c0ae80b90012047c19f8dcd056e26ea0aec15d067e047c00480452aae06ec85992b506421a4c176808b0cb20d6416c82d70706283ca3481410a1210f477341bb808a002408f81bb067d057608f833f008a0024157815d0377196427290b3246e07040dd869127622082157c009023e0cfc6e681d7017202ec4dd415d823e0cfc32c8009008a42cc91b86930d2a1a3c157897d0a6e2b040ae436798ee2e2219fc045023e075c1b78009124e54d45eb8fca86430d6442e89f48617189436d41d78616047c00486a5008a0d648608fcb1c72075c9568aa9124e0ba44ed93a886170114a4a811f8012255c1858339008a0d6408f9253185e238c2898a3e861701141ac811f24a630bc4718a3f07e213648658ae4823f30d410288251fae047c26c8ae51a0e406208fcc15008a555c05d8339185e015407dc1f320122b92004c0450012305408f886f001213641b38009040a03ec4124205986a1b1c36586ad040a4a542b18c3c83eb061411f903a81f73f5c61a8ae5203207cc02a80fa823f002460a853f137e0d9c61a81f5008a055c00a83390c561abc363882510461e2c3c2805909b20d7c1858f61067e52743a491aa80b3051c8a9400986ce07d4022835b0b2a00242b0805901721fd41908b43106214945c784df028e381408f8c6086430d9c02c80090ac207d441886bb03fe0ba43fa80b90b2a01140fe82d327521614630405980120d9c0fa8595008a022c190805903e61df49d586cb1ee21e5a02cc5950ac20164a9a8acc80b3011402c82c30b250c86022861715fe0c663be83210b2500261b381f50b2a002409f80450fea2d742ab8b5d0fea02e42ca804506b6137c0a38e051062323c08fca0f0212492c0d6924903e63f5c02c879d1f9900261b381f50b2a002408f8c8f0172011443781ff219620c208fcc5701721654022808b09be4a0c0ff83ad06321fac3c6883118de2704174811e863302e499a878d138100261b381f5063200245b5861717761654022808b15a211045ea84db09fa13dc81944db9cc24a2427c8b4688834a0c3c683ad04322f4a18cc595008a21bc15bd53515fd00261b381f50b2a0024a9a873280130d9c0fa8595008a022c1ad800915fe1df40f9877a80130d9c0fa86bf008a165426d8319001207cc9698b0b0f1a4eac5fe4009855e25f432c835b17f2016411f82b713be093c433914900123f744a88a0f08820eb45868f4b279d0c663fc877d03e62fe402c86f9056e322c127831889b70d9c0fa85952a6a136c022808b27562bb43658825105620bc3f687030f461e5c0f98da709fe30223cbc5d313fa2ff22cac04517b22d6c87e85950f2e22ac5cd8817161122ae0228bd910de26ea40bc04517b248cc3fcc2e90d9640cc7a18d0b105d1e5e2ca804517b243f45ad89bb002a25ec26f8b9b0a4a2c222cac04517b243f45ad89bb0ac2165400a897b09be2e242928aee8b2b15840228bd921fa2d6c4dd85950f2e1b2c41787a310de30245c4810920662bba3cbd23321f916560228bd90ac21e5c57745938b2a165c2c98f028b2b34442ca90868f2f07cc0228bd921fa26ec4378b8905d248cc7a1477b97f21be411f810918120614826879c8df31e6c3bd900b05d20d6c5fc8059047e0b0c1a08efd026a06b450746bb817221bc022455783fe20c4292c35f164907fe5c78561174107d64ab836714ce155c7e5865506de249c02292f10b7a075c0fa83c724d607fc35586c7104a3f5c80c81f30d7507d61b392f112ae01142de836f14ce155c7e5892703ae0ba42928f4303e607d435dc1ff06de255c7e782d3021e2aa20fac6a70d7a1e342db801510a607d412d83cd078a07c45f0455786de54d4493436f9522158455543678aae01141b789570b7a075c53382d30d7629741af8e1d203a07fc3ce8fd7124e) (q (ReplayFast.packedGroup 6 0x38a41ba914483831c2c03181ba82bb037c6878037018a0574102927500be081475d849b04863b0c0728ead0552037c687806301c638fc062870b03821c840c58e28840b081476082431d86057475c80e51d5a037c68780af015610547d3896d1f320e3c29f8ebd092e118421a87c50e3e091616791748487038c71f819101be343c24e80e51d5a0aa41028ec102ba3ae4711870f1d8a1084802927525be57dc7cc8ebd22e609847f0420582ba3ae40728ead0552037c687803700c6038c71f80c508164b6438582051d8612740c88720840b031407280df1a1e038c71f815d1d7200dc20592d90e221d5475681c11c52056c0c581ff8366075e1ba8eb683831c2c0728ead01be343c03180e31c7e06ec05580ad014e126c24b8ebb1d7a4a942a68a1b1f5905760728ead01be343c01b806301c638fca818ebb09360574760840525b21c2c0ddd3671d6d0576a818ebb0936039475682a901be343c03180e31c7e031420d815d1fe21c5c96f80ef80a600dc9ca85dd01de48ac130807b08ae360a0aec0e31c7e05160c5818d027b38a407dcde91bbd03be1e98cdb08ae37bc6bd40b98e9e03442cc808785a606e2022c1c50116146c3054009808a002413080b90fa603ec399800901de0b9c9be80ef0012021c022826101721f4c07d8b67060a00540ff87810e063f1c32e93dc81f702e409e80fb001203bc1af8d2281f7070407780b900120b447aa8d5a817303bc07d800904c2011405c85bd03ae05140ae8732828b002407d80b9028a20a40eb865d08ae06ea0ebc0fb017200243c680ef040a33fc0e0414581f602e43c680ef010e00240a282ef02ba08145ad8d0d0381051607d80b90f1a002413080450b7a03bc18281d706ce04fc0ff82430e6502e607780870012185c05c828506be051205cc0ef060a03ec0228245017204fc9ba89ba848b1a9471c415d85a20d7c3c48bc681df03bc30880ef008a03ec004826118f216f40ae82e904e2337c0fc937d16821e0422287770f1a1c14122823f1a1a443c4bd427181de021c31b424581de2cfc2b08b58840b021c4e841d19fc2463c27741bb859a09c433f41459a462bfa09ec13d05d6070209ec0870cb503be07d800904c2011409e80ef0d4e05144188e3915fe0704399885303ce2bc460689510b7229ac3198315078a376435f91bb1c8d051607786a701f6115c0438009008a051471c81d116ce0a14138885303ce4fbc0eb865d0cbe20a40dd41d18012513c3c0870303a200220f3c61903cd051600481f901720bb404387f5048a0022077c00901de08140a280b921fa0bb4100916a828b1a9402280fb1c72090c1b381450012021c5ad8245a0321e043818d8f27b9090e352804501f638e40438009040247443f98783203254f45b34205906203bc42481c100120514a9e91d081df03bc5788831109203ec0048261008a1a9450b8aff0382276c399878d1a962542077c0fb001201140778201040a312c4e086a503ae0ba480c8b050f020eb43bb824328260aba121d095250601cc0ba8b931b71075e02280fb0012098462585bd03ad081600480fb04c2011410282430fa616f43368fc70171090e07d808700122d9c0ff82850f1a06eca9e953a840b002410090190f021ddc1749413199203ec04382050f1a288430b823f28450816407800913ca07469f993ee81df03ec043800904c201145ad89bb056e16f43c6836719be03ba09ec6bf027a07440e08b57001107469d586ca8383021c6bb413d81f6115c043800904c201140ab81f9027a185c2de8b6720321e0c41782450d9504f60fc82cd023e1b1c91a868526fa1e043b1877728a209b413a8cf9006e1d6208fc2cd03f2209416d882e81f7002409e8c3515ca07e408f80fb067104f6004813d03f22b9209ecae500123054022811f067221bc26c90190f023f1c381813c823f002404389bf059a30540228a431eca1e0426c877706aa051ca1f834a81f730540048261008a1b0ca9b8205185e209422d8fd703e6406443784d8810f047c043800904c2070405d8339185e03ec22d41c1823e002404386c304c201146a0820509b220947eb944f15c90516004826113b62a942b08bfa827b19749f7411f823e011409e800904c216f40438bd703a252443788145107e02ec1b3897b01de1abc17782431e7e1bc4a48878b15260d042c38135277505161ac8961256a4a1c42e80c3038220b4040905d028a15348c88127258e120215bcc870ac231620e8cbd703a2194422282b717923ee47bd86450c964a8c005411f823e011409e800904c216f4043800906160c844bd9521104a3f5c16b884886434ad432e92171c810c2e004953503f64b4c57842d7801254d4a278366823f2f5c0224087810e20c40438ae5008a0d648708655255a0b5c043800912a20c2c2b0811f16110c2e08f8aee85f70b3c0fd8f5c85af021c09e80450012098457285bd0e65021e09e804506b2002413080870d4e0b5c17690e12182193c3e984d885db00241308045186a16f40ff42d7827a021c00482d7186a0bac4f288290cba180a175ccbf00110b5e02286a706b2002487090c10c9e32fc51f4087810e43f40228c2f255a03bc09e800904c216f465f836681df4dc46444087808a0d6409e80ef21c200241308c350b7a07fc0438d2b13c9021e022813d001209841ac80ef21c2) (ReplayFast.packedGroup 6 0x1f3c386871700823afc2cc80070156119470688331bde070207bc0f71af5081666383bc839b0abc68782051d76001c0ae80af015a029c0b38e3f13920adc76292df039a0bac75c41cd83e6029c05780ad1c7e272475680411d7e00dc0ae8391039a1c643d987ab2026141c1de867b0d624d348e791d0839b029c05780ad13923ab42ce8037018a200403c826104ca055c75481cd199a481a175c41f0bba009215bc007055e029c05780ad040a3aec0b38e3f13923ab422b82af1a1e010475f800708ba3af42a48ca50cf63b1c94c880682cf343c0208ebf091a057406281330ea61f2c0b38eb9056e12fc7c3845708ba0b6e71482d7aa1a3af215bc0410b2e3afa0b3c1671c050abe10280dd054a3ae402692df1d8a107c6c1808322ad0a9606d8e3f01ba3ab40208ebf1d7612340ae80c5015e02b401e917100be17ac385870f0f4a19ec76386791d6e18ac0c795d5202e3aa43208ebc840b001c0578ca51d8a10647ff9110800f010475f80af194a3b0c003858d1d82081475d8ec508322ec41fa8f691f3d08160208ebf1d8612e41528ebd015602b405780411d7e164471f88c91a1e038475682af04c209a41328e6d1d523b7c10242af815602b405780411d7e164471f88c91a1e00dc0708ead0b1a3b04247815d018a200438c87b3272a4b7c16488370ae2404c1f28eb90bd6177420f8624854b010475f85911c7e038475680ab015a02bc4648d0f091e05741cb845d059e353438c87150f661e94a5d856f0869001e7618007054a343a154d0551bbd0a960208ebf04e3123c0ae80c502661f2c23384be8267057404fc70f2009001e04f8ebb1d86010475f80dd1d5a001c09982058cf63b1a099cebd072e036c71f80dd1d5a010475f8ec302ba197410281331d71081601e883308b21f2c3e48fa504761eac3de82a5077a3c4480b41339d7a0e5c06d8e3f0322037475680411d7e123c0ae80c5015e02b40998ea9054a45dc37f87b30bd60f7c33c8ec50a02443c760841f004904ce02680dd015a4b7c1409199195a17748dc400781b638fc0c880dd1d5a010475f848f02ba0314003870b0e261c3c3d787cf22ee04cc25f867b1d520e3c22b8d511d8d001e06d8e3f0322037475680411d7e123c0ae80c5194a081425f867b08ae3b1476382711d5245dc00387b3026509c66a88d030bf647da003c0db1c7e057400392d8826705740208ebf01ba3ab433d8ec7091e031425f84572532036c71f8191015e02ac65283df100a142c2f58ddf1a063aa482187dd0aee14fca2d844d0d4600bc35f8132840b036c71f80411d7e0574062803501ba3ab41538eb6813f3b0c10282a91d7a027c68780dd04e23ab204fcec3040a0aa475e809f00823afc247815d018a0abc385871303a61f3c25f84571f0614fc2bb42af82ba4012154c0411d7e123c0ae827f0f961f2438787ab0f7a0aa475680dd200a343a154c2a9054a0b0c9ce8ec702ba010475f831b1d7200f422c8393202e0ef411d8f1084ff05740208ebf018a12fc22e84591a1e3ae406e8ead055209fa102c0411d7e3b0c1028d0f01ba036c75682af0cf609c47638ec51d7a0c6c4198eb8855f38fc0208ebf02ba031401ac7cb0f8e1c3c01a800100bd09c60208ebf0cf63b1ca2e8ec4840b010475f8ec3091e057406280af00c608146ef819b0e421cac3e38799097e115c232845d1d723af47c1853f0aea140c8c58ec0840b010475f8ec3091e031405780ad014e081471f95f51d5a09c4142c6f51bd238a213fcec706363b12138c15d00823afc06287c7097e19ec9ca84651d8e0c6c75c420580c6010475f8ec3006a0574062870b29fd05760208ebf015e0fe40ae8ec1080e100475c90e71d7507066bd81bb81ee3af20aec15d015e06ec8c58eb8837701042048ebe82bb01048b240ef828a3fc2020c0c5194a039406f80e31d5a343c71f8063006e010411d805f1cda0fe40a2939502ba3aec93a80ef0bba09fc38b8ea91b8a0a9475e84931fe105760ae8ec701ca3ab406f8d0f00824e5401b80c500be0fe45d8404182ba3b1c0718e3f01be343c0728ead018a02bc056870b0e1a1e9438b81c107f205141028d7b00823b0c0dd95031d723b142fe8c9b239a19e41c78ebd0c56118424a84368377018c3b481ba808307fc76080370b36090c93a80511d8a330422b804100f639b413082650bba09166568ea884870fe45d88ec483ff102c2028eb91d8a0c6c75d41c181c638fc0a287110eaa038c71f80df1a1e039475680c5038235ec0b181fe83830704760870d0e2e1c2c3d7815d1d8e037c687803701c638fc0728ead018a02ac12182451d760a1422b82af056e107475c90011d8603dc03b90a31eae098413840f782ae056c71480f711ad0ade38687170e1e109c8bd8f7f0c823aa48bb8f570ed2056c2a68e28855f039475680df1a1e0574763870d0e2e090c14287110eaa038c71f8457099e162c0b38e20850b4124020826104ca09c67368edf1d5109167cc80e5082e4e72121cebd048a090c75d42458e16037c687806301c638fc0728ead092606ea121cebd0e1a1c5c0ae8ec701be343c0728ead272a0c6c1228eb88383057476380e31c7e03940a281c1082a2ec49ce42058e221d54386871702c644146f741c19d761c443aa80e31c7e037c68780e51d5a03140e084930ed23af42cd862f1d6e)))) (q (q (ReplayFast.packedGroup 6 0x9a600485f90086055c13887b50e3609a403c8ebb08ae118475e8f830a7e09fc7148193068509fe0ab92a502d63b0c4de8e3e84e3055c004858b1f461d547c08caf1c5205ac71f426987220ff4021858b297a40041f183df29763afc76185eb0142126c75e859f1d8e38fc7188261201e3ab41328d031d51095e80280c7226d048e802939d2b2a401c68740118f5e1cdc1ef8011024507b606b8037200a1c3438887170eaa01e48f88f8708ae0b6a01ac19101ae1f2c3e680350e1e1d54802951d1d2e343c1638e6d200e3ab20f1c3971842540421b82a30cce18ac8fc8ec683af553c38987cf10663e6475e41cdaa9e11641c992f90e1906ee25184d482bb556c295414b880a141484490048267540c75d40f988423b1207bc1a115be04c2043c1951d6d01ee25580778cce3b1a02ec4191d89013e20f8ec480830aec2559096801f415c6ef400781ea4b1c75c803707f249d42048f991d7e43ec6f48ebd0fc238a40ab8c468003013c68780dd1d5a001c761800f1c7e010475f80c500ba3aa4000828125bd01760c88591091e410c3aa80868003013c68780dd1d5a001c761800f1c7e06440208ebf0b22123c000869f0d361a8406280ad194a47ec7148eb700ca0dd43ae404f800e3b0c0078e3f00823afc2c88270801f001c7618001015e02ac05688c901c2343c756804f1af601743a3800f04c209940a58ea91c52065c0f6825702be03b4869400f80ba1c6405580ad015e23246878037001e010475f80c522b6353403d8eb91d7a115c95b405d815602b405788c90266343a027c0ab015a02bc4648d0f006e0384000869b0d4205740208ebf014e329407c804f00ba078c5d6838f273a084410585cb0bba098475c846522b653cc1de405d81c24b7a027c0e1009e4b7a007c00700021a8429f8553001e055c0208ebf000e3b0c24780010156040c0a68eb7068a0674754805d1a1e037406d8ead1c7e410c2c883750eaa3a5a02ec001001e055c75b8103015605341a28ea9000e3b0c0ce80411d7e123c06281332ba9003e0208ebf000e3b0c2478001018a003c687806301ee38fc0708ead006e06ec0e68ddf03ae544c714814b00ee3adc02e871483af00dc0318ff50e361c9c1628076839b03fc82b41bb800e3b0c0dbc19d1d6d056e232902f1c1903de0038ec30322010475f8591018a06d40038ec30322010475f8591091e3b6a05cc1d30aed003e0208ebf000e3b0c24780c501ba036c7568e3f001e3adc1ba82a7036e0a143a7400f80823afc0038ec301b638fc2c880dd1d5a057406280af1bbe32bc3a9874f0e1e2e9c5c380b91d7619ec75c91470bfa3b1a003c15d00823afc0e68e3f028a001c75c8b87007a1c3438b80f71c1a003a07bc0f71a1e073471f815b1c5205646bd800101f2075c854415b800e3ae40ae8041039a2e1c38587a503ae000475f80ab0206053c6f881ba81ef001c75c815d008207345c3870b0f4a075c71f80011d7e02ac0ad80f71c523af4081814f0a7e32aa0ebc157000e3ae40e68e3f028a05740208ebf007a380c007d4a51a1e03740eb8eac800f073471f80411d7e02bc05582691bbe06340078ec10b320a9475d83991f4e104c05c870b0e221c4c3aa87cf1c4209fc75e800701ef058c07b427f80823afc0628069091609fc39042a58a0a58420b3d0711c51003e0e68e3f04d2377c0c6800100823afc0628dc91d7612340b380dd009a3ab415b870f22ee3aa40f682a500d2019475e8e290206003a152c2a51d6d0ade00092df0172078c8f142a5839a38fc6e48ebb02ce037475680411d7e12340ae93670e164b7c17580b884d3000407f905a839b073475c80a7015e02b44e48ead0156232468780010d361a840ae80411d7e3294802870b0ece0adc22b845d1d7a0e6c6b893d31c5218ac134881f02be35ec07c805100662eb40f68e6d23ba3aa2134c001015a029c130826904ca39b475481e300a6284412b41cd814e02bc05689c91d5a02ac4648d0f00021a6c350815d00823afc0628ca508ca07347148e032092057c13082691af639b407c804f175a43441c785cb2629073605580ad015e232468780411d7e119405389c91d5a05740a59048837714fc0dd414b80021a7c34d86a1015a32941308265029506ee6558ebc829747ec75440b982ba4014003cd0f01ba4e72000c0411d7e001c75d848d0376343c0e68ec101b638fc06e8ead02ba052c96c80011d6e063c9b380b88297010475f81bb1a1e073476080db1c7e166406e8ead018a1c443aa814b1d6d001e0038eb9015e0e647d381c188263b12003c1cd1d8206ec68780db1c7e010475f859901ba3ab4003815d075a0a945c387130f9e19ec4198ec71d7a0e847cc91130bfa10aa0ddc2d71d72070405380af000e02b40dd8e3f13923ab40ae80411d7e4014824870b04c209a413287a51cda3aa433d91991d8e18ac32090171d790b5e0e080a7015e001c05681bb1c7e272475682b782ba4124130826904ca39b47548053195a177476242af89163af20e0c457000e010475f845d1d7a119475c839b014e02bc05681bb1c7e272475693951c764b7a0ddc037039a3b04003815d00823afc2cc92d90e1a1c4438987170eaa1f3c7c38e2903823ae40dd845708ba0b5a0ddc15d00823afc06280ab1bde01e425f8d7b091606ea0e0c1cd1d8200dc0ae92d90e26) (ReplayFast.packedGroup 6 0x1b0483c91fd06b6061a01bc13d1d7e001c6bd803f006e3b0403c839b0272095c40f845704c20bbc0cb80531eee0f442ee842885df001c6bd803f1d7e04f401b8ec100f204e440f826104ae115c892819700a63ddc2ec82ef1d5a09948278ea885df193c000947c832f0984039800125be483476941398802089475d4079806e3b0475f80071af600fc75e845d081a095a01bc13d1d7e001c6bd803f006e3af422e825707f245946e48ec5063605dc9408532806f04f475f80cd000e35ec01f8073062a3aec8b28c4304ae207c385870d08ae098439b87431fd2044403c8e3f097200dc76188651bbe415c6f4802d213a040471481970272154c19b82ef26d900de00380cd00e60c5475d8c430e261f3c246839b0b3a00dc317832080f33afc0038d7b027a0bb403c8ec30b1618bc2ad8ffb1c5104f675f80071af600fc75c8e0d0e321cc409e84fd022104f60038d7b01d603b409e4325800e35ec01f900504ae115c7c18d71064314fc1758e28862b10447cc42c98b420b2471f430b88d60adc66e8e3e85df45849fc42ed800e35ec0b1859100f10bae0038d7b02be03b438587430277021c09d42db800e35ec714815f018e000475c8e03134e3afc760849f05af168426a42c5ab6a055215bc2b71d76127c0038d7b0002033c162870b0e221d5416b815702c6343c04794b11fd6341400f854d24ea113c7618ba71bbe459c51491da85af127c00084d50593162c2cd81b503223b0a162c0cf000e35ec01c849f0002017c1fc84d2856f001c6bd8e2901da05640c58039019e0adc3a987510e1e1d1402f813b050249d215bc0cf000e35ec714818b02b2127c00081b50b1613441fc855920e10a560038d7b02b20a5476042af9bde343a152c001093e001c6bd8747217e0a9475689df06750a960c582a485530aec75682a581aa3ada14ac0071af6062c87b8ebf019e52d44d38ec31d7252e47bf8ebb0a7e101483842858316001c6bd80ed1bbe033c71689a70e8e3ae409d82818a7e3dfa06ac0d5211906de24f858b00020a0471f85a117c60a8c0db8ec100c6031c28084990e4a50c43d9853f20023dfc75c428180c612640038d7b0002064406481631fde06d41518753174a1cec0d28ddf0a16517a120c0071af600fc03184990b1603b40cb815f04fe3b042d08e3f01923e1c7188fef0ea209841518745027642fc29f8337048229148d48ea884ff001c6bd80ed093214043f1853f1efe3ae480093e921b503ee28580fa82ef05dc1cc81c11fc631a47d34271800e35ec0d481a3034e377c71f8e2902b232ba0bbc1771d72162c75f81ed1d7a09a602e8f9883db553c833883282f33e64a7395b908323ad20bbc0071af605dc6ef80eb1d723afc760840709f6162caa781d70e1a1c44389842b1fd21f443e781130a5e20cc75e94e70c3654d44ce41778b56068475c8ebf0b163294aa781d70e2610ac3e788331d7a539c30085f710b1012601e92d8806f12a4a6892b908ae343c06684be800f0464004858b02ae001c687817702e238fc714818b006e3ae40248ebf01ae06d4095c7530e1e553a024c0371d72001c68781771c7e05c4714818b02fa00240ab858b0002329401e80cf036a1d4c387805f07f249d42508324806f001c687817d009200dc652812b1cda08ec756829b0dc504ae23c8ca5052900de0038d0f02ee38fc0b88e29031601940ab80090b163afc06b81b50ea61d5c38787cf006e3aec2468fef22ca547407982c91cda0b8c7564037800e343c0bb8e3f02e238a40c580090b16055c75f80d7036a1d5c3e787530e1e05f400080372a3a39b482590e101e60b8c9ce8413227d03ce22b8473055e12fa01bc0071a1e05dc0958008800f00240ab858b000e3ae40798e3f006e3afc0958079818e40140f687111d861d542864037806e38a40b980f31c7e001c75c8009194a01e4760841b0dc611dc1e785db0bbe565203cc0c702ae162ca818ebb080a40141348710806f03cc71f8037018e001c75c800902ae162c7c387530ea21c3c38b900500f20fe422b9492825716ac2d48dc922c903ce0038eb902ae00240b58e290552064c079859f0b423b0c7608e4f0e721d14a89853f0a8a3dfc75e40f3818e018c75f8ec501e6010c246848b1d763af42098f9881e73afc06387150e1647c48028ebd07f23e648b2404383261cdc3a18721218647b41b48eb6800f031c00480f31d82001c6ef8043075a055c2c580011c063afc2d08e3f195e1d4c3a8870f0e2e401403c92751d8a115c07ac4a1203d001e0798ec10012055c2c580f520b63b0c7018ebf0b4238fc0c881b50ea61c3c003900481e703cc6ef812b1c5200242c5840b200a1c443aa8f8720aa38fa095c0f31bbe03d40ab8001034a05ac0b98e3f02f23aec1fe827108ae11942308ebf1d7a2e944de8ec30a9a1e1c9f6825323aa04aa138c04304ad05e60b58e3f0086055c004858b02f2115c138417982d638fc02181570012162c0bc827180f21c6c134c755028a06d20bcc46104fe3af2079c04302ae00242c582690a0a140c75d8ec301e605ac71f8caf0ea21c5c03c845708c24a9475e40f380860eb403981570012162c6528e29032603cc138845700f21c5438d87430eaa04ec657853f1c7e05e42cf90951f661202138ce2901e6064c021815708d201e438a8743027614fc7c185431d79)) (q (ReplayFast.packedGroup 6 0x1ee0488eb907f20fec7cc8eba80f3003c71f80132c1a0ada007c013000201e4687800f093e11bc16b400f80263afc00782691d75003e0488eb92a9e1c2c3d7870f01a6141c0078ddf012e06847148065010e123403880010e4a0a8c03d80c2801f1234009800f01223ae4aa7870b0e6e1c3c069800110ca3b0c2ce862f0c8638a4151806503261c92007c0071af603a4075800e80f3024403c83f91f3249d203cc007012235ec03c8e2902be3ae4023825708ae0b6a03cc0630026001c6bd80971bbe03ac10a8ec30336041c53d82a300f23aec3b4850b018e3fe2083c013012e377c10a8ec30336001c6bd80eb00c6024475c80011d7e00dc0668157020e123c75d84a71f322f8c1fc841905463f9c091410787f61234049c8650a161d043dc911c8123004c0038d7b0122343c18a8ebb01263afc01b80cd02c6057c71f8e2922ca2ad438580971bbe2e9c10a8ec2812f03f482b409380260c5424f841b06150246009804f2389004e0488ec3002638a40838d0f1d8210b4000813703a6034475f8ead093e11bc03c82e31d76101404981572aaa09fa049c501000e35ec7f587e51d7213ec0ae90008123001c6bd80131c5203b40838d0f1d820004652809108de11cc23a8ebf1d72024c04580d30e5e05648578e3e8127001c0838d0f012211cc75c80011af6004c71480ed08ae11bc75f8093011a055c0928e3f08ea32948a64093800e35ec76084fb008e101c0258e6d2a9e1c343d48fe9077e07f408940918952001c6bd80131c5203b40838d0f1d8200040e78eb90272024c0488157003e436c4d3844d0e5a025c29f91068273001c6bd81cf1d72011c25480131c5203b403281071a1e3b0400082610276007c025844d27a639b429f862b081641c471f86430546093475481d9048e1dac38786f72a9e0e4409c8ebe8277073c75c84a9000e35ec0098e2901da041c6878ec10002023c0ab90db0e5a1d0c0eb84510a7e04ea092c0071af63b040098e2901da436c398818b135e3afc09281a90509075e1ad8ca51b41073e00981071a1e01c40038001244e01341cd94e323121a341eb864303464ec46f541038b3e1352009c1071a1e00040eb8ec30a9a069c00981571be2054400d802f020602348ce8f4a8027073c75f8ec1020e343c0eb8ec30952153495c8eb9080e001c6bd84fb008e069c0008071018607846ef80eb21b61cb439a87670f5e1eb4a5e8ebb1f0656e422b83bb0026086c894816d1c7e166450f421b8c560a8c19b825304923aa20f0c1d71d86069c07e93b52269075e0e78ebf085a074e0698136839f041c687842d0002329424f846f039e3b0c0e98157011e341409b801f01a2113c7568653051e1b8a0e9c1d30a9e00040838d0f039e3b0c76081d728b2067c7f58e3f137a3ae20ebc0070002041c687846f093e3b046bd81d7011e34147f5917f0036007c75c87e5029a113c27d8a3306a653b20ebc001020e343c0e78ec3085a05b471f80cf026d074e00081071a1e073c761846f093e3b040038d7b29624ae47c1844d02da3ae475d838f1c7e13ec1fe8af6839f11bc038854d034e35c4326802f003e17140dbc78701224ec48d041079d82001c6bd8073007e041c71f80c902c6073c01b8ec3036e38a42a68f7f1d7213ec0e98ddf270a162c31741d38a9a0b14a5941b7820e38fc0e78ec3000e35ec0b180371d8203b40c582850352049439890db052a3ae43a88f7f0e8a211a092c7530549041e76080071af6031c0838ebb080a40140928e2902be269c175803705023ae2092c42d036e3b0c2a68f9103a5041e21681b71d86068c000864300e2001c1d081d71c521534adc8125006e055c7b3814f02a2006c08182532692041a0ebc3a1000e35ec0af82250649074e0038d7b02d200da0e7c42d036f031c09b4197882e3b1209bcec11d7a01c40038d7b0072000409b8ebf081a1634247805f0e161c4438987af0e6e1eec3e887cf297e12fc6ef8457039e06dc75c90011d7644947c181d729ce18ac29f842b0bd617f40cb8ec701860a8ca7041cf8b1a3af40038d7b094e3aec28084f90a5106de76081371d7e1634206848f000e35ec01c805f0e261f3c25f84570e161cdca5f8ddf0e221f440388001256e14fc0cb80c305461bd471480fd036e0f3c9e18f9916ea3aec02a85010a5906de7608ebf081a001c6bd803900be1c2c0e9858d091e070475d85010ae5065e0038d7b034206940b38e3e826f3b04000849f026e135424f80071af600e4000845708de11ac6878eb90816017c12b870b02ae058c0af87910e6e38fc71494bf17c6073c6ef82a306e6459c75b8337033a0db209bcec1000e35ec09b84c708d63ae40c3c40b09f625fa09ed3f50aa504de000813d026e086c9ce9595081e0b8c75d8d0f036e0904714413d9d82001c6bd80391d72102c02f870b0f5e400409ccebb00f30e84afb8ec48083422402f4037806e4e7401b8ead027a04e402985dd0082207c1308265048901068639164806f04f403c8261006e0fe48b2839920f23e9a01bc13d0272014c0038d7b006e03b4714806d01d6377c0748ebf019a00fc0008257200a115c22e870f1d7a0e6c53c8d7103c23b0c754848f05da38fc0208ec71d6e06746ab4139a5be065c03cc0071af600dc0758ddf01da38a4074813d00e6207c1fc916507320fcc7d391db20ae) (q (ReplayFast.packedGroup 6 0x128406787250f5649d41dd40499d82003c75e8069004e3ae40098495032200fc02440798942420a020cdb51ff500fe01f80130082065c75d850101f23b02020c0270082021c93a4041804e01e404c80071af63ae4023805f0e221d5429a82c902ae0d3201fc099000e35ec0138eb9008e003c75e803f010e3aec93a8040810f12841fa8ec51d6e17f415a8ec680f33ae40038d7b030e3b0201fc0071af6009c75c8047001e3af4009849507f2017c38587110f5e1f4488e8ebb082a3b042c791ea804f004c0c880071af6009c01f8ddf010e45bc39d875301360a8c04c80788137004c01f8ddf010e001c6bd80eb001e3af424a819100d2033c7fc40878a1604ca01fc03f07f2009c0078ebd002612540c88069194a021c71481a5014214fc7a281550136365c2c58e39099d0286a818ebb010e38a4050800f1d7a00fc06783f9004e004c24a819100d2365c7f8858b0f7a408c22b84ce8143069404dc06d00020a8c06184a5012f3b1c048c2b51d6d021e06780071af6009c0078ebd002612540c880690a8a3fec7fa87430e4e1d3c151807983660dcc16391491d5900fe013803f1c5201b403c81a5001e3af400984950322001c6bd80010072033c02f870b0e221ebc3d281af0eaa0a8c0da80c3094a12847638ebb072e52eca80856f0cd210e203cc013000e35ec6ef8039019e017c3858ba7026500fe009800f1d7a001c6bd854520e100d601c884a804f001c6bd815702c63fac6874013801e3af476180270926122c75d8ebf002652e475c40139d86004c0078ebd004e124c75d848b1d7e125c76382431d82001c6bd803925b21c443aa870d0f521c2c3b380a10912000427d83930776115c2308431085e343c838806b1c52069c00580c3024e3aa41548ead02ae47748bf8e6c804f009c76380131d8207fc0138ec71d6e063c0098ec11d86003c75e8069000e35ec0008039019e4b64048870d0e220a9c15687170eaa3ab4005803504e2069c68785991c5209ec75f8159134e41d475c4035831e001c6bd8163006e381c06a81b304c23ab41b9900e804f3adc0c7800f1d7a01a40038d7b056a00d4687803f0192024403c8eb900263b0476183f9080a009a01ac0791d72004c7618001194a025c1fc80351d7e128c83a80871fd5025e75b82b5031e003c75e8069000e35ec01c80cf01233f9c96c408786b60fa4371407b82ae03cc8c440799d6e0ad40c780131d82003c75e8069009101de2308d6e8093102c0678fe7009100d676083f9080e100475c8027a2163aea009cec3002600d48b28ec3004e000404d40359d86009c0038d7b000200d401c80cf00be1c3438b80770946166c268845708f20aba03bc0071af63b0c01c80cf00be1c2c3a18737001e3af40098ebb092601a401b8d0f00f2377c075818d02421c8403b81a71c523adc1b490be80f33b0c01b8d0f00263aec0038d7b0072033c02f870b0352051403bc06b001e3af424983970f5e0f8403480010e420a8c06184b100ed00de0038d7b02c600da01ac00100f2128c013803509ad01e60078ebd00263aec2498397004e3ae401a807900f60f840348ebf01ae116407785eb000e35ec023800f1d7a0a8c3338ec7096219e431580250b964b0a03dc027001e3af40098ebb072e124c3d887b30f9601e42c5859b1d7e035c22c84be80f31ea40038d7b008e003c75e800100f23afc25184d108ae081203cc7a908b20812013c04f004e013c01aceb9001e3af42c5859b03da3afa013c0f91d720fe40078ebd00263aec1cb84931d7e035c22c954f22e21c2c38785eb0f5e1e9465584370a7e197c76386e5096206240f1401380ba00040098177222200040098ebf1b923ae429982ab08120092009c4ad0b364192007c0071af6004c0078e3f004e343c0b180372c1a009c687800f1c7e001c6bd8163006e024475c804700260adc22b927504ad009e0078e3f004e3b0c0c8807908de3afc013808702ae01e42378ebf001e38fc0138ec30b22123c06b845700f600d425f4027804e3aec0078e3f0026001c6bd8f9902f20fe420c94e71c5241c429f8eb51f65021e0078e3f01ae3b0c04385910369009e0078e3f00f211bc75f80071af6009c71480650316056404b80b900020a8c75b82b5055a0a9c7638ead0c8209ec9cd82588173001c6bd800f1c7e009c71481590316019403c846f1d7e024498f818106aa025c75b82b5055a3b1c32087d4812f123406b85971fdd009e03c8475194a009c0ba86e2804f025c00080b90a9a37c4894801b004e023205cc07908de3afc0488eb907f612340078e3f01ae115c0038d7b1d86021c0c88591036a12fc0ac87cb1c521ecc07d9012812f01e42378ebf01223ae41fd848d001e38fc06b8457000e35ec254843d1d86021c0c88591036a12fc0ab81590f8e38a45d38f451bbd01e60078e3f01223ae40038d7b000201e475f80d7012e02fc24484a91d86021c0c88591036a055c0ac808f1c52006caa7814f0e1614fc05c4097812e01e475f800f1c7e001c6bd807b020e3aec7c192a50a7e059a083c0791d7e003c71f859700f23afc0488eb92a9e1c443aa848d012e003c71f80d700e2001c6bd800104e2030c15181071c5215346b88451005e007c1d481b6820f01940c581591b2d025e0078e3f00f23afc06b80071af63b0c0c88591193a021e048812b1d71) (ReplayFast.packedGroup 6 0x4b72097cfc70cda16dc63494910d6e532498786d324de1a9460d86571afe462c96086091c8e56248e095bd21d24e8a095c0290032494410541258ab628ea091c311025d04861a68b3507ba5532089c01512a22d948068ba28223518c2f14107a6762d3c2748b3882073f848278d3480bb271c02e40fd8dc61a541a340fb838e06fca488c69018503e6327868a80ef060c4ca80df00ed03de37381b10d32111a079c6c31f9e0152077d0eb00a903b62dc8317040e08247d7844b006503ae32a86a71ef221bc00a40d5a4062542068c4cb1fb9032610f8000818f4e1c05cc94516f202862ad8948813f1ab44a3409b802a1afc73889490133156c4a24097927e1b1c4158703002a1afc4db891e81270d6c04581f517f102463558c2b0be1021e32b8d7f29d6385c029906280f3197c169900280df476ca7b813c8093104c7f1404785ba083403c8049059e011a024c07900de012410682dd0efa2924169804680f7162c0044079938e01be536820d05ba0cd473e805d926607e44a6404f81ae1cac7f787cf0ad612fa024c709041a2ac416e8047866a39f2021ce27008339ac73b8e7f208e375201fcb5305bd00de71282391c4d009e11886bd205500860ca95d480272cac815400f9cea333c48c400780d601bc917803b114100060008021000e070475c400780263b0400083f9000e35ec01c8021001e3af427d81cd032e3afa009c00100ba0082000c041007e3afc01b80271d72004c71f8001081641b47604041807e3afc01080371f4e007c0038d7b002638fc0008ca500824d5480280d11a1e3ab403b914d223e4b82020c00f1d7a01040138eb90726001c6bd80390e1a1ea41024041807e3afc010800100f100fe0078ebd004e3ae41c980d3081211646639314806f009c75c8021001e3af425084ad1d7e3b0c204954f03da2604385856f175d009e01083991f4e4de47f186870043004c71f80f70023377c75d800f1d7a001c6bd8039004e004401094ba8023009c0038d7b007200446ef80eb001e3af475d83970926004c71f806907f245942028ec11d8a15e476380371d86066c43290f10e721d040ea87bd0f7210dc1f3862b24e619a47fc80d1018e3ab4687827b271900de0098f8b1c7d009e01b80111bbe3aec0098e3f0a1614147618ec1004e0fe47c59164804f004c71f859d0346001c6bd8039001e3af475d83970926009c75f80d300be1c2c3d787a52a02408c01f8436804f3aec0098e3f001e3af47c880270a7e11e48118d0f013e1efa01bc0071af600e40088ddf01d6003c75e8ebb072e124c0098e3f1d7249d404980371d861414760859d00823afc7c8853f20461efc3d583bd0b963b1421080248083004c71f81a3001e3af4249954f01a61c2c8b887a5202e32ac01fc65f0a7e4fdc7634027802638fc2ce8001037500460038d7b1bbe03ac0078ebd1d76124c0098e3f0002115c0138ebf00223ae493a80931d86128c0814037808e4474010c7b50f723e8c389802128bd00466ef80271d7e115c75d80111a1e003c75e803702963b0201bc013007e38fa008cddf004e3afc22b800f1d7a3aec24980131c7e001c6bd8ca51fd605b47148193006e3ab401c80d100223b0401fc41b229d0046202850500be004438540379fd6013414d914c804f115c0078ebd002638fc22e84591a1e3ae40268f8f1952055c71480d30966001c6bd800f1d7a3aec249806922ca00e402f80430e15004e00980271d7e164406b800f1d7a12540c88069000e35ec01b81651fdd00de01f8eb9008201246ef8037009e45f404b404f804e459438780271d7e035c00393551af500de01380371a1e00fc75c804d00d6004c75f859101ae06442b6800f000e35ec0008753036a06e40ab8159059602347148ead04f60a2c07e8f4502864b3c2a840498546009c0098ebf0b22035c0c8800100923ab40488ec7009e1cec3a9905e809f001c6bd80eb007e3ae4020804f002501260138ebf0cf60124763404f90ca45f475d4049800e35ec075803f1d72004c0138ebf0b22035c0c882cb1d8a06e418d87531d761cec43240418026009c75f8591001e3af402081ed1d71010602081c11d7501061fc8027006e343c0098ebf0b22035c0c8800f1d7a00041cb803f1d72013c760850110be1ed43d987550f9601ec87b403f801e3af400980271d7e16440f64027802606440078ebd000e35ec0138eb9008e00fc024804107f2105404c8eba808300fc0138eb90026003c75e80071af6010468780c908c237bc0d787148083009c0208ebb24ea026a020c0870081026e01f80071af6009c75c8047002606440078ebd0133033c8f98c20810f003c0008ca521f60e8c00f802f094201dc371817502a646b4046407788f60fa48e340418082003c75e80271d720e4c00980071af638a42a28ffb0e9a1f144cd83b320e101060038d7b004e3ae40238013001e3af403b8e2901da05642a28041022101de067808700ee377c2c5803f000e35ec0138eb9008e003c75e8013092a06442b680691b2e1c940ab870f1e8a017c2a8927509d643ea03bc0870b1600fc0038d7b004e3ae4023800f1d7a004c24a819100d2000465280eb270a01dc7fc81571a1e142c75d90fb005e007c1d18153011e38240464087807e003c75e80271d720e4c0038d7b008e004c24a819100d2000426784d708ae))))) (q (q (q (ReplayFast.packedGroup 6 0x4e609c8935138e1fcc3c1901912461a940018fc7264e197449b8f17196610cc4928a17266104e64e381790b5e47443f587e7125a04e471e865d256a24820c5c7eb0fce17ca0bcc97f0012156c0bc41898efe209c94282fc830f49540124181800600220bcc0031305045694883f90719014602887e1022a4d5c2ea924e82ef02b44f692ba82e73f140e290752a2105be29893fe82d7187c0b540a5aad20292075c4df01d505aea2289ac819b03348f841239a6e2c4a07fc0ff0245059e2e190f882cb16dc60d41638dc241ba0afc2f9225105761fc8cfc82b702ac18041559a7a1cf20a9c5311f19053630c93c6825f186409740878c32346497580871fc1052e1ac90e0828b1adc24241418d72186496085e482731ac42f741138d8e209441587730e0603de7af836b27b903b61e1926a812308d404840cba0d24aba062d35f121502f66f082fe814b03b41c0406f9b8610246d94003948215f4723914300064da406540038006520c6e5806f0842189a037c0f7065e032c0019483018a02946e5857d022602f429c841b0cf201bc7fb81ab0282052c6d241138196000ca41923f024e03dc197939c819715f437640c58afa127c2528386814b04640018dcb290615f48a086990d1e1adc2a894dd093e05cc4c38ef7014a409c22740a581ee193c6d080468007000c052816b29ba1a648a040a58232000e8a1800301ee48fc2be8e470dd61bb434c865d0aa2537421691db033e04e49d8866b014a031425980151382032c31195448197258c5b08f3a818b391c19640a58afa391c07b86ed0dd61a64a6e819f247e4ec400a85510cd6476ca73842d0cba044c05280250c4203141979544818b27044b18b4d09e60cf427340a58afa1bb437586990aa212ac0a282a301ee53740cf923f2762005433591db085a1974723858b0a7e0fe40e480c5065e055c0a380cb014a34c47958f211e1a0c1c2468b6516c6056c8e540a58196162c0a68df919ce37cc2478063033a02920a6c0cb0b16053478e8f0b1a52123c0ad896323962d8a0a6c19b0932142c4759430827315f437586990dda154425594e71c8e000c08980f7015a038c33c832f1202112c73386230271052e48e80a3252104e611884252b3e4b7a089c0e10afa1bac3768699057615442558144800703dc2be800301c2044c37682bb25ee3c4c0a24113a25a1bb2001c57d11fe15f400186ec818b05b49ac4003a47e15f42558d030226203433c8639028a038c06d8e4700de15f46808511018a2404315865d01ee48fc197814b213601540f986cf0002000c0a680ed166a17444128fd70271000e6a28da30336000a0a6ce412b49000e0018d9f1b1236346d1848f04ca076a0a5c0f7065e052c48e87091b19052e2dc829703be000448e81ca828b15f45f191a729b9044e07b80ad017a044c97b81c8822712ac05691410d3253742be8e470ce60b0405e8d030cba10b40a2844f270600bc00f81130296371a089c13501ee00544e081ad15020cbc96f801503e6044c2da86310ffe200c3bf87a3029a2b5480c8b6c829b40fc2b38a9082973f84840414581ee239c0b781c881ef48fc2be8be5250e051407b814b038a06fc07d81c708be030c72386eb0dda10b433982bb057e1a64a6e915d298e00b400d802f011a113c0a685a30a7240dc28882131b26275496a80bb155e34bc556414d81ee15f40a581c517ca06fc22f923f0dda071c06186730dd61a64a6e94c7005e113c34782bb0cd6391c2d084c708da35244c59350829715f4376857d1c8e052c1c592870661052ea418145057642f207bc1450afa2f9406080af017e052ca41849f0986129407b845e829702fc2be8be5038a052c22f41458afa469c2a88145029712ac37641458afa05140a98357029a2c9c6d04145a47e15f4456814b028205120a9cb77216505362be8be50296469c2a88357089e00bc0a694c7053e15fa0a5c3570afa53742aa89a30d2613ac7b784ab12e6113a0a2c843278a2b020a1c1fd190104ee35f835319f504e603d901920120bf44aa82e50d7e0c7a050cd3d066a1f0a03dc097129a01ec9c88bd712ed01ee9c880a100f502e604f93fe8143002449f80b9129e25140508139127902861698e1d1276450c0504139a722025c4a6937512ed02e604b80b9129901ee4a99179128a01ec4a68457027204ec2b48904817325143b6894527161864a2288450caa4baca758d1903ce028204cc6190da9025e004807b0172254a03dc09900f6025a04cc13f2721025e4a58097013225244809390812f1b0c0a1894f012e2544422926f22d230a44a383010d5a4bd448f40d595be27149df409f8a62002204dd4450011025e4a9809b0cba027c4a885b101aa1b1c04b83ad104a20ac3fe870310d63bc44a1409b80f6026c4a5414392a625442d88bf5246a209441587ed0e064ad432e8d13012104f669e80ba82771b0c5ec891f059e344425989410976252c365882b0e064fbc32e85391f8a226209cc9430caa3d1c1e3894f0d5604e4362882b0e06291c4a880ef02762f6448f93ef27d619742598e53295d04ee4a183c702723d1c4a786ab0caa291c4a881e9169d04e628883c71e8e19549d58137898e13c2097cc690d6e532498786a50b6e3f1c0978cbd026e4f1c9608fb5061e205209bd18f1fc213bc7d3860926f504ce2db933d0222) (ReplayFast.packedGroup 6 0x34fc0bc95a52ace4a4417382cf027230c41be94cc82d707f443f856917f5052e03b80091f32052c2d185ab095a44240e390e70cc5052e03b813700123f4c3528d6321f61ae466c915106a20b9484a805d122e04e617e87810fe205e409c93a92872268203bc009026e052c0e28f971f8a0d64352816b0d72170491e8f7900ee069ca428a1a82d7189497e41379fa6002409b80dba16a036a09bcf8d0012023432a816b001a02645418fd30d4a44f45818838811b1a94106918f0caa3de47c690611fa6065c2ee865519ae05ac04c8a831a6e1a944738d4906fe53e42d5808d02f2061409b41979f1a05ac32a809915063f4c69b86a5032e3de489e8871024256420d5d2912ace507c812419f8d4a1adc59d4199895a444c30e881c832f04648169245231d036ea7b85a6801b003435c86d30c3a3f4c4c0807b01b607f44ad82e705fa1e043f885d3076e265a06dc00d0d721b4c30c89a8801b3f4c06d800d27fe036a006c3f900f6256c4d5800d1351023606f804b220202320c2c179120e054e45f840b1135036e7e989811356256c10f8b0301b63f8c0a940db81b63f4c4ad81851356087c5818981032e04642028d7c832f04646c0418581b655320b9d06b25d1052e0e293d081b7052c0b980db032a2bf206dc1730296036c97e861d292a061206dc14b1fa6036c36986b916962a641678a430f021c0c34084b31f8a002206dc17302963f4c30f861d18e2036c5a58a9905ce290ca09878118e61fc495685d318460ee462041859846159c6204173a5fa05cc00440db83fa036a0b9c35921c205cc0e28fc50b823e5c91e83590caa01dc31281a72922286a0b9c009038a357c973414b8d4a17ac0b9814b25fa189432b8f7882f732d47f1898482973f4c0bd814a82e7052c7e983f902e64bf430f818519fe2d243f79303047e0b9417491e1162d061652c800d152d05ee4ad8cff1259003610f82e70d6616bc0fe86350fd61fcc3c287e70eca0c2418685f10be608f40cc82b50cca0b54006414ba5fa3f4c2f58b031fa62adc10f85eb0296187c57d8fd3156e0bec526817384ce00220a5c6251302052c2ed813702a7358c6b041379e3e102c2028ec881b707e454b40c78d7e0d4c86e91d5250e069c4ac86e880fb002400189b9018e0bdc2ae855b00fa04dc90a805501b61a9c0f986ad15c240243638b31104a3f5c3fe901905fa2dec344835518da1b8a09bc0c7001214443619139131619541e38f47026d031e17b8009018e13dc2ad90112405031e063953523ad036e2908c3a818f031c06d86ad0d8e20943f6953b14e5036e57495371509031e5fa86bf001249bc03e9245018e0eb490186ad15d2311473040c78a7a022c32c931f01a21bac6e995cb0b3e4a7204bcf37144d01f60c08c908087010c35b862300861adc35f868f0662065c2fc9245008d010e3758097098e16040bd85ab1c26188c0a98043015a036c0e3832b05e60bd4792865119c601f49894043812e131c2c0817b0b56384c31181531a72376c34a869f10b2000c6e98185018e120423f90b108462324889801f25564b840ab9485298a08345b8805d0085031e04b869f098e16046ed80031ba605ec2d58e13030a44cc31181531a720f041e49147033e19640d5820d0d2a1a7c42c8003142228648f3832b02e62eac0d08839204a4a444ad941f018d067e34a86e317e60dfc50c832a830b539c321842308e244ec22a417b898e025c34a82e50a6216743118185066a0cc48598ccb02f6202c92d8651212627b20bdc0970a62131c1728623030a05ec0cf41ab81663c920c2c1851b49067e34a833506620c3c859820d007e39d20c2c19f158a01ec59a9303252105ee0568f24812f131c04b818527a23b440d586e117e6000c0bd81c3125210ea0d5c18502a6025c9e8837f0656131c37085311da2160436f8bf31bb6000c0e48bc501b608b49eb843b1f8e0c9c31e8858830b131c04b86df16761b845f98ddb07f2162c31181a9032e06ac1d681af1b8636ec6d2848d066a327c1bf92b5250e36546d48d65030a06cc07393b08367115c2398dbf01a601a46e841af923a2cd410c92908357131c5f841a98dbe1b841ad8f79008d06162c08623098e025c36f8ddb1386384c2ce92bb066236940cf8ac51b25025e6ed8097030a1b8c84a86230cb2270c0cf92bb0661067e106805d1d25065e1988d931b4906160c285810dd5061626386dd17e6025c0c28ddb032e188c658833502b6083402e8ca2832f030c3118cb1066a0cc494392b50b3a39520c2c4c70b4616043118e12812f131c1fc80030b161a94a64853127a23b448708b3b212a366c2c086591386061435193df1eea108c1cf83c9032e07ac912819f075a083499791e1012d06168708659041a1a9426385311b3642544e18b3b27a2000c34e958927b62b7421183ad08fa205408281850692025e5d581a110724a444b48097138e2c120cfc6590d8653141068b7100ba067c74241a58c7e19e20d1ce73112620e429387db0f5e52ec41d41a19ace350a0cfc8931ce620e4249839707be1ed43e8852c833b17f4884928083370aec7e341978d4a187c87086a307ae19442e441958d7250a20c9c35b1b4105064b3855b030225aa043c5b70c32524469280870bca05045a2822a832304e4a4a818d8006324209cc9c702f204e42e983b71255)) (q (ReplayFast.packedGroup 6 0x1a402b8059119603f445989f900c207dc46d406180b201a4465806700ad0166034805700ca00d42ad806100b2060403188ec80b3156c3c58065119e228c6e785691162016443b406780ca00d4031c0bd145204fa030c55b00ae1e2c03280610d4e16e40338bd91cba018a033c5cb00ca228c4678dcf0149018e0fb80cb0179015e0ab80eb03e6015c0d9816c80af1dcc02b806300ce223c166826a82af1dcc02b806302ae05c493b888e82e3055c3b9805700c649dc0b6c88b1106156c44a878b00ca373c2b4888709be21ca075c78b006a01540d980ea82af1dcc02b806300ce469444e40698ace06fc004406580ca01a446a856711bd01a60b68069006901960b6803500ca01a60b8919680cb00d402b8373002a0194034819911f6000c0c188f3104a1f7c4748157250d066601a816d12a254dc44f81990aca22020ccc03502da0c6402b41718ffe209c0b8416d82da234c0c188250f1600d403381ab1b3206620d5c1ab0d4e05b44698183104a1dcc01a805700c6019c8d28d99113e36b48d641ab82da234c01a80671b3223f20cbc2f1057a0d3c6f08a92818316dc35386bf018219dc1148c131ea6186c631416d830620943b9805700c6019c8d281ab032e05b444f41ab82da25420cbc78b006a015c1b980151b9e05b446f88b90ab615a496588f3028e22020b6c7fd06ca46ba02bc03500ae1b1c01a86ab11a6015c0b686cb2a6601f20b6c0350d5e1ab445740fd9b9e229205ec78b02da03f46e780bc81fb1e2c4598dcf02d902f62ad88b480af20943c58851006a015c05d80bd032e49541308dad06ae23f44548dcf116e094407e41978ffa019c9d791af06ca234a05ec035017620943c581b5113a221405e805501d7220c4478dcf0ad2156c443887301d6225205ec8251fae07cc905888280af20943fe8851017a465c0cb81ab1a7a555c02b41ab904a06ac3c58dcf116600243c58dcf0ab606da0d5c8a50ab60604453419790a202f40cb9535006906664a88dcf117102f641281ab0ee6018c0338199017a06e48d88882837320940cc8c0112a102f641281ab0f16373c05e41b5904a06ce3b9806300ce46c205ec82b0e0602f495a865d27de495444340bd8d4e01841a882f12526465469e92b50d7e4a1c9c4865d23f24fbc2db889f0a6e02f20ccc7fd033106ae3fe878b1152373c45b8d3d11fa06666c791ae830700d40b8c07d0d9505b6453855b1149055e2b68546806b060401a81570abe15a446c415790f6156c43c40a5916202944684035806a00240ab800311e9055e0cc8035806a002204ec6571afd015e46f855b11e500d63528157013a019403480670b1606ac1ad924521c2060c14381b51c5605c40b68d8b1c96015c0d983f9006906d6a7786a5248a06ba0c1c6a529de49140c18f85035f000c9d9418380c601a40c1835b21c20a0c684827d047634820c1c35b29de4384141827d00ca018c0d78cf1030633b40da8e4d046a33ba0dac1c3037a092c3218ba5036906bea7786a5248a06bc0a393f127da06d602b85a2835f53bc00181ae80af14c402b41af9e9241ec3c341ab835606ba0d9c16d0b56170490d41af835e0d540da81b3114906d60da855b0006229a0dbc003116906d6031806710a221044268dcf0f1e1ddc8d241af8d4a438413781af0366159c420885711ce42540db41b380ca019c44788b303f23b8a0d7d0e10d4a018c03381af035a06cc2b381b911ce285c46181b5113906e60318067117a222c0dad1a5251e40fa0d9d0e104de070444741af84de06cc44781af1196157446c81470376455446d864f1f3906ce19b85670ab606cc4738a17036906ae00481ab001a14c40dc81c71082015ea7786a500ae49140e488c711be236c4659197076a43b20e4c06900ce159c46288d11db223520e3c1ab038e06e40e592670ace07220e5c56910e507262b48876838f06ac0dc888f10f215ac93388ca837306e442d41c1835e232c0dfc55d000623620ddc06500c6019c10082731dc6042497788b2835f194447388df035e236a0dcc6a50ad206e41378f7910e906e62b4883d06b243842b388570ca2239c0dbc86d035e21a20dad32b11d906ce458932b119d06be0318067232e46fc6dc41ab8012000c47a81998ab623820cbc8750ad222920c5c6c3008d06162e5804682d730dc11b8d4e82972b5c529834a8273416415040f58c8e438c32540db87562862006c00d001101de0cc9108801b003406d81c506b201dc6af838881b701dc4b2400d827205bc006820d06ae44041468388801b03d40068fd31f1a036ca2292fd0d9a05ac41c883f029505ae7e98b02829704e42d584cd0b4e3e342c184dd007d03d609c85ab099a01dc07a92fc827305bc7e9944516063f4c7c6800d01b60e0c09c8f8d030a01ec0e28383288a00347e986a507b6052c0b582550342559c59a92910d6a087c0fe818b23a105aea22816a830b07147c683831fa6003406d94450fc2307c40c822f107239d40cc95f70b4505ae0cc83f7098a168a0a5c2310182530209cc83900ee0954acf8423026f167c723407780ee01ea046d5a503f64a4203bc6a521663f4c7c6800d0012036c352808d026e01dc09c94451da24f44263837f038e42540b5814b29ce444c00f83c117dd052e08c81ab1a7d04e60048f8d029601dc09b808d1fa6003406d811902d6) (q (ReplayFast.packedGroup 6 0xfe45dc8acf05ba052c1db8e810dae0f3c50b80b8819701ec4cc8975002e0edc0fe800d0a2215a41ab856122c60f644d88913028204248708291277102e68b18b6881534fcc66140a1801a4c22031cdd702e500e68af92e8806b04640214023a5ee008a00bc0350072005c03180088117482c565406380f64044027806325ee01cc14981f32022022a049c6c7104a3f5c80c956c81171b1c4128fd7203228042b58b7c80e71a9c07780a500aa1a7c34b85bb1cf63fb4b0f406396e60ba43638fdb104a04247eb878b05fa07cc02a809315b5013e32b8cd0808b04ec00a4017806a00e400b807b004a0024a9a8044808f02b40578a14808b01140238c270ace3122023cb971796312463285690a2e1fe451c404591de0d4c90a86590dc6131c34a868f18924e242b48a39158a02a440681c30235005e004801700f6061c1ab80450ca6495402392571859011e05d89b2808b011c92a9011008a4bfc5cb4045a0220ba43639535104a3f5c17e81f3025201145914047a4aa54d463f4017802e011c005933701762c8c1ab88e71439011eabf8047009e1afc05d86bd24aa31f45a8927f18fd013e0278dd725d1016e39f87e4809f55fc02386eb0dd212c432e82c315823edc9598e10807300d401c80171806002460e804518a1011e0318cf28073005c6018035008e013c32988f70072351c12a800918a230740d484e1098e022c10885c702722b144469030809f31441278c1c808f005c01a807b190a00e46408047179e0b4c659941f1e72197c3f987a30eca1e0c983901d031e035a023c01700f6050c01cc6570d4e3df4628403580f6005c02d80350072300c5e78047017202840398c851546270432f80cf047e013a050c0fd0c3652bc4e0922d0142032a07ec5b923d2307205ccaa3179e0b4432e8073017243347eb877303f2482c181827516aa05a415e8a3c809f2704642804f0b6a03f43fe8631085a39ec51282bd019503f68668aa2819f4ebc4018779279902e60048d031cf63072039cf471839013e63d87d326c1011e00b80468073016c01c807b002e013c0fc84632012197495a8b28809f011c0a5804f00aa3f8403990110d06164c9ae407380aa07cc3638e11104a19743b9826d047e4b9495a8014809f07e47a3845720121c8c708804f0cba4ad4590405f847e4d1a027c11f0d8d00e602d8035066e01ec53a8a69009e2a740a580731e8e2a7c3559235021e1c04412882f15423f5c3d180ef260e07cc0c790090f260c0c1588039019e0dc47ca805e80e729fc02a856303e61a0c8048e111b1e296a027c05b002e061201ac01700f600d4023804f01720154077814b1e8e01cc550810f153d01ce0fc807301f902e60278aa317322f3c16881f9190632142dc8be71839013e0f9804f15462e645e7901905a21e0464187770e0603dc642404f83e602e453190190f0620bc534814b009e1b1a05cc1f301722da407e81130d5a2e4207ecb6905a2005435f85930d0636ba05cc1f3059e01ce80c87810e061ddc641827500e61a0425994e501722f345d9864f11e102e680c8fd70f3a1e0c417903f0b2e03f201aca75175200d45b9404f8b261a0a01ac07b002e300c1688be9006a2ffc1b28462806b00d417486ab1fb615843808e1114be13e41b183610cca013c7de405b80f6005c02d8c0301722dcc0818a130ad22fa2081c2e9004a2f5c5ee805503e60bf43c18563105e03f634186c681730094353801718060d4437186550c9e01548e480230fa5016e05c80fd02da040c0b8818317ae016a0c1c12903e640245614171a0221b1c083882517ae3f5c09481f32032402458c410381fa05b41a8810311ce04a40f98023201227ca011c35114fa210c0e2827700462af2081c0fd02da016c5eb87d3053204a432785b9058641ac83c925f020619740888463153629fc28c885480b7016c0fc900913ed016e52d89cf00b60434543416d8d4e048c95a865d01fa05b42318a6282db45a400490110d8e20947eb901903e6015407780a51eea39ea07ec6a7154603f495a865d0246180c5cc41238016350415940fd95460b3c06589c1264e321464a8b9906623c5205cc0b91546320416787ef047e33243b09451042e03f45aa8beb283e32143368d1d242503f63f7823f25262e641748cbf26063214a9989c0817302e44ec877c81732a740fc84632012197495a8b50813f4c9c00a40179306005c04f816d159d027e05c82d315d6027c30e81230ace2b8ca4a8b4e813f1adc07e4017930605c404f93ff032a26cc4da82d3002d05c64c1897502db027c00641578d6e1bac4e28add0639035695a832901a9052e16782d314d1048ea1787b681fb532400440d7847a40640ee82b106e21d6c110408f86aa4382013c03505a24e5c7b1903f1cbe326406b84b515a5007635e86b713821afc34b868f0d361a6419680c929d2048c69b802726d208bcae5884f015a007404780eb1e1e379479940eb8c462f9c31340cb96aa33fc55140bd83e603ca052cbe700a901a675184031d3d002e93792b5250e45a435f8351252634f417893890016056c8ac406782a2053c00d814a80cb33fc4e0406386b212dc1288dc720fe01fc1a581a7276101860c093b680b3254457389ef160e2b2468a8a5480af1b8423e86ef2a4d00d6032803500ae209436386ab264e234a02bc78b00ca) (ReplayFast.packedGroup 6 0xb9c04a809b177e1b0c048409b8136027c5e1409b812e2ef49938bc1159a507c58f40978c321ae49264095812e2f0c04a861f2849025e04a801501de07cc58f90091599025604a8bc3177a2c7c35786c7104600240018acd09c60b9c37e85af013e2efa04ac09501362efa04acbbd163e50145664091a6062ef42f58bc30c4e48d44128fd705fa07cc65c8d1f0b5a2f0432f8091021d01b65918649267500ce36080330002098435385b705e21a8c060819703024e04a9982588003013c04a8001197a1b0401980c50d860cd40364095809e00cc537886f170501b606580ce809f013c019c001012a01d44128fd7012e00cc03e890314fa40640f98055049e07e44c44033812a01d44128fd700da40640fc8097014a2f640008bd7006643fc33088888067029432a85b7012a01d44128fd700da40640f985e7078a025c0008bd900120f3441a8cbd0d4e1b040198eb30ff500ce36086a304b607c45f08033020a2a4c614875f1f7d01b6052809717b20024036800316dd01b603681f9012901b604a8075104a3f5c03640a5812a01d44128fd701a6015204bc09500ea20947eb809700aa07cc80c88cd0ace27fa04bc095014a195404b80d50caa16dc0f985e7078a0f34353807510561c0c06680d703f227347d58a0705a60d9433f40d78abe1b0403a88250f163f5c3cd8161233608fc0f88be1133103560f986a703f222447d593e0812f15a42ad8009012e000c43e40978ad2002406a855b012e000c63488e724de5244614835d1436020ca998728812f19542db80a503e6179c1e68001106a1a9c04a8b2b078a01d4412878b01d2495406b809681d319542db80a503e6179c1e2809505d20f3400088350d4e01d4412878b1656495406b933b2a16284a06bc6c117c213b411381f1047e096c8cd8445026a46ec2aa40d58ab615a40c08a00819b0604ab740a58302025403a88251fae4064ab74001800203342db80a51e8e025436080d505e2477c0628fe1231e13bc06b8349028e281206bc095000216dc05286c11e8e033406a80c506aa2812062c2f11a7a0d4406240d580ea20947eb80d383e601b2000c0010d86495419a40cd80020dcc1bc4095801201d4415870300064c9c6d592870cba19f425980950caa2fcc21d8c2901022d3a04ac00323ad01d603a86cb264e01f203ac6c70d961aac91c406da032050202fd20b0116156c58a405983e6118c0c4865d0eea017a01ec55b159d00860a792e300cd004e3538116800f0c4c61940018c363d1c2db86a70d82000401e816728de01b400982ab1fb2446c3b7953107861b8444b800713e228645958105249e058c27683491b4a02542298059252e275a009c06d0c3600f4791801300023d1c1fc85eb0042129403a93831e4e54043dc8713019a01ac8028d32819b186c01e8f2307f217ac0098021094a01b47a3800100ea4e0c79395010f6a3e8c1e583c30b6e059c35389f101d22caa03ac5b728de53c42f092a10dc24c3c77a812b13ea1c22010c61b007a01b47918167002610a4010842480db00f430d80d71a3d00f6009860f15bd004e000861b1e8e16dc3608613196e21841148013224a00f420a840f0db24f1ca7892a12a4a225c9368ceb1565004e1f585b70c36184c7a386a70c9e55a46f1811100262f6c7c1403d8c363cb42db86131e8e44940368411007901b630d8f271e8e16dca788f19112e116467582ab187100f630d86d900c1000601e80010cba16dc052861b02ce3c8c06a8f2f01ae008421284b3192d008630d841b0bbe3cb40108f270956361a010c0d3091a186c1fc85eb2a020e5c3d887b50f661ef438b8fa300ea0bc4101907d00da3b9478780211c5d01d630d85b70d4e1b048ef80e913e22054035853f1a6610d46a68075019903a618280e9020204146ff8ff31c5d035e30d85b728de08a40b38f4707f21a9c360864f2ad23fdc337811101da080c00989f117c20414927844d01ea38bc6d291b920a209847588d3281ab186c2db946f04523c8c0b38f4707f21a9c36083050a2201f421384290c9e55a41e183cb0406004c4f88be101d204040828a451bfe38bc6ce8f268003186c01e865d0d82183c00080d500fa193cab48203063d0356365882b0e063f9201ec5b70c363d1c1fc85cb0d823ccc3098cb710c20fb41f580d51e5a124406b8f2f082253c47fb8f19112e113c01e8ceb2b463c9a06bc6a70a2201f4215864f2ad2378c1e5820317c23e0a06ac415081e3cbc7fb807c819f1b043b840cb8bfe4ad202fc05f295d00ee01d800500fa24e2064c1a71c8d02e63688ce8815302a44d980b9019204bc05c80c90d6e005c1fc8c75019625d443189a5136a0f7406782dd17564bdc0a28913269e035406b86d1023243546dd40d79226398c7198159023236da06ac01701aa2692067c01705a6269406780d58a2a2662067c74b1e01032e05c815701931adc926832b0c322c0c4ae80c9136902e6006801707f202a44d989a5010e26d463a83dd01aa26d44ae8b03043e00043688ed48153266400b83b7015202e40fe945281730b4c05c40a981720b4c05c8017015250bc945895129de15a44f340a981520dcc0a58017076e50bc4ec85d281532bac0548a868173032c05c899913b2005c1db85d30fe61e0c03d856910c624bc4898a43146e257205cc0cb0b9608344ec80170d4a)))) (q (q (ReplayFast.packedGroup 6 0x12c031c55b160d012e00480030d6e009435f804b00bf156c5aa404b8d6e1af403240258d6e1afc35e804b004a270457a8b4319fe2a42012c009004a000c35f868f000a0054327806300be4ac450e405f804a018c02a81f30d7e001400a804b0012024400186a90d8e209441587731fae1c0c02f40638096001400480250d7e024400a80030d7a1aa434786c7104a20ac3b98fd70e06019c28f80bd00bf018c80c805e80cf002401280050d6e1aa402586bf01220054001806703e601cc363882f0f4620ac381933b207e3d8c0d684b304bd019e363882510561dcc381806320122ce2031c0f71495012e004802500061afc35e86b725ee012c0028015012203cc1968a1d11ce0a4c144862719a9012e004802525ee000c35b8b32804b002400186b70d7e1af401289c1265a2bd45a18f0518b9009600480030096305c35f80050d52018c36488250096005400480030d7a1a3c0518067032600940358cc923ad01ae0f78a8c80c71afc00280150d1e018c051819300ce2624a9b851c80cf012c00486bf000a0054051868f0326000c35483f9002e1b1c4128fd70aba475ca0484bc80c7012c00480032429012e35f813f22721afc002813f002a2bbc59e80910d521b2488b8db1104a20bc3c587a300962e2401d8bfa809738041af850f145a2c94545403b8d364672016c5af0b6a324a014cfbb0465008e05c86148043391c006859d001100160029255030200140118bd7009600840838095197100860338181000a008c5eb8029009600b4031937f269e1b0c2db806b22d24ad40108f25189a01cc05980ad0c4e23e429c803a80d700140c0802317ae041a010c0290041019e002802317ae0462025cfe1005200140118655005a1a9c0c08b8104160f34025910c80c700a4002802317ae00b4353818106a21bac737815f0dd100a6002802317ae06043619327005201d495a88250ce63f3c7eb81f3231e488496d82e505fa2d3a014c02900460014ab48bd7043a00b40c0806317d900a60028029264e03ca01fc0b709e100a600285b900cd008e01680050d4e060402a8023005200fc32785b91aaa44c405a8f9b04ba4b9201fc0090302008c01f80af017e06c450e4067805a1a9c0c08038807f001400480230052015401686a703021ba401f85b7007100a60028009030245a495a8033005200fe6268843143900a60118181005a00143538055170209740144039a31e2e040e89262804700b40028055004600e43e98e590d861bac353812303020a647d682de8073001401686e90dd61a9c1a881810071008e01686e90dd6001435383510302008c01cc15f01f239ba016c039005a259201cc039000a00b402a80090d7a1a9c0c0835914fa1b8c01192c51bba4a6c8ec88428073002401681c512c900b60028bd703021afc08340299fc24b92005c6eb09621ba2002c0090d86001499b800506b2060435f9169250e4ad4004923d038a210c005926f1caa2b04078835920d600fc38e8081208218b2002c005019e00a401680092a6600d2016c0cf000a4ad4339916903021f940a480d3041900160028071000a00b4010c1810f2900160168021005206043618ddd02a2033c35f9169250e4ad47928c4d00fa188c01a82bf015a1f94078917f10320d5c00290a71ca900b6549802d0b060022016c6bd0dd200b41ab80670072427a033d2510e0e18a450440398d7a1ba433a8a930302056c2c4402d830201f4036402183020d4401c802d0d7a524454986e90cda39bc0d38020805b00e41a88029030201ac73780f10136019c0a788c1005a09640219028813700e40358e6f06a234b2035c039027a56040c080f1043a25e201cc18100d61af40658bed0dd2031c01c865d01762d7c71b406b86a224c403e83511262060401483f9002e01ac34d86a90d7e478405d86c5047e20943fe855b18b24ebc62d406b9fa23c92014c18100524ad4066402980d6541404d80290fca027c12a92bf240a2fc204fc4a5214900a6014809b013e3e2c40986ea813f026c0359505004a1b0c04f92871ae6167429d409f80d6483ca8280250d860cc4672409b830200a41ab8e5500d6026c33c91690199026e04f80290ce2026c3f280a50e0e2b02052d2c90051026e33880290ca6027c04d83571caa2fcc56089dd0185027e04d806b2a0a0094361920f291a3cf204dc02906ae3954252818100520354004402980d600a405d8b1d0d8e20947eb818113f6027c05280bb0136482a04fc9d3148627aa038c181018100a6a8286c300524634721820d00ba3a92014c06b2a0a01c40148019042648bc058407180d61afc57c926f256a45a4a8280250d8601c45978127189a0aec06e80f10ca205749d18e6719760df490c407180d649bc95a9505004a03c41068ca702f6278450d406b8d86002406b809f014e1b84067807510561c0c06b92b50cba00a400c806b00e2084c3f28f590905029e35e818101ae033c0aa934f2a664dfc94395050d8603a400c806b014e48bc1c49231214e00ec014821281d3002406b86c3013f03ec078809f04bd035e0048c692922060406ac0cd01a70d5c937815b018649443149236819f0604066c0bb1645032e6349491152656040ad8bf6818b376c56040c1817625e2052cb010abe27aa04fd4910d7a376c50d409ba9562fea04ac6c3006603aa048cb1f159a) (q (ReplayFast.packedGroup 6 0x5499c4055802a4452027c015249d012e00a91ac808f00548564045802a43a201fc0150dc500f600a86a2806b511401a403b802a3de40e280568067156c0004017802a4912000c0090152000460e8009002a00ec5cc8c91248a2a8c9968c6b189e2c1c00b803d16aa00fc640804f006500fe1db8c0e807b005401d8b99192249145518b070d6a00f45e7835917ae4254640942d190900f6168835f1ab2356c98b8377190a08fc64087a119a652ba01dc0151922285c9ba8c80806732fc6424027895e43ca012c2551f4d00760008060802b000435280608017021c792400582323a2c08a8d6c80030024012800106b6217400a803b000a1b7434a835b10ba009c93792f7003a1ba40058f2525760afc626911902590016000802506b6217400a803b004e49bc97b801d1386002c000802506b62174001801524de00cc02380050d86030c95a82c10f4d00ee9378003292231a40198a14802b009400080150326001499392f70d860ccc3034033800a1b0c09d4027945249bc001804713d900060128003000a0074000802720221b1c4128fd7007a00ec01f8033008a2a74905813f00cd0116002800320221b1ca9b8b57179500fe00180448077001400180270002404401d86c6807b000c5908b5714b500ce00180150066001480886c7105e1e8c1bd8a63132629a2013c027007a156c000800501220074363882f16ae01643d1899314ad00f600086ad0d5e156c59b40278002005401280330ab60004002801d012200f435680271b5e2a2a013c001000604fc3638027104900f65428ae92a6e30fa019c6a70c9e4ac2000c01d0dd2197403a882b0e06000c002867f00020b4c02f4001807e0094000835500ea000c002801d2a6e2d5c4b88edd0ab6239c0254001807a015401f8075104a3f5c001800500b21e6c174805b0002005c5508a870a4613d49a08033153d00060028075007a00fc02a805900b60ba42ad8a8f00c60004546406380ea20943fe811d0a8249f202fd44912e1016e4128fd7289d0166001801d16de2d5c4b8855b16d1015601f803d00ea20947eb802500061b0c027805503e6016480c8b6e809f55a44f680ad0996020437990370a71012e03a800514a22f2a01fc0750006001400e803f0ab601164c68ace807f00744af8970807b00140c54027a3ae4854664810a804b007400280270dd2197403a882b0e06000c0128971007a157c9ee8a86807b4f744e64025807a0094943856d006601d441187d9000615a42ad8017146a37d451d403d80062c8c0138075104a000c5a78cc9267500ee00e809116ae2a1a013c003004e2872016cb111a4e2432013c0270ca600949378003000a1b0c00e925b13da02b42658083090e4e8c1cd802d0d4e013c2dc8fcf045a2aec19a8322805b009c92d802513da1b0c993802d099616ac01a8538805b000c012802724b627b42658083003a194c243926f015a4e8c1cd86e90dd6190431e9327015e272414e805b0dbe014c42c8a192579009e03e8005000600943618027009e28741318003052601ca013c003143a009c0128659007600b401a4027804e009432c803b005a49bc00286c3003a00fc02280af0079011632c80030cf2030c6de86e6807f1b0c0138005015a00f629c8f34804f009432c803b005a009c001801d269e49bc36185e9098e132c37586211ba64e7cab7403b8886131c5f9402d98d2524432c926f000630a450d8083230a4e8a013c0050d860112012c0250146000c591402580062ce400a932701e607cc0019009169d00760048003004e475c01380250012007400186b700c500760048027004a000c35f801d027e156c580401d8d521adc35e80050012009400e802700063f3c01692f7169d00b601e81f30ab6044c5274027803a009400480030d7e1af435b86a90d2e1a3c016803b212a012c013851f007e017c0f98fce80bf1b144128fd70ab6022a01fc5111bee49841e38be72142338a013c05f0096007401d8651001200b401286bd0d2e009c2888df7078e2f9c01f8ce2804f1afc0048003004a00b4002804b00be1af43548b392486445c6d8879f102207cc0868073024a4cec37d80270dad017e004804b003a00ec016802500061af435492f703ee03cc0f9855b0125012e3478009007600b401280030d7e012c92280a30af5012e004803b005a000c35f813f24f200b435f80090076000c09f8bd1005a009428b868f0d7e002400e803b0d521af4001813f0096370441787a310461e14412878b222e017c28f84490a1e0d7c7e48aac80bf0094016800900761afc001813f0af5012e00280030ab62f2a01dc02d004a0024001804b00be00b400e86bf0d521a3c032803b0326028c3f281f324b22832032c05f005a009400480030d7e0194033d2150ace156c1008a7e80bf00b400480030d7e017c02a81f300cb445c25e405f805a002401280030097148c02f402d8d6e018200ec6bf002a007400480030d6e4cb435e80250d52018c00a8003005a156c640402d802a2704016800300960b9c2e683b700bf156c00b404b8006017c00ac0050029007635b86bd13821afc0258065003a019c55f8a55102601e456a406780121adc001932d0d7a270401286bf00be16d435482e710361fdca08401d8d7e1adc4b18ab325ee204c00e40658d6e00240018c1c8097002400186b7004a) (ReplayFast.packedGroup 6 0x17542fa805500860f5a003c007004a3f1c97e800d00061adc5e280170bfe019a00bcf8d004a3f1c97e8ded1c8e167c000801700061adc361858b064e05ac34f81790c3e00d46128065011500967e38f8d25fa49bc00b8007035a37b40e18025107200340148fc70cba004c728892c804b3f1ca0785ff004d001e7e392fd0002005c006801300061adc2d589cb201e3dfc0bc807b16e230c402e81f90132175449688390582176c916864b1e49000697e86b7000e000402d8af88003001c009800d05ba3e34195926f002e4bf400180010d6e187c0ca819f05e60c3c07f82f123ce097402e8b71006e157c02040078026003416e8f8d065649bc00b92fd0006000435b86c3004a001c0bc861f032a131c26684c5004e00b495a867300d6026a016c179098a133493780030002162c8488ba50ab6068a013cadd04461f5a003cf8d001a0cac97e83f90122001c18780950c4a0e9495d402180061adc0648dfb2b6a053a00bd2fd002608342ee801700a2009200bd2fd0026003410682dd02de05e42ee8fe10132452c5b8916c8027005c0228fc7004e005c01092fd00061adc0168053013205bc32b92f70bae1774025934f00be05e46b1800d0d6e004c67b916d05a62422029c053004e160c016802125fa005c00180010e0e09546a3806102f2189484f84cb176e01d40a7806c80eb0d6c94e803f258a0a0c56b4061804e005c263802d00060004260855f00e9014e01680210b4d00b609b8027805a008400b92fd00a2095403b80272501014604c816f18e900b60108025002e014c01092fd0bba084400186b700e100961d7842302f1008635b93d50a62008463a8c6921ce027400b8531004231d4634802480431adc914801700420d6c02294688043005c022801700061adc038853102f20084011802d010e011e09780968043005c00186b700e214c40bc8021004600b61e780531322196498940218232005c00186b700e214c40bc851104c22b7401185dd0bb24c3c6a99509166a00640908d791aba460469d40198d6e47bc9378062802f098400186b70042066c00c80ab015e039406e80610a6200b400b865907de014401f87292a82019c02382b90b72018c0084047823214c40bc8625008e5422016c0610a62008400c80dd01ca038405780ab010631d48738f991f4e0594017902724ba14c40bc8003029e0224368802c8113000c000806f022a22fc03a408380c214c40bc80210032037407282d90156008c1e793c31f6a4b1c0b292f721b204b40089509166a347c3e0865f204900460bc86d11d1e08dc00840618042006407280e10b550066010819b0032003417040198042503c29881790336020c00c802b1f4e01841e884d30045018603082e08107066c35b80c3018a40d2028c27d04f200fa010c0210d6e0a5c02886eb00ff160c6e94051804210fc03f92fd1f1a003405780ab015a0a5c001832b0112051450a8083099a01fc97e8021052e02b405580af1f1a003419580890c4a358c0a2922d01c6000c35b934f1f8e47e40d283a500c6014406c88391221022604480958d6e3f1c2fa85ff00c6552a044c00305e6183499392cc810701fc21f80ad0de6063203fc6b72452008435b93d501cd01d62ae890c80db04640a9855b121d016e2fe8fc6808f01ec298819125210086036843f0d6e01fc01086590106018403a8ddb008e16a42c080c300b649344f092b480b71b4402d8c2902ad01d635b85e90656493402dcc1125bd008621f806d00fe14c435b80891bb600842d4858100b601341e793c30cae0594a398add0da24b7a02dc179004631d4a48817900461adc02d807520ed024e368860525bd01d635b80750bfa526473a407580ea0e9433c4021804243ba044c5310b36037c57984d280ff14c497b807f292a0f3c03c80858b36391a03cc5310d6e376c03a909f1f8d01d60bc862515f21852036c43f001a3e3472385830b02024c056806d18520caa036c43f1c8e16042c18093015a022435b8dd317f201e403a81af010a4bdc97e8f8d001a1894036841700d60254195406d81124bdc21f8e470b02160c04980ad00061adc6e98bf900f24bf4312800100da0b949c8855b133a4c0c4cf407981120d6c21f86b71c8e160c2c08093015a374c7c6800d00f2475419540798112021497b843f0d6e391c2c18581012602b46e98bf9013e1adca228c2900f1027e044843f00061adc72385830b02024c0568dd317f201d497b92fd000201240358fc70582026e41c855d131d024e46480c301be16aa048ce891ce5022621f8e470b02160c00680030d6e02445878feb2962037c061809307f2134c044809b18524c2204dc3f9001a169404d8131000e0ffc404916d06ea25bc739409b87f200342d29309012b036c0bb40939c8e160c2c0800d0122037c061800329621adc97e8f8d0d86162c0bc861f06560654263841713da4ad445d806b0582022a048cbb50b55022e41c81a303422444086939080fb05fc4c8862c80a348c40288a1b0b5500a64b88029001100ce35b864f29de000c047825d15b100a60018032802b00540144039802a00e203cc015181501d600a819280a30054028400f802a003a039c015026501c600a8b8080db0054596406b802a270a033c0150459019600a8ea080c7005442c4061802a42ca02fc0152255016e00a8c6280b3))) (q (ReplayFast.packedGroup 4 0x1e200ac00f0002001c298817908fe3e64011400f8d6e0004723800d015a01fc003853121fe16742c085830026000c01d8057007e023c00b804d02fa4ae40ba9241001e0f54915805918524ad432e82c1063a1b443e0400f801a02b400080070a6243fc72386b70b06004c6e4819b000600541e28c29256a055c0bb865d0da20064096810103ca003a00ac6b723de385c00a801b065600e496f401b9ad2237200bc0011c8e167402b800d000e000c21d86731f8d003600080070a6243fc723859d0b02160c00186b701860034040801700ae023c241843b0736006c0bf807d23ce152c2dc803c8037336c96385b9009d005e04084811a36034481386510ebd003600080070a6243fc72385830b02030c006801700021b447238581000e14c40bc8013041a006c888918b1f32120406e80928037083408c8e8f011a4d9200bc00d0002046472380070a6205e4009820d00223724a84808d00d10046106811900de023475184091d31003632a800d00220f3400980030d6e01cc00b80710415005e68f8f24802300047238dc9000e14c400186b70c3217742ea801900ce0042006c6550002391c003853102f235fc8888022800f0214000c0a100024bf400380490732104c0ce40079f1a4bf4000926f0d6e3f1c0038fb1025a018c07f801b005e) (q (ReplayFast.packedGroup 3 0x3f1a005c0011c8e14c4884801f0062444400280130da21864302820f25bd00160018e47000e00042988179004600140159108800b066c72385830b02030c06e800300021674003853102f2004c0119111221200c4017801f204e00840bf80050022082c0a640058002391c2988003000e05e40119109204e444400680130da21864908820d011a0012001c013001a002c91380ad0005002e0c6800d000214c4a498fb51c8e1674010817e800700040068531079e4f0c0c680330016003c0018046801f1adc792400b8002003429883cf2786063401986b7001500360018c91001a02b400080070a6243fc00780150caa) (ReplayFast.packedGroup 1 0x7400480010a6205e40038003004600140008e470a62004c8848031003e002c1058e751dae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35713 : (runProg 6 (evenMask 217) (s35713,get4 s35713 0) p35713).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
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
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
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
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h4 h12 h20 h28 h30 h46 h52 h56 h64 h68 h76 h84 h90 h95 h106 h107 h120 h127 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s35713 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3806,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z882,Z4971,Z882,Z882⟩,⟨Z1823,Z5683,Z1823,Z1823⟩,⟨Z2647,Z7265,Z2647,Z2647⟩⟩,⟨⟨Z288,Z4107,Z288,Z288⟩,⟨Z1108,Z5261,Z1108,Z1108⟩,⟨(R Z1972 u110 110),Z5826,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),Z7514,(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4703,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5391 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2194,Z6938,Z2194,Z2194⟩,⟨Z3333,(R Z7716 u52 52),Z3333,Z3333⟩⟩,⟨⟨(R Z701 u110 110),(R (R (R Z4840 u12 12) u76 76) u107 107),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1646,Z5540,Z1646,Z1646⟩,⟨(R u127 Z2435 127),Z7103,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z943 u3 3),Z5005,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1861,(R Z5718 u107 107),Z1861,Z1861⟩,⟨(R Z2713 u120 120),Z7300,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u7 Z315 7),Z4248,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1128,Z5288,Z1128,Z1128⟩,⟨(R u71 Z2010 71),Z6374,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2963 121),Z7557,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R (R Z4769 u12 12) u76 76),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨(R Z1390 u95 95),Z5435,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2254,Z6986,Z2254,Z2254⟩,⟨Z3382,(R Z7751 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4864 u12 12) u76 76) u106 106),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1698 65),Z5570,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2498,(R Z7133 u28 28),Z2498,Z2498⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3983 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1025,Z5037,Z1025,Z1025⟩,⟨Z1902,(R (R Z5756 u106 106) u107 107),Z1902,Z1902⟩,⟨Z2761,Z7415,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z332 71),(R Z4434 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1174 71),(R Z5328 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2057,Z6884,Z2057,Z2057⟩,⟨(R u121 Z3059 121),(R Z7593 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z629,(R (R (R Z4787 u12 12) u76 76) u90 90),Z629,Z629⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5469 u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u46 Z2300 46),Z7040,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3430,(R (R Z7792 u52 52) u95 95),Z3430,Z3430⟩⟩,⟨⟨Z798,(R (R Z4896 u12 12) u76 76),Z798,Z798⟩,⟨Z1739,(R Z5613 u106 106),Z1739,Z1739⟩,⟨(R u121 Z2547 121),Z7163,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3666⟩⟩,⟨⟨⟨Z194,(R (R Z4018 u12 12) u76 76),Z194,Z194⟩,⟨Z1076,(R Z5225 u106 106),Z1076,Z1076⟩,⟨Z1931,(R Z5784 u106 106),Z1931,Z1931⟩,⟨(R u56 Z2828 56),(R Z7466 u52 52),(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4583 u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5363 u90 90) u106 106),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u57 Z2093 57),Z6900,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3208 126),(R (R Z7643 u28 28) u95 95),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u46 Z659 46),(R (R Z4807 u12 12) u76 76),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1555,Z5495,Z1555,Z1555⟩,⟨(R u62 (R u46 Z2360 46) 62),Z7075,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3509⟩,⟨⟨(R u65 Z843 65),(R Z4941 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1788 u3 3),Z5657,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2607,Z7219,Z2607,Z2607⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3823,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z909,Z4983,Z909,Z909⟩,⟨(R u4 Z1831 4),Z5691,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2652,Z7273,Z2652,Z2652⟩⟩,⟨⟨Z292,Z4204,Z292,Z292⟩,⟨Z1113,(R Z5270 u106 106),Z1113,Z1113⟩,⟨Z1977,Z5839,Z1977,Z1977⟩,⟨(R u57 Z2946 57),(R Z7520 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z440,(R (R Z4738 u12 12) u76 76),Z440,Z440⟩,⟨(R Z1363 u28 28),(R Z5397 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2206,Z6953,Z2206,Z2206⟩,⟨Z3341,(R Z7732 u52 52),Z3341,Z3341⟩⟩,⟨⟨Z705,(R (R Z4845 u12 12) u76 76),Z705,Z705⟩,⟨(R (R Z1656 u95 95) u128 128),(R Z5545 u106 106),(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩,⟨(R Z2449 u107 107),(R Z7108 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3861,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z961,(R Z5013 u106 106),Z961,Z961⟩,⟨(R Z1869 u68 68),Z5727,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7322 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4291 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1139 7),Z5294,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2018 71),Z6502,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3018,(R Z7568 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z531,(R (R Z4773 u12 12) u76 76),Z531,Z531⟩,⟨Z1427,Z5446,Z1427,Z1427⟩,⟨(R Z2264 u12 12),(R Z6994 u28 28),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3388,(R Z7759 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4870 u12 12) u76 76) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1704 65),Z5590,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2504 u110 110) u128 128),(R (R Z7143 u52 52) u95 95),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3991 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1049,(R Z5195 u90 90),Z1049,Z1049⟩,⟨Z1911,(R Z5762 u106 106),Z1911,Z1911⟩,⟨(R Z2769 u125 125),Z7427,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z336 7),Z4488,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R Z5338 u90 90),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨Z2069,Z6888,Z2069,Z2069⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7605,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z637,(R (R (R Z4791 u12 12) u76 76) u90 90),Z637,Z637⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z5475 u107 107),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨Z2332,Z7046,Z2332,Z2332⟩,⟨Z3446,(R Z7801 u52 52),Z3446,Z3446⟩⟩,⟨⟨(R Z805 u76 76),Z4925,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1751,Z5625,Z1751,Z1751⟩,⟨Z2556,Z7181,Z2556,Z2556⟩,Z3690⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4027 u12 12) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,Z5239,Z1088,Z1088⟩,⟨(R u46 Z1942 46),(R Z5792 u107 107),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z2838,(R Z7484 u52 52),Z2838,Z2838⟩⟩,⟨⟨Z387,(R Z4607 u107 107),Z387,Z387⟩,⟨(R u57 Z1242 57),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2105,Z6910,Z2105,Z2105⟩,⟨(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128),Z7669,(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u46 Z670 46),(R (R (R Z4817 u12 12) u76 76) u107 107),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1564,Z5513,Z1564,Z1564⟩,⟨(R u62 (R u46 Z2367 46) 62),Z7083,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3519⟩,⟨⟨(R u65 Z851 65),(R Z4945 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1792,(R Z5664 u106 106),Z1792,Z1792⟩,⟨Z2612,Z7231,Z2612,Z2612⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3828,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4993 u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1846,(R (R Z5708 u106 106) u107 107),Z1846,Z1846⟩,⟨Z2660,Z7283,Z2660,Z2660⟩⟩,⟨⟨Z296,(R Z4216 u106 106),Z296,Z296⟩,⟨Z1118,(R Z5275 u106 106),Z1118,Z1118⟩,⟨(R u7 Z1987 7),Z5855,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2951 121),(R Z7527 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R Z4742 u12 12) u76 76) u107 107),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1370,(R Z5406 u90 90),Z1370,Z1370⟩,⟨Z2242,Z6964,Z2242,Z2242⟩,⟨Z3355,(R Z7741 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4852 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1663 1),(R Z5551 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2463,Z7123,Z2463,Z2463⟩,Z3606⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3866,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z968 u84 84),(R Z5017 u106 106),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1874,Z5733,Z1874,Z1874⟩,⟨(R (R Z2740 u54 54) u61 61),Z7378,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z324 71),Z4379,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1146 7),Z5301,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2023 71),(R (R Z6562 u28 28) u52 52),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3032 57),Z7582,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4777 u12 12) u76 76),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5454 u106 106),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2285,(R Z6998 u28 28),Z2285,Z2285⟩,⟨Z3415,(R Z7765 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z774,(R (R Z4876 u12 12) u76 76),Z774,Z774⟩,⟨Z1720,(R Z5598 u106 106),Z1720,Z1720⟩,⟨(R u57 Z2512 57),Z7149,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3999 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1058,(R Z5201 u90 90),Z1058,Z1058⟩,⟨Z1921,(R Z5768 u106 106),Z1921,Z1921⟩,⟨(R u126 Z2806 126),Z7437,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),Z4531,(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R u56 Z1197 56),(R Z5345 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2078,(R Z6892 u95 95),Z2078,Z2078⟩,⟨Z3117,Z7613,Z3117,Z3117⟩⟩,⟨⟨Z649,(R (R (R Z4795 u12 12) u76 76) u90 90),Z649,Z649⟩,⟨(R u126 Z1530 126),Z5482,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7058 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3470,(R Z7813 u52 52),Z3470,Z3470⟩⟩,⟨⟨(R Z809 u76 76),Z4930,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1760 u106 106),Z5632,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7200 u52 52),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3703⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4054,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5248 u106 106),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1956,(R Z5802 u107 107),Z1956,Z1956⟩,⟨(R u127 Z2865 127),Z7495,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u1 Z396 1),Z4631,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1274 121),(R (R Z5377 u90 90) u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2140,Z6921,Z2140,Z2140⟩,⟨Z3317,(R Z7692 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z683,(R (R (R Z4828 u12 12) u76 76) u106 106),Z683,Z683⟩,⟨(R Z1579 u63 63),(R Z5523 u107 107),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2408,Z7090,Z2408,Z2408⟩,Z3527⟩,⟨⟨Z859,Z4954,Z859,Z859⟩,⟨Z1814,(R Z5668 u106 106),Z1814,Z1814⟩,⟨(R Z2635 u52 52),Z7245,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3833,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z918 20),Z4998,(R u20 Z918 20),(R u20 Z918 20)⟩,⟨Z1852,(R Z5712 u106 106),Z1852,Z1852⟩,⟨Z2694,Z7293,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z305 7),Z4228,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1124,(R Z5280 u107 107),Z1124,Z1124⟩,⟨(R u7 Z1995 7),Z6142,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2956 121),(R Z7544 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R (R Z4746 u12 12) u76 76),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1381,Z5423,Z1381,Z1381⟩,⟨Z2247,(R Z6980 u52 52),Z2247,Z2247⟩,⟨Z3375,(R (R Z7746 u28 28) u52 52),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4860 u12 12) u76 76) u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1689 65),Z5564,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2472,(R Z7129 u28 28),Z2472,Z2472⟩,Z3613⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z3895 u12 12) u76 76),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u20 (R u4 Z976 4) 20),Z5030,(R u20 (R u4 Z976 4) 20),(R u20 (R u4 Z976 4) 20)⟩,⟨Z1897,Z5748,Z1897,Z1897⟩,⟨Z2748,Z7400,Z2748,Z2748⟩⟩,⟨⟨(R u71 Z328 71),Z4407,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1161 71),(R Z5319 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u56 Z2044 56),Z6638,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z3046 121),(R Z7589 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z620,(R (R Z4782 u12 12) u76 76),Z620,Z620⟩,⟨Z1458,(R Z5465 u106 106),Z1458,Z1458⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),Z7018,(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3424,(R Z7773 u95 95),Z3424,Z3424⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4881 u12 12) u76 76),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1729,(R Z5609 u106 106),Z1729,Z1729⟩,⟨(R u121 Z2538 121),Z7155,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3651⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4010 u12 12) u76 76) u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1072,(R Z5213 u107 107),Z1072,Z1072⟩,⟨Z1925,(R Z5774 u106 106),Z1925,Z1925⟩,⟨(R u126 Z2818 126),(R Z7448 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4559 u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1222,(R (R Z5354 u90 90) u107 107),Z1222,Z1222⟩,⟨(R Z2082 u120 120),Z6896,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3121,Z7627,Z3121,Z3121⟩⟩,⟨⟨Z653,(R (R (R Z4803 u12 12) u76 76) u106 106),Z653,Z653⟩,⟨(R u126 Z1542 126),Z5489,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z7068,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3500,Z7843,Z3500,Z3500⟩⟩,⟨⟨(R u1 Z817 1),(R Z4937 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1764 u106 106),Z5648,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2596,Z7207,Z2596,Z2596⟩,Z3716⟩⟩,⟨⟨⟨Z269,(R Z4083 u106 106),Z269,Z269⟩,⟨Z1104,Z5252,Z1104,Z1104⟩,⟨Z1963,Z5819,Z1963,Z1963⟩,⟨(R Z2874 u120 120),Z7508,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u65 Z421 65),Z4655,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1280 121),(R (R Z5383 u90 90) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u46 Z2149 46),Z6928,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3323,Z7707,Z3323,Z3323⟩⟩,⟨⟨Z690,(R (R Z4834 u12 12) u76 76),Z690,Z690⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5530,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2426 u63 63),Z7096,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3534⟩,⟨⟨(R u20 Z875 20),Z4959,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1818,(R Z5678 u107 107),Z1818,Z1818⟩,⟨Z2643,(R Z7252 u28 28),Z2643,Z2643⟩,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3809,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z883,Z4972,Z883,Z883⟩,⟨(R u4 Z1825 4),Z5685,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2648,Z7267,Z2648,Z2648⟩⟩,⟨⟨Z289,(R Z4191 u90 90),Z289,Z289⟩,⟨Z1109,Z5266,Z1109,Z1109⟩,⟨(R Z1974 u110 110),Z5830,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z2939 57),Z7515,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4734 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5392 u90 90),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2196,Z6939,Z2196,Z2196⟩,⟨Z3335,Z7723,Z3335,Z3335⟩⟩,⟨⟨(R Z702 u110 110),(R (R Z4841 u12 12) u76 76),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1649,(R (R Z5542 u106 106) u107 107),Z1649,Z1649⟩,⟨(R u127 Z2437 127),Z7104,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3858,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z954,Z5006,Z954,Z954⟩,⟨(R Z1866 u68 68),(R Z5720 u107 107),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7303,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4271 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1129,Z5290,Z1129,Z1129⟩,⟨(R u71 Z2012 71),(R Z6394 u52 52),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7559 u52 52),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R (R Z4770 u12 12) u76 76),(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨Z1391,Z5436,Z1391,Z1391⟩,⟨Z2256,Z6988,Z2256,Z2256⟩,⟨Z3384,(R (R Z7752 u28 28) u52 52),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4866 u12 12) u76 76) u106 106),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1700 65),Z5582,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z7134 u28 28),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z3986 u12 12) u76 76) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1032,Z5038,Z1032,Z1032⟩,⟨Z1903,(R (R Z5757 u106 106) u107 107),Z1903,Z1903⟩,⟨Z2764,Z7416,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z333 71),Z4447,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1182,(R (R Z5330 u90 90) u106 106),Z1182,Z1182⟩,⟨Z2058,Z6885,Z2058,Z2058⟩,⟨Z3071,(R Z7594 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z631,(R (R (R Z4788 u12 12) u76 76) u90 90),Z631,Z631⟩,⟨Z1481,(R Z5471 u106 106),Z1481,Z1481⟩,⟨(R u46 Z2304 46),Z7042,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3441,Z7797,Z3441,Z3441⟩⟩,⟨⟨Z799,(R Z4921 u90 90),Z799,Z799⟩,⟨Z1741,(R Z5615 u106 106),Z1741,Z1741⟩,⟨(R u121 Z2548 121),(R Z7165 u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3668⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4020 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,Z5227,Z1077,Z1077⟩,⟨(R u46 Z1935 46),(R Z5789 u107 107),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u56 Z2829 56),Z7470,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4590 u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5365 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u57 Z2095 57),Z6904,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R Z7645 u28 28),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨Z663,(R (R Z4809 u12 12) u76 76),Z663,Z663⟩,⟨Z1556,Z5497,Z1556,Z1556⟩,⟨(R u62 (R u46 Z2362 46) 62),Z7078,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3512⟩,⟨⟨(R u65 Z845 65),(R (R Z4942 u90 90) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1789 u3 3),Z5658,(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨Z2608,Z7222,Z2608,Z2608⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3824,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z4984,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u4 Z1833 4),Z5696,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2656,Z7274,Z2656,Z2656⟩⟩,⟨⟨Z293,Z4211,Z293,Z293⟩,⟨Z1114,(R Z5271 u106 106),Z1114,Z1114⟩,⟨(R u7 Z1981 7),Z5841,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2947 57),(R Z7523 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z446,(R (R Z4739 u12 12) u76 76),Z446,Z446⟩,⟨(R Z1364 u28 28),(R Z5398 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2207,Z6955,Z2207,Z2207⟩,⟨Z3351,(R (R Z7734 u28 28) u95 95),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4847 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1657 u95 95) u128 128),(R Z5546 u106 106),(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩,⟨Z2454,Z7112,Z2454,Z2454⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3862,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z964 u84 84),(R Z5014 u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1870 u68 68),Z5728,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨Z2719,Z7337,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z320 71),(R Z4299 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1141 7),Z5296,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2019 71),(R Z6538 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3020 57),Z7574,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4774 u12 12) u76 76) u106 106),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5447,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2266 u12 12),(R Z6995 u28 28),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3390,(R Z7760 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R Z754 u95 95),(R (R (R Z4871 u12 12) u76 76) u107 107),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1706,Z5591,Z1706,Z1706⟩,⟨(R (R Z2506 u110 110) u128 128),Z7145,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3994 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1051,(R (R Z5198 u90 90) u106 106),Z1051,Z1051⟩,⟨Z1914,(R Z5763 u106 106),Z1914,Z1914⟩,⟨(R Z2770 u125 125),Z7428,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4515 u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u56 Z1191 56),(R Z5341 u90 90),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2071,Z6889,Z2071,Z2071⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7607,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z644,(R (R (R Z4792 u12 12) u76 76) u90 90),Z644,Z644⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z5476 u107 107),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨Z2334,Z7048,Z2334,Z2334⟩,⟨Z3447,Z7808,Z3447,Z3447⟩⟩,⟨⟨(R Z806 u76 76),Z4926,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1754,Z5626,Z1754,Z1754⟩,⟨Z2560,Z7189,Z2560,Z2560⟩,Z3691⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4030 u12 12) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1097 u30 30),Z5240,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1951,(R Z5794 u107 107),Z1951,Z1951⟩,⟨(R Z2851 u63 63),Z7490,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4615 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1244 57),(R (R Z5374 u90 90) u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2126 121),(R Z6915 u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128),(R Z7683 u52 52),(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128)⟩⟩,⟨⟨Z679,(R (R Z4818 u12 12) u76 76),Z679,Z679⟩,⟨Z1574,Z5514,Z1574,Z1574⟩,⟨(R u62 (R u46 Z2368 46) 62),Z7084,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3521⟩,⟨⟨(R u65 Z853 65),(R Z4946 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1794,(R Z5665 u106 106),Z1794,Z1794⟩,⟨Z2613,Z7240,Z2613,Z2613⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3829,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z915 u90 90),Z4994,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1847,(R Z5709 u106 106),Z1847,Z1847⟩,⟨Z2661,(R Z7285 u52 52),Z2661,Z2661⟩⟩,⟨⟨Z297,(R Z4218 u107 107),Z297,Z297⟩,⟨Z1119,(R Z5277 u107 107),Z1119,Z1119⟩,⟨(R u7 Z1990 7),Z5858,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2952 121),(R (R Z7529 u28 28) u52 52),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4743 u12 12) u76 76),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1375,(R Z5413 u90 90),Z1375,Z1375⟩,⟨Z2243,Z6967,Z2243,Z2243⟩,⟨Z3359,(R Z7742 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4855 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1666 1),(R Z5552 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u46 Z2465 46),Z7124,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z969,(R Z5019 u106 106),Z969,Z969⟩,⟨Z1879,Z5734,Z1879,Z1879⟩,⟨(R (R Z2741 u54 54) u61 61),Z7379,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4383 u106 106),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1148 7),Z5308,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2030,Z6602,Z2030,Z2030⟩,⟨(R u57 Z3033 57),Z7584,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4778 u12 12) u76 76),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5456,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2289 u106 106) u107 107),(R (R Z6999 u28 28) u52 52),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3417,(R (R Z7768 u28 28) u52 52),Z3417,Z3417⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4877 u12 12) u76 76),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1723,Z5600,Z1723,Z1723⟩,⟨(R u57 Z2515 57),(R Z7150 u52 52),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4002 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1064,(R Z5203 u90 90),Z1064,Z1064⟩,⟨Z1922,(R Z5769 u106 106),Z1922,Z1922⟩,⟨(R u126 Z2807 126),Z7440,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),Z4535,(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z5346 u90 90),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R Z2079 u120 120),Z6893,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R Z3118 u128 128),Z7614,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z650,(R (R (R Z4797 u12 12) u76 76) u90 90),Z650,Z650⟩,⟨(R u126 Z1535 126),Z5484,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7060,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3471,Z7823,Z3471,Z3471⟩⟩,⟨⟨(R Z810 u76 76),Z4931,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1761,Z5633,Z1761,Z1761⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7202,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3712⟩⟩,⟨⟨⟨Z247,Z4055,Z247,Z247⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5249 u107 107),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1957,(R Z5807 u107 107),Z1957,Z1957⟩,⟨(R u127 Z2866 127),Z7497,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u1 Z398 1),Z4635,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1276 121),(R (R Z5378 u90 90) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u46 Z2141 46),(R Z6922 u28 28),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3319,(R Z7693 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z684,(R (R (R Z4829 u12 12) u76 76) u107 107),Z684,Z684⟩,⟨Z1606,Z5524,Z1606,Z1606⟩,⟨(R Z2422 u63 63),Z7091,(R Z2422 u63 63),(R Z2422 u63 63)⟩,Z3528⟩,⟨⟨Z864,Z4955,Z864,Z864⟩,⟨(R Z1815 u107 107),(R Z5670 u106 106),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2637 u52 52),(R (R Z7248 u28 28) u95 95),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3835,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z919 20),Z5000,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1855,(R Z5713 u106 106),Z1855,Z1855⟩,⟨Z2695,Z7294,Z2695,Z2695⟩⟩,⟨⟨(R u7 Z306 7),Z4230,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1125,Z5285,Z1125,Z1125⟩,⟨(R u7 Z1996 7),Z6202,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2957 121),Z7547,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R (R Z4747 u12 12) u76 76),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1387,Z5424,Z1387,Z1387⟩,⟨Z2248,(R Z6982 u28 28),Z2248,Z2248⟩,⟨Z3376,(R Z7748 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4861 u12 12) u76 76) u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1692 65),Z5566,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2485,(R Z7130 u28 28),Z2485,Z2485⟩,Z3614⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z3974 u12 12) u76 76),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u20 (R u4 Z982 4) 20),Z5031,(R u20 (R u4 Z982 4) 20),(R u20 (R u4 Z982 4) 20)⟩,⟨Z1898,(R (R Z5753 u106 106) u107 107),Z1898,Z1898⟩,⟨Z2755,Z7404,Z2755,Z2755⟩⟩,⟨⟨(R u71 Z329 71),Z4408,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1165 71),(R Z5320 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u56 Z2047 56),(R Z6646 u52 52),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 Z3048 121),(R Z7590 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z621,(R (R (R Z4784 u12 12) u76 76) u90 90),Z621,Z621⟩,⟨Z1461,(R Z5466 u106 106),Z1461,Z1461⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z7020 u52 52),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3425,(R Z7777 u95 95),Z3425,Z3425⟩⟩,⟨⟨Z787,(R (R Z4883 u12 12) u76 76),Z787,Z787⟩,⟨Z1734,(R Z5610 u106 106),Z1734,Z1734⟩,⟨(R u121 Z2541 121),(R Z7156 u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4011 u12 12) u76 76) u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1073,Z5214,Z1073,Z1073⟩,⟨(R u46 Z1926 46),(R Z5775 u106 106),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R Z2821 u120 120),(R (R Z7451 u28 28) u52 52),(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4567 u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1229 u84 84),(R Z5355 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2083,Z6897,Z2083,Z2083⟩,⟨(R Z3123 u128 128),(R Z7632 u52 52),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨Z654,(R (R (R Z4804 u12 12) u76 76) u107 107),Z654,Z654⟩,⟨(R u126 Z1546 126),Z5490,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z7069,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3501,(R Z7844 u52 52),Z3501,Z3501⟩⟩,⟨⟨(R u1 Z823 1),(R Z4938 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1765,(R Z5653 u106 106),Z1765,Z1765⟩,⟨Z2598,Z7210,Z2598,Z2598⟩,Z3725⟩⟩,⟨⟨⟨Z270,Z4091,Z270,Z270⟩,⟨Z1105,Z5256,Z1105,Z1105⟩,⟨Z1966,Z5821,Z1966,Z1966⟩,⟨(R u56 Z2888 56),(R Z7510 u52 52),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u65 Z422 65),Z4659,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1282 u90 90),(R (R Z5384 u90 90) u107 107),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2151,Z6932,Z2151,Z2151⟩,⟨Z3326,Z7708,Z3326,Z3326⟩⟩,⟨⟨Z692,(R (R Z4836 u12 12) u76 76),Z692,Z692⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5532 u106 106),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2429,(R Z7097 u28 28),Z2429,Z2429⟩,Z3563⟩,⟨⟨(R u20 Z877 20),Z4960,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1819,Z5680,Z1819,Z1819⟩,⟨Z2644,(R Z7253 u28 28),Z2644,Z2644⟩,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3818,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z884,Z4980,Z884,Z884⟩,⟨(R u4 Z1827 4),Z5687,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2649,Z7268,Z2649,Z2649⟩⟩,⟨⟨Z290,Z4195,Z290,Z290⟩,⟨Z1110,(R (R Z5268 u106 106) u107 107),Z1110,Z1110⟩,⟨(R Z1975 u110 110),Z5833,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2941 57),Z7516,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4735 u12 12) u76 76) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1341,(R Z5393 u90 90),Z1341,Z1341⟩,⟨Z2198,Z6942,Z2198,Z2198⟩,⟨Z3337,Z7727,Z3337,Z3337⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z4842 u12 12) u76 76),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R (R Z1654 u95 95) u128 128),(R Z5543 u106 106),(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩,⟨(R u127 Z2441 127),(R Z7105 u52 52),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3859,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z956,Z5010,Z956,Z956⟩,⟨(R Z1867 u68 68),Z5725,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R (R Z2715 u84 84) u120 120),Z7307,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R (R Z4275 u90 90) u106 106),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u7 Z1132 7),Z5292,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2013 71),(R Z6410 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7562 u52 52),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z518 u3 3) u12 12),(R (R Z4771 u12 12) u76 76),(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨(R Z1392 u95 95),Z5443,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2259,(R Z6990 u52 52),Z2259,Z2259⟩,⟨Z3385,(R Z7754 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4868 u12 12) u76 76) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1701 65),Z5587,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2502 u110 110),(R (R Z7135 u28 28) u52 52),(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z3988 u12 12) u76 76) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1044,Z5040,Z1044,Z1044⟩,⟨Z1905,(R (R Z5759 u106 106) u107 107),Z1905,Z1905⟩,⟨(R Z2766 u125 125),Z7418,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z334,Z4471,Z334,Z334⟩,⟨(R u20 Z1183 20),(R Z5332 u90 90),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2061,Z6886,Z2061,Z2061⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z7595 u28 28) u52 52),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z632,(R (R (R (R Z4789 u12 12) u76 76) u90 90) u106 106),Z632,Z632⟩,⟨Z1490,(R Z5473 u107 107),Z1490,Z1490⟩,⟨Z2310,(R Z7043 u28 28),Z2310,Z2310⟩,⟨Z3443,Z7798,Z3443,Z3443⟩⟩,⟨⟨Z800,Z4922,Z800,Z800⟩,⟨Z1744,(R Z5617 u107 107),Z1744,Z1744⟩,⟨(R u121 Z2550 121),(R Z7168 u52 52),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4022 u12 12) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1079,Z5228,Z1079,Z1079⟩,⟨Z1937,(R Z5790 u107 107),Z1937,Z1937⟩,⟨(R u56 Z2831 56),(R Z7472 u52 52),(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4592 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1235,(R Z5366 u90 90),Z1235,Z1235⟩,⟨(R u57 Z2100 57),Z6906,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u127 Z3254 127),(R (R Z7650 u28 28) u52 52),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u46 Z665 46),(R (R Z4811 u12 12) u76 76),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1558,Z5504,Z1558,Z1558⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z7080 u52 52),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3515⟩,⟨⟨(R u65 Z847 65),(R (R Z4943 u90 90) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1790 u3 3),Z5661,(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2610,Z7223,Z2610,Z2610⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3826,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z4991,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u4 Z1836 4),Z5700,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2657,Z7275,Z2657,Z2657⟩⟩,⟨⟨Z294,(R Z4214 u106 106),Z294,Z294⟩,⟨Z1115,(R Z5272 u106 106),Z1115,Z1115⟩,⟨(R u7 Z1984 7),Z5843,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7524 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z459,(R (R Z4740 u12 12) u76 76),Z459,Z459⟩,⟨(R Z1365 u28 28),(R Z5399 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2210,(R Z6957 u52 52),Z2210,Z2210⟩,⟨Z3352,(R (R Z7738 u28 28) u95 95),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4849 u12 12) u76 76) u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1658 u128 128),(R Z5547 u106 106),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2459,(R Z7118 u28 28),Z2459,Z2459⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3863,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z966 u84 84),(R Z5015 u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1871,Z5730,Z1871,Z1871⟩,⟨Z2735,(R Z7355 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z321 71),(R Z4307 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1143 7),Z5298,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2021 71),(R Z6542 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3021 57),(R Z7578 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R Z4775 u12 12) u76 76) u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5448,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2267 u12 12),(R Z6996 u28 28),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3412,(R (R Z7761 u28 28) u52 52),Z3412,Z3412⟩⟩,⟨⟨Z758,(R (R (R Z4872 u12 12) u76 76) u107 107),Z758,Z758⟩,⟨Z1712,Z5592,Z1712,Z1712⟩,⟨Z2507,Z7147,Z2507,Z2507⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3995 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1053,(R (R Z5199 u90 90) u107 107),Z1053,Z1053⟩,⟨Z1919,(R Z5764 u106 106),Z1919,Z1919⟩,⟨(R Z2771 u125 125),(R Z7434 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4516 u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u20 Z1193 20),(R (R Z5342 u90 90) u106 106),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2074,Z6890,Z2074,Z2074⟩,⟨Z3106,Z7608,Z3106,Z3106⟩⟩,⟨⟨Z646,(R (R (R Z4793 u12 12) u76 76) u90 90),Z646,Z646⟩,⟨(R Z1498 u125 125),(R Z5479 u107 107),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2336,Z7054,Z2336,Z2336⟩,⟨Z3449,(R Z7810 u52 52),Z3449,Z3449⟩⟩,⟨⟨(R Z807 u76 76),(R Z4927 u106 106),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1757,Z5628,Z1757,Z1757⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7191,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3692⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4035 u12 12) u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5241,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1953,(R Z5798 u107 107),Z1953,Z1953⟩,⟨(R u127 Z2862 127),(R Z7491 u28 28),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u1 Z392 1),Z4627,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1245 57),(R (R Z5375 u90 90) u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2128 121),Z6918,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128),(R Z7689 u28 28),(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128)⟩⟩,⟨⟨Z680,(R (R Z4821 u12 12) u76 76),Z680,Z680⟩,⟨(R Z1577 u63 63),Z5519,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2401,(R Z7085 u28 28),Z2401,Z2401⟩,Z3522⟩,⟨⟨(R u65 Z854 65),(R Z4947 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1797,(R Z5666 u106 106),Z1797,Z1797⟩,⟨Z2632,Z7243,Z2632,Z2632⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3830,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R (R Z916 u84 84) u90 90),Z4995,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1849,(R Z5710 u106 106),Z1849,Z1849⟩,⟨Z2663,(R Z7288 u52 52),Z2663,Z2663⟩⟩,⟨⟨Z298,Z4223,Z298,Z298⟩,⟨Z1121,(R Z5278 u107 107),Z1121,Z1121⟩,⟨(R u7 Z1992 7),Z6030,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2953 121),(R Z7532 u95 95),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4744 u12 12) u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1376,(R Z5421 u106 106),Z1376,Z1376⟩,⟨Z2244,Z6976,Z2244,Z2244⟩,⟨Z3372,(R Z7743 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4857 u12 12) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1668 1),Z5559,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u46 Z2467 46),(R Z7126 u52 52),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3610⟩⟩,⟨⟨⟨Z35,Z3875,Z35,Z35⟩,⟨(R u20 Z971 20),(R Z5021 u107 107),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1893,Z5736,Z1893,Z1893⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7393 u52 52),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z326 71),Z4391,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1149 7),(R (R Z5317 u90 90) u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u56 Z2036 56),Z6610,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u57 Z3034 57),(R Z7586 u52 52),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z599,(R (R Z4779 u12 12) u76 76),Z599,Z599⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5457,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z7009,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3420,(R Z7769 u95 95),Z3420,Z3420⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4878 u12 12) u76 76),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1724,Z5601,Z1724,Z1724⟩,⟨(R u57 Z2518 57),Z7153,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3647⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z4006 u12 12) u76 76),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1067,(R Z5206 u90 90),Z1067,Z1067⟩,⟨Z1923,(R Z5770 u106 106),Z1923,Z1923⟩,⟨(R u126 Z2815 126),(R Z7445 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4539,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u56 (R u20 Z1201 20) 56),(R Z5350 u90 90),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R Z2080 u120 120),Z6894,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R Z3119 u128 128),(R Z7616 u52 52),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z651,(R (R Z4799 u12 12) u76 76),Z651,Z651⟩,⟨(R u126 Z1536 126),Z5486,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7061,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3472,(R Z7825 u52 52),Z3472,Z3472⟩⟩,⟨⟨Z811,Z4932,Z811,Z811⟩,⟨(R Z1762 u106 106),Z5634,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2589,Z7204,Z2589,Z2589⟩,Z3713⟩⟩,⟨⟨⟨Z267,(R Z4059 u90 90),Z267,Z267⟩,⟨(R (R Z1102 u30 30) u54 54),Z5250,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1960,Z5817,Z1960,Z1960⟩,⟨(R u127 Z2868 127),(R Z7499 u52 52),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u65 Z415 65),Z4643,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1277 121),(R (R Z5380 u90 90) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u46 Z2143 46),Z6924,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z3320,(R (R Z7695 u28 28) u52 52),Z3320,Z3320⟩⟩,⟨⟨Z686,(R (R Z4830 u12 12) u76 76),Z686,Z686⟩,⟨Z1614,Z5525,Z1614,Z1614⟩,⟨Z2423,Z7092,Z2423,Z2423⟩,Z3530⟩,⟨⟨Z871,(R Z4956 u106 106),Z871,Z871⟩,⟨(R Z1816 u107 107),(R Z5673 u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2640,(R Z7249 u28 28),Z2640,Z2640⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3837,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z922 20),(R Z5002 u106 106),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1856,(R Z5715 u106 106),Z1856,Z1856⟩,⟨Z2700,(R Z7297 u28 28),Z2700,Z2700⟩⟩,⟨⟨(R u7 Z308 7),Z4231,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1126,Z5286,Z1126,Z1126⟩,⟨(R u7 Z1997 7),Z6206,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2961 121),Z7548,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z4749 u12 12) u76 76),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R Z1388 u95 95),Z5425,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2250,Z6984,Z2250,Z2250⟩,⟨Z3378,(R Z7749 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4862 u12 12) u76 76) u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1694 65),Z5567,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2487,(R Z7131 u28 28),Z2487,Z2487⟩,Z3615⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z3975 u12 12) u76 76),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z5034,(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z1899,(R (R Z5754 u106 106) u107 107),Z1899,Z1899⟩,⟨Z2757,Z7412,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z330 71),Z4427,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1167 71),(R Z5321 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u56 Z2049 56),(R Z6682 u52 52),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7591 u28 28),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z625,(R (R (R Z4785 u12 12) u76 76) u90 90),Z625,Z625⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5467 u106 106),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z7032 u52 52),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3427,(R Z7778 u95 95),Z3427,Z3427⟩⟩,⟨⟨Z788,(R (R Z4887 u12 12) u76 76),Z788,Z788⟩,⟨Z1735,(R Z5611 u106 106),Z1735,Z1735⟩,⟨(R u121 Z2542 121),Z7158,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3663⟩⟩,⟨⟨⟨(R u20 (R u4 Z160 4) 20),(R (R (R Z4012 u12 12) u76 76) u106 106),(R u20 (R u4 Z160 4) 20),(R u20 (R u4 Z160 4) 20)⟩,⟨Z1074,Z5215,Z1074,Z1074⟩,⟨Z1928,(R Z5777 u106 106),Z1928,Z1928⟩,⟨Z2825,(R Z7454 u95 95),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z363 71),(R Z4571 u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5356 u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u57 Z2086 57),Z6898,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3204 126),Z7639,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u46 Z656 46),(R (R Z4805 u12 12) u76 76),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R Z1547 u90 90),Z5492,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z7072 u28 28),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3503⟩,⟨⟨(R u1 Z825 1),(R Z4939 u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1773,Z5655,Z1773,Z1773⟩,⟨Z2602,Z7216,Z2602,Z2602⟩,Z3729⟩⟩,⟨⟨⟨Z286,Z4092,Z286,Z286⟩,⟨Z1106,(R Z5258 u106 106),Z1106,Z1106⟩,⟨Z1969,Z5823,Z1969,Z1969⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R Z7512 u28 28),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4679,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5385 u90 90) u107 107),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2154 46),Z6933,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3327,Z7713,Z3327,Z3327⟩⟩,⟨⟨Z695,(R (R Z4838 u12 12) u76 76),Z695,Z695⟩,⟨Z1643,Z5534,Z1643,Z1643⟩,⟨(R u127 Z2430 127),Z7100,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3564⟩,⟨⟨(R u20 Z879 20),Z4968,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1820,Z5681,Z1820,Z1820⟩,⟨Z2645,(R Z7254 u28 28),Z2645,Z2645⟩,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3822,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z897,(R Z4981 u106 106),Z897,Z897⟩,⟨Z1829,Z5689,Z1829,Z1829⟩,⟨Z2651,(R Z7270 u52 52),Z2651,Z2651⟩⟩,⟨⟨Z291,Z4199,Z291,Z291⟩,⟨Z1112,(R Z5269 u106 106),Z1112,Z1112⟩,⟨(R Z1976 u110 110),Z5838,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z2945 57),Z7518,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z436,(R (R Z4736 u12 12) u76 76),Z436,Z436⟩,⟨Z1358,(R Z5395 u90 90),Z1358,Z1358⟩,⟨Z2200,Z6952,Z2200,Z2200⟩,⟨Z3339,(R Z7728 u52 52),Z3339,Z3339⟩⟩,⟨⟨(R Z704 u110 110),(R (R Z4843 u12 12) u76 76),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R (R Z1655 u95 95) u128 128),(R Z5544 u106 106),(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩,⟨(R u127 Z2443 127),Z7107,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3860,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z958,(R (R Z5012 u106 106) u107 107),Z958,Z958⟩,⟨(R Z1868 u68 68),Z5726,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R (R Z2717 u84 84) u120 120),Z7309,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4283 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1137 7),Z5293,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2016 71),Z6422,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7566 u52 52),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z519 u3 3),(R (R Z4772 u12 12) u76 76),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R Z1393 u95 95),(R Z5444 u106 106),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2263,(R Z6993 u28 28),Z2263,Z2263⟩,⟨Z3386,(R (R Z7757 u28 28) u52 52),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4869 u12 12) u76 76) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1703 65),(R Z5588 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z7136 u28 28),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3990 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1046,(R Z5193 u90 90),Z1046,Z1046⟩,⟨Z1908,(R Z5761 u106 106),Z1908,Z1908⟩,⟨(R Z2767 u125 125),Z7419,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R Z4475 u106 106),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u20 Z1187 20),(R Z5333 u90 90),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2067,Z6887,Z2067,Z2067⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7596 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z635,(R (R (R (R Z4790 u12 12) u76 76) u90 90) u107 107),Z635,Z635⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z5474 u107 107),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R Z2321 u61 61),Z7045,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3445,Z7799,Z3445,Z3445⟩⟩,⟨⟨Z804,Z4923,Z804,Z804⟩,⟨Z1750,(R Z5618 u107 107),Z1750,Z1750⟩,⟨(R u121 Z2551 121),(R Z7170 u52 52),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4026 u12 12) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,(R Z5237 u106 106),Z1082,Z1082⟩,⟨(R u46 Z1939 46),(R Z5791 u107 107),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u56 Z2832 56),(R Z7481 u52 52),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R Z386 u68 68),(R Z4603 u107 107),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u57 Z1239 57),(R Z5371 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2102 57),(R Z6907 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7668,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u46 Z667 46),(R (R (R Z4816 u12 12) u76 76) u106 106),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1559,(R Z5511 u106 106),Z1559,Z1559⟩,⟨(R u62 (R u46 Z2365 46) 62),Z7082,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3517⟩,⟨⟨(R u65 Z849 65),(R Z4944 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1791 u3 3),(R (R Z5663 u106 106) u107 107),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2611,Z7224,Z2611,Z2611⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3827,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z913 u84 84),(R Z4992 u106 106),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1845,Z5703,Z1845,Z1845⟩,⟨Z2658,(R Z7276 u52 52),Z2658,Z2658⟩⟩,⟨⟨Z295,(R Z4215 u106 106),Z295,Z295⟩,⟨Z1116,(R Z5273 u106 106),Z1116,Z1116⟩,⟨(R u7 Z1986 7),Z5848,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2949 121),(R Z7526 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z460,(R (R (R Z4741 u12 12) u76 76) u106 106),Z460,Z460⟩,⟨Z1369,(R Z5401 u90 90),Z1369,Z1369⟩,⟨Z2212,(R Z6961 u28 28),Z2212,Z2212⟩,⟨Z3353,(R (R (R Z7739 u28 28) u52 52) u95 95),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4850 u12 12) u76 76) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1659,(R Z5549 u106 106),Z1659,Z1659⟩,⟨Z2461,Z7121,Z2461,Z2461⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3864,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z967 u84 84),(R Z5016 u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1873,Z5732,Z1873,Z1873⟩,⟨Z2738,(R (R Z7360 u28 28) u52 52),Z2738,Z2738⟩⟩,⟨⟨(R u71 Z322 71),(R Z4335 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1145 7),Z5299,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2022 71),(R Z6550 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3022 57),Z7581,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4776 u12 12) u76 76),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5452,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2268 u12 12),(R Z6997 u28 28),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3413,(R (R Z7764 u28 28) u52 52),Z3413,Z3413⟩⟩,⟨⟨Z773,(R (R (R Z4874 u12 12) u76 76) u107 107),Z773,Z773⟩,⟨Z1713,Z5596,Z1713,Z1713⟩,⟨(R u57 Z2509 57),Z7148,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3998 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1056,(R Z5200 u90 90),Z1056,Z1056⟩,⟨Z1920,(R Z5766 u106 106),Z1920,Z1920⟩,⟨(R u126 Z2803 126),Z7436,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),Z4523,(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z5344 u90 90),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R Z2077 u120 120),(R Z6891 u28 28),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3107,Z7609,Z3107,Z3107⟩⟩,⟨⟨Z647,(R (R (R Z4794 u12 12) u76 76) u90 90),Z647,Z647⟩,⟨(R (R Z1499 u95 95) u125 125),Z5481,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2339,Z7055,Z2339,Z2339⟩,⟨Z3469,Z7812,Z3469,Z3469⟩⟩,⟨⟨Z808,Z4929,Z808,Z808⟩,⟨(R Z1759 u106 106),Z5630,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7195,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4042 u12 12) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1099 u54 54),Z5245,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1954,(R Z5800 u107 107),Z1954,Z1954⟩,⟨Z2863,Z7494,Z2863,Z2863⟩⟩,⟨⟨(R u1 Z395 1),Z4628,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u57 Z1248 57),(R (R Z5376 u90 90) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6919,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u127 (R (R Z3263 u95 95) u125 125) 127),(R Z7690 u28 28),(R u127 (R (R Z3263 u95 95) u125 125) 127),(R u127 (R (R Z3263 u95 95) u125 125) 127)⟩⟩,⟨⟨Z681,(R (R Z4826 u12 12) u76 76),Z681,Z681⟩,⟨(R Z1578 u63 63),(R Z5522 u106 106),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2402,Z7088,Z2402,Z2402⟩,Z3524⟩,⟨⟨(R u65 Z856 65),(R Z4950 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1813 u107 107),(R Z5667 u106 106),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2634 u52 52),Z7244,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3832,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z917,Z4996,Z917,Z917⟩,⟨Z1850,(R Z5711 u106 106),Z1850,Z1850⟩,⟨Z2665,(R Z7290 u52 52),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z304 7),Z4226,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1123,(R Z5279 u107 107),Z1123,Z1123⟩,⟨(R u7 Z1993 7),Z6138,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2955 121),Z7539,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R Z4745 u12 12) u76 76),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1377,(R Z5422 u107 107),Z1377,Z1377⟩,⟨Z2245,Z6978,Z2245,Z2245⟩,⟨Z3373,(R Z7744 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R (R Z4859 u12 12) u76 76) u106 106) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1672 1),Z5560,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u46 Z2469 46),(R (R Z7128 u28 28) u95 95),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3611⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3881,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u20 (R u4 Z973 4) 20),Z5029,(R u20 (R u4 Z973 4) 20),(R u20 (R u4 Z973 4) 20)⟩,⟨Z1894,Z5745,Z1894,Z1894⟩,⟨(R (R Z2744 u54 54) u61 61),Z7398,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z327 71),Z4399,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1158 71),(R (R Z5318 u90 90) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u56 Z2042 56),Z6614,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R (R Z7588 u28 28) u95 95),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z615,(R (R Z4780 u12 12) u76 76),Z615,Z615⟩,⟨Z1447,(R (R Z5464 u106 106) u107 107),Z1447,Z1447⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z7017,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3422,(R Z7772 u95 95),Z3422,Z3422⟩⟩,⟨⟨Z782,(R (R Z4879 u12 12) u76 76),Z782,Z782⟩,⟨Z1726,(R (R Z5608 u106 106) u107 107),Z1726,Z1726⟩,⟨(R u121 Z2535 121),Z7154,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3649⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4007 u12 12) u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1070,(R Z5212 u106 106),Z1070,Z1070⟩,⟨Z1924,(R Z5772 u106 106),Z1924,Z1924⟩,⟨(R u126 Z2816 126),(R Z7446 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4554 u106 106) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1210,(R (R Z5353 u90 90) u106 106),Z1210,Z1210⟩,⟨(R Z2081 u120 120),Z6895,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R Z3120 u128 128),Z7623,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z652,(R (R Z4800 u12 12) u76 76),Z652,Z652⟩,⟨(R u126 Z1541 126),Z5488,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7064,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3475,(R Z7828 u52 52),Z3475,Z3475⟩⟩,⟨⟨(R u1 Z814 1),Z4935,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1763 u106 106),Z5636,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2590,(R Z7205 u28 28),Z2590,Z2590⟩,Z3715⟩⟩,⟨⟨⟨Z268,Z4079,Z268,Z268⟩,⟨Z1103,Z5251,Z1103,Z1103⟩,⟨Z1962,Z5818,Z1962,Z1962⟩,⟨(R u127 Z2869 127),Z7501,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u65 Z418 65),Z4644,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1279 121),(R (R Z5382 u90 90) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u46 Z2147 46),Z6925,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3321,Z7705,Z3321,Z3321⟩⟩,⟨⟨Z689,(R (R Z4832 u12 12) u76 76),Z689,Z689⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5526,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2425 u63 63),(R Z7093 u52 52),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3531⟩,⟨⟨Z873,Z4958,Z873,Z873⟩,⟨(R Z1817 u107 107),(R Z5676 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2642,(R Z7250 u28 28),Z2642,Z2642⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3839,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z926 20),Z5004,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1858,(R Z5717 u107 107),Z1858,Z1858⟩,⟨Z2706,Z7299,Z2706,Z2706⟩⟩,⟨⟨(R u7 Z314 7),Z4239,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1127,Z5287,Z1127,Z1127⟩,⟨(R u71 Z2007 71),Z6322,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2962 121),(R Z7550 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z4768 u12 12) u76 76) u90 90),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R Z1389 u95 95),(R Z5433 u106 106),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2253,Z6985,Z2253,Z2253⟩,⟨Z3380,(R Z7750 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4863 u12 12) u76 76) u106 106),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1695 65),Z5568,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2489,(R Z7132 u28 28),Z2489,Z2489⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3976 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1023,Z5036,Z1023,Z1023⟩,⟨Z1900,(R (R Z5755 u106 106) u107 107),Z1900,Z1900⟩,⟨Z2758,(R Z7413 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z331 71),(R Z4430 u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1171 71),(R Z5325 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2052,(R Z6694 u52 52),Z2052,Z2052⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7592 u28 28),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z628,(R (R (R Z4786 u12 12) u76 76) u90 90),Z628,Z628⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5468 u106 106),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2295,Z7039,Z2295,Z2295⟩,⟨Z3428,(R (R Z7780 u52 52) u95 95),Z3428,Z3428⟩⟩,⟨⟨Z794,(R (R Z4889 u12 12) u76 76),Z794,Z794⟩,⟨Z1738,(R Z5612 u106 106),Z1738,Z1738⟩,⟨(R u121 Z2544 121),(R Z7161 u52 52),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3665⟩⟩,⟨⟨⟨(R (R u4 (R Z163 u3 3) 4) u12 12),(R (R (R Z4014 u12 12) u76 76) u107 107),(R (R u4 (R Z163 u3 3) 4) u12 12),(R (R u4 (R Z163 u3 3) 4) u12 12)⟩,⟨Z1075,Z5216,Z1075,Z1075⟩,⟨(R u46 Z1929 46),(R Z5779 u106 106),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u56 Z2826 56),Z7461,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4575 u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5357 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u57 Z2089 57),(R Z6899 u52 52),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3206 126),(R Z7641 u52 52),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z657,(R (R Z4806 u12 12) u76 76),Z657,Z657⟩,⟨Z1554,Z5494,Z1554,Z1554⟩,⟨(R u62 (R u46 Z2358 46) 62),Z7074,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3505⟩,⟨⟨(R u65 Z840 65),(R Z4940 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1787 u3 3),Z5656,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2605,(R Z7217 u28 28),Z2605,Z2605⟩,Z3735⟩⟩,⟨⟨⟨Z287,Z4094,Z287,Z287⟩,⟨Z1107,Z5260,Z1107,Z1107⟩,⟨(R Z1971 u110 110),Z5824,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R Z7513 u95 95),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4695,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5390 u90 90),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2160 u58 58),(R Z6936 u28 28),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3328,Z7714,Z3328,Z3328⟩⟩,⟨⟨(R Z700 u110 110),(R (R (R Z4839 u12 12) u76 76) u106 106),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1644,Z5535,Z1644,Z1644⟩,⟨Z2431,Z7102,Z2431,Z2431⟩,Z3566⟩,⟨⟨Z881,(R Z4969 u106 106),Z881,Z881⟩,⟨(R u4 Z1822 4),Z5682,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2646,(R (R Z7255 u28 28) u52 52),Z2646,Z2646⟩,Z3805⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35713 ok35713)
