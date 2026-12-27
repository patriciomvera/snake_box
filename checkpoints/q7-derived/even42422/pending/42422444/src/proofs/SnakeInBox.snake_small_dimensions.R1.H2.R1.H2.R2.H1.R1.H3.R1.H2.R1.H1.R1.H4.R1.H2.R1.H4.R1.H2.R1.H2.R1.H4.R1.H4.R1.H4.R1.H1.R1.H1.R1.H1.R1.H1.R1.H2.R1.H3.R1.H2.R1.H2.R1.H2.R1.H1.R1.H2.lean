import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s24157 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 123154362794070) (lf 90117) (lf 90117)) (node (lf 55528894275589) (lf 126450683002932) (lf 55528894275589) (lf 55528894275589)) (node (lf 114912724082885) (lf 7305631306099873546252) (lf 114912724082885) (lf 114912724082885)) (lf 17248821441)) (node (node (lf 1269899) (lf 774704904928591900) (lf 1269899) (lf 1269899)) (node (lf 8707709976289488437388) (lf 9150503900445091135552) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1843417) (lf 828753601236353050) (lf 1843417) (lf 1843417)) (lf 3408183)) (node (node (lf 1243008891726479364) (lf 1008906378532012072) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 103366039781530) (lf 123151745499222) (lf 103366039781530) (lf 103366039781530)) (node (lf 125909249589412) (lf 936857585553293354) (lf 125909249589412) (lf 125909249589412)) (lf 3473789)) (node (node (lf 846764701413228692) (lf 8486367059599694495788) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 15369543875) (lf 936838891573641224) (lf 15369543875) (lf 15369543875)) (lf 16040902862) (lf 105562444922932))) (node (node (node (lf 1204363) (lf 126452897726554) (lf 1204363) (lf 1204363)) (node (lf 88859811120685952419553286) (lf 7379562420672666271798) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14027448519) (lf 7969885229540465754124) (lf 14027448519) (lf 14027448519)) (lf 3178765)) (node (node (lf 7527046280383705464964) (lf 7527172387765978988572) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4362477585) (lf 8486529200181396406336) (lf 4362477585) (lf 4362477585)) (node (lf 6241869901) (lf 882806692772347936) (lf 6241869901) (lf 6241869901)) (lf 3342663)) (node (node (lf 10805764245) (lf 1026930672914726952) (lf 10805764245) (lf 10805764245)) (node (lf 106115691372703) (lf 1035951066443415642) (lf 106115691372703) (lf 106115691372703)) (node (lf 1108016365720617126) (lf 999917876343930928) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 85767946993675)) (node (node (lf 12819095707) (lf 1026915279752052780) (lf 12819095707) (lf 12819095707)) (node (lf 98531217785703672605851654) (lf 882806691161735176) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 679987) (lf 100064886997046))) (node (node (node (lf 10000343173) (lf 123152416636939) (lf 10000343173) (lf 10000343173)) (node (lf 2751766537) (lf 100061598629942) (lf 2751766537) (lf 2751766537)) (node (lf 1008921229322191048) (lf 999890386673778708) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3162395)) (node (node (lf 1187857) (lf 1008892085552283676) (lf 1187857) (lf 1187857)) (node (lf 11363716796102272647188) (lf 1117002666804428872) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 193520556769312) (lf 999895885305741348) (lf 193520556769312) (lf 193520556769312)) (lf 3490145)) (node (node (lf 14563942537) (lf 125351037190184) (lf 14563942537) (lf 14563942537)) (node (lf 141300197744801) (lf 1117018059967381604) (lf 141300197744801) (lf 141300197744801)) (node (lf 991273) (lf 1071975470918910040) (lf 991273) (lf 991273)) (lf 109960491499560)) (node (node (lf 123705863954589) (lf 1116987273641803820) (lf 123705863954589) (lf 123705863954589)) (node (lf 4899528713) (lf 999910177078067208) (lf 4899528713) (lf 4899528713)) (lf 8121147447) (lf 1026926274868150283))) (node (node (node (lf 1368199) (lf 136347495776263) (lf 1368199) (lf 1368199)) (node (lf 97318390292645) (lf 9150611981338590085174) (lf 97318390292645) (lf 97318390292645)) (node (lf 14497235092) (lf 972878684648833046) (lf 14497235092) (lf 14497235092)) (lf 3162411)) (node (node (lf 14027202705) (lf 100059182432296) (lf 14027202705) (lf 14027202705)) (node (lf 9076653869361651925158) (lf 1035940071327055948) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7181475939) (lf 972878685722574886) (lf 7181475939) (lf 7181475939)) (lf 3359091)) (node (node (lf 18143888236565) (lf 1008900880973856812) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161584323) (lf 5903624711100845686792) (lf 14161584323) (lf 14161584323)) (node (lf 892973) (lf 1071978770393317446) (lf 892973) (lf 892973)) (lf 819749693805658123)) (node (node (lf 11208532131) (lf 109956934729780) (lf 11208532131) (lf 11208532131)) (node (lf 972891882211803272) (lf 7305577262904345001996) (lf 972891882211803272) (lf 972891882211803272)) (lf 140754200477880) (lf 109960223342664)))) (node (node (node (node (lf 155659) (lf 126452897726550) (lf 155659) (lf 155659)) (node (lf 125905692565637) (lf 125351037190196) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912724033677) (lf 7453223273088327909388) (lf 114912724033677) (lf 114912724033677)) (lf 3195139)) (node (node (lf 42334217707533) (lf 85767947190300) (lf 42334217707533) (lf 42334217707533)) (node (lf 7449485359) (lf 1035933474257289280) (lf 7449485359) (lf 7449485359)) (node (lf 136904298930377) (lf 936857584479551514) (lf 136904298930377) (lf 136904298930377)) (lf 3375425)) (node (node (lf 10537312389) (lf 1116992771199516712) (lf 10537312389) (lf 10537312389)) (node (lf 1548445) (lf 136347495645270) (lf 1548445) (lf 1548445)) (node (lf 7449927751) (lf 114361558761520) (lf 7449927751) (lf 7449927751)) (lf 3383707)) (node (node (lf 1302559) (lf 900814489246040108) (lf 1302559) (lf 1302559)) (node (lf 15369576645) (lf 7010510420318724866056) (lf 15369576645) (lf 15369576645)) (lf 909421) (lf 6040223755))) (node (node (node (lf 1597587) (lf 7114276875) (lf 1597587) (lf 1597587)) (node (lf 126455045701766) (lf 864791191127326774) (lf 126455045701766) (lf 126455045701766)) (node (lf 14966972619) (lf 122059750473740) (lf 14966972619) (lf 14966972619)) (lf 3162383)) (node (node (lf 647215) (lf 9150485866255372320796) (lf 647215) (lf 647215)) (node (lf 11879678096) (lf 9150620994035402981440) (lf 11879678096) (lf 11879678096)) (node (lf 6241755165) (lf 7305793446681575456800) (lf 6241755165) (lf 6241755165)) (lf 3359063)) (node (node (lf 12416458903) (lf 112155958018088) (lf 12416458903) (lf 12416458903)) (node (lf 35738356162593) (lf 125351439925338) (lf 35738356162593) (lf 35738356162593)) (node (lf 6913040457) (lf 1071961177267748926) (lf 6913040457) (lf 6913040457)) (lf 1116978478555529244)) (node (node (lf 14966841503) (lf 1008900880974168108) (lf 14966841503) (lf 14966841503)) (node (lf 127007486189767) (lf 936853185225015304) (lf 127007486189767) (lf 127007486189767)) (lf 2023603) (lf 100064618692662))) (node (node (node (lf 11074117765) (lf 1117015862219309152) (lf 11074117765) (lf 11074117765)) (node (lf 11611234467) (lf 100062672371766) (lf 11611234467) (lf 11611234467)) (node (lf 1008921229322158224) (lf 122059750539284) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3391773)) (node (node (lf 2214731785) (lf 1035913683316555804) (lf 2214731785) (lf 2214731785)) (node (lf 30239992635415) (lf 1117002666804461640) (lf 30239992635415) (lf 30239992635415)) (node (lf 141302345490641) (lf 7969885242734605287460) (lf 141302345490641) (lf 141302345490641)) (lf 3457381)) (node (node (lf 972865490509791368) (lf 1035951066443415592) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 141300197630113) (lf 122056529059872) (lf 141300197630113) (lf 141300197630113)) (node (lf 58830516477995) (lf 999907981678657598) (lf 58830516477995) (lf 58830516477995)) (lf 123154362794024)) (node (node (lf 15100813469) (lf 100061598367796) (lf 15100813469) (lf 15100813469)) (node (lf 5973286921) (lf 999917873659576328) (lf 5973286921) (lf 5973286921)) (lf 7986798679) (lf 105560230330379))) (node (node (node (lf 9740205138888510980100) (lf 774704900767809564) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 95119232770189) (lf 900825484362317888) (lf 95119232770189) (lf 95119232770189)) (node (lf 48934106488855) (lf 936857584211116054) (lf 48934106488855) (lf 48934106488855)) (lf 3440941)) (node (node (lf 10134659219) (lf 5771788328) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 1035940071327088716) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15504023779) (lf 999903582021468198) (lf 15504023779) (lf 15504023779)) (lf 3375481)) (node (node (lf 18143888187405) (lf 7379517379178834346028) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235342531) (lf 999880490263674888) (lf 15235342531) (lf 15235342531)) (node (lf 15906676941) (lf 130856783577198) (lf 15906676941) (lf 15906676941)) (lf 1008900880973791243)) (node (node (lf 11476983971) (lf 1035937872303685684) (lf 11476983971) (lf 11476983971)) (node (lf 927853687049044106) (lf 999880490532110348) (lf 927853687049044106) (lf 927853687049044106)) (lf 893021) (lf 112155958018059)))) (node (node (node (node (lf 1138821) (lf 136348502523990) (lf 1138821) (lf 1138821)) (node (lf 1026915284114751620) (lf 123152416636980) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1062963875027697804) (lf 828755799320117260) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 3449251)) (node (node (lf 95118293082253) (lf 7379517370382741323804) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228243495) (lf 1026926274868363328) (lf 4228243495) (lf 4228243495)) (node (lf 51133398212635) (lf 828753601639006240) (lf 51133398212635) (lf 51133398212635)) (lf 3506497)) (node (node (lf 1237015) (lf 1008911876090232872) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 1117015860944044118) (lf 1564735) (lf 1564735)) (node (lf 61029808136231) (lf 7305766433879904206896) (lf 61029808136231) (lf 61029808136231)) (lf 3506559)) (node (node (lf 2080595991) (lf 9150485875051465343020) (lf 2080595991) (lf 2080595991)) (node (lf 13758931077) (lf 999890385868472328) (lf 13758931077) (lf 13758931077)) (lf 974965) (lf 7113965579))) (node (node (node (lf 1409359877) (lf 136348770959450) (lf 1409359877) (lf 1409359877)) (node (lf 26940786663461) (lf 8412616117599299239990) (lf 26940786663461) (lf 26940786663461)) (node (lf 16040845519) (lf 828747003763834900) (lf 16040845519) (lf 16040845519)) (lf 3195157)) (node (node (lf 1302673) (lf 85767947468828) (lf 1302673) (lf 1302673)) (node (lf 3691421747) (lf 8265060189303468556360) (lf 3691421747) (lf 3691421747)) (node (lf 123160269275294) (lf 999917875270189088) (lf 123160269275294) (lf 123160269275294)) (lf 3359067)) (node (node (lf 14564139159) (lf 1035940071326973992) (lf 14564139159) (lf 14564139159)) (node (lf 1441187619047604256) (lf 136347495776346) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 8121016361) (lf 114362498351174) (lf 8121016361) (lf 8121016361)) (lf 3489988619)) (node (node (lf 53330676293663) (lf 1116987273641672748) (lf 53330676293663) (lf 53330676293663)) (node (lf 1035941177416278150) (lf 936856483759947784) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 135255098540210) (lf 900825487650652224))) (node (node (node (lf 13221798021) (lf 1117018060974129252) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131661) (lf 1035927976699183158) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107586627) (lf 936838892513165334) (lf 6107586627) (lf 6107586627)) (lf 3178785)) (node (node (lf 10805715085) (lf 864785690750451752) (lf 10805715085) (lf 10805715085)) (node (lf 11437512780695877238806) (lf 8486529204579442917448) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123709622460577) (lf 828759099599880230) (lf 123709622460577) (lf 123709622460577)) (lf 3457387)) (node (node (lf 972878685320413320) (lf 125351439925288) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 9445602264933327044768) (lf 118761215402072) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 13355929156955920744490) (lf 999917877283455038) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 126452897726504)) (node (node (lf 15101075617) (lf 900825483422728244) (lf 15101075617) (lf 15101075617)) (node (lf 114912455614601) (lf 5903624713299868942348) (lf 114912455614601) (lf 114912455614601)) (lf 16712130743) (lf 109960223178824))) (node (node (node (lf 13490069641) (lf 918820090991149084) (lf 13490069641) (lf 13490069641)) (node (lf 97318390243469) (lf 8486403099391829803072) (lf 97318390243469) (lf 97318390243469)) (node (lf 53332287348809) (lf 1071971070590697494) (lf 53332287348809) (lf 53332287348809)) (lf 3260721)) (node (node (lf 10403111059) (lf 126450682724392) (lf 10403111059) (lf 10403111059)) (node (lf 16711688377) (lf 8486511192379956658252) (lf 16711688377) (lf 16711688377)) (node (lf 15504007331) (lf 999907980068044838) (lf 15504007331) (lf 15504007331)) (lf 3506553)) (node (node (lf 10478164982626875818004) (lf 8412535047308448284716) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1613893) (lf 999881589775319048) (lf 1613893) (lf 1613893)) (lf 1957999) (lf 1035922479140667403)) (node (node (lf 15235113123) (lf 1008918473160097844) (lf 15235113123) (lf 15235113123)) (node (lf 113263322349706) (lf 7010456379322219577356) (lf 113263322349706) (lf 113263322349706)) (lf 1941693) (lf 1008918473160097803)))) (node (node (node (node (lf 1138823) (lf 123154631229530) (lf 1138823) (lf 1138823)) (node (lf 30239724199971) (lf 1117018059967332404) (lf 30239724199971) (lf 30239724199971)) (node (lf 5302214727) (lf 909828289194442764) (lf 5302214727) (lf 5302214727)) (lf 3211529)) (node (node (lf 112711552835717) (lf 9150404801462079504412) (lf 112711552835717) (lf 112711552835717)) (node (lf 35737416605737) (lf 8412724209487914467392) (lf 35737416605737) (lf 35737416605737)) (node (lf 1558296054712582170) (lf 7453250305681208459296) (lf 1558296054712582170) (lf 1558296054712582170)) (lf 3227973)) (node (node (lf 12282159251) (lf 918844280247222312) (lf 12282159251) (lf 12282159251)) (node (lf 4228309039) (lf 126450951569494) (lf 4228309039) (lf 4228309039)) (node (lf 1108016365720846534) (lf 999907980739133488) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 85770967089180)) (node (node (lf 10805829783) (lf 918828889097732140) (lf 10805829783) (lf 10805829783)) (node (lf 1630279) (lf 999892584891760648) (lf 1630279) (lf 1630279)) (lf 974931) (lf 864791188308672523))) (node (node (node (lf 2483134469) (lf 1035951068658057312) (lf 2483134469) (lf 2483134469)) (node (lf 3288670247) (lf 8265060179407863906358) (lf 3288670247) (lf 3288670247)) (node (lf 123709085556937) (lf 828750302298767380) (lf 123709085556937) (lf 123709085556937)) (lf 3227927)) (node (node (lf 1302663) (lf 1026906483659063324) (lf 1302663) (lf 1302663)) (node (lf 1466531) (lf 1008916274136924232) (lf 1466531) (lf 1466531)) (node (lf 53332555800609) (lf 828759099465662500) (lf 53332555800609) (lf 53332555800609)) (lf 3490139)) (node (node (lf 12416360585) (lf 125351037157416) (lf 12416360585) (lf 12416360585)) (node (lf 106115691389105) (lf 1035951066711900256) (lf 106115691389105) (lf 106115691389105)) (node (lf 8121000009) (lf 118761215950936) (lf 8121000009) (lf 8121000009)) (lf 105562176487464)) (node (node (lf 10625756950164884652048) (lf 1026915280154820652) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 4899528773) (lf 7969885227341442498568) (lf 4899528773) (lf 4899528773)) (lf 2023543) (lf 105559156588555))) (node (node (node (lf 319495) (lf 126453166194790) (lf 319495) (lf 319495)) (node (lf 11068532859376786292772) (lf 1008906379203444790) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14564352197) (lf 999895884366217238) (lf 14564352197) (lf 14564352197)) (lf 3162407)) (node (node (lf 11879456905) (lf 1008900880973791272) (lf 11879456905) (lf 11879456905)) (node (lf 105015642841239) (lf 1117002666804592712) (lf 105015642841239) (lf 105015642841239)) (node (lf 1153045214564909216) (lf 882806693175001126) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3375473)) (node (node (lf 10671595675) (lf 136347495776296) (lf 10671595675) (lf 10671595675)) (node (lf 5033730115) (lf 6493884492663606050824) (lf 5033730115) (lf 5033730115)) (node (lf 7315742797) (lf 972891882009591878) (lf 7315742797) (lf 7315742797)) (lf 136348502523944)) (node (node (lf 2885984291) (lf 1026926274868150324) (lf 2885984291) (lf 2885984291)) (node (lf 972891882211819716) (lf 6493920523659648335884) (lf 972891882211819716) (lf 972891882211819716)) (lf 141303956299993) (lf 1026930675263766600))) (node (node (node (lf 221195) (lf 1035913683047612444) (lf 221195) (lf 221195)) (node (lf 8707709976289488486564) (lf 918839883140268096) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1549291054346977352) (lf 7010483408616565243930) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 3424565)) (node (node (lf 7748434236364146507923) (lf 900819985864507432) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12013887643) (lf 9150611993433217990732) (lf 12013887643) (lf 12013887643)) (node (lf 107598678076771388835266596) (lf 8781623047872106397734) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3375485)) (node (node (lf 88521223397517) (lf 864785692227010604) (lf 88521223397517) (lf 88521223397517)) (node (lf 13490495683) (lf 936836692550352904) (lf 13490495683) (lf 13490495683)) (lf 909391) (lf 100064618266676)) (node (node (lf 29140078370853) (lf 1117004865827602484) (lf 29140078370853) (lf 29140078370853)) (node (lf 12249124496039062568972) (lf 999883789067042828) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 25636552766) (lf 1035940073810214988))))) (node (node (node (node (node (lf 155653) (lf 123151745466379) (lf 155653) (lf 155653)) (node (lf 88253503491431971867082756) (lf 7114244148) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 114912724082829) (lf 7453205258689818394636) (lf 114912724082829) (lf 114912724082829)) (lf 141303889002688)) (node (node (lf 1400971) (lf 9150359765465805717532) (lf 1400971) (lf 1400971)) (node (lf 3288719403) (lf 105559156768832) (lf 3288719403) (lf 3288719403)) (node (lf 16711885001) (lf 7453250302382673575962) (lf 16711885001) (lf 16711885001)) (lf 3424567)) (node (node (lf 10537312403) (lf 1026920777309929512) (lf 10537312403) (lf 10537312403)) (node (lf 104465551409306) (lf 125351037190230) (lf 104465551409306) (lf 104465551409306)) (node (lf 1062975421309026468) (lf 7969885246033140170794) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3506557)) (node (node (lf 846764701413228684) (lf 864785693569187884) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 13758963909) (lf 6272640657369000624136) (lf 13758963909) (lf 13758963909)) (lf 1958094) (lf 109960223064116))) (node (node (node (lf 1335435) (lf 126450683035659) (lf 1335435) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 864791190053584950) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14966989007) (lf 936859782563315724) (lf 14966989007) (lf 14966989007)) (lf 3195149)) (node (node (lf 139275) (lf 900805693153017884) (lf 139275) (lf 139275)) (node (lf 91880723694654925561987088) (lf 1026926275271098432) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6241869853) (lf 891813892027105312) (lf 6241869853) (lf 6241869853)) (lf 3375437)) (node (node (lf 10134659209) (lf 1035937872303685672) (lf 10134659209) (lf 10134659209)) (node (lf 12819292319) (lf 123152416637018) (lf 12819292319) (lf 12819292319)) (node (lf 9076870067985174806694) (lf 8781623053369664536624) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1035913683047514123)) (node (node (lf 14966579355) (lf 1035922479141011500) (lf 14966579355) (lf 14966579355)) (node (lf 98531217821732469624815622) (lf 891813890416492552) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 13651122103079349665842) (lf 1008906378532012043))) (node (node (node (lf 11074084997) (lf 123154631311456) (lf 11074084997) (lf 11074084997)) (node (lf 3288670217) (lf 1008906378532274230) (lf 3288670217) (lf 3288670217)) (node (lf 8265082710607389065360) (lf 7453250299084138692628) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3195163)) (node (node (lf 1140957193) (lf 9150593952646429409308) (lf 1140957193) (lf 1140957193)) (node (lf 1387172460461588500) (lf 1008916274136957000) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1585320401323098144) (lf 114361558663204) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3514795)) (node (node (lf 14564139169) (lf 126450683035688) (lf 14564139169) (lf 14564139169)) (node (lf 106115557171377) (lf 1117019159479009382) (lf 106115557171377) (lf 106115557171377)) (node (lf 598057) (lf 130856783380590) (lf 598057) (lf 598057)) (lf 112155286634507)) (node (node (lf 15100813471) (lf 864791188308672564) (lf 15100813471) (lf 15100813471)) (node (lf 5973286981) (lf 972891877848842248) (lf 5973286981) (lf 5973286981)) (lf 974951) (lf 1035933476472012864))) (node (node (node (lf 1630343) (lf 136348502524010) (lf 1630343) (lf 1630343)) (node (lf 103915728511147) (lf 9150620988537844842550) (lf 103915728511147) (lf 103915728511147)) (node (lf 118761350267028) (lf 122058139942934) (lf 118761350267028) (lf 118761350267028)) (lf 3244331)) (node (node (lf 1543675923) (lf 105557411659816) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 112157300277324) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7181492323) (lf 122058140074022) (lf 7181492323) (lf 7181492323)) (lf 3391859)) (node (node (lf 18143888236557) (lf 1026915279751774252) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235326147) (lf 828743704423596040) (lf 15235326147) (lf 15235326147)) (node (lf 7315693645) (lf 122059750981706) (lf 7315693645) (lf 7315693645)) (lf 864785690750451723)) (node (node (lf 11476967587) (lf 109957203165236) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 7453151215494289850380) (lf 1663051) (lf 1663051)) (lf 1153058410315055288) (lf 1117002667811340360)))) (node (node (node (node (lf 286739) (lf 126450683002891) (lf 286739) (lf 286739)) (node (lf 94569074278532) (lf 7114276916) (lf 94569074278532) (lf 94569074278532)) (node (lf 130306155323533) (lf 999889286625263628) (lf 130306155323533) (lf 130306155323533)) (lf 3227907)) (node (node (lf 42334217805837) (lf 1008892084880834588) (lf 42334217805837) (lf 42334217805837)) (node (lf 3154468903) (lf 105560230510656) (lf 3154468903) (lf 3154468903)) (node (lf 15101272265) (lf 122059750588442) (lf 15101272265) (lf 15101272265)) (lf 3408193)) (node (node (lf 1286293) (lf 900825483422728232) (lf 1286293) (lf 1286293)) (node (lf 12953559213) (lf 1026943867054456918) (lf 12953559213) (lf 12953559213)) (node (lf 7449927719) (lf 972878686393663536) (lf 7449927719) (lf 7449927719)) (lf 3408255)) (node (node (lf 2214846491) (lf 900814489514475564) (lf 2214846491) (lf 2214846491)) (node (lf 13490495621) (lf 7305658325498614562824) (lf 13490495621) (lf 13490495621)) (lf 7449976881) (lf 125351036878859))) (node (node (node (lf 1597603) (lf 136347495645191) (lf 1597603) (lf 1597603)) (node (lf 1035927981061849222) (lf 7527172402059630149686) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040714443) (lf 999917873928011788) (lf 16040714443) (lf 16040714443)) (lf 3211535)) (node (node (lf 81605370723245044590002182) (lf 8265060165114212745244) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105564995944592) (lf 1116998268758081600) (lf 105564995944592) (lf 105564995944592)) (node (lf 15034212558) (lf 936857584882204704) (lf 15034212558) (lf 15034212558)) (lf 3490135)) (node (node (lf 14563942551) (lf 112156226453544) (lf 14563942551) (lf 14563942551)) (node (lf 175926223028272) (lf 1117018059967332442) (lf 175926223028272) (lf 175926223028272)) (node (lf 991335) (lf 891820490707484740) (lf 991335) (lf 991335)) (lf 1116978477548142603)) (node (node (lf 1318945) (lf 1026915279752085548) (lf 1318945) (lf 1318945)) (node (lf 927851487757353094) (lf 999903580008202248) (lf 927851487757353094) (lf 927851487757353094)) (lf 1859795) (lf 1116992772206690358))) (node (node (node (lf 13221601413) (lf 1035953265466703883) (lf 13221601413) (lf 13221601413)) (node (lf 94569476931722) (lf 1116992771199778870) (lf 94569476931722) (lf 94569476931722)) (node (lf 1008921229187940496) (lf 999917874464882708) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3473693)) (node (node (lf 3288473609) (lf 9150620974244193681436) (lf 3288473609) (lf 3288473609)) (node (lf 34638307581975) (lf 8412724213885960978504) (lf 34638307581975) (lf 34638307581975)) (node (lf 123710025113761) (lf 122059750670372) (lf 123710025113761) (lf 123710025113761)) (lf 3506533)) (node (node (lf 972878685320429716) (lf 123152416636968) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 7121298999747529801888) (lf 114361021407280) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 13355938164705535475786) (lf 8781541996272953114686) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 123151745089547)) (node (node (lf 106113677893777) (lf 1026920777309929524) (lf 106113677893777) (lf 106113677893777)) (node (lf 114912455614661) (lf 1071978766232567816) (lf 114912455614661) (lf 114912455614661)) (lf 7986798647) (lf 1116998269764829248))) (node (node (node (lf 79791760605864921497911300) (lf 85765396955164) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 130303739125925) (lf 900825484630753344) (lf 130303739125925) (lf 130303739125925)) (node (lf 47834326425623) (lf 7969885235038023893014) (lf 47834326425623) (lf 47834326425623)) (lf 3457325)) (node (node (lf 10403094675) (lf 6040223784) (lf 10403094675) (lf 10403094675)) (node (lf 12953526455) (lf 112157300310092) (lf 12953526455) (lf 12953526455)) (node (lf 15369789635) (lf 8781505954281794551846) (lf 15369789635) (lf 15369789635)) (lf 3408249)) (node (node (lf 51129505521685) (lf 819749695953223724) (lf 51129505521685) (lf 51129505521685)) (node (lf 14161633475) (lf 828744803935240200) (lf 14161633475) (lf 14161633475)) (lf 15906676909) (lf 1026915282100977708)) (node (node (lf 12013854883) (lf 109958276907060) (lf 12013854883) (lf 12013854883)) (node (lf 927853687049044106) (lf 8781316788803793485836) (lf 927853687049044106) (lf 927853687049044106)) (lf 208914994790492) (lf 112159246467148)))) (node (node (node (node (lf 1204357) (lf 136347495612427) (lf 1204357) (lf 1204357)) (node (lf 125355869642884) (lf 1117015860944044084) (lf 125355869642884) (lf 125355869642884)) (node (lf 1062962225558880396) (lf 7453250294686092181516) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3482023)) (node (node (lf 112710479126669) (lf 819740900128636956) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449600047) (lf 1035933474257322048) (lf 7449600047) (lf 7449600047)) (node (lf 50033349713947) (lf 7305658338692754096160) (lf 50033349713947) (lf 50033349713947)) (lf 3522881)) (node (node (lf 10256632915856606773254) (lf 1026926274868150312) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4362592311) (lf 1035953265466703958) (lf 4362592311) (lf 4362592311)) (node (lf 127008828350631) (lf 936853187909369904) (lf 127008828350631) (lf 127008828350631)) (lf 3539327)) (node (node (lf 4228112411) (lf 918828888023990316) (lf 4228112411) (lf 4228112411)) (node (lf 125907840311429) (lf 8781397851398063046664) (lf 125907840311429) (lf 125907840311429)) (lf 958563) (lf 136348502523956))) (node (node (node (lf 2483101701) (lf 1026943869403299936) (lf 2483101701) (lf 2483101701)) (node (lf 22542605918217) (lf 8486403093894271664182) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912858317001) (lf 7010456383720266088468) (lf 114912858317001) (lf 114912858317001)) (lf 3227925)) (node (node (lf 1695889) (lf 1026906483659030556) (lf 1695889) (lf 1695889)) (node (lf 1499315) (lf 918844282260521032) (lf 1499315) (lf 1499315)) (node (lf 123160269275294) (lf 6494001601647080685604) (lf 123160269275294) (lf 123160269275294)) (lf 3391835)) (node (node (lf 10805747849) (lf 1117004865827602472) (lf 10805747849) (lf 10805747849)) (node (lf 175926222913568) (lf 8486529217773582450784) (lf 175926222913568) (lf 175926222913568)) (node (lf 991333) (lf 972886383511928902) (lf 991333) (lf 991333)) (lf 9328558120)) (node (node (lf 53328528777233) (lf 8412724198492798189612) (lf 53328528777233) (lf 53328528777233)) (node (lf 1035941177349128326) (lf 7969876220142187741192) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 991349) (lf 900825487919087680))) (node (node (node (lf 1105927) (lf 1117018059967332363) (lf 1105927) (lf 1105927)) (node (lf 24741897609229) (lf 100062672404534) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107586579) (lf 828753600967917590) (lf 6107586579) (lf 6107586579)) (lf 3244321)) (node (node (lf 11879456909) (lf 900814488306286632) (lf 11879456909) (lf 11879456909)) (node (lf 101717107957927) (lf 1026930673317609544) (lf 101717107957927) (lf 101717107957927)) (node (lf 141302345375905) (lf 7010555472807673069606) (lf 141302345375905) (lf 141302345375905)) (lf 3506539)) (node (node (lf 1269787) (lf 1117018059967332392) (lf 1269787) (lf 1269787)) (node (lf 9445602263833815416992) (lf 14899871861) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1941613) (lf 936857587298123844) (lf 1941613) (lf 1941613)) (lf 126450682626059)) (node (node (lf 8265006124671624773776) (lf 918839882200645684) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 119311039013061) (lf 6051198665889813790732) (lf 119311039013061) (lf 119311039013061)) (lf 16577781943) (lf 109960491614280))) (node (node (node (lf 900799099506311300) (lf 85767947091996) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130304007577765) (lf 900825485704495168) (lf 130304007577765) (lf 130304007577765)) (node (lf 66526963769431) (lf 999917874599100438) (lf 66526963769431) (lf 66526963769431)) (lf 3309873)) (node (node (lf 12013723795) (lf 7113965608) (lf 12013723795) (lf 12013723795)) (node (lf 136352328261814) (lf 1008918473831350348) (lf 136352328261814) (lf 136352328261814)) (node (lf 1876069) (lf 122059750686758) (lf 1876069) (lf 1876069)) (lf 3539321)) (node (node (lf 10478164982626875817996) (lf 819749697295401004) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 55530505183301) (lf 6493947543058389352456) (lf 55530505183301) (lf 55530505183301)) (lf 7449960551) (lf 94567328989228)) (node (node (lf 8338730055520019054755) (lf 1026932871938015284) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1679437) (lf 7305604284502109274124) (lf 1679437) (lf 1679437)) (lf 17181802684) (lf 1008918476045942860)))) (node (node (node (node (lf 1204359) (lf 125353386082394) (lf 1204359) (lf 1204359)) (node (lf 56628540203047) (lf 126450951569460) (lf 56628540203047) (lf 56628540203047)) (node (lf 7449731147) (lf 114361558466572) (lf 7449731147) (lf 7449731147)) (lf 3227913)) (node (node (lf 112711552966797) (lf 7379562406379015110684) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288703017) (lf 8486511185782886891584) (lf 3288703017) (lf 3288703017)) (node (lf 12765561280206010400794) (lf 936842191719186464) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3162439)) (node (node (lf 12282224791) (lf 109956934729768) (lf 12282224791) (lf 12282224791)) (node (lf 11732417495893667069982) (lf 1117019159478976598) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1108016365720846502) (lf 8781541988576371720240) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 900805696441352220)) (node (node (lf 12819112095) (lf 9150503889449974857772) (lf 12819112095) (lf 12819112095)) (node (lf 47833655337027) (lf 828759097586614280) (lf 47833655337027) (lf 47833655337027)) (lf 974899) (lf 900819990092513334))) (node (node (node (lf 4630618117) (lf 1035951066443415563) (lf 4630618117) (lf 4630618117)) (node (lf 2751782921) (lf 8412634131997808754742) (lf 2751782921) (lf 2751782921)) (node (lf 114912724066449) (lf 7010483405318030360596) (lf 114912724066449) (lf 114912724066449)) (lf 3277079)) (node (node (lf 1695879) (lf 85769021243420) (lf 1695879) (lf 1695879)) (node (lf 1466515) (lf 1026930672914841672) (lf 1466515) (lf 1466515)) (node (lf 193520556802136) (lf 7231916400593078714404) (lf 193520556802136) (lf 193520556802136)) (lf 3318163)) (node (node (lf 14563844233) (lf 126450683002920) (lf 14563844233) (lf 14563844233)) (node (lf 106115691389089) (lf 9150621011627589025888) (lf 106115691389089) (lf 106115691389089)) (node (lf 8120999977) (lf 14899871928) (lf 8120999977) (lf 8120999977)) (lf 105557411561483)) (node (node (lf 87046201075363972919820304) (lf 9150611975841031946284) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 40136939708425) (lf 999907978054778888) (lf 40136939708425) (lf 40136939708425)) (lf 991351) (lf 105562445135936))) (node (node (node (lf 581639) (lf 1117019160485757030) (lf 581639) (lf 581639)) (node (lf 11068532859376786292748) (lf 9150593966940080570422) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14161584277) (lf 8781442895090918227990) (lf 14161584277) (lf 14161584277)) (lf 3211559)) (node (node (lf 14026940553) (lf 1026915279751708712) (lf 14026940553) (lf 14026940553)) (node (lf 100617327796375) (lf 112156226535500) (lf 100617327796375) (lf 100617327796375)) (node (lf 1153045214564843680) (lf 891813892429758502) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3408241)) (node (node (lf 10537361555) (lf 819749693805723692) (lf 10537361555) (lf 10537361555)) (node (lf 5033746499) (lf 7453115184498247565320) (lf 5033746499) (lf 5033746499)) (node (lf 7315742765) (lf 122059750948934) (lf 7315742765) (lf 7315742765)) (lf 136347495235595)) (node (node (lf 2886000675) (lf 1035933474257109044) (lf 2886000675) (lf 2886000675)) (node (lf 7969930299079227113608) (lf 828743704692031500) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 141303956299961) (lf 1026930675532202056))) (node (node (node (lf 352267) (lf 1116978477548240924) (lf 352267) (lf 352267)) (node (lf 8707655931444491223180) (lf 8265060184905422045248) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1549304248956297288) (lf 7305631313796454940698) (lf 1549304248956297288) (lf 1549304248956297288)) (lf 3473717)) (node (node (lf 1220629) (lf 918834384642424872) (lf 1220629) (lf 1220629)) (node (lf 104466222563498) (lf 1035940071595622476) (lf 104466222563498) (lf 104466222563498)) (node (lf 130307497435301) (lf 1071978768245833766) (lf 130307497435301) (lf 130307497435301)) (lf 3391869)) (node (node (lf 86322065875085) (lf 864785692495446060) (lf 86322065875085) (lf 86322065875085)) (node (lf 125907571876035) (lf 6125057697579801018376) (lf 125907571876035) (lf 125907571876035)) (lf 909359) (lf 100059182432267)) (node (node (lf 55528357437477) (lf 6040502324) (lf 55528357437477) (lf 55528357437477)) (node (lf 12249124504285601153036) (lf 6051252709085342334988) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 25636487230) (lf 112157300195339))))) (node (node (node (node (node (lf 286725) (lf 125353386082390) (lf 286725) (lf 286725)) (node (lf 88255274378863047984037892) (lf 136347495612468) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 112713566560397) (lf 936836692818788364) (lf 112713566560397) (lf 112713566560397)) (lf 3162371)) (node (node (lf 1663115) (lf 900805692213329948) (lf 1663115) (lf 1663115)) (node (lf 3288719399) (lf 1008911876090413120) (lf 3288719399) (lf 3288719399)) (node (lf 1777865) (lf 8781442897289941483546) (lf 1777865) (lf 1777865)) (lf 3309887)) (node (node (lf 1220755) (lf 1035927976698888232) (lf 1220755) (lf 1220755)) (node (lf 1581245) (lf 126450683035734) (lf 1581245) (lf 1581245)) (node (lf 129757741613220) (lf 122059750719530) (lf 129757741613220) (lf 129757741613220)) (lf 3539325)) (node (node (lf 846763051944411276) (lf 9150449846254446313516) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 125907840344261) (lf 6494001586253917896712) (lf 125907840344261) (lf 125907840344261)) (lf 16040902862) (lf 9060401204))) (node (node (node (lf 1597579) (lf 126453166162010) (lf 1597579) (lf 1597579)) (node (lf 127005875298467) (lf 8265006136212335362102) (lf 127005875298467) (lf 127005875298467)) (node (lf 16040730831) (lf 999910177346502668) (lf 16040730831) (lf 16040730831)) (lf 3244301)) (node (node (lf 385041) (lf 900805693421453340) (lf 385041) (lf 385041)) (node (lf 105564995944592) (lf 9150611986836148224064) (lf 105564995944592) (lf 105564995944592)) (node (lf 6510321741) (lf 972878685319921696) (lf 6510321741) (lf 6510321741)) (lf 3457357)) (node (node (lf 12416376981) (lf 109958276907048) (lf 12416376981) (lf 12416376981)) (node (lf 105565935550622) (lf 1117015860944044122) (lf 105565935550622) (lf 105565935550622)) (node (lf 843877) (lf 891817192172601406) (lf 843877) (lf 843877)) (lf 1035913685531148316)) (node (node (lf 12819095703) (lf 94565114232876) (lf 12819095703) (lf 12819095703)) (node (lf 98531217821735768226848774) (lf 114361558433800) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 2023651) (lf 1035927976698888203))) (node (node (node (lf 13221568645) (lf 1117015861950873696) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 1026920777310191670) (lf 1400875) (lf 1400875)) (node (lf 941365585509941392) (lf 936857584076898324) (lf 941365585509941392) (lf 941365585509941392)) (lf 3277083)) (node (node (lf 2214731789) (lf 1026906484061798428) (lf 2214731789) (lf 2214731789)) (node (lf 1499191) (lf 1026930672914874440) (lf 1499191) (lf 1499191)) (node (lf 123710025179345) (lf 936853187104063524) (lf 123710025179345) (lf 123710025179345)) (lf 3391845)) (node (node (lf 14564139145) (lf 136347495645224) (lf 14564139145) (lf 14564139145)) (node (lf 106115288670369) (lf 747672312786239496) (lf 106115288670369) (lf 106115288670369)) (node (lf 61030076801099) (lf 936857586895470654) (lf 61030076801099) (lf 61030076801099)) (lf 9060401192)) (node (node (lf 10805813393) (lf 900819985864507444) (lf 10805813393) (lf 10805813393)) (node (lf 48933166948361) (lf 122059750440968) (lf 48933166948361) (lf 48933166948361)) (lf 974935) (lf 1035933474257109003))) (node (node (node (lf 1122313) (lf 136347495776267) (lf 1122313) (lf 1122313)) (node (lf 97318390292621) (lf 1116992771199942710) (lf 97318390292621) (lf 97318390292621)) (node (lf 14094467220) (lf 7305766419586253045782) (lf 14094467220) (lf 14094467220)) (lf 3375405)) (node (node (lf 1812111379) (lf 109955995041832) (lf 1812111379) (lf 1812111379)) (node (lf 9076626847213796245654) (lf 1117004865827684428) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7181459523) (lf 1071957877524906022) (lf 7181459523) (lf 7181459523)) (lf 3424627)) (node (node (lf 15944730714125) (lf 94565113954348) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624729795) (lf 936830095480487944) (lf 13624729795) (lf 13624729795)) (node (lf 7315693613) (lf 999917878088761418) (lf 7315693613) (lf 7315693613)) (lf 918828887084204043)) (node (node (lf 12013838499) (lf 1008916274136809524) (lf 12013838499) (lf 12013838499)) (node (lf 58829979623499) (lf 936830095748923404) (lf 58829979623499) (lf 58829979623499)) (lf 136905708208312) (lf 1117002668079775816)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126453166162006) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125355869642914) (lf 136347495645236) (lf 125355869642914) (lf 125355869642914)) (node (lf 1062963875027697860) (lf 828753600296828940) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 3252619)) (node (node (lf 80999653353768227677749252) (lf 1026906483658752028) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228243499) (lf 1116998268757917760) (lf 4228243499) (lf 4228243499)) (node (lf 16711950553) (lf 999917874867535898) (lf 16711950553) (lf 16711950553)) (lf 3440961)) (node (node (lf 1220741) (lf 105558888153128) (lf 1220741) (lf 1220741)) (node (lf 12953559197) (lf 1035951066443415638) (lf 12953559197) (lf 12953559197)) (node (lf 6912794663) (lf 122058140155952) (lf 6912794663) (lf 6912794663)) (lf 3441023)) (node (node (lf 2214846487) (lf 8265042159511796252716) (lf 2214846487) (lf 2214846487)) (node (lf 125907571875973) (lf 7453232278088559411208) (lf 125907571875973) (lf 125907571875973)) (lf 909361) (lf 126452897726516))) (node (node (node (lf 7158066364012550996100) (lf 136348502523994) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 126456052375686) (lf 900819986804178998) (lf 126456052375686) (lf 126456052375686)) (node (lf 14966972615) (lf 999881590580625428) (lf 14966972615) (lf 14966972615)) (lf 3244303)) (node (node (lf 1187979) (lf 8412634117704157593628) (lf 1187979) (lf 1187979)) (node (lf 12886352016) (lf 918844280918343752) (lf 12886352016) (lf 12886352016)) (node (lf 123160269275294) (lf 7969885240535582031904) (lf 123160269275294) (lf 123160269275294)) (lf 3178841)) (node (node (lf 12416376969) (lf 1008918473160097832) (lf 12416376969) (lf 12416376969)) (node (lf 175926223028256) (lf 126450951569498) (lf 175926223028256) (lf 175926223028256)) (node (lf 843849) (lf 114362364133444) (lf 843849) (lf 843849)) (lf 1116978478823964700)) (node (node (lf 35736342749213) (lf 1035922479141044268) (lf 35736342749213) (lf 35736342749213)) (node (lf 8486430125394151096454) (lf 8781505937789120135176) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1859763) (lf 1116992771199516683))) (node (node (node (lf 11074183301) (lf 125351439925259) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 1008906378532306998) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 7305631311597431685142) (lf 1728595) (lf 1728595)) (lf 3490077)) (node (node (lf 3288604689) (lf 1116978477548781596) (lf 3288604689) (lf 3288604689)) (node (lf 11437512784544503578662) (lf 1008916274808094792) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 141302345490593) (lf 828755801064947750) (lf 141302345490593) (lf 141302345490593)) (lf 3359083)) (node (node (lf 972878684649324680) (lf 1117015860944044072) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 9445602264933595545760) (lf 13960151157) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13355938164705535475754) (lf 8781560010671462629438) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 125353386082344)) (node (node (lf 123708011454621) (lf 1035927976698888244) (lf 123708011454621) (lf 123708011454621)) (node (lf 110514274869385) (lf 5534689831825006821388) (lf 110514274869385) (lf 110514274869385)) (lf 7986667575) (lf 1116998270033264704))) (node (node (node (lf 9740205152082650513412) (lf 819740897712603164) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 130303739125901) (lf 8265042170506912530496) (lf 130303739125901) (lf 130303739125901)) (node (lf 12618104419557713788950) (lf 999907978994302998) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3506477)) (node (node (lf 12013707411) (lf 123151745187880) (lf 12013707411) (lf 12013707411)) (node (lf 136902151184567) (lf 1117004865827717196) (lf 136902151184567) (lf 136902151184567)) (node (lf 15369789603) (lf 936857585284857894) (lf 15369789603) (lf 15369789603)) (lf 3424633)) (node (node (lf 51129505521677) (lf 819749696221659180) (lf 51129505521677) (lf 51129505521677)) (node (lf 15235375299) (lf 7305586267904576503816) (lf 15235375299) (lf 15235375299)) (lf 15906480301) (lf 1026915279751708683)) (node (node (lf 15235080355) (lf 1117002666804314164) (lf 15235080355) (lf 15235080355)) (node (lf 113263389532298) (lf 6051225687487578062860) (lf 113263389532298) (lf 113263389532298)) (lf 2105581) (lf 112156226453515)))) (node (node (node (node (lf 1335429) (lf 136348770959446) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 1035953265466703924) (lf 1368103) (lf 1368103)) (node (lf 1062963875027648652) (lf 7453277316283856453644) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 3383707)) (node (node (lf 95118293049477) (lf 8264961085922410414108) (lf 95118293049477) (lf 95118293049477)) (node (lf 1450033) (lf 105560230543424) (lf 1450033) (lf 1450033)) (node (lf 1558296054712647754) (lf 999890387479085088) (lf 1558296054712647754) (lf 1558296054712647754)) (lf 3547567)) (node (node (lf 10256777031044682629126) (lf 1035933474257109032) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4362592303) (lf 125351439925334) (lf 4362592303) (lf 4362592303)) (node (lf 131407143297191) (lf 936857585955946544) (lf 131407143297191) (lf 131407143297191)) (lf 85771235328007)) (node (node (lf 4228112407) (lf 8265060173910305767468) (lf 4228112407) (lf 4228112407)) (node (lf 15369543813) (lf 7305676339897124077576) (lf 15369543813) (lf 15369543813)) (lf 958547) (lf 136347495333899))) (node (node (node (lf 4630585349) (lf 1026943867054456843) (lf 4630585349) (lf 4630585349)) (node (lf 2751782949) (lf 900819988146356278) (lf 2751782949) (lf 2751782949)) (node (lf 123709085573325) (lf 936833394820726804) (lf 123709085573325) (lf 123709085573325)) (lf 3162391)) (node (node (lf 1302667) (lf 1035913683047989276) (lf 1302667) (lf 1302667)) (node (lf 12282388643) (lf 9150503904843137646664) (lf 12282388643) (lf 12282388643)) (node (lf 14966964382) (lf 828753601907441700) (lf 14966964382) (lf 14966964382)) (lf 3440987)) (node (node (lf 12416458901) (lf 6040502312) (lf 12416458901) (lf 12416458901)) (node (lf 106115691421881) (lf 1026943867457142880) (lf 106115691421881) (lf 106115691421881)) (node (lf 827465) (lf 122059079745606) (lf 827465) (lf 827465)) (lf 100064618266664)) (node (node (lf 53330676293661) (lf 1008900881645305900) (lf 53330676293661) (lf 53330676293661)) (node (lf 1646665) (lf 7453376393276635529224) (lf 1646665) (lf 1646665)) (lf 958565) (lf 918839882200645643))) (node (node (node (lf 73735) (lf 1117018061242564708) (lf 73735) (lf 73735)) (node (lf 26941055082509) (lf 1116992771199811638) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728707) (lf 999890386807996438) (lf 1728707) (lf 1728707)) (lf 3277089)) (node (node (lf 14026940557) (lf 918828887084204072) (lf 14026940557) (lf 14026940557)) (node (lf 105015777091751) (lf 9150611991234194735176) (lf 105015777091751) (lf 105015777091751)) (node (lf 1153045214564909264) (lf 936845490656772134) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3539307)) (node (node (lf 10404098780955983101962) (lf 126450951569448) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1597507) (lf 130856782831726) (lf 1597507) (lf 1597507)) (node (lf 893035) (lf 7969885260326791331908) (lf 893035) (lf 893035)) (lf 126453166161960)) (node (node (lf 1335331) (lf 105559156588596) (lf 1335331) (lf 1335331)) (node (lf 114912455598217) (lf 6124985642184786214924) (lf 114912455598217) (lf 114912455598217)) (lf 2039929) (lf 109960223211592))) (node (node (node (lf 1138699) (lf 1008892084880736284) (lf 1138699) (lf 1138699)) (node (lf 130304007577741) (lf 9150485886046581620800) (lf 130304007577741) (lf 130304007577741)) (node (lf 66526426882121) (lf 6051252716781923729434) (lf 66526426882121) (lf 66526426882121)) (lf 3375413)) (node (node (lf 14161207443) (lf 136347495333928) (lf 14161207443) (lf 14161207443)) (node (lf 12819259547) (lf 9150593979034708475980) (lf 12819259547) (lf 12819259547)) (node (lf 7315693605) (lf 1071971071664439334) (lf 7315693605) (lf 7315693605)) (lf 3187075)) (node (node (lf 10478164980977407000588) (lf 9150404810258172526636) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11953832472922519257092) (lf 6125039683181291503624) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 909419) (lf 1116987273641295883)) (node (node (lf 1351717) (lf 1035940071326974004) (lf 1351717) (lf 1351717)) (node (lf 42336231399437) (lf 7453178237092054122508) (lf 42336231399437) (lf 42336231399437)) (lf 25636552814) (lf 1026932874555457612)))) (node (node (node (node (lf 1335431) (lf 125351037190155) (lf 1335431) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 1117019159478976564) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449731143) (lf 7453340366678639755276) (lf 7449731143) (lf 7449731143)) (lf 3260681)) (node (node (lf 6346382602072256233604) (lf 864776896402423836) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4362477613) (lf 1008911876761583680) (lf 4362477613) (lf 4362477613)) (node (lf 1558295504352788506) (lf 7305703374689027883040) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3227975)) (node (node (lf 100615985488019) (lf 109957203165224) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953575607) (lf 136347495776342) (lf 12953575607) (lf 12953575607)) (node (lf 1071983720075411622) (lf 972891880533196848) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 85770967367708)) (node (node (lf 14966595743) (lf 94564040491052) (lf 14966595743) (lf 14966595743)) (node (lf 47834058006599) (lf 7010555456314998652936) (lf 47834058006599) (lf 47834058006599)) (lf 811091) (lf 900819990360948790))) (node (node (node (lf 4630683653) (lf 1035951068926492768) (lf 4630683653) (lf 4630683653)) (node (lf 26940786647049) (lf 918834386655871030) (lf 26940786647049) (lf 26940786647049)) (node (lf 123709085556881) (lf 936836693355659284) (lf 123709085556881) (lf 123709085556881)) (lf 3293463)) (node (node (lf 1695903) (lf 1116978477548650524) (lf 1695903) (lf 1695903)) (node (lf 1387172460461703204) (lf 1035937872303800392) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1585320401323098144) (lf 936845490522554404) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3408225)) (node (node (lf 14564139157) (lf 136347495612456) (lf 14564139157) (lf 14564139157)) (node (lf 106115691323553) (lf 1117015860944126048) (lf 106115691323553) (lf 106115691323553)) (node (lf 6778593321) (lf 130855843856494) (lf 6778593321) (lf 6778593321)) (lf 105562444922920)) (node (node (lf 10805829789) (lf 1035922479409578028) (lf 10805829789) (lf 10805829789)) (node (lf 5973286983) (lf 8781541966586139164680) (lf 5973286983) (lf 5973286983)) (lf 8121147495) (lf 1008911876090232843))) (node (node (node (lf 1122439) (lf 1117019159478976523) (lf 1122439) (lf 1122439)) (node (lf 11068532857727317475340) (lf 8486529194683838267446) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14564237461) (lf 855785094336987158) (lf 14564237461) (lf 14564237461)) (lf 3260711)) (node (node (lf 11879587985) (lf 1035922479140667432) (lf 11879587985) (lf 11879587985)) (node (lf 135802505322647) (lf 1008918473160179788) (lf 135802505322647) (lf 135802505322647)) (node (lf 1153045214162190496) (lf 909828290939273254) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3457393)) (node (node (lf 711654513434574986) (lf 864785690750517292) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 13356277955) (lf 999876092217098248) (lf 13356277955) (lf 13356277955)) (node (lf 893029) (lf 999917877820325958) (lf 893029) (lf 893029)) (lf 136348770959400)) (node (node (lf 3422871587) (lf 105560230330420) (lf 3422871587) (lf 3422871587)) (node (lf 972888033719779464) (lf 7010429357724455305228) (lf 972888033719779464) (lf 972888033719779464)) (lf 141303956054201) (lf 1035937874518523976))) (node (node (node (lf 614411) (lf 774704901304713244) (lf 614411) (lf 614411)) (node (lf 8707709976289488486540) (lf 8412634137495366893632) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15101272265) (lf 936836693758312474) (lf 15101272265) (lf 15101272265)) (lf 3522869)) (node (node (lf 29139004465171) (lf 100061329932328) (lf 29139004465171) (lf 29139004465171)) (node (lf 104466222563482) (lf 9150621000632472748108) (lf 104466222563482) (lf 104466222563482)) (node (lf 129757741859012) (lf 7305703380186586021930) (lf 129757741859012) (lf 129757741859012)) (lf 3416479)) (node (node (lf 88521223348365) (lf 8265006130714777223212) (lf 88521223348365) (lf 88521223348365)) (node (lf 13758931139) (lf 6493992579054663139336) (lf 13758931139) (lf 13758931139)) (lf 7449960551) (lf 105562176487476)) (node (node (lf 55528894308389) (lf 123151745466420) (lf 55528894308389) (lf 55528894308389)) (node (lf 100344827939107644646129676) (lf 828750301761896460) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 17249018081) (lf 1117004866834595916))))) (node (node (node (node (node (lf 548869) (lf 125351037157387) (lf 548869) (lf 548869)) (node (lf 125905692565667) (lf 123151745499188) (lf 125905692565667) (lf 125905692565667)) (node (lf 130306155323589) (lf 6493992581253686394892) (lf 130306155323589) (lf 130306155323589)) (lf 3187075)) (node (node (lf 1155085) (lf 918820090991247388) (lf 1155085) (lf 1155085)) (node (lf 4228259887) (lf 1026926274868330560) (lf 4228259887) (lf 4228259887)) (node (lf 2040025) (lf 8781505947684724785178) (lf 2040025) (lf 2040025)) (lf 3350935)) (node (node (lf 10537312403) (lf 100062672109608) (lf 10537312403) (lf 10537312403)) (node (lf 1548461) (lf 7114276950) (lf 1548461) (lf 1548461)) (node (lf 1892455) (lf 891813893100847152) (lf 1892455) (lf 1892455)) (lf 3359103)) (node (node (lf 846764701413179532) (lf 7527172396562072010796) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 112713432342661) (lf 828753600028393480) (lf 112713432342661) (lf 112713432342661)) (lf 16040902862) (lf 9060433972))) (node (node (node (lf 1335443) (lf 9060565082) (lf 1335443) (lf 1335443)) (node (lf 100066766635142) (lf 8486367065097252634678) (lf 100066766635142) (lf 100066766635142)) (node (lf 13893198023) (lf 8781559983183671934988) (lf 13893198023) (lf 13893198023)) (lf 3260685)) (node (node (lf 253963) (lf 8412616103305648078876) (lf 253963) (lf 253963)) (node (lf 12886352044) (lf 1035933474525855808) (lf 12886352044) (lf 12886352044)) (node (lf 6510321693) (lf 7305766425083811184672) (lf 6510321693) (lf 6510321693)) (lf 3490125)) (node (node (lf 14563860629) (lf 1117002666804314152) (lf 14563860629) (lf 14563860629)) (node (lf 1581121) (lf 1035953265466703962) (lf 1581121) (lf 1581121)) (node (lf 8121016421) (lf 972881985465417790) (lf 8121016421) (lf 8121016421)) (lf 85769020735499)) (node (node (lf 14966579351) (lf 1116987273641639980) (lf 14966579351) (lf 14966579351)) (node (lf 113812943986883) (lf 1071957875511640072) (lf 113812943986883) (lf 113812943986883)) (lf 2023635) (lf 1035927979182309430))) (node (node (node (lf 10000375941) (lf 1117015860944044043) (lf 10000375941) (lf 10000375941)) (node (lf 10994466657705893576714) (lf 1035927976699150390) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1008921229322190992) (lf 999907978860085268) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3375389)) (node (node (lf 3288473613) (lf 9150611967044938924060) (lf 3288473613) (lf 3288473613)) (node (lf 34638307680279) (lf 109958277054536) (lf 34638307680279) (lf 34638307680279)) (node (lf 141302345490649) (lf 936857585150640164) (lf 141302345490649) (lf 141302345490649)) (lf 3424613)) (node (node (lf 828750302433935496) (lf 1026943867054456872) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 141300197695665) (lf 891787500862357512) (lf 141300197695665) (lf 141300197695665)) (node (lf 61030076604459) (lf 7969885257028256448574) (lf 61030076604459) (lf 61030076604459)) (lf 6040125451)) (node (node (lf 12953329821) (lf 918834384642424884) (lf 12953329821) (lf 12953329821)) (node (lf 4899512329) (lf 1071971069651173384) (lf 4899512329) (lf 4899512329)) (lf 974903) (lf 1035933476740448320))) (node (node (node (lf 9740061023700435124228) (lf 136348770959466) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 130304007577771) (lf 7527172407557188288576) (lf 130304007577771) (lf 130304007577771)) (node (lf 14497120404) (lf 999903580947726358) (lf 14497120404) (lf 14497120404)) (lf 3391789)) (node (node (lf 1812127763) (lf 112155286732840) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651826838) (lf 1026932871938129996) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7181459491) (lf 7305766428382346068006) (lf 7181459491) (lf 7181459491)) (lf 3252619)) (node (node (lf 51129237069837) (lf 1116987273641361452) (lf 51129237069837) (lf 51129237069837)) (node (lf 14161600707) (lf 7969660047360073564168) (lf 14161600707) (lf 14161600707)) (node (lf 7315497005) (lf 122060287901784) (lf 7315497005) (lf 7315497005)) (lf 94564040146955)) (node (node (lf 15235063971) (lf 1026930672914726964) (lf 15235063971) (lf 15235063971)) (node (lf 113813212455107) (lf 7969660049559096819724) (lf 113813212455107) (lf 113813212455107)) (lf 140754200232120) (lf 112159246434380)))) (node (node (node (node (lf 1106053) (lf 7114244107) (lf 1106053) (lf 1106053)) (node (lf 125355399856260) (lf 1026943867054456884) (lf 125355399856260) (lf 125355399856260)) (node (lf 936861435992506508) (lf 7453232280287582666764) (lf 936861435992506508) (lf 936861435992506508)) (lf 3318163)) (node (node (lf 81000833945388945089052676) (lf 85769020932124) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449468971) (lf 1008911876090445888) (lf 7449468971) (lf 7449468971)) (node (lf 16711885001) (lf 7305649331493499338784) (lf 16711885001) (lf 16711885001)) (lf 3473729)) (node (node (lf 10537312389) (lf 105559156588584) (lf 10537312389) (lf 10537312389)) (node (lf 12684992669) (lf 123152416637014) (lf 12684992669) (lf 12684992669)) (node (lf 61029808365639) (lf 1071957878195994672) (lf 61029808365639) (lf 61029808365639)) (lf 3473791)) (node (node (lf 4228128799) (lf 900814490588217388) (lf 4228128799) (lf 4228128799)) (node (lf 15369609413) (lf 936839991085285384) (lf 15369609413) (lf 15369609413)) (lf 202317522370608) (lf 126450682724363))) (node (node (node (lf 872488965) (lf 136347495645195) (lf 872488965) (lf 872488965)) (node (lf 1035927981061849222) (lf 8265042165009354391606) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040714439) (lf 6051225691885624573972) (lf 16040714439) (lf 16040714439)) (lf 3178773)) (node (node (lf 1187975) (lf 9150503880653881835548) (lf 1187975) (lf 1187975)) (node (lf 1466419) (lf 918844281186779208) (lf 1466419) (lf 1466419)) (node (lf 15034212510) (lf 999907979665391648) (lf 15034212510) (lf 15034212510)) (lf 3277145)) (node (node (lf 14563860617) (lf 1026932871938015272) (lf 14563860617) (lf 14563860617)) (node (lf 1441187619047604256) (lf 1117019159478976602) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 843817) (lf 122058945527876) (lf 843817) (lf 843817)) (lf 94560953106443)) (node (node (lf 53328528793629) (lf 94565114265644) (lf 53328528793629) (lf 53328528793629)) (node (lf 1035937878814244998) (lf 7305793433487435923464) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1728691) (lf 1116992772475125814))) (node (node (node (lf 13221666949) (lf 125353654567012) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131685) (lf 1026920777310224438) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107619411) (lf 999887088273063958) (lf 6107619411) (lf 6107619411)) (lf 3522845)) (node (node (lf 9731940489) (lf 819749693805658152) (lf 9731940489) (lf 9731940489)) (node (lf 11437512784544503578646) (lf 9150593976835685220424) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 141302345441489) (lf 936842192121839654) (lf 141302345441489) (lf 141302345441489)) (lf 3391851)) (node (node (lf 972878685320429704) (lf 1035953265466703912) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 9445602264933595480224) (lf 1071961172771455038) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 13355938164705535279146) (lf 1071971073275052094) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 125353654517800)) (node (node (lf 15100813457) (lf 100062672109620) (lf 15100813457) (lf 15100813457)) (node (lf 119311039013063) (lf 5682263784414951669772) (lf 119311039013063) (lf 119311039013063)) (lf 16712130791) (lf 918844284206678088))) (node (node (node (lf 9740205152083120300038) (lf 900805692213231644) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 103915728511141) (lf 8412616123096857378880) (lf 103915728511141) (lf 103915728511141)) (node (lf 1777753) (lf 122059750555670) (lf 1777753) (lf 1777753)) (lf 3522861)) (node (node (lf 14161191059) (lf 125351036878888) (lf 14161191059) (lf 14161191059)) (node (lf 16711622839) (lf 8412724216084984234060) (lf 16711622839) (lf 16711622839)) (node (lf 15504007363) (lf 7969885243834116915238) (lf 15504007363) (lf 15504007363)) (lf 3449251)) (node (node (lf 51129237020685) (lf 8264961094718503436332) (lf 51129237020685) (lf 51129237020685)) (node (lf 8338874188302428700867) (lf 936831194992132104) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 130307430383788) (lf 1026915282369413164)) (node (node (lf 12013887651) (lf 112156226453556) (lf 12013887651) (lf 12013887651)) (node (lf 112163810721930) (lf 828747003226963980) (lf 112163810721930) (lf 112163810721930)) (lf 2105533) (lf 112159514902604)))) (node (node (node (node (lf 1597573) (lf 123151745499147) (lf 1597573) (lf 1597573)) (node (lf 56628540153895) (lf 125351439925300) (lf 56628540153895) (lf 56628540153895)) (node (lf 1695823) (lf 8781442889593360089100) (lf 1695823) (lf 1695823)) (lf 3178761)) (node (node (lf 112710479093893) (lf 8412535038512355262492) (lf 112710479093893) (lf 112710479093893)) (node (lf 4362477615) (lf 1116998268757950528) (lf 4362477615) (lf 4362477615)) (node (lf 1558296054712647706) (lf 7305676353091263610912) (lf 1558296054712647706) (lf 1558296054712647706)) (lf 3195205)) (node (node (lf 10256777044239291965446) (lf 1116998268757737512) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4362592287) (lf 1117018059967332438) (lf 4362592287) (lf 4362592287)) (node (lf 135805189808295) (lf 7969885249331675054128) (lf 135805189808295) (lf 135805189808295)) (lf 85771235426332)) (node (node (lf 10805829787) (lf 8412634126500250615852) (lf 10805829787) (lf 10805829787)) (node (lf 8412634141899923931268) (lf 7453250292487068925960) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 974947) (lf 136348770959412))) (node (node (node (lf 1409392645) (lf 1026943869671735392) (lf 1409392645) (lf 1409392645)) (node (lf 26940786663433) (lf 9150485880549023481910) (lf 26940786663433) (lf 26940786663433)) (node (lf 123709085573321) (lf 6051252713483388846100) (lf 123709085573321) (lf 123709085573321)) (lf 3211543)) (node (node (lf 1695883) (lf 1116978477548617756) (lf 1695883) (lf 1695883)) (node (lf 12282388627) (lf 109957203279944) (lf 12282388627) (lf 12282388627)) (node (lf 1843297) (lf 8781397866791225835556) (lf 1843297) (lf 1843297)) (lf 3473755)) (node (node (lf 14563942549) (lf 123151745466408) (lf 14563942549) (lf 14563942549)) (node (lf 106115691421873) (lf 9150612004428334268512) (lf 106115691421873) (lf 106115691421873)) (node (lf 827433) (lf 1071965575314260038) (lf 827433) (lf 827433)) (lf 100064886702120)) (node (node (lf 10625612834976808796176) (lf 9150593961442522431532) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 48933166964805) (lf 936857583271591944) (lf 48933166964805) (lf 48933166964805)) (lf 958517) (lf 105562176667712))) (node (node (node (lf 188423) (lf 126450951569419) (lf 188423) (lf 188423)) (node (lf 11068262641749675245580) (lf 8412724203990356328502) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1728659) (lf 936845489583030294) (lf 1728659) (lf 1728659)) (lf 3195173)) (node (node (lf 10805715081) (lf 94564040146984) (lf 10805715081) (lf 10805715081)) (node (lf 101717107859607) (lf 9150620998433449492552) (lf 101717107859607) (lf 101717107859607)) (node (lf 1013431976446263456) (lf 855785095410728998) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3285391)) (node (node (lf 85232590831888008332066826) (lf 1117019159478976552) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4765294659) (lf 5460866824533992112136) (lf 4765294659) (lf 4765294659)) (node (lf 7315742821) (lf 972891881875374148) (lf 7315742821) (lf 7315742821)) (lf 9329000488)) (node (node (lf 2617548835) (lf 1008911876090232884) (lf 2617548835) (lf 2617548835)) (node (lf 119311039013001) (lf 6272559594774731063308) (lf 119311039013001) (lf 119311039013001)) (lf 1693419988264583256) (lf 109957203165195))) (node (node (node (lf 106507) (lf 1026906483658653724) (lf 106507) (lf 106507)) (node (lf 6936768500368374268044) (lf 918839882871832640) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 66526963769417) (lf 828750302701420570) (lf 66526963769417) (lf 66526963769417)) (lf 3391797)) (node (node (lf 14161240211) (lf 864791188308672552) (lf 14161240211) (lf 14161240211)) (node (lf 12819194011) (lf 1026932872340865100) (lf 12819194011) (lf 12819194011)) (node (lf 6778560549) (lf 999917875672842278) (lf 6778560549) (lf 6778560549)) (lf 3219847)) (node (node (lf 88521223397525) (lf 7379562415175108132908) (lf 88521223397525) (lf 88521223397525)) (node (lf 11953940559313576148996) (lf 6493974564656153624584) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 909415) (lf 1116987274916986924)) (node (node (lf 55528894275619) (lf 112157300195380) (lf 55528894275619) (lf 55528894275619)) (node (lf 12249124504285601153092) (lf 936833394283855884) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 210014640652350) (lf 1035940071326973963)))) (node (node (node (node (lf 1597575) (lf 125353654517850) (lf 1597575) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 136347495776308) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027448523) (lf 936857583540027404) (lf 14027448523) (lf 14027448523)) (lf 3293449)) (node (node (lf 7526974222789667537028) (lf 8265006121918684200988) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4362477609) (lf 9150593972437638709312) (lf 4362477609) (lf 4362477609)) (node (lf 6510321755) (lf 936845490254118944) (lf 6510321755) (lf 6510321755)) (lf 3260743)) (node (node (lf 819742003734659206) (lf 1008916274136809512) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953575583) (lf 1026943867054456922) (lf 12953575583) (lf 12953575583)) (node (lf 1108012517094375590) (lf 122059750768688) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 85767678558219)) (node (node (lf 10671579287) (lf 1008900880974135340) (lf 10671579287) (lf 10671579287)) (node (lf 56630687899719) (lf 936845488643506184) (lf 56630687899719) (lf 56630687899719)) (lf 811059) (lf 100064618528822))) (node (node (node (lf 9463472261) (lf 123154362876000) (lf 9463472261) (lf 9463472261)) (node (lf 3288670245) (lf 9150503894947532996662) (lf 3288670245) (lf 3288670245)) (node (lf 123709085524113) (lf 828753600833699860) (lf 123709085524113) (lf 123709085524113)) (lf 3326231)) (node (node (lf 927828394321723526) (lf 8412724189696705167388) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 1387172460461703188) (lf 109958277021768) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 193520556802080) (lf 7969786163542802956324) (lf 193520556802080) (lf 193520556802080)) (lf 3440993)) (node (node (lf 12416458889) (lf 123151745499176) (lf 12416458889) (lf 12416458889)) (node (lf 141300197744817) (lf 9150621013826612281444) (lf 141300197744817) (lf 141300197744817)) (node (lf 991305) (lf 122060287705176) (lf 991305) (lf 991305)) (lf 109960223064104)) (node (node (lf 106113677910173) (lf 9150620983040286703660) (lf 106113677910173) (lf 106113677910173)) (node (lf 48933166964745) (lf 936859782294880264) (lf 48933166964745) (lf 48933166964745)) (lf 8121147479) (lf 1026926277217255488))) (node (node (node (lf 1237127) (lf 1117019160754192486) (lf 1237127) (lf 1237127)) (node (lf 11068532859376786243596) (lf 1026920777712959542) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14497235140) (lf 114361558548502) (lf 14497235140) (lf 14497235140)) (lf 3309863)) (node (node (lf 14027071633) (lf 1116987273641295912) (lf 14027071633) (lf 14027071633)) (node (lf 7010591510958326464662) (lf 1026932871938097228) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1859683) (lf 114361558679590) (lf 1859683) (lf 1859683)) (lf 3482023)) (node (node (lf 1286173) (lf 900814488306352172) (lf 1286173) (lf 1286173)) (node (lf 13624713411) (lf 5534689829625983565832) (lf 13624713411) (lf 13624713411)) (node (lf 893005) (lf 8781623065464292442182) (lf 893005) (lf 893005)) (lf 94561490010123)) (node (node (lf 6644097059) (lf 918844280247222324) (lf 6644097059) (lf 6644097059)) (node (lf 972891882211819656) (lf 7231790286609372577804) (lf 972891882211819656) (lf 972891882211819656)) (lf 140754200477912) (lf 1035937872303685643))) (node (node (node (lf 1155211) (lf 8412490002516081475612) (lf 1155211) (lf 1155211)) (node (lf 8707709974640019669132) (lf 8486421113790339317824) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16711950553) (lf 999889287564787738) (lf 16711950553) (lf 16711950553)) (lf 3359031)) (node (node (lf 29139004465157) (lf 100061598367784) (lf 29139004465157) (lf 29139004465157)) (node (lf 104466222497946) (lf 1117004865827848268) (lf 104466222497946) (lf 104466222497946)) (node (lf 129757741858980) (lf 7453367404769078444074) (lf 129757741858980) (lf 129757741858980)) (lf 3441021)) (node (node (lf 720662262378037388) (lf 8412580083304722071596) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125907840311491) (lf 828752500516749320) (lf 125907840311491) (lf 125907840311491)) (lf 1958118) (lf 105557411659787)) (node (node (lf 55528894341157) (lf 125351037157428) (lf 55528894341157) (lf 55528894341157)) (node (lf 12249124504285601103884) (lf 7010483400919983849484) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 17249018049) (lf 9060434006))))))
set_option maxRecDepth 524288 in
private def p24157 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17aa37dc6fb0bd51b8638085ea8c171bfc2f545a38dc2168a006c60b00191826304800c8c0b18140064e2f81ce015c7174ea98b9e381a6f3c0831bcd36860318da09b3f036c6cf40a180fe0282113c061044d0fae04283ea87df02141f7422b80c208aa114c061045108b6030822c8497020c12543ad80c60eb208fc05f023d027e03f809e813b01fc04e407380ba01ca6bbc0811aed0576040815c875f018c1d743b180c60ec26e1c3651b8536c60218db0845f018411746318c321bdc31881009d4f15a42f9436f89d60dba752c40908893a8e33d866b8dbe19aa720c0cb1c813a862b682789cd70a1c066832905451aee300830b1b091a160c98059059639aa1d9c06307650d4635d868486970d442f7834a8c831bd4320403980ee031c12a803901193a7e07181129d3b09fc74dc0d30559393672685189d33036474bc2eb05593a5606c82ac9d2702c405984b48a2b10bc28a4e9180ba010c0394493892612446c74e8f89161372739c44f1b2918e6070862d884602fa055c0550156015431686e70c7239ca746c329036d39ce73981129d17122c26a4e899bb6148a743c083017d0fb604283ec8ce702ac339811487e302141f846cf8d9e1bf4742c70b0be93a0e21184b49d03108c73fc4c50961000e16580029cfb15146c74e7b81660ab273cc61b0cc539de26884489ceb09341544e73858a089a003c055000d39c61bf85028c5318a405546e38dfa1b8c2d14e2580aa08cc01980668cbf032411b82850005145628a85868017015401a83c700d1000e02a80030d76197c10e800b000a3892001c0550c3e18f40014e6f849a0a92714c00d015638a430446998dce1a62350c1e304f91a1e34386a08c5718ac0554e2b815638ac0aa4e47809a391a736c61b0c4939ae07381129cd3127c733c44f092d091e03d82469ccb0a641994e63871213f2730c055019206340db81131c6a194a72fc0b105590eae031842106ba0eaa72ec0dd055938ee03f80d304e238ea72dc1d109b93966376868c9caf17ac37586fd0df539561c785029ca71204230444b889612f2728c70b0d671bf43594e4f853e0caa376c6ef0dd91aae35586c30e2138ce2e285f881a303447194e4d884a160a383c7090e0e380a725c4310b05392621280be8c0f033c3034e4783c2082a70cc0b1016a3862722c0bd0b05198637a866092ab15d44aa4e438ca6186e373861a9c83016411b803100cd188e37b86229b1f168c2f58d8f0dc138fe30a85f89c7b16cc30a8e029c77012404e469d80b238ea306c18b02c602ac04786290dea1882303c07f007e0272035c62d0155001e05586290c5a181c30686170d3a001c0354e3b83b6087a001c0670006044a71cc0851c6f107c05f4e358dce18e2339c6390dce18b2307c60f0ce5001e00383a09c6701fc0be8e188c6b1bd431a4e3180ae00cc06480671c3702ac70d86168c8b1b5c3224e2187960e5a32cce210cb138be0c881129c5b1bd432c46438dee190a34dc6f50d3538ae3218e298dee18aa713c6510371197632c86f50ca118ee31d86d70cb9389608980671c4718d4710c6f50c2d37060428dc09c3f183c32f4e1d8e16084e37e86ce841b083400a82129c371bd43144e19808e027270bc06103c2089a70ac2ef0bc11b7603081e10451184e30986dc9c27018c1ae83ae9c23005c015820a9b5301146d44e0f8bee185638386150df31be42f54e0d8712117a705c42d096938260f581ed0b61381e24185de9c0b024c20a4e038b7617e233bc6fd0ced38061c1845e9bf317ac25f8df90df537fe6e2802c9bfb171c2fc4dfb8d1219fe384867e9bf31bf435e4df7838a19e608581808c2319e419686110d1937d638387090ce937ce15f8dc78bd6371c33c45d78b66175a6f8c2b1042e0b32372c6e50b451ac638486b09bdf073426e4ded8c221a0c16746a98e121aa26f5c2fd05fe0ae41254de98dde19e26f3c1f1049537962b4838f0819378e2d286bf88fe17f42ef444b8dda1bbc35f4441888202cc2254de18b8e0c4c16641e583ca078c1804ddf8602377604181e304950fa61b283e89bb70214213836507e1375e6eb8bc29bb317f42f34dd7877a2eda6eac3070601374e05880b30959374618585f29b9f018c1d54dcd8dae18ea6e5c0b7017600b26e4c5eb0d8e371e37786fe9b8b07940f385b09b87018c21383aa9b8310a41f84dbf80c6177c2e783b29b7b10c405f4c2d989630b42348c469b7706742564db98bfe179a6dbc5cf0bc936d605780b903a536ce24485e69b63017406c80729b5f0d1415643e9810a109c1f444d389a617ca6d6c4c90be536ae2118449016212c26d1c08506be368a257c42100c60f2c1ae83ac895712bc05e84aa9b3f10846cf4da980ba036c1ea80729b4f06742658da5884612c26d1c401083e0fa26d0c42107a20eaa6cfc3d1089136762f5832b0df61bf43454d9b8ada366618785f29b2f0c342f94d9589420f942ac8d93892a36462f586b11b1f1c2437c4d8d8ab20f942a746c58dfa1b126c5c4a10ace362612c8d878bd619ac36f87009b0b15b42f94d8389420f9424d4d81893e125a21bc437087e02fa6bfc6e91afb1c243834d7b8b4e35e62fe82ef091a178a6bbc0f702b935d62d985c10bad35ce22a8457005908be0f4822e9ae3127c6b7c44f092935b62af84a507ed35ae14e856104b1) (q (ReplayFast.packedGroup 6 0x7340c14f7d821605fa7bdc3e50a953de61f284949eef03ec0c24f7580fe02040c14f738a6e1d727b8c6d10a993dbe13e8f6d815a0ab27b2c0110046083a6f6cef90a9930ee3708bff8c26163a3b9c5550ac21dca5f8cbf11eca30ec0b28bfe98f337b43864bf197e231e27b5c55f0dfd3da6224841097ef05a40b08bf69ecf1b1c3864c33815a0aa25f8cc3302d22fc27b2c16102c62f727b1c1e904513d860058e23022507c602580a083df07bc0f885b09ebf17bc15c85b103e20c027aecd7108e61acc35e84bc9eb73c6c187809e9eb302c42234f5781c2111a101c23303ae080a7aac5c30bed1c1e38386e89ea7138427c4e579cae35d27a8c29d1b393d3e72884968c8b1914313808e9e9b064407381549e971b0437f4ed5818600bc76884cb0886057c76a4f49807a0402382c3c50e093d1e07180e7179d19ce02b86729cf339e41234f4584a23d0e0ed82469e8301440164f3f8ba616c279ec19f01e2047a79dc54d1e730c4412282fa9e6f1ae438886b70da215d42a58f358b2e17d217ac2f51d993cce06980a09e3b37a43464f07863a3bf615982fa90bb026c0c34823904623d429b8a189047150429988ee8fef1fdc1a9480b891a37623d2c1d10f491fde76584dc8fbf1b043884723891a136236ac5750bed0fe63ef880b0da61b54327807900ee0fe4391882302ea03ec35387f690970c44719483b8706119a411c3f90e46128c411480b80fa01ec78343f987f220ec77e885d0bfa208c03c807d1016113c24e86b70da23c743c7c3090be50fe603e80791046127c24c86b70da21ac43ef878f0b6e0fe44258f318aba1be21fcc3f91e3a0e24794c45f1de716ac27e47f787f201f403b84671e460dc41c1884b0fee158c1fe47df9dfa121c42e477181aa111a3a9c2f10bc50fe63ef8efd10ba0fe42fe883b1de6117c794882310161acc24f84711e250fe61fc87530ee11e9626e84d906a63b2c1a643f98f4a0fe442588578ad617ca1fcc7df0f4a01f403b85f30aa615b43fb885706e60fe23a9c07d00ee01ec3a985610536096c33286cd1e0f153c42b47a58f4a03ec03b807b0ea61e3c783867b0cd60c1c3b8856103f20972783c2c303f23c1a779cef3071e212c29a87de9de71fdc79884a110450fe67798f1507f13cc61b8807700fa1fdc2af83fd0d4a1e3c797c5b70dc11e963d287de9e3703540504d7b8bbe169427f47c5856219f415e47a590461184794880b0d721acc2e287110d7a1f142fc87a51076127c25d47a58b4e3bf442e85fd0bc63bf442e8d7b05e23c6c3d247c58b8a169c77e885d08e220ec2fe8d7b0bc61e9417887c5062617e2796c49f09793cae2ab8ef29e5301e403e844d093a208a2a7c5550a9d3c7603e807b0aa63c72793c55f0c153c961c784649e470e2423342cf85620c4c1674f218dc21b442a84f1f8d9a199278ec8570a9f15d42a74f1b86261f1278cc1cd06993c5e18882fc9e2b1b343514f138d7a12ea788c4ed00593c3e2dd85d69e1b157c1fd4f0b821e1192784c4ed09d600b2777c4a71ddd3c1e18387709e0b16fc2eb8e599cb20cb2781c10b08c13c0614e825a9dff0c1c2f94efd8a821d4a77dc47d1c193be636886e09def0c142f94ef580fa01dc1fd4ef380fa01ec7764ef19cae175a777c07900ee06d40b94eed89c21542775c01304153ba6025809e9dcf01341074ed181be3b42316c19d01be18b2772c16901193b8e2b684129dc302cc2c14edf832a0b2c0894e2b81c20aa21b4c36906ce16c2342c07b051a38aa32cc3c10a1a01b432c821e8c770b2c342863b04390eb621083ac9dbb03841564edb80be069405f4ed9868617ca736ce6d011d3b3619283091d993b5e24f860a9dab0fcc0474ed381c2111219ec33d1cb93b4626581d29d9f0c94766c2b306013b2e0d486389d9306a46de4ec781d2047a762c4310b093b0e21683b29d830d742168dce9d7f10846e74ebd857a19dc345832a844718ec1114ebb86ba373a75cc2c505e53ade01583969c4f18a47134eb583ca082a759c6fd00d53ac60d484ac9d5f0d741d94ead803a082a755ce411d3f00c43184e318b4619d26e4c421076509ee34985ea84ef09ec2f882768e13372427c47058c6201a2381c0d508120282380c6250dfb18cc08046fb8bd60d8e349832c86c30d8c1b085b08def019c7118e2e8deb0af4166867f0ce91bbe37f86e78d8212ea173c6a70dfd0b7e16f85a905cd02ae03080aa8c1b031430646e5831a38c236fc18d1d3d197e0c6865e8daf0134105406780aa019a036c05500d901a602a806880df015403744f98b6a13e20aac07902a9087602c821c82af01e40ab43a380b60e8a1d0c05b0741023603b808c874b016c1d2422380b2088a10fc059043d088602c8220822b015c08a411780ae045a089c0570225023e03b808e858316dc16042bf8b6e0afa161c5b705850af62db82bc8d8f1bbc37246838dde1a0a361c6ef0d8d1a5637e86fa8ccf1bf433346498dfa1922006c6e7001918ce37386328c531bd431446058dea1812349c6950d2519f634a867c8cdf1a54337464f8d2a193a360c6c30d811ae636186b88d4f1b0c353464d8d861932368c6df0da11a9636f86a48d931b7c36445a38e12168a366c7090d991abe36b86ae8cab1b5c32a46098dee182234bc6f70d2d195e37b86568bd71c142f546ff8e06) (ReplayFast.packedGroup 6 0x9946638d011c4a075c1458e7899fb017c0318c6900c233b468a8cfd1c8208dc00186171a8a198417b8f431a0133f6031828505220a2c68882f719f93ab624084dc9aab077c07d814780be01740a34d33876a02ec057844903be03ec02f805d0902052268bc00f1d59023e0b4808e8c1301ec0ed8608811f03140474d0380ba018c7fe8bba99d3169c2304cc9806e1c060628700995b13f45dbc5ab08c92ebe031805d1ffe2eda5b1c4d11f911a762408442868f3f541a38ed88cbf075c10e45298aee0c4c7aa452189022d7a264c67d05850eee2df85d6868704d426b43358792345a137c3bd07862eba131c3c7079235520efd0010782077c1dd8521200213240318263200634c2131c1df077614848008b6309920ed405c806300c2017c2658ce91a6631ac6778cad019206341e3823b1aaa319c2f982631a2e0a1432f8003058a351c19a832484c7018c00e834304de3324019806300c233bc11d80af00ce185c30c8e2d0cae0aac0eb824d04c60814681852905161a72137c26f0dad33a61e4900098cf02ec0578fec96c713240318ff31a691326031860116c633a475c84c918cd3ae60318fd51a2933a630083bf19d213247ea8d1c99d333a46b34b638782018c03090051d7233c42648b62a00b34d42648d309d73401c2fe860100c60f248028eb90cbd40260ca8002a00f018c02f8c6d099231a2802cd5d099a32b2801c13509b940062908ffb9ff63ff605c80bb09693fee031805d17920ef45dd4ff3826a13627f6c4070889311605782a8908b148c404452189020eee0ef852107760ed405d80af00ba3ff4290813d03bd0eee22e83ba8a430ed405d80b90a4212cc7f64521817602e402e852109662f221ddc3b5017602bc031813d077520062cd82be8a431484164880110892da63758b678cee3e0a5b2c2cb1a89200623a880096c7018c0308cec96c30f246ac41df80c6077c622805d00c6077c623805f16be1314265814896bf0ed47e441df87822d7a0eec1df03ba168a5afc05d16d2017c5af8b630a423fcc5b0814316ce11a45b284cb10013fce02e805f03560524240805d1fd22da2290c3b5017602bc02e84b70a423fcc2248b649fe712dc1648ff31ff53ffe1dc8bb09ff714841da80bb015e01747fd8ffd88922e927fdc13d0a42017405d80af076a11245e14ff989d213fa7fbc729036a1f2a306c0790c19354e14880028a4314841da80bb015e018c1e083c9078e354c2248d589aa702ec057806308ba11246a945218782148263dc677058514861da80bb015e018c63d451d8a42169428e4c7b889231121ddc4491a620eec696470182d21c025f9cbf318f605946004bf382d205845f94ff58b7617d27f9c47708e220427f8c56d013610527f7c6eb0cee0af2380c701011d3fae24f8e3e9fcf17441768f929d7b0ac475e4d51853e0cca6a4ce31057931be1ab83748e6b0c4417442c99fd23fac178848718de018467b805f18e6359c1648b711fd602e41778d490e6a0b2c1928d509a9308dc674cedd1a4131be24382c916e2017c6748c6f1fda017c0318c6d00c231545b880bb015e143411d87510b9e147c22385ab1c0133a67f582f100c2018c164846919e2356c2438b711fd602e41778ce90e6a0b2c1928d4899d301840318cf1046e319e76e8d1896e3018c02f805d17922dc42348bba85933fac05c8ce905920bc417783251fce1e7a164cfeb05e2017c7f580b90f6e0b2417783250f3e0c4c63342c98f6e3fac67482ef0e8a1e7c3c2823704660b2c1648ebc99d302e403082f105de1edc192879f062633a27f5c4871fd23faa7f6c05f00c602ec05784491ace31bc6ad83bf08d21f427f5c05f00c6018469f8d3b1a6a318c67184691fd6173c2e888090f3e085c3a24feb9a7e018c69a805f18c611a42f185ff0f6e3b743a2829f1a193fa605d80b909653f9e02f805d16e20b2c5d54cfb9fce33c42848cfa9fcf14342858d609fcb02ec03180610b9e3f8e2c185209fc315dc2fa4fdf862637f47eec32b1fb71a4c389485d861e21727ecc677057d3f5e11c8b7c9fab02bc1564fd3846e08cc65c4fd18ad614127e7c06300c23f36274851e9f97003c00e820e9f9302ec05784489f8f092c1598fc5860e0bf2459c8b308e622fa7e1c017003e00940158d7308c53f0605985849f7f38241134fbd8f1e02727ddc36d0b6103d607a811e9f73033c0394fb7872a01342814fb58dc21b442a54fb38da21ada783c3051e0d3ec602f805d03a205226e8c6011ba137261ee8dc907c13ebe2338455072d3eb62e885de9f57120c7004fa983363a1a367c5551f5216742cc86cf0a953ea62aa8f371f413e9e2f881830302011c0504fa589d213f2365c6a70d953e8e2b3808b07ff1b8435283fe899f17b420a84cf08bd3e8624f849485cf12941738d6c871b0c3c2b6809b04f90dee1bd838d00593e7e189832c9f3b2e1c66c83bb19b53e6e42f852f0eb93e662a0852b0ea93e5e2b58e6389d2398a7cac5cf1f2717fc24385e29f230e241ee4f8f8d5211b27c6c0b7015a11227a5c023044d12f67a584bc8923124434a4f8b8872137261cc5610d2930c661c8c3102c62f6a379c2bf0cfa1bcc2eb4f8980fe020c13e82770ad63d927c3c47d08bd3e16364867a9f070ac415f4f7f861a01fc0408f7e9f0330dc0b18bd28e9f1504299874e9eff))) (q (ReplayFast.packedGroup 6 0x2a8c75c8b14a00314cc29a8ad89e170e447854fff8b6616d450c4ffd80061f8a3d8c0030f613fee2d985b70f2535162df8d449fe71acc7894edf8aee3b7a7f6c0fb057d3fa621d80be9fc30c442fc4fd58bfa17ca776c5571dd93f262e383130bed3ee60ac81829f470db41f84c898d721c442fa45959912164c2ca85511ebb3ecc24d4c898df23c843588c889eb70e147d24f5385c6067e0cf80f102b93d1618989ce9e87037c22446118c223e0a79bc53316513c763678a0c9df313a47724ef58b863f82772c5cf0a313b7e1cf8d609db337a41614ed593a20c4c4e24c7b98f61baa768cf831e3a0cca75cc1b51eb93ace00b820e9d572dd40a7427b84f60cba383c7070bad3a960f185029d3f014420a4387870e10525b4cb691ae939fe2a785751cef1b4438785f69cdf08242814e619bd20afa720c5771ea938960fa82c29c47000c3c14de78a9e155477c471b80061c6a6bfc5b51afd375e0cb81d29aff155c6bf4db38b420afa6bfc4e11e4135562dd8ef09a8f15745a04d4588e63bc2699c55d0aaa285a68bc1b509791a162548fa28cb308ec32c419383261a1219ac0cd0669300606481b88c770a4431d469d8b5a3002304c07f0d39016602c860884c70f0413146cf8aea1b3a68ac5551e6d1c8e0e48722840700cc1014d11806e3b92681c44f0939340624f849899fb0a341234cef893e12fa269c1a309a5331e0d1815c811f00dc0474cab8aae3d4a654c2f11f25329e1898dfc994703547ad4c9d833a3b4236fc0570dbd325e2fe8db2992700fc7dc4c8f834635da644c59d093531ae07d84648e871d0c3984c6980fa203c6b888288e87154c3a18ef50d4a16dc2a986e098cf07fc12e4c4d8b6e3be23a1c5b70aa601f403d87430ad21fec77c854e983f361c12d47438e8616dc2a9884d1df201f403d854e8e87313460f856d0a6e1d0a626c55300f601dc0ff825d0cde16dc2f54c1f8a6e1cba3c8c2b305c11d7e2f6845f0b4e178a398c7310f220a6c60f875e988b17142fa4c2188be169c2ef47918f221cc460f875f0aa601f403b807b04b61994366854e983f15ac29b878a98030bf418183071bcd2fce0f0822a977f16b428f4baf8b5e0b921d1ce2300d10d5e1ab83a296eb3b1c0a84b65849e39aa5b1c5550abe157457b48698a6a21a25b0c5350a5a14fc59f4b5f8ba613a428c4b5d8a561504491487f9bae0f045b0487d90d22b542a0892090d3150c29f89528e03149429a853315ad1bf656a852b15a11a7602e80cf1b79196e0eb8291043918be2d883610c4313c40164605864a0c14180452183d2092a269c42909610e761ce84d310fa07f443f44d383f207ec446439d90d221dc0ff886a86a3069419243458562363a054c44707b5000e310800307820174054805f09022d7c5b7433582d21bf210cc0bb0b05077e2fa8d7f0bad040632d821e8153000c0ef83350c420d14290839b090202a405d80b900ba12b45e240a9876a050c0808481015202ec05c805d06a212b45ae40a9801e0ed400f839707e6038c030805d006e02a43808b748153003c1da801f072e0fcc05d80af00ba014c054844916f104060a180e300c20174029839d00ee00dc2698bbf171e2de420c835b031a05a4062810116c618bc31a860504321b7a269c3b5071e1a72054c03700ee038c0c680c50152023a1cec3b5017602e402e839d06a239fc5ae439d80ba2f142408fe88737007c05d83f0815318943118e35073a0454054839b09a51486310852116c90e7631b839d0c552d961a28bae96c7038c759439d873a045234ec0bb015e1a72310c3451ff5186e189879e89870ccc26186c10d210cd602e8345066a2e92269c03700ee038c0c6808f018a18943108e35001a18a410c811286a302ec0578ea4868b0f0400143359aaa0ed405d80af1cee01740ef80fb0637017c0a64003866a018c18d8003076a2d8c698433583be017c18d805d01f6053218dc0031a06018c1a28b65066a2d9400181df1a06186c03183b5017602bc007831b16c20d442218f5b09a5186e1da806316c22fcc1e480bb017202bc031806119de186c720833b0c32188c76a8d5c97e70f246104b658286000a37ec255011918c614e83328c37032c031806100be31ac6778d47046e0a148044351876a018c5b08c6704c50d161a28fd4868f06546a9431b96c2102413140039a06077c0318b651946307c64e8003188a09d41a3400380c6017c62680e300c2324c0188c010186000c18d8625011a093468b8c8f0c62389218dc00300c6017c62680e300621bf2001c0631802030c02f8c4d01c601846498031015e2fcc6348ca7032a0a441658edf000618f41198351191e0c6c19382a5049a098430d8c9698d302bc031833905ee325c737861b80c2018c64981db0516030c12386630c3608ec0334c1f83be018c02f8b65189a038c0308c931a06390414286170cc218d476f8ca7183e31a46008bf305ee3d1464b4c6983be340c5b28063183e057c057800f013e0f1c65584091951307e031805f189a038c0308eab19252d966998c1f16ca340c0ef806300c2017c6768c691a2a32247204b65983e34cc68181df00c6018402f8d3119da31a40718fd5064e0ce45b28e609913038c74f4c1f9a66340c0ef80c9015e018c030805f001e057c0b4816119da31a460f8c89031a02741268cfd1c76) (q (ReplayFast.packedGroup 6 0x127c75c424b8252022444085b707c62c8c587824b1e6e128c460424b880a04a459e85a708aa0fc4059841f195226d454e82ab053a347a044c089071e0d7c1f740899bb60f8c23183e707da0fbc20b841f085600ac46285b701122cc40c98ef91cc1022612585b70112064e2af85611331022637c8d7d0d6235c40448ef91dea2c62044c6ff0d4e1be435889c110c22bfc7d08d0107f634142cc84530112022c0c98e3e87cf118c1f385690b6e26f44d78fa50ac239867308b2c937b0f9c2b48ddb1f7a119422f80fb137a158480749bd93823e94241857f137a263c76f89a4a01f16dc37c86b10c1637a41f18db31f413ef62b48ef287cf15a41f3906488c716dc1f18b23136a15842318f5f95e612845878f37889e364a231c9b50ac22c8c2b484631182128c7d28b391cc31a543858ef488c715a41f3c3091ebd04a61f3812906be0fbc1c185330a7e2b4a094c46307ce04a24dcc1ff199522062b0855d137104a6730812911022002094c1291cc20c146ed85b707c611342d7845507e2107c79b8eb920be1bb42ae90729d731bfc35c8fa09cc3127c79b412982523cdc24f835f07de0e0c84b8fbc825304a45b183ef118a0dac40041298252119422f80fb08de3cdc24f8e61110314cc2b089b88253376c1f1845507e202cc20f88810aa604a481d902f212d04a624f9065201e04a2440c4151d72025c023846708de220275cc5d51d713ef629989b9162a158475ec5bf203d3a9614e81ff1d790f9e23183e71d4a15a41c783051ebf3d7c27e839b871e11942b4839b0b5a13b41b6908307e203ac05e841f210a05727afc569071e3bca1f3c46307ce3a961f788c506d60db41af8c7b88ca117c07d846f09fa154c73043e78ad20e3c84e838f0ad2107c20a83e701660e6c0428ea508ca117c07d804708de31ec7de809d020e05ec7af802c9d4b0e3c2b4841f082a02cc2ea85ab2136140a231c4630b7b14cc59a4463936a158459185b70b7a3a941f78af300560dac1af84a10496182c7838de914b20ac42e082bf1de203ec23784629d4b15a475283f10056005c1b6820b1ca93a962b485bb071e02cc20f8ea5082a42842d5846520f2428e023809ca1430e3c84fc56909f916f64da8561164616f41f78af306d60d7c25088008b7b16f41c78569083e42761f8836d09f916f61c78569136a158459185d5082a16f41f8836b06da200428184a32136381446045bd871e15a42ea89b50ac202cc752909b1caa16ac27488011672128c2de90791181426e0248eb98c063ef2575c6b90ac61bfa462c4a5093e2baa440d065207641944628565130626bc4408eb91349231683288c516514196253849f1175212e0858466825316ec2d785a7093e2a5458390650bae294c37481291afa212a84cce33160d425e2398477157d2b9e252849f15cd42561778790a12707fc0fe88d8a1234244250849f15e9424659284a515d910160858464826329541898a9682530c2417d852105d21e44094810b0262061c2028466a11f2cac24f8b36a11b07fc0fe88dea117113c58d48c3a1162c9425188c2a117127c25388bca11327c42508a06a10f148417d5085810a3c2c016835f082a05ec232508384960c02445ca09093e283a444c8891116128c5034889893e129c4444e618b663982840ca57093e293a83fc5b31de129ee53c8a7b09422a3a53cc49f094a29e283ec5a118d541ee24f8872913f227424f889e9fb3175c23286eb01f63f6283cc30908be119423780fb02f6175c18086eb055e3f6283bc15320eb0c4417f48018b66182c6f4845f08ca11bc07d8801203d41ce2dd85d708de11cc23b83d9157531ae6f486c3058231ac27c507181f605d2837c0fb1f05398680f860b0b36398263dc5a50b7239542eb81f518f541b60fc89469f0b3e146554c6b86e231aa835c9f30116258a834d069115e129446150698952129c57a5067890a1182832c3131aea1ba4830cd7d1bf922b683084a5094e22b2831c4a910e9418657784a9117d221e44389f10952222a443c4a5094e221a82fc6b50e1a340482ece031e2f054c78b505b8b6e1f1282cc3131b39415e15985d10b613a96752824aa0ab16a428f505385d61e42828c5b70d29407624f901ca09f0acc181504d86263af2818c2952061412e0fe8ebc91a307fc0fe88d0a093071c0c34ea589da3a92823c2270a3d41162ad86fea08706d4308504182ca0ff281fc15305fd32de10b8cb69d9f057476782fea07b0acc783831d0ba20bb429082e09e23141427f83931e213e167c282c2a07716ec80f50399fba3f226efc5ad1bbd40de15985d305c940d61888e3ea06707fc7f7cfef1ae940c60d583328d970ff436584f8a05f16ec80f846f07b140b60e884d8a0570ac415e4fbb86d63eea264c4c90bd5265e2ab89968f8b1f142f55029860a0acc18e82fc95ef2bdc2b2856313312bde4dc856715ed265e2ad8559132d409e024809ea04b06d437d461186261842811c5590aae2be2810c1f50579407e2db8ef086c70d8c3894ecf82ba3b3a80ec2b1089e363a7f7c2b11fdd3ed627085571f69406e1b580f71b960fc280cc401083e117c80bc45507e1405620f8448a02702cc1f85011836a32c2807cb2308e62c1a806cc7b0bad402e083802ca007171471f48c5a0062312804c7df0975401e1f8841f0829401605e8324a007) (ReplayFast.packedGroup 6 0xf945454ab782160c240c290831bee00540504ab3a00e104a53dc0d5089126764da8a9d053a0caa4a5c6f90d62360a044c4ab01111fae1f28fa0882f0f9436743ff890e0bc42f342539fe635c2044c089071e064c0448389071e094c2db841707fe11044a587eb094a1be46be899d147317142ba85f4933b0e2455b854312691fae1ca838907020e3c57687eb0fde2abc2ba8adb08e235a46b3857f08b213a42e78d8f0495252e2db849f06121b8437c86d11afa1ac44a543ff81120e241c782530b6e23141ff8ac7160e184e37f84710dcd0ffe1b885b7061217ac37c86ff0cfa1ac4360861307fe37e404381ab0306061c0a980fb1b66125a309c389071e2acc25d847115c5105e0448389071e094c20b8613100212942db8821a0e61be2400c53f155d1dce271857d1e763d52309c49f0b6e0c247d083e51aaa11cc23b8aac882f16ec2db88c50c161bb484b85d68113200404483fd0aa632b40878773059228e21fec555082d0226410880104a616dc04483fd0aea26742e285f50e161c3c34a86130b1e12944c9829b125526762db83fd0aea2b6c4ce84a50dc2184c2c7829b12690ff659888c50df21bfc6be86c11dea12ec596846f0b9e3e942f685de811302241848569082601fc04b8a7b05920ff253dc07f105a28e21fec3fd195a39540bd8eb490432084129494b8aea17d42fd8597104f1664188854d1b02091481f4821893e16dc37c86b10bd619f44a58d8102a61bfc36083091bf212ec0d5846f0302117c07d85af057e0bf42cd90349003094c04488011042209c0c9c5550325209e2a984130aaa209a410c5e90aa629ea400c2531042200471e4f3788e640247fa4e3d8b7616dc71e85751fea1c2c38686950dda12942eb847315b538f629f8ac718f7042c24284669003127c2db83090bd61be471e867d0d620c444004b3982164122400c49f1002252c2d786a51b01208604482530ad2104c04b8b3900fe14ac27e84e910420ff2413c09700fe209c1fe90a0967315a424f8a7b861216ec82f86eb0dd219dc3598d7d0bf20c444a58d8102a60bf42d785ad18f5252e22685a11ebd1a960a982fc84a7252c2aa8253135215d453d8389158614fc5928f37151e40f452682b10d4a2ce436d46a58d4a163a805c5a708b2177a53dca7b10962c9279bc9a9053a3cdc7f68a4c9e6f26a414e8b011bcf17141f383111bbf3f742fb4b398cee0af40fc893e95bb0c748294a7b8a8224fa51cc3fd09f91a9614d893e87fb16ac27684eb20161192129c3fd071e252c12985550b6e0c242ba8a390aea0e3c2509091132a2b7435285c514f617d481e870b1e6e19dc158892d131b07e415e43fd9296094c04483fd0aaa16dc1848575131a28e637086f90da235f43588a39188a2b7251cc57507ca363468f854b048a0c442ce82ff02a6360a4c6c5750b6e12848488add0b8a113c2fa870b0e1a19dc3528a7b207a28e415886c709be408428046a595ba17142fa87130d26265414e832b1fbe0c441f38a3887fb15a420983090d4a05ec1fe46a589fa377c28243fd8ad232b2129c55516720dc41c78389061215542db907907ca128475c8de70dc217ac15786a50cfa14fc15e83fd04a6263283cc53f15613ae61f284a11bce1b8437c82450da235f475c82fa96732ce42dd856920be41d637490739afa3bf62ba8ff4967316dc83a84a10a8224b24a5c089164641cc59e8b3907122b342a1894a9b1f0aec2d84b39936a15842db8309161e17142278efd153a40f42ff8a59201e0ac457984a10df238fc6c78d7d0d620c4426f8ef50bea125c59c857102a6173c28d852105fd3bf658785c5136a15841848efd15e6128437c8d7d194e38fc1cd8a589dfb0a742b0856908263e940438b390aee163c36d86d90cce35f412d8e411f9209141888efd14b141ce83983890a7e2b32839c9b50ac216dc8398af3094241d62f58d55100219f423785ab08ce1404712c0fb1c4941ce2958b3920cb13a4850505f8bae11bc794503b844a134e28f851b085e373a044c309010a022421484d3096240be0d48dea9eb715a47ad500f8ad21e3a7f6cfc906263f721cdc31107cd022618480890aea0e6c1f6841f085635a27dec5750b8e17d27d0c49f0df21ac437086d11a023e840a9859d0b32154471f824520e93dde2278d1509293d7e7f684649e6f29342508a389dbf3714105439ba14216ac1cd4eb98622347a1f3c5d105660c241f3468d861219a4346832b06660c440d582fb030e0914043825a9cc30e3c7d2484b890e212a68fc5750a96165c2fb432f853a0c24334868d1ad6097c122808705f6061c18881ab065d09762db860b0dc237a433582c104ba021c7bb4d05891e36da4dec1f9205526e62e0901e93331a54460c68b0665105e2b089c087cf0bec2909094849700b415c862e82530e3c2b484ed09f902261f181290112092c1f683ef083e00ac00b821111020f9c4628417135e26e45944417910216dc75c844f162a26e44d243e78b6e3d7c591424b84960e0c1b88129011222041f183e7082e2ca4231c535158d105e24f85b71d72182c2ce844f0d862c544d281ff09f10f9e59a85351599092e094808904960f9c22f8417090e2cc220bc46f110216dc24f86ee87cf22041f185a708aa0fc405983e7166226bc59481ff19520aac54a829d041a33021f3c44d0b6e)))) (q (q (ReplayFast.packedGroup 6 0x124e2da81ff0c161b0c6f482c3057a03ec2cf86c508c909764cf849f037a26342da83090926182c37c86b10db2091412e81531b1e36040ff844d0b3a41f212ec5b50d2a1c2c18482fd0622400c2fc89a70b360972512c37108cd124e24f898d0b6a287c4b38a0509c2411435c84931ae1281e0de85b5143e28142278d9513f242544fdc53513d925e62da870b0e1a25e437149d78b7e170452044f986e21b0c27c499f837a267629b8944931b15942ab89c0930726e44ff496f8b66156c72b89cb1d7a29124b5c53b11d90f9e71882c0837b0f9c0de808912d6283c81e8a57056226cc59a8b0b0b9a15d42fa870b0cee26344a3496b837a02241f38a9912d6295c1f381bd01122cd42ba89b3053a379c585496b87ce06f40448a9913660a7459a8827862615d481c43e78fd606f441389b514222a740ff8b0f0b8a42ac52c83e7062217e4389869313391e4615990870f2124de1588d48904f06f44138537126d209e0de8827207a13844c185b50b8a113c4b785750bea1c344b58537120125be0de896e930713842ab8a0713522c0452681ff13061c347de496f8a6e23b246cc5c5089e3d3c2fc4827837a209c1f3831112de267c29b88d8933f0a742ba89cf0bf525be29b8910904f13842da882713ae25844d4899f12de15d42278fc912d61c324ebc29d0aea273c7e48c451485273e2ab90b2904f2a3c54289d7144a17142278826934b0c4c5264993925a128449f4983856216d44b58979889a31aa0dec7eb037925ae15885cd0d8d209e1588f671f791fae65485a721490e6e79a854c837b02240de839b15ce2bdc413897913061fac2db8417142d1fae18486950fd61c2c58a8ca712d638ca4c1caf715be27cc2e285b71c7e0c4418983e7147525e658185c5141216dc71f831106260f9c5274827954629f420b8a908927127c37c86b10d2a1c2c2e28e331cd2124c1888153055e0bf21cdc089037a2bdc413839b12f11b6624f82fb06020c440a98e3f0b3236021cdc49f0b6a0c241cd86d9134a171471f8311062642e21cdc49f0b6a0c2414e86d90d2a1be435e870b0d62329c77a839b097611bc4c981ff1b1609144e78a4913062c624e7ce6920ee38ca4c9ca1b139e260e1778db687372b8c51e839b1c6525e604481bd104e2bdc58384a5118a2b6c4c985750b8a0a7485a482795ee0c2453c85b5217a16d436c8a8b0b8a113c34a8a771c7e1c2c0a983111dea17d417e82ff154e15c42d485ad0a42146a0dec089110206f236cc49f0b6a1a5437c870b0d621b3427085750bf6209c2fa46798d2a118e3458630837b118c04481bd02a619e436c8979217626824bcc6d9093e02244bc8b1513fe15d42db909b0d2a0f9c3858c8892f3127c2e28e690d721c4437f85f50b6e15d450b46d981120c244d58b2914120a742ba909b05661b642c7467993b216dc33c496b86220f9c52f4463837a054c23189788d8b0dc427c44638b6a118c362849f217626942ba861512d51b1684a85351315118e2da8463093e42fa231c29d08c642dc2e285c713f61b144c14463a12a118a583c5b50d2a1c2c653898393062c1c520857507ce322618885fa9307171471985f5062215d41f38a5292f342c44bc897b1912260a858c5b52182127c54a90b113aa1b16425870b03fe0dc43628caaa18342f485fc6f90d62360422690a4991317147348575191142f630a90b092d7329c2fd839b12d542ee2e28e690d721c446538e330bea0c442ba90b987ce25ca85bc575216b17d4859cbff0e1d42c65418a39152942be2ba90ad8b8a3a1284dc5b7215a3e8484d9080a15b17142e38a448cf32a8c5438a910b8a15d424f8e84837b42a40de425d83fe09720ded0a706123cec0de8678a157329c6facdf5205542a62e882ef090e1792853c5af214b042c24384609cef39dc850c4e10a9942762ba854ca1370a747ef48818aaa220260fc29d183d425e785837d16593dc637084e11ee142561c18c7aa11310ac7dd83f09fd310cc7f44af7932e2bda842c54111f1420e14e829b121d41e621483eca0e7107c1f64c3b853a30ea82fc6b1092d414e2478db985e236e2824c29f11ad40fe2ba8fc8a06b0bbc2f2502f85aa0bea810c1350bc53cee19282fc92fb3cec4be829f11b13cee14e829b12211b6636d86d9042635f42fa85fb0b2e3cea7f9c5c71f4315d4742c6951d09198e21483ea83b30ac4563400d83b2003433182469eef13a428043f787ca0fda79fc4e91e7d3bc62f5867d057a166c77849959eee15642ad89949eef2bcc2b389b4872715a400b809707262aca12cc29b04b13da614c832a9ebf02d48174f1d80fe021405680b71ed13ad604080191be537de59682fa93e3180c80749ef893e3d7a044cf1d071e0e241848eb50882064c04484ab13e22d4c4f7810b090e37dc34a86bd097e06ac0c381f1019e07140a882ef1e793ad60448f1d07120e3c75a4df7821637dc0f881849ebf3fcc734457389c615cc2a64f1d90963c724fec45f0bda3bca4f8ca0713fa27c4508908907ca3dda78ece3d18f6022475aceb51eaa287c50689f907ca3c727aac53f0a82239275aca130a7e279271ec569021632b24f7c4a5093e27ba6f9c2fd05fe020c5964db38102020c17f4d8f936239a44d34b2d85720aec01641c5838a061c0678148958f16dc6f94a778df21ac4734849b14ee) (q (ReplayFast.packedGroup 6 0x10d6445846f011204c44fd86d90a6a28da203c0890bfa0c247ea809308de10d42d782b905763c2c22f837d080e372c26a86ab096910d604483091faa17f439a409381120c2404986010be615bc044809309020cbe04483090c0217cc0e684dd09b2102c35584750305024e299809282630e0c21c8e0108ce115409885ed082a10340be8dc109ad04c626e84d502fa3704207409382620acc51e88810b6a0c2404986ed02620acc0498a3d1102267c2da8309086a258c085846706e232ac36486c30dc22084250899b065e2a02049c131056628f4440899f0612024c4e08a1f15562c740ff85c50d1a07fc16182bd01f6167c23384f9065d1a3633d86750cd635f46b58f390bf1024e1848a3d133e02240859095039211842338181030e11341c8840902b2024c26b8e0b00e6052443f8111158215d434644758bda11d440d4435941a3ae44fc4131933e220451e8435111616d453b85af055e118422f89a101f60dc40988f85158e12843794a778112267c51e843503920c240858ab708ce061c79e81c503e110d604482f314ee1aac25a84351a7129de1798d3e94b7115452cc37d08bd28f6853899f147a292604485fd1f5928f604485fd06123f544cf856f0e6b1cd440d8159096a10d426e817708c2402c2334a0795fa275e1f28b2e936b170c58d49a1940a283473989f8933f1204044488b94ca2aac189888a932f02c41924983937e07fc50e46ed96622c743768afe92c716d437981ff134e1bb44d8488b9382287c5328ea515551cd604483091e763d7c0e087349087072426e481b903605dc26c46f38de6266a419c4e10a95208654b832f1361206e233840709a91dbe25089b88ed7174c28d4735830617cc20584da82632a5c4d88a5502623a92379c1fb12651bb62508a3c8d570c240ac8f5e8d53417c37c468d8b8a1aac2fa45498b8a171c52545398b9e11b223ac4b5086a1372236c5fd0912177a1cdc5c5089e3d3c2fa42c78bfa12247c5425d88723a3a0dec43d086a02fa044c089037a09741cd8b370a720b1c3468b0b08ea1522163c25d0736022429c883710660b1c2d781bd166e0acc52b85c1055e283c37980fb08ca11b4346caef09422c7a236c5af212d0b1e044825d037a0e6c59b85bb163e0c2458585d70b761bac3748d7d058e3c5c2fc42c79afa2cd44d9855b04261dcc59986a90d6616ec2d9844f1a0611b42fc8ff50a8a0c4437182fb058e148439a8a568a7314e4237825d01120e6c59a89b30ab61a342d782af1492283a346c25d01120e6c59a89b30ab606f459b85b306122c7c51e8b0a8a934254565453984ba02241cd8b351366156c0de8b37141e3af4585439b84ba06f4044839b1682152429c849f165115262398b148a73022412e839b162a02240de825d07362d042df8a171102407a1cdc39b093e1a3415982af0b5e14e412e808916062b9c445881f1036275c2398f0b12c62cb21cdc0890d1a220415982af0b5e14e412e85bd0b661bb43b585bb0bae113c37586e90d66084c3718d7d1ae215242a2839a8d1b1a3412e80891042127c3b78a4f1e0e148429c8add0ba614ac593476f8a72208412e80890b82127c581847320ea175a3b5c98314891bb64d5855b149e26e4504468d8a720974044868d0b5e210c2ad89970ed61dbc785810b14862cb2346c53904ba022441085e9093e2a444d58b030b7611cc2eb86ed02161a3414c8940904314e412e8089061220842ad89a1135616ec239899e904314e42d9882092e71c2c77e484385660abc2d7884311162b9c840849f1e16170440f881b16062cb4239896386fa3f62421c84312ca25bc522484392c6210c4ff496f856229dc4dc496b81f611824b2c5b31a89210e239896e907f021c0c34539811209740de89bb143216dc2ad8539056629848478ff28a7309740de8089137628642db855b06122cac8478a3d162d124e79c832a84bb06f412e85af05720aec159849312ca284459e89b514b207fc421883f1fde11bc29c846108be281c56649658a6606f4249825d1426155c4db82b314b61b662e3896a892709742d784930b7b11bc78144938b7a097415986d90926259424f8a53206626ba4b2c25d0b7a1b6424982b3055e022444085b50bd619f415e81ff12e5124e36c85bd04ba16bc0de898d13822cc424f84928db316f42da81bd143e25942b286d9141529de2378a4994ee1182503c10f06f200b22dec5330b7924de2a58fb3093116f60de85bd09c2155c12e82b30b6a24dc4ba89a70b9a40744d84937837a16f4270855704ba0aec15c82af0b5e16d40ff8c6b0c16127c418882d21223c2c016837d080916f60de8a071419097612e89370b7925e62508af2926f14cc49b496b83fe138415889791f7924de4b5825d037a26dc0ff8b251622113c5248a5b0b9a24da524c25d037a2924783852115ba174c2928b3a926f13842da89369493097452485bd837a2cf404485bc929712844a54a7781f62b1a524c533149118862778620949309740de89b7153e2c442e28575053a273c2fa4a3d889e1bfc80186b90d4b0c4435284968e6b174c3548d7d089e11b42fc81110e6925ae51e825d12d5290e1be8464947b09740de8a128d571aac236499f889e267a4b9c9b912e5267e2eb86eb0dd21acc6be905d092d1c1e2dd87068db3127c6aa46c59f1e1ba212ec53304b9) (ReplayFast.packedGroup 6 0x50c6aa800300c2017c02e81df0466315464a8b9104463102119c06300be14445dd8caf18da311c111c0c90dbe00c41d141dd803e006c05480e308de0eec3748d7d000616fc2d980bb017212cc031805f056238cc0ef8571032a0774165851118d90776031806100be33c462a850f08d6168a0cac06300c2121439f87dd0a4613a40aac53b0fb1044e23783bb0dd235f405d80b90966044c23783bb0dd235f4030805f1c66077c18882df0aea1ea2089c061046638ca071c783003502a600d82c908ed006e00d80bb017212cc031806100be05542d985bb01523c3c3748d7d05ce38cc6ae8cf718e630b46a4829108d6143407181950226077411142e782aa02a400d80bb017212cc001806300c2017c6ae8cf718e6312c0ef87070a1a10741d280e3032a1a7c6e68114815305542d982190006006c031805f00ba11cc3e887ff0292127c0d583dd07060e243f380a91009055610c801b00be01741648ffb1ffa05240d5882d093e119c1c183890ffa2144054c5631bf1014e2af82e6803702ec05c84b3003e086416480530f0a20443ff849f01521e7c00d815484673444671415581f6380c5b3870a80371ffc24f80a90f3e03ec05c806300c2006c18883a1060a042c0ae87451f060bf433a85ad1afa3fd42b88531108902a6030805f0152055418882b305d1055670187110d82042c175871d0f6e06d425f40a980c6018469a8ce31072147c286880880a70b247fd80bb017212cc02980a9105a02ec05c84b302aa113c10c85c5059203ec08582330f560ac47c186751afa1ac42d185f51ae21514431415580c6017c0aa8c6284670b2405d80b90966086409a82eb1fee186c65841559a7e11a469a40a980a62dc42e2821901f602e4031806100be006c2398d5d19ee31cc23586c50152057c0ae8c8d1c5e18f470f8707201a08cc32d40a98b8a0864239806119ee017c63980631aba11ac36280b90036042c0ae8c8d0322039c71786370c860552029c5c50592086403087930f0e11cc2278cf70d8a1de4029810b0e31014e10c80b90036057c0ae90291b6a40443be401f8592007c029821918d611cc3db80530b7a36d410c801f18d611cc237805f00ba1e1438e8149036a02a407d86111012174c3cf461b902202ec05c806300be12cc6278469195d16f600f85a70b7911de2428ffc87d7129434a43a18c361eda1adcd290a22349210dc30905f9014e23b801f994a02ec05c84b30b4e02bc031806100be0174029801f0036003c37383b5090a380467b8c731792357478183eb013e05746b28c2b191a01f41ad8419005e030c0c880690c2e1a6c31a86290742086c71746e7843216e400185d70faa1bc424f86e68f07121400187d088ef1e0c652821908e6169c23784770fa238043f387ff093e02a440485d30f3e0ac467480fb0abe2b1a6a4c06100be33dc1658c729777018c02e8bbb0a222f2a3c6c10b20cd02a600187d10b4e02ec057806300ba11bc70080a900061f441c4852710091e0e65282190f0a11cc05d80b909661e0c030806319e2017c63687071a6a0b2c17587788f0708643c280bb017212cc652847300c201743c68cf717220f0424287828f1b16e4286878d0ba61de4362846b1a9135562b881de9a93017c6398d45890a388a362c70705961b141dd4d1180be32ae1658c62994b0b24635c0030fc6169c24280bb015e018c02e8e01088e0f7a41cc06100be16b42d282e48e932e1c2888ba284331d2410c88388d9313a403180610d912ee62b58bb70a0520e641c806100c6147241cc52f10710cd601b83349767026c77148338aae20ca593c55721410ffe2ff83fe961f15a472a460983521822391c5fd0e452c2e0628d1094fb15ac53e4b078b6e3ffa579c5d11af10d162db83448f4b18043d247df89761f7c2fc4ae38b6a1a5256dc4a10c152b3606f8e48956f12048164aa78aaa157c57f4aa380fe021420943b984c60ee45d94a9f8612020404180b51d9a3ad254ec0cf01412a66275838109f925ae2dd896a95170c340e68186950b174c28f412b965a35cc095802c94fb13b410384fe94f300b40ad8df294ef01cc0a44a49871e1052129c49f04a528f61c0845508c928a604080830601289e2f78186934302144d049fb83520bf24e7c05109f926d60138eea93430d7c016436b86d60faa4cfc48108cd25ae2e289b4859f171c16743b987722ee2095c81b020e0c2407cc15b01f204ac0c045b18b4e134a15bc5d3056e16c2410c56704bd1bb63768b7f1fa632d215bc2b5056d1c0e02587028ddb208437642b7856e00b24b1c0030e7d077e2dd81de911728a42be8a26904308f41188b86903735cc016810708c11cd604d84108de7349c685832919491bb66688fd317351b66341870c81db03b407785b08a9316ec2a446c98b9e147a361c32f19a208ec5cd46ab9bea3f22346c2171bc113e614f8fde88eb128480144078122060a197c23904862e1a098c48108bd024e049846f065e024c237840708ea02240988a49200111d6299809308de101c044813108ea292429a899088eb13e4044809308de04c4203829d08ea14d42ba8ac1139e311227cc093080e0224237813108ea14d453a4475812611bc5244435885a0f7a203c5331102024c23785b5080e222c2708435130a259c4ba83130562171c36a870b0cee1b8c15f844d12d5))) (q (q (ReplayFast.packedGroup 6 0x20482740198b0e02d430286f50e7a1cdc3ab871700320c94189807f0106020418182ff17e216a42f781430bbd006607d87370e7a006405a80b7015a19c439982b1057e19d46be867f1f9237842b8850b0a3a1d523abc02500222a7a37ac019016a02dc05686710b0e0044011832518da0a9410585808c0b02d42c3808301020c9430288250bc1181600c8025002202042f78df28b0f02d47f38083010231cc30285a91951160611d8243048232ca2a3c07f0022020c01182770a8e083a119c22b0eba0904121823b015a0044041802301021604119904f0afa0a941058cb305aa32e2119c22b0eba08ec1208581016e02d400c80ad0ce20bcc15682328b031e5c040902918e61ebc18882b10b8e1bd219dc56b1ba10ce60da899884570ce419d822b0eae3e6c2e886bf0ff23f9c05b85810b0e1a762b4877c8b0f008c11480b7015a111c2c387550f8e0a7c5cf45878d3a161c5c9477d9e3a0e145514725856628a234ec50b0a1233b22c3c50d17790cee19c833b045515f604180810566375219dc0ad055a3f9c7cd433984561d5c5da8b5e84571fd41158c3304560cec04180810afa31b46ea83390b0e16a47c9885e8afb3db4115433b815a004403982ad20a63e6a115c7570d3a1df419d8547016a02b40088073064a008c008820b045602dc82985850f5e219c3cb877710be1d740fc857d196d151e03f80830ad6213a19dc77d0d3a1d5c05b80b500fe020c04083250c0a16142c383050b522e5442f85471f260cec3aa8f7504721c945ac8b7302c62dda3bec69d0046089c05a8083010220f4302469d8eae1df43d387c50106020417f869d0be2207a3e2c75710ce1ebc04180230102217c1158b4506060bfc63687970b5a17c4184877709fe1cb42ad883103ea128c3e247a78eae1df463987a7168e161c3e34b47804613a42e79046968b2d1c2868b4490b3129c68b47a78eae1df45c687a70b0f02dc2c3802304562e0c5c547a7816e161c3d388590aea0c4c5d64b8d816e160c77c4b838a1a151a40fce171ff11df63be808301020bfc63685f10bde02b4008802300e6123c1058d7a8efb31cc3e6875d064e006405a80b7015a19c40418081060631b417985af0b521ba43be47f5815a006405a80b70ce2160c28e47578eae207c3fa484f860e09f23fac7f518a920f62d48bbe8d3b020c04083030d3a415241bcbd309ee2f7a3fac0b7016a0064056801101060204039867120a60c943fa88258b520c0a3fac0ad002201cc247808500fe11b464685df0fea17b42088aa307aa3c7240fc75718aa1fe62e880ad002201cc24790348feb1fe440f85250fe9207e2928837109e105c40f47f9907a216441284170ff12dee7eb8b7a8a8f02dc2c28023045602145c680830a8e2e4c28488588a8f2e0c2a38b928eaf313c0428bb50eae2f045cc854717952e660418b988eaf1d5c29b884e991b02dc7f14c7982c606e263bc0b7016a12ca639c083010231aa636c08301020c1c17f4c6b860a0bfa62acf7310a9313e05b80b50969312e156827697172ef42858b8a976b02dc2c14b9581062e540428bb5177a151c4338ef910b1311e2b48f109883120c41d4bb7871e2edc5874c2d8ab212a434a489f913e129c2518a8e98573eac1c1845515652ff60e3897982162172462c8c512f22c8a5e4c56b072a39ba5ddc27f01a6027a5c8c4ed040e2c3a5b8c56b071e026c559810b14792db6253869492c323b450781fb12c126ce849906d1365190e20180d50c852d9e0e684d8959b075c10fc285043d2a762048ee893f7035406783de926f174c174459d926e0f946c6859d1eb924de2ac83e5094224da1a2c4e1068925c61248dd492b7005475b48d58ad613fa431c38f08bd21160d189fa80af015402b805b16d920b60648c9e901300ac011801d002a0c246fb47ff83c23b9a3dbc03f15391e0e027845e8ee3113c7bc47078f061c1c3b847a98ad214123c3c08315991e0e0b487708b2734942868cd684430a4411045918aaa1644368854b1a3e164c30a45918e1e1b842c885f6876310841d8477d8efa08fc11a8cd08efb32e411c8cb48ef33f6c7cf477197fa05845f7470782ca31da373c7070dce254c29289568e8b254c47a81ff11bd1c660fc81fb14311c1e2a085330a56253a382c705139607e44b8470583fa07ec4ad46e980863b7a373c5370a5e2cfa36fc8550eee07fc3cb46719e9602fa0ddc1bb0caa19c2362c02f01191a6e07381148cc73714773465b861a060a321c41f088918de76d814e88f311a423c461b87960eaa2dfc02f00d116f605880bd08890e5e300848102a213640a4846105d6069c07a428b80260e5a02cc28b00b10e5e01483968b7736a426e45a399b60b2c69245458086083c105856b09f914ee2fe84dc8a2307a41134427884e0d941d9450f9c820a7c7ee410186be198a02cc059020112fe2bc85f4897b266c2a088d488ef0e242f68fa488d7129c25e43a39ece17e21a5c2eb038e0d2a1d0c4a30d290b9e2018770859316d47b8423380ca1b0a111c5c718f237f20efd0231682158c57f41dd86120bfc041878f0ada37aa0cac1970102037c71b411387963b02071c0f1198d02a60188704803f33841658d268037007c6a2801a803f007c00d80a901c611bc00181df0ae20652071c1dd003602a4071811308de02ec05c84b3027a) (ReplayFast.packedGroup 6 0xca6250832883b70bbc31d405983b601623bec47307751d5618481868e9f06340dc4613893e184a39ec3850f510da61b48dce8e6f180477b47358aea2c9a054c0e501511bf605e8f588def060c02381808d3f03ac0ae4687808e027a322c369075d055e0ab85250a5a24820abc9230a6a253a08bcb61022d00ee01d80c502c619140ab42c98aae0b2231fc5b71b3918f6247863b8ba217922dec30f030115ce2548f268a2f148449b4499887210521e0c30506990e962d385af05c50d5e300830d1e310d3e2b6844486530f9468a8498816b018405a432384ae3a8c15e42db8aaa15ca16bc56b0a050b562d38e0c849f371c4de424186263da2110c46107a611920f6c56d011106762f68199881a104c0c4c0d5013904b62b68734823b0c341a741178e021bf208ac0d304ca0aa205ac1e10eb902ae7048228814b03847244005800a02945f2842317d1029625a8be880cf3f142908302800f0324034400597ca001c5ea80b1000a2d5c3aa8bd1014a08d45ed8bd3028a3a440968be707a2019c5e68be10d3e373408a40a5800a2d5c3aa8bd1023a2f9c05a863f014a2f3408a8be107a202aa08ac00717aa045c3e28114823b00143d740b58d0e02ac033c00516ae001c5ea83b507ae0f441ea8be717c22f7c286835708d2019c5f440ab800a2d5c0588073002e004c7488da9106e2f7c05e80b9016a11242de8c4712420f0c434848d17cd019e0d38bcc800b001c5ea823b023a03245e88199032e066c5e68bcf17ba0b2c033863b0c7a37340028e1f0c3a02ac2838220823b001c5ea823b17d2001c5ea8189034e06a45e68d5317b904561658bdc815701b41e383c117ca2f7c2578be080cf06640cb873d1799001e08a800716ae1d3c0554007823a04540cc8bd1019206945ee80070162019c30b861f0cc2183c0ce82270a2207540f08bd717a62d9467e8e7517b106763a78114823b045405c80b5006600d45e98bdf03c208a411385d305b604743ae4115833a1cdc08a419d833a2fa208ac75502962fa405582d305aa068c08a81e91f8d04560d183028157001c11381ed17c202945e68bdb028a2f9c234875517a202ac47e40a5834e2fa2003c0a5179a0ca400340a5814a090400340a5844e0054058800700e6093c7228be1044e0054058800700e60ed4116850703122fac20e8bdb028a2f9c23483a50d3e373408a80a51e8d090612082250efa2f6411f8bd30086083c27485451b522f92120c6dd045a2f4c11f8bdb1d322f62003cb57016209041218bd317b62f6470b82d7179a001c6d78bd0833b069c0ce8bcd000e2f42073c3cf1b8502ae162822703c22f4c1168bdb000e07b40a28be117ce11a45f28da917be3ddc27b8938800f001c7228bea800f2d5c0648007179e02960d18be8800f02940c48b5700f2039c5f08509083a0f0400380ab048207845e940e780f2029405e8b5701ce00ac0f08bd30766090428b86e51c12106c80b8be281cf039c0528b570156106c5f28be30dee0d940c480bd16ae385c1628f6117be0f2c6e740ab81ce01e40c480aa814b2d5c052828f05262f5c5ee81e9034a06845e68bcf06461bde5e9803304821bdc162822686470c8c70b47c583522fa23d7c73716ad1e9e0d2811e8efb036474b8bda8ef3063c14386288eef0da46d0475d86c23d020f6c1e117a607b400a8073049f0f445f241ed83da07a45eb81f5016603645ec8277049e1d741e68501106e08fc46d475d8056373a3aac13f17b51d3e16b8bda8e8310a480b473d9c5e2f3a39bc14517b50ca60968bda837739ac194818f03751c1e3838c308e4b0c1c3924117831a11a408b4733885e0eca261c4a709851cb6396823b046a2dfa396ccb504822e1a392cdd503420bea37ac1c309ad1a760e184d88b031a742c08b7a8dbf238c46889128d3b08fc1208235170919c62db86848963011403940198ab2252a008c01900221d3a012c58316bd0046012867100321504008802304163e642588740804b15ac34e8491090a009234ec0190ce215043a046718a7e0062258c3891eed0afe2b482be82e31bfc326817089230e247798f86804b0e2405b80ad004a0afc2238fa507660f6215fc38f15450aae23e8f2284f709ec3f9849f0fdd09ee25084a5103108462d9899882cf1de4653401984f6059c00c8211109220c424f80b7016a01fc04084b10ce230a46458b531bf206ac0b18f7d0e59084605b80ad088d00660b380b7016a12b4155816704f62124418849f0032021403f8011004602047c683cb212a2a8c771869d0e5a154c10886df160e37e4605816318fd0aae13d808500fe103c6f2838310aa14d43f2427b803202dc01283b3016e009400c8dcf176a09ec2f78ea884f7173c041802301021c9418085ad0de9059e00c80b7004a059c6e785390765059e04184911e0e124433880b7016a02b403f808301021f3443382bf0622160c76685750afa1cb43cb8777055616dc14e8c17190a058c0b3827a8e2f16d47da42bf857e124640a849110621c5c1888c728e2f3dfc39684a30ce21e5c2db90028deb089c28d449190ce19c405b85830aea20c43d780b5010a02043e6832506263f246a68b4f190e124438546718aaa219a119c5611ea108ae2539024803308ac00c82328c0b3e04617458797f631d40b28c368033006417785d10bc217bc39242bf8106)) (q (ReplayFast.packedGroup 6 0x1af4188845f1c021c7419683890fce1a4c40284a90ac617aa197c2190f0a017402f81310916053c18d81ab01f602ec308879e8433017402f81310916053c0e4832f06c6086469f436380be318a197c06300ba32741ef421980c611a469a8c9d1a61051e1c486e6826f04c4203805f00ba12140a781ab1022101c05d81370f56018402f82df206e0c441b1885a826f02ec05c82c506260c942d1401f803e3182098c0bb0262101c7fe81370432051c001805f00ba053c085846f0e361f4425381b5077504de02f805d0902053a098c1ab080e3ff400181310f360cbc18d846f090235d410c86f10d821f0a098c13706e2018402f86bd026202e405787b0826f02ec2038ffd0006018402f85d705be1af418886eb035604dc3ec87d10f7e086472c877c8f7f06ac72980fb1c460cb434586770f7e0b0a09bc0bb080e175c37581ab00be018416f83110d7a3ff42d980030fa204dc18d846f1e0904de0d58003017604dc08588630e361f3c196868b185a1f82375c05f00ba051c0a7848108ba042c10c8ca1036a1c6a2ebc05f00ba175c0a780030f3606ac02f805d029a0cbe07d80bb00c201747118ed1065e258a2ebc003080e3ff43cd85c108de175c37886c10dd606ac24082190f873cb43ea46eb880e3ff4001879b0b8211bc2eb86eb0cee051c07d8f831c451efe0fe89628b47017c2d18c5d08d2349a3d8c40503a5101e030805f080e1af441c90568b47018c030805f0b45164e62d8d1b08d2348a203c40701720c9405d80030b25168e2d18c648b271ec403180610f361f6418986c90b261f723d8cfe5000614943ee4739841e1bb2203cc97003502ee00d87b10916101c05d87390f9502ee3d880bb00c6018429c84890f8616142bb8d5f0a1a33e2203c7bf080e1f2a3dfc46f0e731ec4031805d0a660f741c487be880f1ec429c87c30a5e1ce20e5c1cb080d2e5629a8ace972716b42d485af1f7e147a18dc05d06352dde2b4838f195927f61c4848313fa177a5b3c5d11c2926ce2d384831c192586076845b0d8921f627681e109fd18164d989608b0f161c3024005800a05940b18c3c800b00140b08c048b0f161c0b4816117d9031e60d80c71a111b764c48771130d15162a2853310f91516434887d0a6e249a021c04303c22d9c03980b30dba2ddc75d854496ef010c5b380731dc20784021822716ee1b72214c07700fa2fd21b5c42906d516462ba8590971b0c1c17d4b8b80f601dc03e8c12970b11f42334b839ae611925bfc4691a312d9e5b386dc86ef00f41bb4b6796ce07842a2c043041e13a42a244998ada12625bdc19b03a52dde0f08b5f041d2dce46f829d122d2d9e02181e10712083a5b2c4a520c52d862c68b9e96b3020c6de4b57816202f42244b53860a0bea421c5ed10850d8e1b18e4096a316a42d6851a969f026c2b68ab2931b26344dd855b16812d1e2af86f8968b12044314b2790c616ac5874ae3918e2ade29b887a953f121441d4a9d853e412a53cc35d08bd137e26f837105ad287e1b881f505ad286e179814a942f3e0c508c675141735f46534a038aaa2b1a3d3c5d505e50a462ae892e851b0a441468ccc81e703cc3d349f7820a0434016469b83161a6a4f5c55521391dc62508770872f07441cb409389e6024a4eec0e10f511d4e3008ab68bff17fc3a949998c022d9a4bcc2ef0c790a9607082a4905b032c41645bf818616fa173c41f05cd252e0308e86926f147c217858291c7035454e488f861229e2424c5571ced20f62db8ef0902b158461d46cb8ac61b2a3d2c4810f491fd62b28c668f9b129478643ab9b860eac20847c78b6616dc50646c5809a37fa34dc0c518f106460c8869a867f13742f6840c84a309443624337866e0cfc2f946bd8b4e2eba322c47f0bfa135230ac5a50b5a1912287c10f020e1882261c35d1c4112ee2428f228897112c40a4477835625e2225c83d089611dc2af8d3313ee12ec4f589370fe912ee25d852d143512ee2f68e6088ef112c2f688490f8e284447184c30a1e3e9423b84bb0d7a0e3c34a844116a5143e4718a1b0afe15dc77a8b550c29130e3e38a1110921f34789444b8f8e130c225844113d6280c50889f70abe21242438b510c26282a225c44b13ba120c28785de8987130c4f5888f0a6a285a261d095098523ce6cd8088911f130c1c7884a909f1a0c16644c3911e112c4ee87c7142206d442488f3053e130a424ca030f8e284441e847113d6282c3e38a1108962774427870b0e221b0467781b5111e212463d483d8f8e284424f8a0a88972054501883d20a627aa1ddc44b077524de699855f1eb627da491c3e11d5e0f7a471c7c70955213e77a8e3314363d141778d0490930e243e6483d8bfe20f43888ef51436121c3a9483d8f8e284423886c10976129c3f5888e906f06d40b347f9844a07ca3e6ca171a662b8a3e3c7c7143e1fe43e38a1f08da1f32412c1c91049143e2e885cf1e8a143c50d482588fe14ea3fbcaf3023d03d607a8ec708c10d5e300830d0fee0d5a40fc37908bd0b862408f0280cf0b84171819f00cd20662748b0e902b1f1c50f47f98b9e1fd6479852f1435143e28788f28f9b1f344f547538b9e1d4a3f9c56d1dfd1fbe2b0860a8f9b150c47947c78a8223ca12cc56104b11f1626e8da902911ebe2ba857716851ea621284488c77022c2548d8704bd) (ReplayFast.packedGroup 6 0x174114848109d20044007802509760e247c3810d06420cba012c56b09d2228436284fb1c8e119a007c0111cc62a642828025001e0f3e19788a4864308943df422986420f3c3d8805d045204e425d422986421f641e787b100ba010c1c4848504520b5437484bb02461af21bdc02b06f5234e28085ab08bd0c861e787b100ba1f644698389090a3ca42b584bb1c220c82469c7d900ba0f3c3d88389090a08a47088dc88fb301741e787b1071214042d5848508bd08a62b58209045213f21bdc029002e38442b5837a8f6314fc5ae43cf80ba0f3c3ec83890f6212141f047b189d214042e980431f9a1ec428d47d980ba13a400887d90ad629f427e8a99085d228627485d300223ddc1ca838120761eaa3ecc8d300ba22844b08ddd017a17c44da87d892c3384401247d99e0e1f62469c05d1eee0e0402e8f7709d2174c00884d3044a10be27483950f5500966e78024801f13a42e9887d001e10bc7e648a180ba3fe427484fd00a2174c1058e1111410f3e02e83cf0ad6398c274856b09fa1ea61c78440879f017446984e90f523d6c2238ee10f7e2d7c1e783cb0a02391c79148d3884210945af47a9888215a47fc84e9213e0144105800f1dc21ea2452c6f11ca51416009839507830f0428248a190fa134a442c95f13be1a1444243c19532004427e85ab0b4a0f021bdc01106f61aa427e488f871231ea42dc389090a3ca2190c13d0272372208dc2eb0642046c16f4229802208a408c86a890a3246c239891e9073409c13e42298b5a08a2282c0110a0a13fc1ca86a88453169411482e49037004454c838f16ee13f427686f0845321f41144811816602f40e94805a0d622322b1c5630aae2bea1f5c56307d51ff61868b388fcf0e9405547e3894a24c23f0c4811cb51f762908adc8097012c0c3451785660c748148f07033e145a3ecc0891d9d1eae19782b680830e2c1f0804108cd1e7e3c1846108be0df4378478388aa0cbc378839108cd13be27884ee8a1f16ac28784608ed712c40a444ef8b5613bc37884608d8b174c2698a850c77115453c45678f0611821e0c6c508c90e6e0d480be80bb14cc02e430385660c747a990288423159c31d405d80ba1e7c30082eb03a20c741e0405d8a8224e43d5854112261dac2d9894109460acc02e830306220842181c5b30f4a400a108c1530a8216cc7e2830311b609143d2829d0bd61f64108405d889e128c1cd858900b91f66337816304b51eae2ea87ab0dcd1f562af8ada8f5717542a285410f3e16cc00882e1212a31ec2d5845708aa2504497838b005a157c250800f0d2a15c43858ff48f3f1eac3cf47d1844a2a123d5c7cb0a8217542a287cf0fa21eac49c47d1894a425449747ab8b661eaa3e7c47312711eae78987ab0d291f2e3cf876b094e15043d287c392ca24e23dfc5d30a362a143d8c3a90b051eae2c48f368f4f0c8405f47a58a8215544a8479f8a82251a3b5c54110ed1d763b5875d11491e6e2ba8a348f270c3c3c3c09b0305047630081cd02390d5e0e68f7f06ae2662174c19f05d11e162508ab08efb0cbc230476b894612a4557475d894222823acc55515a51d462db8d908e9b40ac7c181f501f6217481881368e7f3a7413c47398562280a394c3110c7d000e00189608e3b000c5c1471b80062d62362c0030d891bc600189f68a1f000c287435780060d5a310c0030c411bae0018e388d93000c3ae40a58006029215bc003056d1aa60018f088d1b000c3c3467f800637da0cac003032918e6001888e8257000c095462f80062682316c003103506f600181bc8c23000c7f445d780062cb22d1c0031be5092e001824a8b03000c317437b80060dea298c0031f51149e0018e86888b000c3d24437800618b2203c0031d910eee0018eca86c7000c31c40bf800602fa1a6c003086d00b6001802c865f000c6b9431b836a3542139c3e50e2d09763f980928433000c04d885d1fe22ecc0ca8184841f0a7c49040af81aa1112031c3951f6e119202fc29d11a5017625186a88037000c03f802d1ae62962007c2250ed5000e007800305e2003c02f801a801f003c02e40618c0207441a6405d8eb2258c03185330e99003e00785411ff900762ac8f7a801f006c001820f05d6000c300806100ba003c00e80af061617cc2b582190e7102be057806100ba003c00e82a904161bb210cc06100ba09cc396420f841e15043d5420f8916000c30081d11f62097407d810b0a821e4c3fe87290562157c10c405f891a000c02f805d03a2053a0aac6bf08fe33a2098c56b1b3102ee675850d1a9502e60c08ca302fd000e05c80bb05de04c400181550eb21d34293875082ab00740078003041e02bc030805d065d000e0318002826302ec2e98fcf017202ec177813110a215043a641318a6e02e405d82ef0a661d62001c0b901760bbc7fe80030e7e04c429887dc8263000c2e98fcf02a902ee18d800302621f8c39f80af00c2017405d832f855a160205dc0030f36388c158873f0176003c00e81f5041e40ac36486750fba19fc346431b80c63f2c18d806380c601742428f90863702e4057806100ba0ab42c0874d0a4a0bcc7f28750843312a45634137861e026c2b6828082631e9c05cc137026202e4057805f00ba121418d814f0216074a09bc0bb026e16cc098806100be0174245814f0356072410c832f05be))))) (q (q (q (ReplayFast.packedGroup 6 0x15842af899a87f70fec3174833919a129c59e48218aaa351a21ac4351245207e46584a915f91c262da870890370f942ca43db87b610323f0c9a5151d1f6618081a10d3d1f5656c8ab507ca2b223e5c2fb064a068617d81a106011f0e4088f428a17405420945098a16142467345f78b8e17dc427870c8cb72eec13c43c78f5e350a1a4c3490cb50ee6045882084df0f1c1e483c31761098e1dc826304dd0f1e6ab83c71785005e00b83ae8f4b108c26c4085810a103a38ec71d176d07c60f88f1b0f1b3a4c26b46c58d8a2ba424f8af08e3b0afc1c78569147a2acc024871d1722027405980d507e2379225dc10b09751e1625184a111551de643a84a3127d014609b838d1fe204b40f1808300a20d7c31c476f912a128c526475d857e2edc5878105021a1aa239ec08300fe3dba37acbb7071e2e44104871c8cff020c03f827e81730abc05c400d88a63cac4198eed051e0032317cb1f094622fa2eac56b0c0636622cec10b060e28a42ce86f08b830afc5c8878310c5109e2278a6a87b7109c1ed45bd860e16722d9c5550d29167615c824906021c9434f41c58612071225dc1c9061e061c04a885d05c212047d741c58392042c24084bb0302119c79e8395038a29da2c4c55d12a107f60fe902a820f043c08386a88aaf3fc4317812c8a67234436f81fb12b90d9e1b3845e84171204105452b8b6e30b20e5c30b039509460618250885318043f0437f89d60dfa16cc079085103ce16c80f28a1f115452143458aae0d12280c0cd0ef106ee06681ba891712842ce44739b6619fa1fdc49f094e22e21eccf0318f6143c2d383cd0a3d0e1623e820b18f50cfe08585bc86431b6436a4271865e1e3205cc2451ba9009613880250a8214cc0078902804b09c42e08533064202e4012909516c60cfc1c28ae720fd0e165078aef0ede2c7a19fc27101721504299878481730c8400785d508fa009484a810b18f6072405c4271804a223c19040b98716082c50d8f3d01ea02e40d386f48417042c3008def1b520e5a099c2711e650096099802504160c842ea838510450b5624582d482670fec0128321041604cc2a08533070a1f62099c47d070620ec1f083d91bb604cc19f43fb804a150419085330416003c2d9838512061e944a8887703b225bc42886f90dfe03ec226892f0d621a9c5c2894106e20f948208d82870b11f424882ab071217b41f0813309b90b563008e5a804b009422585550f962014443854111da259447440258a8214ac190800f05aa0fec402875d004a0e1216ac3fb06420e24274850103ea3d6c7cb81930a821cf419083890a82003c23982d5120111ce1908541097603ec2d9883d058611cc6f489290faa24d21fdc00f064214cc1fd85410f86162442889028b1314cc2aa85888f87003c190853307f615045b187c3128d20162b4881a8e7b3d6c43843fb903e22b21c2c38905aa2412105c3fb064220141c2909f09da1cf42b4885b04152016402854110e321e443884a110e521e625484a31255201642d819307f60c841c485b30df235f4358880505aa3bf422548058a82003c47e88ff11f61dc448342d58b6617ac4dc82b10cfa11bc16a82bc87f7216c190800f110214cc1fd8439100a207e40f888d094e283a40fc879090a20ec07d8b69103e22ca43cca57094e225a402c80510f221464dc846f110a0762402ca5714be214452243fb8a6615041fd87d990ee12a449743fb90b614cc44085b30dfe1a9c3ec844b13e620141fd83e514111f6645283210b66216c29988810df235f42a0800f11a6076407d87d91709234e77e8a5e914b216c2998881001e22923ecc3710fb122962d986f91afa234c4dc88a51f7a2cd2469ca571476297c20b8a4e90b70c84469883910b5234e42d8321087216cc2a0853312a221dc4978c2d12e5216e19087cb0ad6216a3e5c5330f9522962398b1515be105c58145898b122cd479b8b14910b03ec41d48798896283c4ff88518aea3cda41cc56b0921207e25384a3163d1f3e2d785a91f7e2d423dfc32f0a0b12142308485103e1bc2105c50504151ec65b2892d094e21c23c2c7cf128d1d7643c84a912610c8619087b081f30c3c07c46e9871e38f2362c4a1094a2c822d8c83904f10c86008853f06421af42b58a7d09d2235454c8bc9065e22940fa8f550dd23fbc2a08850864317542a285b10a7e17542a2906506421b122d8c7bf0b610c86190878515851b1646985c10a7e1b142a0885120fd16c629f85d50a8a41943ae85b08dbb03ec72945b18b6614fc36286f90d62234c2e085d50a8a419483f846f0b62221436e898a8b6313a47bb846708be391c70885b0910b16cc29f85d50a8a41941b888850a7e16cc36285eb0cfa1be46be89bd1dfa2492469c53f0dd122864c384a11315210e4ef84a113c51b7636e898e9003282c37c47bf89d2004424087bf05c22a647fc85050b4e18b40f084d289b73a4c26d47bf8902042c3df84668fb3236c43b8685125d1efe2f881c910861c0c0c346e9801e4212362c5550ac2263a35ec5d50a8912e625c816689f70e04316437f86fe427a217c4e91f9a0d742694321894a127c40042e5870210ba16ac1f511a508a625290ac80bb18046cb404385661dca012c5550abe2bea007c05d0452003c3d882ab071211f47c388d305aa16bc22a8dc90086048c09c82e4801f) (q (ReplayFast.packedGroup 6 0x164213ac0a10b6e01745548233137e0b04117c5b70df618fc2f581ab052a19f4069c85d1c4a04da050c0a1137e0174554829d06561a246be896a8143028457e809b13bd02862508b2e80bb287402e80d316862bf4465852b0db6157c3d7858f04ea298c2db881f0bd619f4050895681a7217c069805d05822874465827514c60ac41868ac701f61bd454f8116814308fc815405d80ba034c185857f05aa02c405e8159037e02843c38447045d0b565a186c110be184c1a682d4863f15b430883870aad08be02e815918d609d41178a630f5e33d46a782cb18e2069c6b4405d86220c7c2608b3f16861ebc2aa83e71196034c2b5805d0c272cec4ab854315ae184c1f186cf165d184e069885f165e105c57e812d8c2204b21f3c27514c6171c50e85b7061a383a160c5551685034e06988cb137e09d453182c115fa022c50e895706af15841ab42c187ce034c4658b3b04ea298c1e08b3f143a0ac44c185b5137e1584253860b1bd20b0407d8a9f16362cbc3098ad68ab716dc50e43c1871e15a41e089b50eb90f9e2ad860107ce1d0408b43e78ab62cfc5a184e1130609d45318a1d056216dc4df80d311962bf440f808b165e0f94365837106e62b5c58d884f170a113c07d83e68cf703ec09fc481088a0e5c09f899e8ab72d0c4df855b01a6232c50e860104ea298c1828ea715fa022c4ab8357937a07e433d866b1155034e1ab80890c02034a1abc35701111b064ab854315ad162659f84c18a6e255a12cc1f904b10c362518b2e84eb0bac182831d00c20f1a0eecf6315b9034e8078093167d028608e81cd0c020c3437b818301a609d40ee80a084eb04740e6830d0306180413a85f288ef24e43a2894708ee21dc253870b0b12414447744779406251c49c9095124211c43a287110d8211dc26047459472254238cc31311f11b6649989f903f2266a354d00918890e6e211839a8ae314944e543939dea2bf21a5c6a90e890c0e1c98570822b0c0c1a581150ff9043e087832e8d531aa438c908d12cd1aa64a98719137517860d485268ae315a43548e710c7113f61248393037a155a176c5cf0bc10b362e382cd0db237f2172c4e90b9e385c2694215842a2af4297891a842b085455d85371235085627482ed131215ac53e84fd042a1f4c17242ed923608542b089e10b6e174c14d81f90a822b047f38a690566419455688bf11460c2417682331e723622176c4a50d7e2ae210ac2150ae228b417689890ac2246c14d89e1137a2ffc33d42ed923615ac27484fd14fa150456085cf044e10ba10ac91b143629a455f89e1004a14dc5608abb1f2a0bb42e784e9145a146c15882150a220c8418887cf16a50c862e383210599286e14f8a1b1fbe28b250dcabf0aea0a7c0128ac10a6e2aec77c85cf064e0acc1b48e7b05de343a505c9970559280e4978951128e105c4a049ff8b6a16dc4f349fd88aa169c2d583d909a6115c2d785df08ce17b405a8ff893ef0824103802c92ff25fc121823b19a525fe5ce82391711197e14282310cbd1b7e2f684148a6714cc36f89d903f225fa4f9c5ef0bda0a9c72f852704fd0eb68448e8884c709bc1d68262908b211425a49e38c023a9a264c5b70991277e08583090392061a4dcc10b133d20ee23e883a9367121c85285a70bc926966908b7f18b11616212858490a311f442843c78afe12ac1e344ed89da264c7c347c584921f124d0ce5d050100160028c7d000a2fdc61a499988be0e0437844ed8ad613b41038502932716ac5e4832e92c737144b1498f89020f3c197838108bd262e085838f133d261e2518b2a86ff04a41bf86f116ed185630a8e1309f926162db88ee912f425418488968dbb113436e43eb8b6a0faa1edc60707b525ce84a90908a17142c22047e78ba21f9c16f496f9f760fba1a9c5ed0be20d4a4b5c96b0bf1259659d84a515f9172652d862d0722043c23344138b9215dc74243ab9b860eac209496383de196a299c4f30a6525862ba844a92bb020c03f827c9263092440449299b3e103a44bc47d18f6042c1c58896812f025c74f4387812e0e1a25dd0950975241e0ad830091fb036c70248fb80563aca46dd02b08951e0e24287830a091d0621c83831d1611f47c38b8509ba1d04068840e8edf1dbc25388da8ef31de4253907a91b7127c44948d391b205840b348d18716119a10cc30f04311f1627887c48f0b127c3c243d9936627f2023c48507b1006e023801a8077062c01d48bf85360842442c6010f1e0c744428f069173211425948b3848a1cd23eec7dd1e0d0d5e240835691570a6c12f48a59b521fe609c846686af042c1ab83970f6e04e454547ab89d2235216bc4e905ae0e045e487ab0ff1225e0e481f1030d012e084804a8f4b1e9426e47f98f8a0b923d5c2490f55136e30084da8f8b0ad43fc40f98bae18b4197802d08ba03e227dcbc909f5041e16b810717710ba61748fc48d3b3d8c81741c383861a740d387c490e321c45b94895962e2cac5a0877115f116262aa85888b77020c03f80ad189504fe09f85ba910b099c08e4871853e21c243cc537137521d629b8932826714dc4ac4049809204ca41ec83d132521c614d89848523157c148486390c622f425088ae90c712a42518aec90b715842ae88da90a310d4745484f909e292c2e48a62909f172c2e68b1a907b127c252892a8c5f) (ReplayFast.packedGroup 6 0x6dc1268cd1064e0a9201bc06d19ae063c01d8cdd00fa00d461f8293009233640468c0d006e031466f808f035a030602a80c0811f337c0248cd900d233846718113077a336a046c04919b2338c017808f076a337c211870311c61024046408f80da335c149818f0076337403e8035187e023c5c3805500620324060ce1b000d023e0248cd919c600bc66f84230e06238c20483d5011b0c3c1a78dad088501260348035144900f601d8cdd06b200d461f803d06ee0dd427b83f3009232d2036c069035600d40a88035187e01b466c8ce300763374017808d19ca18242038c0d01020fd466480e51901023601a8c3f00da336401e8ce3035200bc66f84230a4e33340d5803b19ba0a3c04683bb010201fc640817f0e0e303438a83f50c1902362c68cd080db337c0d68cdf00d2338403683bf01c501b60648035187e00c467181a9005e337c2118527199a001c30c862300da30340b4808d04a209347158cd080db00bc03f839a80d3338c0178cdf084601a4047844880d301b4034408f898a337a036c3d319bd01a601a8c3f005e336466f842307ae2e1c00880bf0346069c6408c5302c2062a01dc0e919be039c0478c0d00d2324401a8c3f02d2337c0608cd9007a03a403683f300762e1c7ce818c811f03bc66f806d01d101a6074802f011e303466f841f080601a2047c0c101d2050404783b51b863e72047c03501d2030461f80f1190205940a08b8719b200f40c683f3011d03c60ca8cde8183337c06080e881df100c66f40e9806a337c6d1846681831004036408f806a30fc6408165170e030c0178cd90152337c670841f00d31344223403b87e60f8c200840300d2336460686250c4e38d432a803b011e320201dc035187e11bc072869b0076094c0c880c0811f338c0d18e8080db107c0178255088d01a601a8c3f07e6100c0478c0c80730334746403581e20a2401c8cdb00d2314c01a812109ae069c70540358072336c16e8cd90512042c21080e908be169c2d7877706d22e1c1da803500d903a601c8cdb084203a46e7803919b60b74144836681d300bc08580f108721a1c606861d0caa01a462984b701d101a6088803919b60b74144806901de2e1c22f85a70b5e1ddc66f40ef851201940a7406981e2338c2658cde80730b7466c828919c2042c07884b7076e117c077806918a611a423c86ad0c6a064401c8ce280d303c416e828919b233841db810b096e00bc090819f192232040918b87006a032403486190c3a1a5c32a8c6f0d360fcc0b142dd99be0b7466d828919c236a45c383bf19be36a45c3810b11c6303416e8cdb0b7e187432a86af0512338408580f1096e11e462980e981d204846718cc719021a6c64842dd8c36337a144ccdf01e209562628ce2835b36a45c3418d8b7e030c736418b8846004401780c90016185c32080bf03463d34640406d970e01b42df86c30e5a38ec60641638d0e3032097c02508f503c62558ce281c7186c66d402f805e337a060c12f18a500be0178ce51c96338a01cccc7190100be017838719c100be67180c101c2036c06a8c0d01be32440788cd9170e00bc1e28007007218643118cd101c632040b18251011a33341268ddc81c71864311861701c2334414480db170e015406a8c0d00ee037c64880c1031614043148cd7031a314c071815f04a20bdc666418b816202b420e841b19b633741f481bd1ba500e630c862319a232d419a8039187e057c0b18c8101d6331c67140f181c2334414480db170e015406a8c0d005e01dc06f8c910182186c66d841d070e33841df80070c2e186430f85010c52188c3078cd7031606346408c5301e232d401c8255035a1bb415140f181b6037c0a880f101b6037c05880ad16ea03cc16e86c906c2079c001438799c613146e943738b6a3cc2186c5cb062615dc6ef42d5926e146a13ac29d209904a62e785de814315546f6405d9afa28e2029c6e700a60c1c0508d8500ba180c050805310be045e5c88993168902862ad8b4315fa2c6c7398b2e80a7014c465830d12ae01745548053119626fc14c80a11cca06d459d8481143a07e42db885f04222bf43cf81290b1102864df8a1d0b6e30e434540538142022402e80a100a6180c6cd40539686028459d8afd022e0dc413a8b3f0b6a014a08bc275167e16d40508b3b022e2bf416a8b4300a7275c029411784ea425408b42d584ea2cfc57e837318f62b5a13ac0a104ea2bf41f3838701120b54122855b1686155459786ff0d4e0f941fb84df1e410f9e050808916e225921c3c05d155202840448957053e28740fa82d5048a156c5a185550d2a17ac37c868b0cfa1b3419982c3057a06ac07d859f10ba281c2a842d5814202245b8805d014228741c38b430aaa2aa44b2872905a90e1e02e838715510b56050896515fa02242ad8b430aaa2cec18482fb143a16b41598f6b0bd6298c59786a70cfa40ac1f28a1f1ad909d6050805d13e1028650e830900ba2aa442f80a106222cbc1898a6305660bec13a84a115fa262c59f83e705aa17221f3c24901250b5659f847d0e0109d618480a106220174554831314c60acc17e815902b60bec42f82750abe15842ae8afd137e13f459f427581420c44184805d15520c4c53182b305fa054c59785b70df21ac4845849681432cbc050827505aa2bf21c3c29f12ad0b565a182c187ca))) (q (q (ReplayFast.packedGroup 6 0x1e2fe81790a761e940574001904a0b6c19a825d039210fc24485fd096e057c26c8fa7002605ec00083d5184100061da90790002029c03e80771806001c5ad4013891210fc7d385f1030e1edc78d80130bfa13640d187f702910cd612e85fd0e81097612e873105b70c247ea425d88fe0c247ea87430bfa01dc03d833504ba3a9c09483f906961ed43fd816f1e3e0b6a1a5c4a10a5a1f5a12ec25d0f82201c03c807d00ee01ec0b78665103a1ac4681425d8bfa01e403e807700f61fd412e86650d620d2c3f48d030fd90d2e25087d70a7a1d1a19ac34b0eda097419a434b9d4e0cd63b284a10ecd0c8e09483f885bb19ac0b7411d85ba0474178c47f1b71047608e82e98e5601e403e882f09460bc435c82e909350bc6432807d00f61b4c2a7411d90ca0474188807d00f60c743d685c71cfd04763ca82dd023a0cec3ad853710a5047616e811d052a01e403e807700f61dd43ad81f904ae0c8c33285a10d62127441742e9889e204a16ec2dd07fe20bc03c807d1a020b96432807d1a290b761ff884685af01f403b807b0f9a3c542a742d38136142c7f840e181c211042b6850a857f1a8414042b7805a175c4b842a992620222152c821154e2dc41fe404588ce01143be428b875e384c7e1426f90fe384c137402180420a2a149c55d03b10a3e2b0805a851b0a6c1dc42898b6a2612143c5c1131601ae52d871d071e15a4086806a8417082c4804255856242ac1898fdf04620b32129c5370069094607d81908043009c010879e849f35dc230414182823fe2107c39f1ab1082e47b81b510d907c62f689a1144d07361c484ec831b12840c641b786f623ea0d6c4f10fa1064615f86f4828b0514452418f8afa0b5a0c6c55907ed062e169869c82df1584780404b809207244dc89df09020c244c5804b03e105b60e6831d110a047471584db0551059610589b880bf35f42fc403582de05a4184805f1faa209439181c9084600d202fc91f00be23e40b6890b123a127c0b2405f82d23f9c17784ab0316017c1538d0c8317247c0b782150316246448e849f16e2043c1b9805d1249062e0b482ef09560fcc2208d3a82cb23940b2817f8b6e20020b7c16f0b6e23920b7c16f123e05b4485886f036a129c0b28df882df23940b6890b02d22bcc38c88f902de3e0c830867482df05a457988f902da242c38c886f123a085425188d282db05b46dc816882db121c0b4c025124d058e0b1810e82cb1554492416389e615120a0c2e51c2215ac54c412394ea0a744c841138ac2157c4c88b7115690446087879d06fe28ac47c81111122044c2af85b70d2a1b6c2a08a370a5e28cc2e7812319522882091ca2b0abe0a7c3cd858e822712940e28a2e822328ac2af85b709521a54345811101f6044c2a08a3682270ffc0aa8a21063628ba088ca2b0abe16dc25486e10da2182c6f486950e160b0c563811303ea0abc4b4856b060e044451a41138b6e1fbc0fc8ed882231dcc7fc8a32821f04440878a6f060a1af456a89ff0fb60bc424385ff042a111456883fb0eb2104a01ac03502b23a0a088c10f14de1af43f58ad4821f043c5188921053e209c569410f82222bcc0874111801e2b52087c759159627fc15981110dfe043c35c8113036a229c10d8ac502a639a410a411393fe1a543458d5112410446565849f1589043e18889e7041e18fa00ec4e3003903c668a877081df209c22540e9821e0612073c8ed0a6e283c0748a130a86039a074c54111d9039e1ec89e481cb16dc2b086fe81c7038c2b281ff053a097c2db80e5058605a40b7867881cb19f433b85eb0d1605b431840e383fe15942db86690cde19ac6f4868f058618c40b585ea81a30e0c21c847d0e821b7c85180d10f19017e02f890a81ab39ec76940c58aea1aa2060c4e10e1102a61848fd50111010e1838042814b273c27f409d85660ba2047c4eb0a05023638288e1119e07fc481407f873a18140da8532806b060c37b80d5006901b638e838f0ad212040868a5b0b8201ae559809d20260662034c749174d016e2db824e8093009401ec03d10f2237a01ec2a710e208341a5854519720bcc4c6803d00b6012201ec823160e17ac6c4803d0d2619bc33e8245046618c412f82c305660c440b482fb06122b8a02dc05b0a6e01a444b887a80d3128c4a2405b930e225c463404992e6230a01ec9170a6e2a9201dc2b71f7d00e61548352806f15dc4aa402f99c6337c0178da7192100d6205834f1e3500c60188007800e390c600402f80763374671802f0832336c66f804902263362017ccdf00d2338401783c9170e00d46d48cd8806b01a467083c3005f00dc672806d19ae063c0348ce119c600ec66e807d006a30fc0178039170e00c406480070182186430e8287051a188c32a8cd10e3602340d18c0d1902099466f816101521c0c66c4039806e33940368cd700d2338c0d58035005e01ac02d8039051a00f438d405b80d2338c66f805b19b600d408983d11f863afa035cce300d206ac01a80c5019a337c6068cd100fe029401ec1a7029500e6671803719ca10c40368cd7031e00ec66e807d006a30fc017862b0c52188c328808d181a01fc01c81611902068c05f4039831e00ec66e807d0c56188c3148651011a303403586991c4e00e425b8cd119be27741ea803d19b102360c78035187e05a466f8b0b0072) (ReplayFast.packedGroup 6 0x93414e80e3021e038410883c1156907c60f685b714ea07c44c88009159e0704091848101c6043c0fd81f5164e2ad4254905883f707b413a8a7483e307b453a81f1021e0c4c54e816883e30c1c0af87e50ad607c456784810b8202bc00a8249040e196a0f8c1c103da29d42db8b6d0d160c6c0b441ed83e222a40f684a3159107b60fd89910ac227b4797866b042e07b451b421783f626444f68f07048a096401a41fb83e222a418581fb159e180410b810f1b0a2b6455a857509521f5438b421783f60cec56741fb95b207c445484a713da16dc2d9870b147208520f8c54515b205940448b7102ca2b3c55a8417159107b602d816882271574089810e8383155456c41bb8b96393c6fd8df0837306d443541a38abe37e20cac383081d02ee28480ba822304444e240a382f62c640d18b13037215ac54c80a3040e08244068195079e2c320cac1bb15c2156405181f5140216dc252860b1bd2121c81581db148d028e0dc81a3162620340e083950146065445a830f0ad6023c53e85f30bba18b20cac1a3162606545448a010b6e06ec57081b9101a29f446a8de316322c342ac885908de02ba0e0c1a316263f440dc40a383462c4c0dc8487014623520ddc1a3100a2c4a0dcc1951512268c0dc817b15e6291c49d8a0103f209d20dcc17b161a268c0dc8a471276158450085b7137a37a476b8b04837324ec4bc85430429068e29b893a832b0ffc0298541127506162328a3d01f105ee012805282f3173c35f408f8702023a0bac45506dd012e3c7804b0c0505ce025808882a3081c3e2414b840e263a09bc569149100060008e28825b0004339411d800218a2080c0010dc9038601a81f913d902be4c9899908c1029e8028eb0814716942f2409783f20a32041c1c7067d01f65928339152d01ee154863880f3420c824897a801315840da800880ef0d941b6852280eb020c298863680632ccc4a3821714ad004e2868d3480132db4231400793263cfa000c025000e047439d8007023a1dfc000879900261d8c03b8356800300c404b811d0026001c03c807715e61ef4253800902ea03ec0b981ab05de0004243814b02a212ac0cf860717f1002604b811d000e00c457987bd094e1dfc326811d0026001c0728762800f004c003872f012e004c00380090ed23bbc32686910635002601885fd000e004c579848d0ec21cbc14f8031061a0c8a003c09700ee01ec0038075035606d43a5800905ba192a004c0310bfa025c000807900ee1d1c00484a320e101d614e8097118201e403b807b0c92199c0b985e904b5001e04b807900ee01ec14c800700fa096c2f481730c9a1a447324007800e07e404b81b501ce00c42fe800703ea07e40fd848d0e6235ec3c54007812e001c03a407d8cd61a3c7324075853201dc03d82570cd61a3c03a82410ef501d604b803100ee01ec0b7866d0c9a3bbc03e80a3000e01d2051c03103f201d203ecaf30e95001e2db829d00ee01ec0b7866b0d1e0ccc3348de9058605ac003407595e6039a009c07500f201f400988170146191c35880a6814701d40098079102e01f405180a79a06200a051c0750026025c03c8077102e128c0ba80fb01ce16dc35b86b10da2028c41a8f2b1081028e0c88b470fe1004e01885fd012e01e403e807b014e1b4c35c80af01460384251801281c301f403d881d1afe12a43f987ec814f01f403d80a70a9e02be03c807d1052340c40740a780fa01ec35880a30a9e20a442684a306e5028e01885fd0ad63bfa04bc00100fa01ec04b86b70da2153c393409780021c8403c807d1a061c7a03ac001012e1c9c00080750e41025e253807900fa025c77786470c9e1ac468087890b6e17ac2aa8828812f04743dc87c900eb01f4367404d89522d1a018c00105d1004e2aa859480133ab4240899f1ca6238c6d184d9191e0b62000c001105e0b94000807900fa340c409400780ee01ec0044001823a000400340098ac2307a003c0890026001c018800903da02c405e83f106be30ac16940318026001c18780310f26061403c8077026a2fba018c013009a0bdc0188324809b24c40ad8013000e0c3c47981ed009a3fc42ab8097009e07c2026c07502b60c7c00488f303da100420f81950dd623f410c80e1026e0e3402682f9169e3e8c80d8fbb20ae176c2ec8eaa801307b403a807d00ee104416c8159025a36ac6124007802601f403b8009000e0bbc60c4007801201f403b801300f6304c16c82f7183a001c3de83130f4500c603b807b05de3042009c09b000e01e43f888410652205a004c009000f001c03e80770f9a0b5c35186b118d1002603e807b0f7a21042a786d10e1e40fc3d185d1056625ba003c07d0ff61b3c3f6400182be028c00480a700f201f403d84b70bfa00041878d9b1faa004c13680af190605ec0bc8c43193211fc00384dd076a00c40dc8b970ca60f543198f4919fd02be2fe8d9b0e460dac0808f870c862092009c5fd1b3602bc0098b8a815f11fc057807d00ee0c3c7ea8267182a17f40d184d909aa0704346858d184d068e03b807d015e0b641878fd504d630241338c15049a17f417b8c1d05b2068c03b807d096e057c1188c0f0392300c3d284dd0376252c11e80db16b508c625b815f00fa01dc118825d0376300a12ec07d00ee132c61140af8bfa366c009d07920e61912000c11d0001)) (q (ReplayFast.packedGroup 6 0x15ac297854300a6398c01a407d8a8600d202ec00f0112059402e406782da022202ec173001d010e18481bf1f71003e04e80a1004a010c52a8831117a01f4033800f1662120402e8b2b01c626c458485cd010e218c3cf85bd153e02be29a8034810f076436e834480bb003c01280a1013a010c52a8067090201f4143886302fd010e0508025166202840128087165622f404e80670b6e017443185eb0df21b346be866f15da20c400780431362025c4a24043890202bc0a8804300a5021e05080251339017601280a11062003c04384810f3e0ad4143805d009102860078af3014212342fe80d102522942068c00f15e6028429788fe814301f4189809d001e0284195868b0cee3e0c07d815481430274033807d02fe0a7c653807d0626027438587130cee1a4c7c1832d02d621ca04ec07d11d60a7c0078025141a2bcc07789c880fb021c4878087001e009454b848d0bfa04a40504067801e019c03e848d15e617f4043812900f215844b6897b061a26b203ec0250ac226c2033c025001e019c2fe85551661019e2a98efe80bb1e7c013801514b6167412482b70e4a093a007c00f00fa017449f80e7010e2a3c0338b1f0fc22a72033c0e700ce40ac4de81f513521eac2978b2080cf021c54786770d161f84727405d80ce129c03e8087013a20dc4878537051e2a444bd805d014314bc549405d810e1eac0fa8a8320562a5402e8674813b021c4ea84f911d501f6033800f010e2724511876f149a23fc2db831b0d1616cc5294067801e021c44e8873053e224c41388ba801f003c03e809d117a174417782b300cd027603e83111176021c2ba889d116217146ef829f10e501f6043800f01a2043c2db807d152e227c4bd809d06222a542db80870aaa15d470785c5150502761598087171a027454a8245152215542ba8f7080fb003c06882b300fa2c944d485d101423f140cf811c814301f40878311164616dc2ba80f701421c2c2fd40f78aea2c042e28ddf053e1de2003c151000d01f608785b7001e034404382b3094e06d4089812b02820c4418b83151f8a2e340a98245013a20ac59885550aea16cc6f6817100fa1c2c2cb84e509ce03fc07e82a1097e000204ec2b3171a09247e2819f0ad615f418385d1013a0b8c0c58ff91e7e3e9407b86c8828306d4196822b0d1215546be9098825706d4253812b06661a2c2d989ae8257021c03c4113822626ac29b88d6822706d425385b70566044c2ae83730df61b341888fc5171a067c12287351662174408ec2ef05c5044e25385b7165216cc345831b1281043e04389d501ce06d4444844b0aaa15d408786950d163544475410f810e12ac5a48b551022160a068c0d121522832068c0870b6e42a454b8009164902862d98b22810f021c1ff800f021e0444043831d166215541598b8d048a1f1c2ba80a10592165c595833b01a1044643186bb1185043e4a280870a5e145c029408787fe009404380e1933a2caa068c8c31d09021e1ff8025141a295445e80d1136225141ab808701162bb42b4838f0eba384455940d187fe00940688aed0abe218c2b58a0d14aa0ac43e3860b1bd2251415e81f50a5e3fe402940d184a20ffc012833b11862954506873916610296068883a809714b429f8052807b06c408e4035807a00d4178804b006a05e401e404b81c229c4052803d006a038423f804b0b4e16e42e88461146603ec02fc3131f06017c33a404b809600f2052c03d01c227a42e7804b8d7e00d601a90a9007900d601e83ff006a29b4052804b021e226c25385b51442171c2ae8e850aea29ca025c04b007a050408940a5806a1ecc089803d0b9e012c088810f1f4a13a40528381025621f42174111806a28844e882b10b6e171c53984e1042a28e438584270dc500d60888113006a0c4c025829f1c9e209c34586770a6e043c7fc81f511b5044601a85370221048e355858b2099044e01e83ff01c227a40708a3314e2095401a404b8096044c2f6803d006a14bc0a589e88097044c2258113138a012c4e885f10bda048c087885712be0a744134123822627140258ed50096044c4e885750b8e16d42a988271c1e0a744af856d1085044e129804b024617b401e8113022200d4297814b14e1044e2f88253021e012c09185ed10ae25dc2a9811304a6043c2b4804b0246299c2508a6a824717c4129810f0ad217b442b8123114200d401e82530bda07e413a8b670221048e129810f0b6e154c2f5817f0d26044401a8e4f0622048a0a5c2ef05d9048e01e85d10be217b442b82ef0f21044e02d803481c314bc01a404b87fe00f601289ed0b6e00f455a8ad9159239cc10a403d81c222a408981ed14ea16dc3f2803d0bd61a4c337804b16e2264409182330c620c440d5814b01f613240fc816882970c240c38181010e056c0b7825f048a07d44048302809707b42db8a7501c222a4089803d0bd619bc3498309021e012c4c8812303fe18c4264825f035603ec41f404b821e16dc07088a9022607b453a803d0dc21b442f5867d0d2608bc3a68311146e0acc56c88b3171900f601e804b01c222a4564849f09762b3a01ec04b03da00f2025c1ed01c222a42b48b71009503860b181c10b6e07b453a803501c2052c5678b6d0d160c6a070c03501c226440f88a370a5e063c029414b81c226443f28209029503862db81ed14ea) (ReplayFast.packedGroup 6 0x6ae0129068833f0094410419d804a1e5a0ccc025149506560128b1083230094502418f804a28fa0c5c02513f106260128ae4830b009457f4181804a2a020bcc02515e905ce012887a82e30094457416f804a220a0b6c025119905ae0128aaa82d300945324163804a2cf20b0c02510cd057e0128b1c82a300944a6414b804a26da0a0c025138104fe012897482670094499412d804a269a095c02512790446012896681ff009446f40fd804a23d2069c025122d020e012890880d7009445b4061804a2262029c02506762082000c025001e014c0008165167a018401a8b1d08e2020c4f7406180a600040e3833f0002056c01280530002219c3fe809504e2009400780530002059459e849f10ce005401582a9056e0c440a980d2800300940298001022a1aec59e811100c2171c162882103221d740358e1708de049c09e84ab005e32ac3ef4001804a014c185886700022cf4300867b01fd0006012844b119a01842db8053022200040a985c7001e0c2c4338feb06220bf415c80fd02c211ac237879f03462bfa07ec025089603f40294001804a112c029811100c20ac40008ac7004a003c00080ff167a0454410806b08de27bc58e4115804a2a9a07fc02500a61aec553844b01fb04440ec806080030094029830b10ce03ec0008601027d0006012844b022a23342db8053022203f407f8061167a37e401282b10b8e16dc0078861167a06bc0d98b6d0bd63fac37c8e850d0219f418c86b1205639a46c08d0108a2106c000812d03ae0b4208ac025154e00940298251104101860128a65004a0c74783805306160bac03083c70ba60452033c6b11afa1a946fe4053804a014c59e83051382112c2db811d03f204844f18aff117e23340338a65051e048e250800e82430094099809c823b00944ac4093804a024c807809c80a70094182811d063a0bac3c885d300a614bc4ac411d889600945328959004a12dc0448833051e2702004c44b0b6e0022089c0250549043e01285751381043614d829f130103be1318034819b0df406640e19eca16ea069c8d91639020e0a98082813b03bc0698aa5013a231c0b28088813b03bc5838b17001e113c4c68b410b8a128c04e82af1b2639f4742409d81de2c1c4c680d3154a0274182860103a21d4c24080e081df2d045838b17001e113c0778821013903be0698aa50d76044a069ca1901a6231c077800e81a7034c193804881a7057c00780d3021e0432069cb170b8a17e438587130cee1acc349832d065606ac14a80d31129044e6ca8af8821f120418388c710aa044c087856d0136172442e82bf04920cf4404410f83be043a089c10b118d043e57c889509421d42086cb3706220c4c53082b30436003c8478153160e2c5c73486b9054a1bfa077c4a30b6e2d042d9870b14722c5a066c39101f10316238849f018902964c98184800f15f41598006814302940508a86814b243404283d900f9028629b890c810b0094546401b810a006c2418fab0b4e31042fe9021058d021600d83831096006c2418fab08aa16bc6208383021a02143af8d050b3a30ac0cc82e70199021600d8c4109063eac22a85af0b56169c1c181390bbe37242f787d90b3a148416a403989920764046401ba12a0e0c01c847d107602947c384990b7a115c00d4039804a230c01c8549010a15a42f88553001e0e0c2428a9f021a117c52d8b07089a1bfc37c86b91afa125c0a98fe10b4502160078383154600944618085090a2a7c086878308be16f4226819907c6125435c898d160e1bfa042c48500d500e61c1848508be2a7c0868a5b18f601ac0508085087610cc0c49019156606745b3804905d600e409083a500221e9a042c485070631ec03580a108be16bc2d585a7153e04340778085044a0eb40ca819d1c323aa46bb90290091021652d81050de2006c04240ef814212141c18c7b00d603342f68b670dcd03362428a5b070631ec1ed8ab281430e0c2428a5b153e117c2d7859c813b2d0458b908f215d01ae2e0806a810f0eac2108a7a80f3120430081c3133d01760258034801f028403c805d019a1eec04e8087006a003c24390a5109607140858a83071e2a3c4fe828b08e211041078a92819b028403c8a91010e02ba050c3ff00b9021e02e83d900ba414c04380790a6e243a043c07900ba414c548407980f2021c01a854311d5021e03c80a1010e2822050c0790a6e23aa03cc07901420c9c077407980ba01e405083130b8e0ac42db800f021e047406685fd214a042c2268167074606ac270885d1189033618980cd153a044a066c3130562057c25b8a11205607f40b38fdf04460b34066874f0cba2b3208ec52500f1044e6cd883c821f028403c855d02fd028605080790a6e01741778af300ba12ac243893f126a149469f894308e2341401a40a180f214dc47f4079801e042c02e884b214a121c04e8079148202843d083d9071e07144fe8035088229345288e1308e2083a03cc00f00ba01e407bd0a50b5e121c2fe830903921c8c070c7a5108901e6070800f0216017442590a5090e0f641c7803500f209ec4fe852d0d8901e618985b7001e05fc11985530246157c0fa8ff900f22dc457481bb125501e619389ad00f20c32077c0791fbd038612a894081a314b401a40a1949e027602e800f05de26ca043c3d900bb0094070894500ba)))) (q (q (ReplayFast.packedGroup 6 0x57a021c01d013a010c028849f0b6a2baa028c043093e054c02880008087127c0a980430312058c7288e6680a30f946808d6f0329010e4798bfd0c0500a604d804311e615b4184879303960d241a08051057e1844066850a803b018c2ea800f00c600045b88113061200742ba80c50ad600a425083e50b6e2b6c37c8de90d9a152c6c6859f048a0af40fa873e805306040458827000e063a00ec029001e018c3ab80c500022dc4089817b036215fc00e80770ad6073430a401d803a12846264077839a06240d58d608053018c5b89079005210b403b80ab0eae15ac184873f01a627da03bc029086210b405e80b302621334263800f00c600045b88113048a01dc0a9815b00f20ab42ba848b0312022c2c98007023d01e6000817b0362138c245854d1c3a071a03bc0630eae0c240c1826904ca01e2014c131099a018c3ab830900ee023c013802902b602ac31c818301221782047c063011e0294184830105fe06a417a408f80c61d5c03b8131099a15ac1848249005a02940c18269011d02960ac84b480ef04c426680950212289a031c00f02ca12ac0b2800116e2018c05280bb1f2e110406a83e51ac60fbc064802b044e01da06ac07d0265032621583ec817705ec44780d0814b3c1c00381dc80c70c242d48a290b4a15ac2d3806314fa05b4052845d0809022e0c0829f026501e62b583090502025413c8249020e023c07c406d8aee232202fc6e71072017202ac055037e076202ac13f0116063a01dc75301f610a403c8e82804b00440128381072a0e242e784e9002200ec217402588b611644fe4009807a00242e786bf00aa002401090a5007a00242e785ab0c363932010c009007a173c01083cb004a16ac7264025804200f4004802507a60f2c1bc82210b9e00440ed87bf09de2e4c331803b03de07ca010c61b001200f42e786bf00420ffc3e14021804a002401e85cf1b521afc008848703b600845c98b57023e160422d8148804b002401e85cf0d7e0e2c1c88440801300241c583950a890026004838f071202ec012833b0e060dc43fe807d00bd009601e800909d20e041c480bb00220094179806d079d00960048389071e03546d483810176004424083cf14fa06ec68581c11735002604e85b501760dc405785370036002401280ff0d0a03240b94009813a02bc1e5803d01760de41e9819f002203f43168165035a0314057801b0a6e0094091800881fb00f405d809d015e0f2c06283d5033e00443df81ad009602bc00d85370b6a00940e18083001215cc1cb8de920dd03261c280488177015404e83710a8a000400d800f004a06341f286a30d6214dc0a88d710255017e09980ff01fa19c40b9403d807a05ec068803d028d01561c487a8807b00f402a85370a4a42a44824055807a017c02a8389017614bc00d8947052224bc1448577045224e205dd0a914b9015602f8054807b017c01e805580fa11041c78156807b017c25783d507a60e2405d85250a6e36e4162801b0dfa0c9400881f70af216342bd89150626329c38687130d061a4c0fd8331007a413408082ce807b0154064806f0c2e00f407341fb97560d8c5ce41f78a4a14dc6dc82c50dfa0c942c281f7122a3f2438580e707d627d20fbc55d0a4a16d415881fb06261aac7f685f71a962eb40fb8201052e19620fdcdb914fe2a6c11480a0817736e4162801b0dfa0c941088585058a3b7411680bb129e0c4c4bf40bb862602ea02fc1fb0712081c02f8209041d0846550852f1225083e50a852f11dd082629b852511e1017e373846d0b72017c0aa80fb05e2082410786751f05083e29782f11afa14a44894209942e2a8202fc15501f60bc429b852500bd081e0fd83890dce11b42e881fd83fa241429b8a5c83fb14bc292890283f7017417886bf02aa16e42e880fb03f6034403e890483f7034403e805f91e2017c48a41f9893e12840bc41f180361cdc2b4854480df0ed4037412f876a04ba01ac3bf006907b61e2803483bf0ef401a41d1876e00d20e4c3c3006907061e4803483570e7c01a419d88e200d20bac4a10581034e1c0817481570c24069403b807602aa0c2c4b91001031641180c50002062c0c88117801e03c61f280f0818b03140ce8116818b039c062800e82db13ec22f40c58002105c0c5801b006a03140c8416b8942206a0b4c9eb1e721b520b1ca390001058602d81328097012c0e0415f8a6e0272036c5d32075012e00d803510d201b40d5801b006a057c832804a82bf02740d5801b015d050667d80a282431814299822b07390476137803481cb372407740d38576241a004c08302fe034a000c1210012058400081cd023900060078009000205ac0b1849f01ca05b40da844b0b6e0c1c30181a31b0a0612072c009024200042ea400981ca05b40048185028200040b5829d089616dc0e48210823b00d42a1811c81cb03940048185035e112c0af85b708ea003a072c009030a00040b5831302d20acc188800f09420c2417e81530282112c072815f0d72399a004c00902da038e00d80350a6a1ba404e40098012058c240800902c60504000816b0896038c143809c80130504000800902d507260fc811c804b009443a409d804a02720e3c0250725071601286d88387009455b41c1804a218a0dfc0250c5d06ee0128870836700945ca41b1804a1eba0d7c02507f9) (q (ReplayFast.packedGroup 6 0x342472f8e7b096634ea035c001002e163469e848f0e6634e4698850d009101a60008053002e123c68281db00d207d40db8bf3005e01ac68482390b1a34f43998d310a1a23c448a86ab120901ae0008053002e123c03485e50b520a9c1308dd480d3000402cc017091e179c2f685e50b4a076c4058d391a0a2d3466184ff03fa01a411a805880d3014c034847709ea149448a8185129101a602985330c0a216c0c240178002121c0008db71a7201ac00b80691749005e00b80d91f8234242c68d3c802f01ac00b807280d734c40ef8d3880d307b47098d2c80cf00ac031c5d704922e32030c4870001017623f800080ab0244282404d80ba0134000847f0bfa04a402a405d809a017402680e7033a129c030405f81ce221c02f819d00c32584354405f81a2028a02ec07d11d1013600089790002014c1ec801b009a1e044e989d9138612a402e89db1d5217bc02f844d0b5e003c033837280bf00042e7848308c2117c2b38379020a092a02ec00100a60f6429289d8809b013400083d90036272c4e385b50952017407381b50345017600083d9000214e42b889cc809b00041ec801b194e35f427c88e70512013202dc15500010166116802e80af170c2e280a280ab034403e88f080a70ffc0004025800200947d2404b96d62e8c034804988d2028a021c8111b7500ee43b8913128e240c82188ee805323c44828915129e158c0bf401982720472006cd5b1ace00d45e240078002177c2e7811c8003001c0068029000200640c04001800200a40068117014100a6007801900c6006401d829d0052012402584a1061206247f68c45031e1c4c15981c5008501260148814807704b408884bd089e16dc02f401980360064068906502f5001e0068006805315d40004019801a001c00c401d857e011200cc049001b003c0068019003a03140b280530b6e000402590ae803b0064006801d022216dc2e280290e6e012c2a9810f1d090076014805d00ae00740f8800c803b012c00e800d007606fc0c58171031e020c02a8356803b016400cc019001a017400e80578ba61f7200ec12d0ac206440cc82b10322180401d8ac7009612840498188803306442db800d00760c2c0b280530002012c03583a11e5e2b1c38586d10115003602e830500b6031400c800d003616dc00e88190a89007600d801d009607d403f8057013a067c04281c90dde06ca02bc01b0ada3c741c7871d010e034c378400d80ba007402d801900360004062824d00960f8c6e1806106aa115452d850f001e03ec09d812700ae003440c81f50aaa1322006c0010b6e02740cf80950df2364c10086cd001901861f1805d003a016c00c801b0ada3c7400080c500960c1403083f1001e025c40c809d1afe091423983371d41025e00e804b03ea01fc6e5832f012a04147924095800216dc04e819f09c2182c83e8d9280c315b41c88099200d006608a800100b6031400c85b7003a012c2a48fa080b706bc02d801b0a8a016c00e830500ba206403f86d70e39016e00e804b0032018402d85b70322045c000405b8096018404a805b0322039c4b0822880b7012c34a870b0bd619bc02d809702c604aa04ac12d0296043c1144091890a115419786f111a1017e6ca800080bb15fc04a805f00ba006c0bd81b1001e170c08a809080c301840c540958dce01741c48011012a11f41558efb092211542f880e50272111204ac1b10afe025204dc45508bd02560bd805d003606fc2e1800f012312ac0fc8b551d09016e0b7805b02e5018625e8161031d016e025805b00c1023e39e80b503d21cfa043cdc3081a01460438440803300642e9831d20523f9c01482b305d63d4a00ccfe700523c1c18e902905d63d8c08d82df02320572003c007013a00040cf8051056615d42da801900961be41648d7d048a32245c64051800e067c0284007818a00642db804b060e000404780510d2a1be415980070e161b343b9817a811f15540004051818a006402585b70d2a1c2c028800081070764041408b8b3e0abc2cd8168810b0304000407f804e0ae40f281e30342057203cc533011a01fc0b340778cfe258c016405180ee28e4028407794720212031c5b70316064402cc0f10001010e14e86930cde124c6b5402982ca007604480198002018c007802902ca006407880e303010066021800f00c6113c02c801d013a00a418881530b6a006407181650aea17140458dde80c70164188800f02ea038c0c440598086003c0ac8153005205943ab801d013a018c227855d000201641598b8d048a01dc0b5818880b300a40b2800f00c6113c0008575003a0274050845108a616842cc8199062614dc29288490642031402c82010d55018e01481650086003c0a98757003a0274184807905f620242d782af0566152404780010b6a138436386b50e1a360c031408f81361fcc06684ce80f300a40b28043001e05640a98757003a02741228001033e138403b909d0da61b4435c870f1b0628e40c44077849215b404d81bd019a1052031c57503023f240c74051a07e0662021c02905c216bc01481650eae0c246ea824901d202541974029801e010c18480510ada026c47986030692257401440518086007404e81f9000215d4028827302f10146000801d013a13842da84170312113c2e281630e16084c37180b913d5010e0218151003a) (ReplayFast.packedGroup 6 0x14c0bb817d0206042413e8277056e15ac47d401f803e028c2bf401f8146007c04d801f007e02cc05e803701fe019201bc42d0842038a00fc03f00d200bc0518071003e34fc03f804a803f007c0388069014600bc024803f084600dc2554065811a3aaa01bc307012e01942d48b8d016a01a4017826b04da1bb4063803718be0d1c5d3401f80460c1c6d9803f003e025c03285a905fa022c1a680bf039e1372045c197029d007e0388069014600bc01f801f009601fc6dd814e80ff022c11b8d0c80e300fc080810500fe149c038408b806e350a03fc10101ba3aaa038cb8d0b5201ba024cc5d06b634940248d26807f03540388023013a17b42f78281019e00fc00d80ff013d01c6011801b013a17bc7c4802300e201fc0f1805480ff02742f785ed01fe16c2011c0a5004501a6034806d812601ba034c0a30459019e0cd81a5029d00d6082803480af341c00b80a30b0a163469b402380ae008c649801f00ce01fc034806d1b56005a03fcdc3125101b60e88d2e80d3008c033801f039234aa033c4b100bf02b4002879e8047028c00b801f076200f401140578882005a00fc0a3003d00d606c8db11926043a00fcd3f1d8a350469c8dd3011631dc6d2839b086e069c37980fd045a007c065402380462e8c0f68d2a8047074401a8ba0800b003c00280fb00fe036c001400580fe036c00b807f014e01a406d80cf08c202c43aa8d77000a04dc06887850046044400a8083019a015c02f80670b6e064c34a870b0bea15d403640a7816601fc06d806901a202c4256802b019e0054053895b0152154c2f8856d015e11840c38d77041a168c18880bb009a161c2db810c817708341ce8cca815f02a42f6807f02720272054c0b3005601fc06d80a712b6033c1f88410814f01fc06d811908cd02860158023002a018c05482a9014215ba03fc07f005603bc004811c814310f4068407f8122008c01380150c4202cc0158dcf0b061462034c02b0166373c06f80d70166160c0138023002a047431080ba8077025c75640258c0a045c0194003802e000c03f8139027a04d40688007004a000c03e40258006005c02785ed00fe020c0858019015e009401d40318192028421a8342800701fc00b8139006201fc00180a716dd000e018800300fe041c03481130a2a2f1c5e28dd301162d82089c08f07bd01a60838017171e047c5bc80830216044c1658ba900d22f12083c09701922142001c03100fe041c08d8002814f049400b4003811e0f7c001809b085a2f12001cb8f00d6005c05382350bda17bc0018b8081370ecc757809a823f04d400b411b80fe046609c8016820f005c03f813900fe00c403587ff1702041c11f8b9e820f01ac00b87ff010608b428880a70bda17bc043810704fd014e0298b7a8087014c021411780a625f201dc053007500a6029802880f3014c03c411580a61cfa086c0530241038602980e081ef014c086400181ee0002054c0a90001044e029820a822327f4000410f80a627ca083c0531d3504160298e7a8203014c72f40ff9366000207ec7e7000103e6029873c81e3014c76e40ed80a64012074c0530f95038e322800081ab014c74a40d38d7e0002068c53b0001033602989968197014c44540c98a720002062d00b000103060298f3a81773b9400040b980a6375a05acfd5000102ae0298350814f3aa400040a59bb20002051cdb7000102862448000813b179c00040998bbe000204bc5fd000102562ed80008127174400040918b9e0002047c4830001023602981d28117014c156408780a60a9a042c053122101de029891480df179400040658bc60002027c5dd0001000e0008ee711f63d940f3813d07c217cc2ed80028063014c000803100ca01fc00b848f07c20f7c027835d00de17b42f785db054e006c1ec810b020a116c331807680df00040298e7b1b7d01660298a0a8063014c00080590062019403f801719aa004411d8085091e049409a83e107be315c416804f06ba0d1c68990051b7e175c2ed804f020a116c2c08eae80b301fc0188059010a01ba041c2ef000101be000805300ca08b411385cf004e07ac703848f0bda17bc153808f07c101660328085045a000402985390b9e00445a580171c0e17b42f785dd07c20f7c68e804f06ba144c076802d03c207ac047887d197a14cc4408605011a12e482c403380a60a9c1068cbc8063014c0008083046e032c03f8017090600c41778125026a14ec0198c51068e332c0538cc4806700040418237002e0f6403f82ef0216120c09a853b00361ec4065806f0c2e38b430c865700a608dc01d805903fe00ca018c00107b2005c03f820d049a3b9c0f181d503ea120c00d8083046e0a14065806f05de04d408586170c3e14ec3d886611c5a183c10e821f0546141c14880870a4a00c2043c2471936416c0dc40838002032c03f83d901063b9c3ff820d03aa078c1268ccf0506090c73c806e8107090c041408580020bbc00b40838002120c032801707c20f7c177807f08b60de4041822d1d8633ca041c001090601041ec801b0b9e14e475485ed0bde0a44082810b00ee01643d88038806700cc0eb865f04060a4c102407f800205542558c4880d70f64000406980a6029a02cc04d10d5005e00080590002005c6828001002e18f40008053002e325c0db80691e7a2fcc62f802f00d6))) (q (q (ReplayFast.packedGroup 5 0x33ca009c0110bda17bc07c80550056005400180ed00c5003600880030016003404d80b701da10841d380410002018c02a400d8bde17b400680f90001003600080110752000c006800b09de005c2c1851a8023000c2f7800d0bda002c00080f9002213bc01280170c76134a008c0110bda17bc00080f900160474009803519260072012c5ed0bde000c00080f9001a002c27780170a3d00462f685ef0006000407c809700160044078844100a2009452d8037002e0afc2248409084a147407240298122009e0308098804b01843cf402392921f8c014401987120de41c5800508c2115c00080e1005a09240028461000616bc06285ef01d1004e00c80128043050c0094011828a004a007c1390025003604a80128017013c0094005826a004a001c083002500060098061000a01ac001800100b6034c09c80310b4e008422f4003800a01ac106801b0006018404381170c0a32fc09780110d5e015430e8015001a003c5be80231e36130c6038cbb0186002a011c00500d6000c012400f802601841e687f8801b0014001811700d61814019801300c2051400483dc800b003c0098061000a016c06981350b4e0244068803d08bd001600980830006039c0028805132a16dc03e8901010a24b42508800800b12ac08b8087041a181466040038046009c001806b15ee001407d800d009a21ac29b888c801b004c25b8083007222b429b87b0800b004c01384b70046000c00286fd00d6083404184ab00f2332a002c01300c2118422b85af0b4e020c0ae80990bde0302001c027096e0184220800301f6118422a802f015a02c40598005095a373c022800c805f004c03084b70882000c07d84670046020c258802f01ea02340a4402f804612dc220800301f601842308455017a373c017814900860032017c441000603ec2308455017a373c0d3800c804f004c01184b700c2020c00d8037005e02e40408f3d0f3e00540138073029203ec0018b5702b900be00980370036018401184b7010600bc22f84670b5e03ec851800316ae142c2f880c0805f00bc07d8009000500de00d806100bd00be0308461004612dc01785ef018900be00980610722006c52d80830b46033405580530ed5008e25b808880270184009401f860e030200bc5ef0bda144470b81148027029400b809d00de17bc2d4803f073201a40178013084622e2009c0370146007c00980231a1900fe01b80570146005c210809a806f007c043402381ee237414e8076803f01b401b801f1e7a008c1838db305fa0ae402a4037803e3cf401f80ed019a03cc03a8dd4803f00fc00f80ed019a0c1c02c854700ce053c293814d014a) (ReplayFast.packedGroup 3 0x2c047845f06f2000c04c809308c2159c0068011816e02f4076807b0d3e023c0018099012602f42d48010801b00340478003013216a4049801b0dfa004600f8000801b002c047845f06f2000c04c809308c2159c00d806b000a0204075802d0dfa111c0ae80cd014100160058021000a1182005c0030b4e009a004c03b00ba000c04c85a70012117a001c0010022002c0018019000a119a001c011001a006c04b800b0026000c7ab80d507bd000e00980110bda17bc07c8055002a01ac0018017001a006c04b800b057e27ec04f8447067e12ac1ef8f3d008e15fc011800b003a26940a0402388ee1494011401d8472)) (q (ReplayFast.packedGroup 1 0xa4000800500110006005800100c2003c2304001801a000c0308001000e1fcc220400d8016000c047809908be159c230809306f200340088922801b) (ReplayFast.packedGroup 0 0x6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24157 : (runProg 6 (evenMask 217) (s24157,get4 s24157 0) p24157).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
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
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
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
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h47 h52 h56 h63 h64 h76 h84 h87 h90 h93 h106 h107 h109 h110 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u42 := (R u106 Z2136 106)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s24157 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4594 u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z884,(R (R Z5385 u90 90) u107 107),Z884,Z884⟩,⟨Z1951,Z6939,Z1951,Z1951⟩,(R u126 Z3306 126)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4933 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1128,Z5606,Z1128,Z1128⟩,⟨(R u106 (R u76 Z2281 76) 106),(R Z7322 u28 28),(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,Z3574⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R Z5095 u84 84),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨(R (R u93 Z1498 93) u125 125),(R (R Z5789 u107 107) u109 109),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7668 u40 40),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3877⟩,⟨⟨(R Z701 u110 110),Z5242,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u106 Z1746 106),(R Z6801 u40 40),(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R (R (R Z2874 u87 87) u117 117) u120 120),(R Z4264 u90 90)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4630 u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z942,Z5431,Z942,Z942⟩,⟨(R u71 Z2010 71),Z7018,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3372⟩,⟨⟨Z296,Z4991,Z296,Z296⟩,⟨(R u56 Z1202 56),Z5638,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u62 Z2356 62),(R Z7445 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3651⟩,⟨⟨(R u76 Z573 76),(R Z5132 u84 84),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1585,(R Z5818 u109 109),Z1585,Z1585⟩,⟨(R Z2664 u116 116),(R Z7727 u47 47),(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R Z4091 u109 109)⟩,⟨⟨(R u71 Z745 71),(R Z5279 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1788,(R Z6840 u28 28),Z1788,Z1788⟩,(R u57 Z2947 57),(R Z4340 u109 109)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4659 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u52 Z986 52),(R (R Z5473 u107 107) u109 109),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R Z2077 u120 120),(R Z7104 u47 47),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3441⟩,⟨⟨Z334,(R Z5038 u117 117),Z334,Z334⟩,⟨(R Z1312 u28 28),(R Z5678 u107 107),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R (R Z2479 u40 40) u47 47) u64 64),(R Z7519 u47 47),(R (R (R Z2479 u40 40) u47 47) u64 64),(R (R (R Z2479 u40 40) u47 47) u64 64)⟩,Z3762⟩,⟨⟨(R u76 Z590 76),(R (R Z5166 u84 84) u109 109),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1642,(R Z5858 u117 117),Z1642,Z1642⟩,⟨(R u56 (R u52 Z2684 52) 56),(R Z7765 u28 28),(R u56 (R u52 Z2684 52) 56),(R u56 (R u52 Z2684 52) 56)⟩,(R Z4144 u84 84)⟩,⟨⟨Z788,(R Z5308 u117 117),Z788,Z788⟩,⟨(R u52 Z1828 52),(R Z6871 u47 47),(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R u57 Z3022 57),Z4447⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4713 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1103,Z5497,Z1103,Z1103⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z7253 u28 28),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,Z3517⟩,⟨⟨(R u71 Z370 71),(R (R Z5073 u84 84) u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1389,(R Z5720 u107 107),Z1389,Z1389⟩,⟨(R u57 Z2512 57),(R Z7593 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3833⟩,⟨⟨Z653,(R Z5201 u90 90),Z653,Z653⟩,⟨(R u65 Z1694 65),Z6733,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7831 u47 47),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z4195⟩,⟨⟨(R u65 Z840 65),(R (R Z5354 u90 90) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1870 u116 116),Z6894,(R Z1870 u116 116),(R Z1870 u116 116)⟩,(R (R Z3119 u116 116) u122 122),(R Z4498 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4602 u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z909,(R (R Z5391 u90 90) u109 109),Z909,Z909⟩,⟨Z1963,Z6953,Z1963,Z1963⟩,Z3319⟩,⟨⟨Z263,(R (R Z4944 u90 90) u109 109),Z263,Z263⟩,⟨(R u7 Z1139 7),(R Z5620 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2285,(R Z7378 u40 40),Z2285,Z2285⟩,Z3614⟩,⟨⟨(R u76 Z477 76),(R Z5100 u84 84),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z5794 u107 107) u109 109),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u52 Z2619 52),(R (R Z7692 u28 28) u40 40),(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3881⟩,⟨⟨Z705,(R Z5249 u107 107),Z705,Z705⟩,⟨(R u106 Z1752 106),Z6809,(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u56 (R u52 Z2879 52) 56),(R (R Z4283 u90 90) u109 109)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4635 u109 109) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5439 u117 117),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u71 Z2018 71),(R (R Z7028 u40 40) u47 47),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3382⟩,⟨⟨(R u7 Z316 7),Z5000,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),Z5645,(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R u62 Z2368 62),Z7461,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3716⟩,⟨⟨(R u76 Z578 76),(R (R Z5139 u84 84) u107 107),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1614,(R (R Z5824 u109 109) u117 117),Z1614,Z1614⟩,⟨(R u52 Z2669 52),(R Z7740 u28 28),(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z4114⟩,⟨⟨(R u71 Z751 71),(R Z5285 u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1797,(R Z6851 u40 40),Z1797,Z1797⟩,(R u121 Z2957 121),(R Z4354 u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4668,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1054 93),(R (R Z5477 u107 107) u117 117),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R Z2081 u120 120),(R (R Z7164 u40 40) u47 47),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3452⟩,⟨⟨(R u7 Z339 7),(R Z5047 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1355,(R Z5685 u109 109),Z1355,Z1355⟩,⟨Z2488,Z7548,Z2488,Z2488⟩,Z3780⟩,⟨⟨(R u76 Z594 76),(R Z5173 u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1652,(R Z6337 u47 47),Z1652,Z1652⟩,⟨Z2738,(R Z7779 u47 47),Z2738,Z2738⟩,(R Z4162 u84 84)⟩,⟨⟨(R u76 Z797 76),(R (R Z5319 u90 90) u109 109),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u52 Z1838 52),(R Z6878 u47 47),(R u52 Z1838 52),(R u52 Z1838 52)⟩,(R u57 Z3032 57),(R Z4455 u117 117)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4904 u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1108,(R Z5589 u107 107),Z1108,Z1108⟩,⟨Z2198,(R Z7273 u40 40),Z2198,Z2198⟩,Z3530⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1393,(R Z5727 u109 109),Z1393,Z1393⟩,⟨(R u121 Z2535 121),(R Z7602 u47 47),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3858⟩,⟨⟨Z663,Z5210,Z663,Z663⟩,⟨(R u65 Z1701 65),(R Z6745 u47 47),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2815 126),(R (R Z7847 u40 40) u47 47),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4227⟩,⟨⟨(R u65 Z849 65),(R Z5358 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1919 u109 109),(R Z6898 u47 47),(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u62 Z3191 62),(R Z4519 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4614 u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z915 u90 90),(R (R Z5399 u90 90) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1974 u110 110),(R Z6972 u28 28),(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3333⟩,⟨⟨Z287,Z4954,Z287,Z287⟩,⟨(R u7 Z1146 7),(R Z5626 u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2304,(R Z7413 u28 28),Z2304,Z2304⟩,Z3618⟩,⟨⟨Z493,(R Z5120 u84 84),Z493,Z493⟩,⟨Z1553,(R Z5800 u107 107),Z1553,Z1553⟩,⟨Z2632,Z7698,Z2632,Z2632⟩,Z3885⟩,⟨⟨(R u7 Z716 7),Z5256,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u106 Z1756 106),(R Z6815 u47 47),(R u106 Z1756 106),(R u106 Z1756 106)⟩,(R u57 Z2933 57),(R (R Z4299 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4644 u109 109),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z971,Z5448,Z971,Z971⟩,⟨(R u71 Z2023 71),(R Z7058 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3413⟩,⟨⟨(R u71 Z320 71),(R (R Z5021 u107 107) u109 109),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1239 57),Z5656,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z7483 u47 47),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3733⟩,⟨⟨(R u76 Z582 76),(R Z5143 u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5833 u109 109) u117 117),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u52 Z2675 52),(R (R Z7749 u28 28) u40 40),(R u52 Z2675 52),(R u52 Z2675 52)⟩,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨Z768,(R Z5290 u109 109),Z768,Z768⟩,⟨(R Z1816 u107 107),(R Z6858 u40 40),(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4422⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4686,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1079,(R Z5483 u109 109),Z1079,Z1079⟩,⟨(R u57 Z2100 57),(R Z7210 u40 40),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3469⟩,⟨⟨(R u71 Z362 71),(R Z5060 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1365 u28 28),Z5693,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2498,(R Z7578 u28 28),Z2498,Z2498⟩,Z3806⟩,⟨⟨(R u76 Z598 76),(R (R Z5179 u84 84) u117 117),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1657,(R Z6673 u40 40),Z1657,Z1657⟩,⟨(R Z2744 u61 61),(R Z7791 u47 47),(R Z2744 u61 61),(R Z2744 u61 61)⟩,(R Z4170 u84 84)⟩,⟨⟨(R u76 Z803 76),(R Z5340 u90 90),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1851,Z6886,Z1851,Z1851⟩,(R u121 Z3048 121),(R Z4478 u107 107)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4910 u84 84),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1114,Z5593,Z1114,Z1114⟩,⟨Z2247,(R Z7286 u40 40),Z2247,Z2247⟩,Z3548⟩,⟨⟨(R u65 Z424 65),(R (R Z5083 u84 84) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u76 Z1439 76),Z5733,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u121 Z2548 121),(R Z7615 u47 47),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3863⟩,⟨⟨(R Z675 u30 30),Z5216,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1712,(R Z6761 u47 47),Z1712,Z1712⟩,Z2825,Z4235⟩,⟨⟨(R u65 Z856 65),(R Z5366 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1923 u109 109) u117 117),Z6923,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,(R u126 Z3208 126),Z4527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4624 u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z928,(R Z5406 u90 90),Z928,Z928⟩,⟨(R u7 Z1990 7),(R Z6995 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3352⟩,⟨⟨Z292,Z4964,Z292,Z292⟩,⟨Z1193,Z5632,Z1193,Z1193⟩,⟨(R (R Z2319 u47 47) u61 61),Z7428,(R (R Z2319 u47 47) u61 61),(R (R Z2319 u47 47) u61 61)⟩,Z3635⟩,⟨⟨(R u76 Z522 76),(R Z5127 u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u63 Z1571 63),(R (R Z5807 u107 107) u117 117),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R Z2660 u116 116),(R Z7715 u47 47),(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R Z4058 u90 90)⟩,⟨⟨(R u71 Z736 71),(R Z5264 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1765,(R Z6826 u47 47),Z1765,Z1765⟩,(R u57 Z2940 57),Z4319⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4654,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u52 Z977 52),Z5457,(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z2067,(R Z7072 u28 28),Z2067,Z2067⟩,Z3425⟩,⟨⟨(R u71 Z327 71),(R Z5030 u109 109),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5673 u107 107),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2467,(R Z7512 u28 28),Z2467,Z2467⟩,Z3739⟩,⟨⟨(R u76 Z586 76),(R (R Z5159 u84 84) u107 107),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1637,(R Z5843 u117 117),Z1637,Z1637⟩,⟨(R u52 Z2680 52),(R (R Z7759 u28 28) u40 40),(R u52 Z2680 52),(R u52 Z2680 52)⟩,(R Z4138 u84 84)⟩,⟨⟨(R Z780 u12 12),(R Z5299 u117 117),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u52 Z1821 52),Z6865,(R u52 Z1821 52),(R u52 Z1821 52)⟩,Z3018,(R Z4439 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4696 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1098 u30 30),(R Z5490 u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u106 Z2164 106),(R Z7245 u47 47),(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z3498⟩,⟨⟨(R u71 Z366 71),(R Z5066 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1379,(R Z5703 u117 117),Z1379,Z1379⟩,⟨(R Z2503 u110 110),(R Z7589 u28 28),(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3826⟩,⟨⟨(R u93 Z628 93),(R (R Z5188 u84 84) u117 117),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u1 Z1666 1),Z6720,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2780 62),(R Z7823 u40 40),(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R Z4182 u84 84)⟩,⟨⟨(R u1 Z817 1),(R Z5346 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1865 u116 116),Z6890,(R Z1865 u116 116),(R Z1865 u116 116)⟩,Z3103,Z4490⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4916 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1124,(R Z5600 u109 109),Z1124,Z1124⟩,⟨(R (R Z2264 u12 12) u42 42),Z7298,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,Z3566⟩,⟨⟨Z436,(R Z5090 u84 84),Z436,Z436⟩,⟨(R u93 Z1490 93),Z5741,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2585,Z7629,Z2585,Z2585⟩,Z3873⟩,⟨⟨Z680,(R Z5238 u107 107),Z680,Z680⟩,⟨(R u106 Z1740 106),(R Z6788 u40 40),(R u106 Z1740 106),(R u106 Z1740 106)⟩,(R u63 (R u56 Z2833 56) 63),(R Z4254 u90 90)⟩,⟨⟨Z875,(R Z5371 u90 90),Z875,Z875⟩,⟨(R Z1947 u40 40),(R Z6929 u47 47),(R Z1947 u40 40),(R Z1947 u40 40)⟩,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),Z4536⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4595 u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z885,(R (R (R Z5386 u90 90) u107 107) u117 117),Z885,Z885⟩,⟨Z1954,Z6940,Z1954,Z1954⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4935,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z5617 u107 107) u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u106 Z2282 106),Z7337,(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3575⟩,⟨⟨(R u76 Z467 76),(R Z5096 u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5790 u107 107) u109 109),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2611 u122 122),Z7669,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3878⟩,⟨⟨(R Z702 u110 110),(R Z5243 u117 117),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u106 Z1749 106),Z6806,(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R Z4266 u90 90)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4631 u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z943,(R Z5435 u109 109),Z943,Z943⟩,⟨(R u71 Z2012 71),(R Z7022 u40 40),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3373⟩,⟨⟨(R u7 Z302 7),(R Z4993 u107 107),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1203,(R Z5639 u117 117),Z1203,Z1203⟩,⟨(R u62 Z2358 62),(R Z7446 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3671⟩,⟨⟨(R u76 Z574 76),(R Z5133 u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u93 Z1591 93),(R (R Z5819 u109 109) u117 117),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2665,Z7729,Z2665,Z2665⟩,Z4103⟩,⟨⟨(R u71 Z746 71),(R Z5280 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1789,(R Z6841 u28 28),Z1789,Z1789⟩,(R (R u57 Z2948 57) u61 61),Z4343⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4660 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u52 Z989 52),(R Z5474 u107 107),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z2078,Z7112,Z2078,Z2078⟩,Z3443⟩,⟨⟨(R u7 Z335 7),Z5040,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5680 u109 109),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2480 u40 40) u64 64),(R (R Z7526 u28 28) u40 40),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3763⟩,⟨⟨(R u76 Z591 76),(R (R Z5167 u84 84) u109 109),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1643,(R Z5864 u117 117),Z1643,Z1643⟩,⟨(R u56 (R u52 Z2685 52) 56),(R (R Z7767 u28 28) u47 47),(R u56 (R u52 Z2685 52) 56),(R u56 (R u52 Z2685 52) 56)⟩,(R Z4147 u84 84)⟩,⟨⟨(R u76 Z791 76),(R Z5314 u90 90),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u52 Z1832 52),(R Z6874 u40 40),(R u52 Z1832 52),(R u52 Z1832 52)⟩,(R u63 (R u57 Z3029 57) 63),Z4450⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4714 u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1104,Z5501,Z1104,Z1104⟩,⟨(R (R u106 Z2186 106) u122 122),(R (R Z7254 u28 28) u47 47),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,Z3521⟩,⟨⟨(R u1 Z389 1),(R (R Z5075 u84 84) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1390,(R (R Z5721 u107 107) u117 117),Z1390,Z1390⟩,⟨(R u57 Z2518 57),(R (R Z7594 u28 28) u47 47),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3835⟩,⟨⟨Z654,(R Z5202 u90 90),Z654,Z654⟩,⟨(R u65 Z1695 65),(R Z6738 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 Z2789 62),(R (R Z7834 u40 40) u47 47),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z4203⟩,⟨⟨(R u65 Z843 65),(R (R Z5355 u90 90) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,Z6895,Z1871,Z1871⟩,(R Z3120 u122 122),Z4506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4603 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5393 u90 90) u109 109) u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1966,(R Z6956 u47 47),Z1966,Z1966⟩,Z3321⟩,⟨⟨Z267,(R Z4945 u90 90),Z267,Z267⟩,⟨(R u7 Z1141 7),(R (R Z5621 u107 107) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u76 Z2286 76),(R (R Z7389 u40 40) u47 47),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3615⟩,⟨⟨(R u106 (R u76 Z479 76) 106),(R Z5115 u84 84),(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨(R u126 Z1541 126),(R Z5796 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u52 Z2620 52),(R Z7693 u28 28),(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3882⟩,⟨⟨(R u7 Z707 7),(R Z5250 u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u106 Z1753 106),Z6811,(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R u56 Z2882 56),(R Z4291 u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4641 u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z967 u84 84),Z5443,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2019 71),(R Z7031 u47 47),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3384⟩,⟨⟨(R u7 Z317 7),Z5005,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1232 u87 87) u120 120),(R Z5648 u117 117),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),(R Z7469 u40 40),(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,Z3722⟩,⟨⟨(R u76 Z579 76),(R (R Z5140 u84 84) u109 109),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5826 u109 109),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u56 (R u52 Z2671 52) 56),(R Z7741 u28 28),(R u56 (R u52 Z2671 52) 56),(R u56 (R u52 Z2671 52) 56)⟩,Z4115⟩,⟨⟨Z758,(R Z5286 u109 109),Z758,Z758⟩,⟨(R Z1813 u107 107),(R Z6853 u47 47),(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u121 Z2961 121),Z4362⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4675,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1072 u87 87) u117 117),(R Z5479 u107 107),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R Z2082 u120 120),(R Z7167 u47 47),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3455⟩,⟨⟨(R u7 Z340 7),Z5049,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1358,Z5687,Z1358,Z1358⟩,⟨Z2489,(R (R Z7558 u40 40) u47 47),Z2489,Z2489⟩,Z3782⟩,⟨⟨(R u76 Z595 76),(R (R Z5174 u84 84) u117 117),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1653,(R Z6513 u40 40),Z1653,Z1653⟩,⟨(R Z2740 u61 61),Z7781,(R Z2740 u61 61),(R Z2740 u61 61)⟩,(R Z4163 u84 84)⟩,⟨⟨Z798,(R Z5321 u90 90),Z798,Z798⟩,⟨Z1845,(R Z6882 u47 47),Z1845,Z1845⟩,(R u57 Z3033 57),Z4462⟩⟩,⟨⟨⟨Z164,(R (R Z4905 u84 84) u90 90),Z164,Z164⟩,⟨Z1109,(R Z5590 u109 109),Z1109,Z1109⟩,⟨Z2204,Z7274,Z2204,Z2204⟩,Z3531⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5080 u84 84) u90 90) u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u76 Z1426 76),(R (R Z5728 u109 109) u117 117),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u121 Z2541 121),Z7604,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3859⟩,⟨⟨Z665,(R Z5213 u107 107),Z665,Z665⟩,⟨(R u65 Z1703 65),(R Z6754 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u126 Z2816 126),Z4230⟩,⟨⟨(R u65 Z851 65),(R (R Z5359 u90 90) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1920 u117 117),Z6900,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R Z4522 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4615 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5401 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1975 u110 110),Z6976,(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3335⟩,⟨⟨Z288,(R Z4958 u109 109),Z288,Z288⟩,⟨(R u7 Z1149 7),(R Z5627 u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2313,Z7416,Z2313,Z2313⟩,Z3619⟩,⟨⟨(R Z514 u12 12),(R Z5121 u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u63 Z1560 63),(R Z5802 u107 107),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2655,(R Z7700 u40 40),Z2655,Z2655⟩,Z3886⟩,⟨⟨(R u7 Z719 7),(R Z5260 u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1757,Z6817,Z1757,Z1757⟩,(R u57 Z2935 57),(R Z4306 u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4650,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z973,Z5449,Z973,Z973⟩,⟨Z2057,Z7059,Z2057,Z2057⟩,Z3415⟩,⟨⟨(R u71 Z322 71),(R Z5023 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5659 u117 117),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R (R Z2452 u107 107) u127 127),Z7490,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3735⟩,⟨⟨(R u76 Z583 76),(R Z5146 u84 84),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5838,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u56 (R u52 Z2677 52) 56),(R Z7750 u28 28),(R u56 (R u52 Z2677 52) 56),(R u56 (R u52 Z2677 52) 56)⟩,(R (R Z4128 u84 84) u90 90)⟩,⟨⟨Z773,Z5292,Z773,Z773⟩,⟨(R Z1817 u107 107),Z6859,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u62 (R u57 Z2966 57) 62),Z4424⟩⟩,⟨⟨⟨Z88,Z4687,Z88,Z88⟩,⟨Z1082,(R (R Z5484 u109 109) u117 117),Z1082,Z1082⟩,⟨(R u57 Z2102 57),(R Z7217 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3471⟩,⟨⟨(R u71 Z363 71),(R Z5061 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1369,(R Z5694 u117 117),Z1369,Z1369⟩,⟨Z2500,Z7579,Z2500,Z2500⟩,Z3808⟩,⟨⟨Z599,(R Z5181 u84 84),Z599,Z599⟩,⟨Z1658,(R (R Z6677 u40 40) u47 47),Z1658,Z1658⟩,⟨Z2772,(R Z7798 u40 40),Z2772,Z2772⟩,(R Z4171 u84 84)⟩,⟨⟨Z808,(R Z5341 u90 90),Z808,Z808⟩,⟨Z1855,Z6887,Z1855,Z1855⟩,(R u121 Z3059 121),(R Z4480 u107 107)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4913 u84 84) u109 109),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1115,(R Z5594 u117 117),Z1115,Z1115⟩,⟨Z2248,(R Z7287 u47 47),Z2248,Z2248⟩,Z3550⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5734 u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2560,(R (R Z7624 u40 40) u47 47),Z2560,Z2560⟩,Z3864⟩,⟨⟨(R Z676 u30 30),(R Z5218 u117 117),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1724,Z6768,Z1724,Z1724⟩,(R u56 Z2826 56),(R Z4240 u117 117)⟩,⟨⟨Z859,(R Z5367 u90 90),Z859,Z859⟩,⟨Z1924,Z6925,Z1924,Z1924⟩,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),Z4528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4626 u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z935,(R (R Z5408 u90 90) u117 117),Z935,Z935⟩,⟨(R u7 Z1993 7),(R (R Z6996 u28 28) u40 40),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3353⟩,⟨⟨Z293,Z4979,Z293,Z293⟩,⟨(R u56 Z1195 56),Z5633,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R Z2320 u61 61),(R Z7429 u40 40),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3642⟩,⟨⟨(R u76 Z525 76),(R (R Z5129 u84 84) u107 107),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1574 u29 29),(R Z5809 u107 107),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R Z2661 u116 116),Z7717,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4074⟩,⟨⟨(R u71 Z739 71),Z5266,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1767,(R Z6829 u28 28),Z1767,Z1767⟩,(R u57 Z2941 57),Z4322⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4655,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u52 Z980 52),Z5458,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z2069,Z7073,Z2069,Z2069⟩,Z3427⟩,⟨⟨(R u71 Z329 71),(R (R Z5032 u109 109) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5674 u107 107),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R (R (R Z2475 u40 40) u47 47) u64 64),Z7514,(R (R (R Z2475 u40 40) u47 47) u64 64),(R (R (R Z2475 u40 40) u47 47) u64 64)⟩,Z3756⟩,⟨⟨(R u76 Z587 76),(R (R Z5160 u84 84) u107 107),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1638,Z5845,Z1638,Z1638⟩,⟨(R u52 Z2681 52),(R (R (R Z7760 u28 28) u40 40) u47 47),(R u52 Z2681 52),(R u52 Z2681 52)⟩,(R Z4139 u84 84)⟩,⟨⟨Z782,Z5301,Z782,Z782⟩,⟨Z1822,(R Z6866 u47 47),Z1822,Z1822⟩,(R u63 (R u57 Z3019 57) 63),(R Z4440 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4702,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1100 u30 30),Z5492,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u106 Z2171 106),Z7247,(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3500⟩,⟨⟨(R u71 Z367 71),(R Z5067 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1381,(R (R Z5717 u107 107) u109 109),Z1381,Z1381⟩,⟨(R Z2504 u110 110),(R Z7590 u28 28),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3827⟩,⟨⟨(R u93 Z631 93),(R Z5193 u90 90),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u1 Z1672 1),Z6725,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2781 62),(R (R Z7824 u40 40) u47 47),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z4183 u84 84)⟩,⟨⟨(R u1 Z823 1),(R Z5347 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1866,(R Z6891 u28 28),Z1866,Z1866⟩,Z3104,Z4492⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4919 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1125,Z5601,Z1125,Z1125⟩,⟨(R (R Z2268 u12 12) u42 42),Z7300,(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,Z3568⟩,⟨⟨Z440,(R Z5091 u84 84),Z440,Z440⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z5743 u117 117),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2605,(R Z7631 u47 47),Z2605,Z2605⟩,Z3874⟩,⟨⟨Z683,(R Z5239 u109 109),Z683,Z683⟩,⟨Z1741,Z6793,Z1741,Z1741⟩,(R u63 (R u56 Z2834 56) 63),(R Z4255 u90 90)⟩,⟨⟨Z877,(R (R (R Z5382 u90 90) u107 107) u109 109),Z877,Z877⟩,⟨(R Z1948 u40 40),Z6932,(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R Z4539 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4598 u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z887,(R (R Z5388 u90 90) u107 107),Z887,Z887⟩,⟨Z1957,(R Z6941 u40 40),Z1957,Z1957⟩,Z3317⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4940 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5618 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u106 (R u76 Z2283 76) 106),Z7352,(R u106 (R u76 Z2283 76) 106),(R u106 (R u76 Z2283 76) 106)⟩,Z3611⟩,⟨⟨(R u106 (R u76 Z470 76) 106),(R Z5097 u84 84),(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z5791 u107 107) u109 109),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R (R Z2612 u116 116) u122 122),(R (R Z7679 u40 40) u47 47),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3879⟩,⟨⟨(R Z703 u110 110),Z5245,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1750,Z6807,Z1750,Z1750⟩,(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R Z4278 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4632 u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z958,Z5436,Z958,Z958⟩,⟨(R u71 Z2013 71),(R Z7024 u47 47),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3375⟩,⟨⟨(R u7 Z305 7),(R Z4994 u109 109),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1229 u84 84) u87 87),Z5641,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u62 Z2362 62),(R Z7449 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3675⟩,⟨⟨(R u76 Z575 76),(R (R Z5134 u84 84) u117 117),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5821 u109 109),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u56 (R u52 Z2667 52) 56),(R Z7734 u28 28),(R u56 (R u52 Z2667 52) 56),(R u56 (R u52 Z2667 52) 56)⟩,Z4104⟩,⟨⟨(R u71 Z748 71),(R (R Z5281 u107 107) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1790,(R (R Z6843 u28 28) u40 40),Z1790,Z1790⟩,(R u121 Z2955 121),Z4351⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4666,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1023,(R Z5475 u107 107),Z1023,Z1023⟩,⟨(R Z2079 u120 120),(R Z7153 u40 40),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3446⟩,⟨⟨(R u7 Z336 7),(R Z5043 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1341,(R Z5681 u109 109),Z1341,Z1341⟩,⟨Z2485,(R Z7534 u40 40),Z2485,Z2485⟩,Z3776⟩,⟨⟨(R u76 Z592 76),(R (R Z5170 u84 84) u109 109),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1649,Z5977,Z1649,Z1649⟩,⟨Z2731,(R Z7777 u40 40),Z2731,Z2731⟩,(R (R Z4154 u84 84) u107 107)⟩,⟨⟨(R u76 Z795 76),(R Z5315 u90 90),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1833,(R (R Z6875 u40 40) u47 47),Z1833,Z1833⟩,(R u63 (R u57 Z3030 57) 63),Z4451⟩⟩,⟨⟨⟨Z141,(R Z4715 u117 117),Z141,Z141⟩,⟨Z1105,(R Z5504 u117 117),Z1105,Z1105⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z7258,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3527⟩,⟨⟨(R u1 Z392 1),(R (R Z5076 u84 84) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1391,(R Z5723 u107 107),Z1391,Z1391⟩,⟨(R u57 Z2524 57),(R Z7596 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3837⟩,⟨⟨Z657,(R (R Z5204 u90 90) u117 117),Z657,Z657⟩,⟨(R u65 Z1698 65),(R Z6743 u40 40),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 Z2790 62),(R Z7837 u47 47),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z4211⟩,⟨⟨(R u65 Z845 65),(R Z5356 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1879,(R Z6896 u40 40),Z1879,Z1879⟩,(R (R Z3121 u116 116) u122 122),Z4508⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4604 u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5395 u90 90) u109 109),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1971 u110 110),(R Z6961 u28 28),(R Z1971 u110 110),(R Z1971 u110 110)⟩,Z3322⟩,⟨⟨Z268,(R Z4946 u90 90),Z268,Z268⟩,⟨(R u7 Z1143 7),(R Z5623 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u76 Z2287 76),(R Z7392 u47 47),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3616⟩,⟨⟨(R u106 (R u76 Z481 76) 106),(R (R Z5118 u84 84) u107 107),(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨(R u126 Z1542 126),(R Z5797 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u52 Z2623 52),(R (R Z7694 u28 28) u47 47),(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3883⟩,⟨⟨(R u7 Z710 7),Z5251,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1754,Z6812,Z1754,Z1754⟩,(R u56 (R u52 Z2885 52) 56),(R Z4294 u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4642 u109 109),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R Z5445 u107 107),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u71 Z2021 71),(R Z7050 u47 47),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3385⟩,⟨⟨(R u71 Z318 71),Z5006,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z5654 u107 107),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R (R Z2449 u107 107) u109 109),Z7470,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,Z3725⟩,⟨⟨(R u76 Z580 76),(R Z5141 u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5828 u109 109) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u56 (R u52 Z2672 52) 56),(R (R Z7743 u28 28) u40 40),(R u56 (R u52 Z2672 52) 56),(R u56 (R u52 Z2672 52) 56)⟩,Z4116⟩,⟨⟨Z761,(R Z5287 u109 109),Z761,Z761⟩,⟨Z1814,Z6855,Z1814,Z1814⟩,(R u121 Z2962 121),Z4363⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4679 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1076,(R Z5481 u109 109),Z1076,Z1076⟩,⟨Z2083,Z7195,Z2083,Z2083⟩,Z3456⟩,⟨⟨(R u7 Z342 7),(R Z5052 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1363 u28 28),(R Z5689 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2490,(R Z7568 u28 28),Z2490,Z2490⟩,Z3801⟩,⟨⟨(R u76 Z596 76),(R Z5176 u84 84),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1655,(R (R Z6549 u28 28) u40 40),Z1655,Z1655⟩,⟨(R Z2741 u61 61),Z7786,(R Z2741 u61 61),(R Z2741 u61 61)⟩,(R Z4166 u84 84)⟩,⟨⟨Z800,(R Z5322 u90 90),Z800,Z800⟩,⟨Z1848,Z6884,Z1848,Z1848⟩,(R u57 Z3034 57),Z4464⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4906 u84 84),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1112,Z5591,Z1112,Z1112⟩,⟨(R Z2212 u47 47),(R Z7275 u47 47),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3533⟩,⟨⟨(R u65 Z421 65),(R (R Z5081 u84 84) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1427,(R Z5730 u109 109),Z1427,Z1427⟩,⟨(R u121 Z2542 121),(R Z7613 u40 40),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3860⟩,⟨⟨Z667,(R Z5214 u109 109),Z667,Z667⟩,⟨(R u65 Z1704 65),Z6757,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u126 Z2818 126),Z4231⟩,⟨⟨(R u65 Z853 65),(R Z5361 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1921 u109 109) u117 117),Z6918,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,(R u126 Z3201 126),(R Z4523 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4616 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z917,(R Z5403 u90 90),Z917,Z917⟩,⟨(R Z1976 u110 110),Z6986,(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z3341⟩,⟨⟨Z290,Z4959,Z290,Z290⟩,⟨Z1182,(R (R Z5628 u109 109) u117 117),Z1182,Z1182⟩,⟨(R (R Z2316 u47 47) u61 61),(R Z7420 u47 47),(R (R Z2316 u47 47) u61 61),(R (R Z2316 u47 47) u61 61)⟩,Z3620⟩,⟨⟨(R Z515 u12 12),(R Z5122 u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u63 Z1562 63),(R (R Z5803 u107 107) u117 117),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2658,(R Z7713 u40 40),Z2658,Z2658⟩,Z3898⟩,⟨⟨(R u7 Z722 7),Z5261,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u106 Z1758 106),Z6822,(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R u57 Z2936 57),(R Z4307 u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4651,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u52 Z974 52),(R Z5450 u117 117),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z2058,(R Z7063 u40 40),Z2058,Z2058⟩,Z3422⟩,⟨⟨(R u71 Z324 71),(R Z5024 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1276 121),Z5661,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),(R Z7491 u28 28),(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,Z3737⟩,⟨⟨(R u76 Z584 76),(R (R (R Z5157 u84 84) u107 107) u109 109),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1633,(R Z5839 u117 117),Z1633,Z1633⟩,⟨(R u56 (R u52 Z2678 52) 56),(R (R Z7751 u28 28) u47 47),(R u56 (R u52 Z2678 52) 56),(R u56 (R u52 Z2678 52) 56)⟩,(R Z4130 u84 84)⟩,⟨⟨Z774,(R Z5294 u117 117),Z774,Z774⟩,⟨Z1818,Z6863,Z1818,Z1818⟩,(R u62 (R u57 Z2970 57) 62),Z4427⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4688,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1088,(R Z5486 u109 109),Z1088,Z1088⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7224 u47 47),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3472⟩,⟨⟨(R u71 Z364 71),(R Z5062 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1372,Z5696,Z1372,Z1372⟩,⟨(R Z2501 u110 110),(R Z7583 u40 40),(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3809⟩,⟨⟨(R Z620 u29 29),(R (R Z5183 u84 84) u117 117),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1659,(R Z6705 u47 47),Z1659,Z1659⟩,⟨(R u62 (R u56 Z2774 56) 62),Z7799,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,(R Z4172 u84 84)⟩,⟨⟨Z811,(R (R Z5344 u90 90) u109 109),Z811,Z811⟩,⟨Z1857,Z6888,Z1857,Z1857⟩,Z3071,(R Z4482 u109 109)⟩⟩,⟨⟨⟨Z194,(R Z4914 u84 84),Z194,Z194⟩,⟨Z1118,Z5596,Z1118,Z1118⟩,⟨Z2250,Z7293,Z2250,Z2250⟩,Z3563⟩,⟨⟨(R u65 Z428 65),(R (R Z5086 u84 84) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u93 Z1485 93),Z5736,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u52 Z2573 52),(R Z7626 u40 40),(R u52 Z2573 52),(R u52 Z2573 52)⟩,Z3866⟩,⟨⟨(R Z677 u30 30),Z5220,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z1734 u42 42),Z6780,(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u63 (R u56 Z2827 56) 63),Z4247⟩,⟨⟨Z864,(R Z5368 u90 90),Z864,Z864⟩,⟨Z1931,Z6926,Z1931,Z1931⟩,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),Z4532⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4627 u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z938,(R Z5410 u90 90),Z938,Z938⟩,⟨(R u7 Z1996 7),Z7003,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3355⟩,⟨⟨Z294,(R Z4983 u109 109),Z294,Z294⟩,⟨(R u56 Z1197 56),(R Z5634 u117 117),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R Z2321 u47 47) u61 61),Z7437,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,Z3645⟩,⟨⟨Z531,(R (R Z5130 u84 84) u109 109),Z531,Z531⟩,⟨(R u93 Z1580 93),(R (R Z5812 u107 107) u117 117),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2662 u116 116),(R Z7723 u40 40),(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R Z4086 u107 107)⟩,⟨⟨(R u71 Z740 71),(R (R Z5277 u107 107) u109 109),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1770,Z6830,Z1770,Z1770⟩,(R u57 Z2945 57),Z4324⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4656,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z982,(R Z5460 u117 117),Z982,Z982⟩,⟨Z2071,(R Z7077 u40 40),Z2071,Z2071⟩,Z3428⟩,⟨⟨(R u71 Z331 71),(R Z5034 u109 109),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5675 u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2477 u47 47) u64 64),(R Z7517 u40 40),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,Z3759⟩,⟨⟨(R u76 Z588 76),(R (R Z5163 u84 84) u107 107),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1640,(R Z5848 u117 117),Z1640,Z1640⟩,⟨(R u52 Z2682 52),(R (R Z7762 u28 28) u40 40),(R u52 Z2682 52),(R u52 Z2682 52)⟩,(R Z4140 u84 84)⟩,⟨⟨(R u76 Z785 76),(R Z5303 u117 117),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u52 Z1826 52),Z6868,(R u52 Z1826 52),(R u52 Z1826 52)⟩,(R u57 Z3020 57),Z4443⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4703,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1101 u30 30),Z5494,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u106 Z2177 106),(R Z7248 u28 28),(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3503⟩,⟨⟨(R u71 Z368 71),(R Z5068 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1386,(R Z5718 u107 107),Z1386,Z1386⟩,⟨(R Z2506 u110 110),(R Z7591 u28 28),(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3829⟩,⟨⟨(R Z647 u109 109),(R Z5195 u90 90),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u65 Z1689 65),(R Z6728 u47 47),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z7827 u47 47),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,(R Z4184 u84 84)⟩,⟨⟨(R u1 Z825 1),(R (R Z5348 u90 90) u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1868 u116 116),Z6892,(R Z1868 u116 116),(R Z1868 u116 116)⟩,Z3116,Z4494⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4921 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1126,Z5602,Z1126,Z1126⟩,⟨(R u106 Z2279 106),(R Z7302 u40 40),(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3570⟩,⟨⟨Z446,(R (R Z5093 u84 84) u107 107),Z446,Z446⟩,⟨(R (R u93 Z1496 93) u125 125),Z5745,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R (R Z2607 u116 116) u122 122),Z7636,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3875⟩,⟨⟨Z689,Z5240,Z689,Z689⟩,⟨(R u106 Z1743 106),Z6795,(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R u63 Z2836 63),(R Z4262 u90 90)⟩,⟨⟨Z879,(R (R Z5383 u90 90) u107 107),Z879,Z879⟩,⟨Z1949,(R Z6936 u28 28),Z1949,Z1949⟩,(R u126 Z3302 126),Z4546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4599 u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z897,(R (R Z5390 u90 90) u109 109),Z897,Z897⟩,⟨Z1962,Z6948,Z1962,Z1962⟩,Z3318⟩,⟨⟨Z247,(R Z4941 u90 90),Z247,Z247⟩,⟨(R u7 Z1137 7),(R Z5619 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u106 (R u76 Z2284 76) 106),Z7369,(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,Z3613⟩,⟨⟨(R u106 Z473 106),(R (R Z5098 u84 84) u117 117),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R (R Z5792 u107 107) u109 109) u117 117),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2613,(R Z7690 u28 28),Z2613,Z2613⟩,Z3880⟩,⟨⟨(R Z704 u110 110),Z5247,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1751,(R Z6808 u28 28),Z1751,Z1751⟩,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R Z4282 u90 90) u109 109)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4634 u109 109) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z964 u84 84) u87 87),Z5438,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u71 Z2016 71),Z7026,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3376⟩,⟨⟨(R u7 Z308 7),Z4996,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z5643 u117 117),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u62 Z2364 62),Z7454,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3677⟩,⟨⟨(R u76 Z576 76),(R Z5136 u84 84),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1606,(R Z5823 u109 109),Z1606,Z1606⟩,⟨(R u52 Z2668 52),(R Z7737 u28 28),(R u52 Z2668 52),(R u52 Z2668 52)⟩,(R Z4107 u117 117)⟩,⟨⟨(R u71 Z749 71),(R Z5283 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1792,(R Z6847 u28 28),Z1792,Z1792⟩,(R u121 Z2956 121),Z4352⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4667,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1044 u29 29),(R Z5476 u107 107),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z2080 u120 120),(R Z7155 u47 47),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3451⟩,⟨⟨(R u7 Z337 7),Z5045,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1353,(R (R Z5683 u109 109) u117 117),Z1353,Z1353⟩,⟨Z2486,(R Z7547 u40 40),Z2486,Z2486⟩,Z3778⟩,⟨⟨(R u76 Z593 76),(R Z5172 u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1650,Z6001,Z1650,Z1650⟩,⟨Z2735,Z7778,Z2735,Z2735⟩,(R (R Z4159 u84 84) u109 109)⟩,⟨⟨(R u76 Z796 76),(R Z5316 u90 90),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u52 Z1834 52),(R Z6877 u40 40),(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R u63 (R u57 Z3031 57) 63),Z4452⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4716 u117 117),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1106,Z5587,Z1106,Z1106⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R Z7262 u47 47),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,Z3528⟩,⟨⟨(R u1 Z398 1),(R (R Z5077 u84 84) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1392,(R Z5726 u109 109),Z1392,Z1392⟩,⟨(R u57 Z2525 57),Z7598,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3854⟩,⟨⟨Z661,(R Z5206 u90 90),Z661,Z661⟩,⟨(R u65 Z1700 65),Z6744,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2792 62),(R (R Z7843 u40 40) u47 47),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R Z4223 u109 109)⟩,⟨⟨(R u65 Z847 65),(R Z5357 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1898,Z6897,Z1898,Z1898⟩,(R (R Z3123 u116 116) u122 122),(R Z4518 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4607 u107 107) u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5397 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1972 u110 110),Z6965,(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z3326⟩,⟨⟨Z269,(R (R Z4948 u90 90) u117 117),Z269,Z269⟩,⟨(R u7 Z1145 7),(R Z5625 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u76 Z2288 76),Z7404,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3617⟩,⟨⟨(R u106 Z484 106),(R (R Z5119 u84 84) u109 109),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u126 Z1546 126),(R (R Z5798 u107 107) u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2625,(R Z7696 u28 28),Z2625,Z2625⟩,Z3884⟩,⟨⟨(R u7 Z713 7),(R Z5254 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u106 Z1755 106),(R Z6813 u40 40),(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R (R u56 (R Z2902 u40 40) 56) u64 64),(R Z4295 u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4643 u109 109),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z969 u87 87),Z5447,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u71 Z2022 71),Z7054,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3412⟩,⟨⟨(R u71 Z319 71),Z5010,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1235,(R Z5655 u109 109),Z1235,Z1235⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),(R Z7471 u47 47),(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,Z3729⟩,⟨⟨(R u76 Z581 76),(R Z5142 u84 84),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5830 u109 109),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u56 (R u52 Z2673 52) 56),(R (R Z7745 u28 28) u47 47),(R u56 (R u52 Z2673 52) 56),(R u56 (R u52 Z2673 52) 56)⟩,(R Z4123 u84 84)⟩,⟨⟨Z762,(R (R Z5288 u109 109) u117 117),Z762,Z762⟩,⟨(R Z1815 u107 107),Z6856,(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R u121 Z2963 121),Z4364⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4680 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1077,(R Z5482 u109 109),Z1077,Z1077⟩,⟨(R u57 Z2095 57),(R Z7199 u47 47),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3458⟩,⟨⟨(R u71 Z361 71),(R Z5058 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1364 u28 28),Z5691,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2497,(R Z7573 u40 40),Z2497,Z2497⟩,Z3803⟩,⟨⟨(R u76 Z597 76),(R Z5178 u84 84),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1656,Z6597,Z1656,Z1656⟩,⟨(R Z2743 u61 61),(R Z7790 u40 40),(R Z2743 u61 61),(R Z2743 u61 61)⟩,(R Z4168 u84 84)⟩,⟨⟨(R u76 Z802 76),(R (R Z5323 u90 90) u117 117),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1849,Z6885,Z1849,Z1849⟩,(R u121 Z3046 121),Z4470⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4909 u84 84),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1113,Z5592,Z1113,Z1113⟩,⟨Z2242,(R (R Z7284 u40 40) u47 47),Z2242,Z2242⟩,Z3534⟩,⟨⟨(R u65 Z422 65),(R (R Z5082 u84 84) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u76 Z1430 76),Z5732,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u121 Z2547 121),Z7614,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3861⟩,⟨⟨Z670,Z5215,Z670,Z670⟩,⟨Z1706,(R Z6759 u40 40),Z1706,Z1706⟩,(R (R Z2821 u117 117) u120 120),Z4232⟩,⟨⟨(R u65 Z854 65),(R (R Z5365 u90 90) u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z6922 u28 28),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,(R u126 Z3203 126),(R Z4524 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4623 u109 109),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z926,(R (R Z5404 u90 90) u117 117),Z926,Z926⟩,⟨Z1977,Z6991,Z1977,Z1977⟩,Z3351⟩,⟨⟨Z291,Z4960,Z291,Z291⟩,⟨(R u56 Z1191 56),(R Z5630 u109 109),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R (R Z2318 u47 47) u61 61),Z7427,(R (R Z2318 u47 47) u61 61),(R (R Z2318 u47 47) u61 61)⟩,Z3633⟩,⟨⟨(R Z518 u12 12),(R Z5125 u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u63 Z1563 63),(R Z5805 u107 107),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2659,Z7714,Z2659,Z2659⟩,(R Z4052 u84 84)⟩,⟨⟨(R u71 Z733 71),Z5262,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1761,Z6823,Z1761,Z1761⟩,(R u57 Z2939 57),(R Z4308 u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4652,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z976,Z5452,Z976,Z976⟩,⟨Z2061,Z7068,Z2061,Z2061⟩,Z3424⟩,⟨⟨(R u71 Z326 71),(R Z5027 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1277 121),(R (R Z5672 u107 107) u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2454,Z7500,Z2454,Z2454⟩,Z3738⟩,⟨⟨(R u76 Z585 76),(R (R Z5158 u84 84) u107 107),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1634,Z5841,Z1634,Z1634⟩,⟨(R u56 (R u52 Z2679 52) 56),(R Z7753 u28 28),(R u56 (R u52 Z2679 52) 56),(R u56 (R u52 Z2679 52) 56)⟩,(R Z4132 u84 84)⟩,⟨⟨(R Z779 u12 12),Z5296,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1820,(R Z6864 u40 40),Z1820,Z1820⟩,(R u62 (R u57 Z2972 57) 62),(R Z4434 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4695 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1097 u30 30),Z5488,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7243 u40 40),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3489⟩,⟨⟨(R u71 Z365 71),(R (R Z5065 u84 84) u109 109),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1375,Z5700,Z1375,Z1375⟩,⟨(R Z2502 u110 110),(R Z7588 u28 28),(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3823⟩,⟨⟨Z621,(R Z5185 u84 84),Z621,Z621⟩,⟨(R u1 Z1663 1),Z6713,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2777 62),(R Z7808 u40 40),(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R (R Z4176 u84 84) u117 117)⟩,⟨⟨(R u1 Z814 1),(R Z5345 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1862,Z6889,Z1862,Z1862⟩,(R (R Z3094 u28 28) u64 64),(R Z4483 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4915 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1123,(R Z5599 u107 107),Z1123,Z1123⟩,⟨Z2259,(R Z7297 u28 28),Z2259,Z2259⟩,Z3564⟩,⟨⟨(R u65 Z431 65),(R Z5089 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u93 Z1487 93),(R Z5739 u117 117),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u52 Z2576 52),(R Z7627 u47 47),(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3868⟩,⟨⟨Z679,Z5235,Z679,Z679⟩,⟨(R Z1736 u42 42),Z6782,(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u63 (R u56 Z2830 56) 63),Z4248⟩,⟨⟨Z873,(R (R Z5369 u90 90) u117 117),Z873,Z873⟩,⟨(R Z1945 u40 40),(R Z6927 u40 40),(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),Z4535⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4628 u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z940,(R (R Z5413 u90 90) u117 117),Z940,Z940⟩,⟨(R u71 Z2007 71),(R Z7017 u40 40),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3357⟩,⟨⟨Z295,Z4984,Z295,Z295⟩,⟨(R u56 Z1200 56),Z5636,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u62 Z2351 62),(R Z7439 u40 40),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3647⟩,⟨⟨(R Z545 u107 107),(R Z5131 u84 84),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u93 Z1582 93),(R Z5817 u109 109),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2663 u116 116),(R (R Z7724 u40 40) u47 47),(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R Z4087 u107 107)⟩,⟨⟨(R u71 Z742 71),(R Z5278 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1773,(R Z6834 u40 40),Z1773,Z1773⟩,(R u57 Z2946 57),(R Z4334 u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4658 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u52 Z983 52),Z5462,(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z2074,(R Z7097 u28 28),Z2074,Z2074⟩,Z3430⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z5036,(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5676 u107 107) u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R (R Z2478 u40 40) u47 47) u64 64),Z7518,(R (R (R Z2478 u40 40) u47 47) u64 64),(R (R (R Z2478 u40 40) u47 47) u64 64)⟩,Z3760⟩,⟨⟨(R u76 Z589 76),(R (R Z5165 u84 84) u109 109),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1641,Z5855,Z1641,Z1641⟩,⟨(R u56 (R u52 Z2683 52) 56),(R (R Z7763 u28 28) u47 47),(R u56 (R u52 Z2683 52) 56),(R u56 (R u52 Z2683 52) 56)⟩,(R Z4142 u84 84)⟩,⟨⟨Z787,Z5305,Z787,Z787⟩,⟨Z1827,(R Z6869 u40 40),Z1827,Z1827⟩,(R u57 Z3021 57),Z4446⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4704,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1102 u30 30),(R Z5495 u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R Z7252 u28 28) u40 40),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,Z3505⟩,⟨⟨(R u71 Z369 71),(R Z5071 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1388,(R Z5719 u107 107),Z1388,Z1388⟩,⟨Z2507,(R (R Z7592 u28 28) u40 40),Z2507,Z2507⟩,Z3830⟩,⟨⟨Z652,(R Z5196 u90 90),Z652,Z652⟩,⟨(R u65 Z1692 65),Z6731,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7829,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,(R Z4191 u90 90)⟩,⟨⟨(R u1 Z827 1),(R Z5352 u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1869 u116 116),Z6893,(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R (R Z3118 u116 116) u122 122),Z4495⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4931,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1127,Z5603,Z1127,Z1127⟩,⟨(R u106 Z2280 106),(R Z7317 u47 47),(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3572⟩,⟨⟨Z457,(R (R Z5094 u84 84) u109 109),Z457,Z457⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z5748 u117 117),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R (R Z2608 u116 116) u122 122),Z7661,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3876⟩,⟨⟨(R Z700 u110 110),Z5241,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1744,(R Z6796 u28 28),Z1744,Z1744⟩,(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R Z4263 u90 90)⟩,⟨⟨Z882,(R (R Z5384 u90 90) u107 107),Z882,Z882⟩,⟨(R Z1950 u40 40),Z6937,(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R u126 Z3303 126),(R (R Z4590 u107 107) u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24157 ok24157)
