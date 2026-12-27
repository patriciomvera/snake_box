import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s36464 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 819740903416971292) (lf 7453223278585886048278) (lf 90117)) (node (lf 126455045701766) (lf 954848888547131420) (lf 126455045701766) (lf 126455045701766)) (node (lf 8043708269824413548682) (lf 900819988146356278) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 663601) (lf 1130514568285077542) (lf 663601) (lf 663601))) (node (node (lf 1269899) (lf 1116987274916986924) (lf 8560081973902582349860) (lf 1269899)) (node (lf 516143) (lf 136347495333928) (lf 516143) (lf 516143)) (node (lf 1008921229187940496) (lf 900825485704495168) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2056413) (lf 747678904554258440) (lf 2056413) (lf 2056413))) (node (node (lf 12013756563) (lf 9060728890) (lf 936857586492899398) (lf 12013756563)) (node (lf 16644571321) (lf 94565113954348) (lf 16644571321) (lf 16644571321)) (node (lf 9224371956382669815962) (lf 981901274113589332) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162407) (lf 127555697704968) (lf 3162407) (lf 3162407))) (node (node (lf 253979) (lf 1117015860944044043) (lf 253979) (lf 253979)) (node (lf 46734412161093) (lf 7114014772) (lf 46734412161093) (lf 46734412161093)) (node (lf 65427854647335) (lf 1130496974353940492) (lf 65427854647335) (lf 65427854647335)) (node (lf 3490125) (lf 7453376395475658784780) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597573) (lf 85771235967004) (lf 8560145016600784257046) (lf 1597573)) (node (lf 1400875) (lf 8265042150715703230492) (lf 1400875) (lf 1400875)) (node (lf 130306155323595) (lf 1035927976967716918) (lf 130306155323595) (lf 130306155323595)) (node (lf 2023635) (lf 1130512369932877872) (lf 2023635) (lf 2023635))) (node (node (lf 112711552966797) (lf 119856096297012) (lf 855785095410728998) (lf 112711552966797)) (node (lf 3691421747) (lf 123151745237032) (lf 3691421747) (lf 3691421747)) (node (lf 1531287650685190164) (lf 9150566950839874437184) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 17248821441) (lf 855766396733407240) (lf 17248821441) (lf 17248821441))) (node (node (lf 954848892909928580) (lf 954873081225707592) (lf 7674755369545411149892) (lf 954848892909928580)) (node (lf 34638576148527) (lf 1116987273641410604) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825498701903) (lf 1035947769519194202) (lf 69825498701903) (lf 69825498701903)) (node (lf 3375413) (lf 1044946171204288520) (lf 3375413) (lf 3375413))) (node (node (lf 999903581552459926) (lf 9329164394) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 56630151028807) (lf 1035937872303685684) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500755017) (lf 1130507970007253012) (lf 66527500755017) (lf 66527500755017)) (node (lf 3318163) (lf 6272586620770541846548) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409392645) (lf 109960223064104) (lf 828753601236353050) (lf 1409392645)) (node (lf 59926403964965) (lf 8265123215508996046876) (lf 59926403964965) (lf 59926403964965)) (node (lf 1695823) (lf 1035937872303685690) (lf 1695823) (lf 1695823)) (node (lf 8523800679) (lf 1130511271360757822) (lf 8523800679) (lf 8523800679))) (node (node (lf 1302667) (lf 954863185621057590) (lf 8560081977201117233194) (lf 1302667)) (node (lf 65425170161703) (lf 1035937872303685672) (lf 65425170161703) (lf 65425170161703)) (node (lf 2023575) (lf 8486457146985404858440) (lf 2023575) (lf 2023575)) (node (lf 3547567) (lf 792723697592205320) (lf 3547567) (lf 3547567))) (node (node (lf 50031738724379) (lf 1008918473160097803) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691421881) (lf 9150503889449974857772) (lf 106115691421881) (lf 106115691421881)) (node (lf 17248821471) (lf 137999850315814) (lf 17248821471) (lf 17248821471)) (node (lf 3211583) (lf 8191020978444014092300) (lf 3211583) (lf 3211583))) (node (node (lf 2886000675) (lf 85770363011100) (lf 2886000675) (lf 2886000675)) (node (lf 57729796874309) (lf 1117012562409111604) (lf 57729796874309) (lf 57729796874309)) (node (lf 7181459531) (lf 1130514567211335702) (lf 7181459531) (lf 7181459531)) (node (lf 3424633) (lf 8560036929110215540756) (lf 3424633) (lf 3424633)))) (node (node (node (lf 581639) (lf 94567328546860) (lf 8191264180520473935898) (lf 581639)) (node (lf 130303739076749) (lf 918828887084204072) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972615) (lf 1035947767908483130) (lf 14966972615) (lf 14966972615)) (node (lf 136905775456441) (lf 666609712007053320) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5436219409) (lf 109960491499578) (lf 7453340386469849055280) (lf 5436219409)) (node (lf 105015642841239) (lf 1035947767908483112) (lf 105015642841239) (lf 105015642841239)) (node (lf 1794139) (lf 8265096220299510841420) (lf 1794139) (lf 1794139)) (node (lf 3293455) (lf 101166478606344) (lf 3293455) (lf 3293455))) (node (node (lf 1946378261) (lf 1117009265149542484) (lf 1946378261) (lf 1946378261)) (node (lf 6644342851) (lf 94566456573996) (lf 6644342851) (lf 6644342851)) (node (lf 15906709701) (lf 138000520839176) (lf 15906709701) (lf 15906709701)) (node (lf 3260743) (lf 7305658327697637818380) (lf 3260743) (lf 3260743))) (node (node (lf 29139809902597) (lf 1035913683047710748) (lf 29139809902597) (lf 29139809902597)) (node (lf 1044949476249747652) (lf 1035927976698921014) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1040491) (lf 1130525562596212762) (lf 1040491) (lf 1040491)) (node (lf 3408255) (lf 7305793440084505690132) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 548871) (lf 900805696441352220) (lf 8191102048734865047574) (lf 548871)) (node (lf 26940786663461) (lf 85769020981276) (lf 26940786663461) (lf 26940786663461)) (node (lf 981897982089117834) (lf 8043699250522946633782) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1657384043480219696) (lf 101166479269930) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 24740957921293) (lf 9060171828) (lf 999900283352629284) (lf 24740957921293)) (node (lf 3288703017) (lf 900819985864507432) (lf 3288703017) (lf 3288703017)) (node (lf 14698586323) (lf 8265060184905422045248) (lf 14698586323) (lf 14698586323)) (node (lf 2105533) (lf 882786895388639240) (lf 2105533) (lf 2105533))) (node (node (lf 46731190509587) (lf 918839882200645643) (lf 999910180299456586) (lf 46731190509587)) (node (lf 32439015923739) (lf 7084369473998944649260) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832853149) (lf 9150593983432754987092) (lf 14832853149) (lf 14832853149)) (node (lf 3309863) (lf 936853181466918920) (lf 3309863) (lf 3309863))) (node (node (lf 2080595991) (lf 126452897759334) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289283) (lf 918839882200645684) (lf 117111747289283) (lf 117111747289283)) (node (lf 128108608413863) (lf 1130512367516958732) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391829) (lf 6124994653782087483412) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1597575) (lf 85771236130844) (lf 8560172038198548529174) (lf 1597575)) (node (lf 58827831861283) (lf 7822338307344378200092) (lf 58827831861283) (lf 58827831861283)) (node (lf 130306155323589) (lf 1116992771602710582) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056371) (lf 1130525564072607792) (lf 2056371) (lf 2056371))) (node (node (lf 7527046286980976582794) (lf 9060565044) (lf 936849888703545382) (lf 7527046286980976582794)) (node (lf 3959840787) (lf 8456192040) (lf 3959840787) (lf 3959840787)) (node (lf 117112149942421) (lf 1008911878103760960) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195139) (lf 936831191234035720) (lf 3195139) (lf 3195139))) (node (node (lf 3691241495) (lf 1008916276754251848) (lf 8560289157077627813956) (lf 3691241495)) (node (lf 96114251527134608856825886) (lf 8043645201829859950636) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 105785658228184424664121374) (lf 1035951066711900256) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3506485) (lf 5534689831825006821388) (lf 3506485) (lf 3506485))) (node (node (lf 237585) (lf 85765396955164) (lf 237585) (lf 237585)) (node (lf 12027736546106338197510) (lf 1008918473160097844) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8121032745) (lf 1130517865612050452) (lf 8121032745) (lf 8121032745)) (node (lf 3490145) (lf 7453178241490100633620) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630683653) (lf 119856096297000) (lf 7453250302382673575962) (lf 4630683653)) (node (lf 11068532859376786292748) (lf 981870489130188828) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 663631) (lf 981896874993221690) (lf 663631) (lf 663631)) (node (lf 2040055) (lf 1130525565012131902) (lf 2040055) (lf 2040055))) (node (node (lf 1695903) (lf 1008906381418037302) (lf 7453340383171314171946) (lf 1695903)) (node (lf 11437512784544503578646) (lf 954875276826345512) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1108007568218308758) (lf 981894677043822664) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3227913) (lf 936838887815544840) (lf 3227913) (lf 3227913))) (node (node (lf 85232590831888008332066826) (lf 112157300195339) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 141300197744817) (lf 954857686116761644) (lf 141300197744817) (lf 141300197744817)) (node (lf 1859683) (lf 138003608412254) (lf 1859683) (lf 1859683)) (node (lf 3350935) (lf 7674521151578461880332) (lf 3350935) (lf 3350935))) (node (node (lf 11476967587) (lf 7822194192156302082076) (lf 11476967587) (lf 11476967587)) (node (lf 12101532530700077023300) (lf 1117015860944044084) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 109412288167125515646877738) (lf 1130493676758532122) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3539321) (lf 7674638249566820237332) (lf 3539321) (lf 3539321)))) (node (node (node (lf 2751537157) (lf 864785690750451723) (lf 7453232293481722200100) (lf 2751537157)) (node (lf 8707709976289488486540) (lf 1035922479140667432) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53331750395977) (lf 1035951066443415610) (lf 53331750395977) (lf 53331750395977)) (node (lf 17249018041) (lf 747674506507681800) (lf 17249018041) (lf 17249018041))) (node (node (lf 114361021636748) (lf 116557561364538) (lf 8191264192615101841456) (lf 114361021636748)) (node (lf 7010591510958326464662) (lf 1035951066443415592) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 50033349713947) (lf 8486484170782192386124) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277079) (lf 101166881308680) (lf 3277079) (lf 3277079))) (node (node (lf 1279038238836817932) (lf 1008926172627337306) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 5570650179) (lf 918834384642424884) (lf 5570650179) (lf 5570650179)) (node (lf 129757943185604) (lf 138001460477960) (lf 129757943185604) (lf 129757943185604)) (node (lf 3457353) (lf 7453250294686092181516) (lf 3457353) (lf 3457353))) (node (node (lf 11611185285) (lf 7084369465202851627036) (lf 11611185285) (lf 11611185285)) (node (lf 58829979623499) (lf 7379562420672666271798) (lf 58829979623499) (lf 58829979623499)) (node (lf 843855) (lf 138001058660388) (lf 843855) (lf 843855)) (node (lf 85770966892555) (lf 7674737328758622568468) (lf 85770966892555) (lf 85770966892555))))) (node (node (node (node (lf 286739) (lf 954848891969896476) (lf 855785094336987158) (lf 286739)) (node (lf 57727649128487) (lf 7822284264148849655836) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535388921869) (lf 8265096208204882935862) (lf 44535388921869) (lf 44535388921869)) (node (lf 974899) (lf 1130512369530224682) (lf 974899) (lf 974899))) (node (node (lf 80999653353768227677749252) (lf 105562444922932) (lf 828755801064947750) (lf 80999653353768227677749252)) (node (lf 91880723694654925561987088) (lf 1008906378532012072) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1728707) (lf 8265096213702441074752) (lf 1728707) (lf 1728707)) (node (lf 1153058959399813308) (lf 999880487445102600) (lf 1153058959399813308) (lf 1153058959399813308))) (node (node (lf 46731190509573) (lf 1035933476740448320) (lf 7305793463174249873470) (lf 46731190509573)) (node (lf 11585104749883086422042) (lf 8043600165833586163756) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14832804045) (lf 1117009263874359380) (lf 14832804045) (lf 14832804045)) (node (lf 3162411) (lf 936856480001851400) (lf 3162411) (lf 3162411))) (node (node (lf 6375596055) (lf 1117019160754192486) (lf 6375596055) (lf 6375596055)) (node (lf 14295834821) (lf 1035933474257109044) (lf 14295834821) (lf 14295834821)) (node (lf 1044962122311188646) (lf 1130525561656688652) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3539285) (lf 7231799298206673846292) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1335443) (lf 3489988619) (lf 8560181045397803286550) (lf 1335443)) (node (lf 90068884532267569981440010) (lf 9150503880653881835548) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121509793800333) (lf 981890277923356730) (lf 121509793800333) (lf 121509793800333)) (node (lf 1126035161941164210) (lf 138001998348358) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 647179) (lf 136348770959412) (lf 7305793449980110340134) (lf 647179)) (node (lf 1387172460461703204) (lf 1008911876090232872) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 990909030104334484) (lf 1116998269160849472) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3285391) (lf 855768595756695560) (lf 3285391) (lf 3285391))) (node (node (lf 819742003734659206) (lf 109958276907019) (lf 8191291228506517274698) (lf 819742003734659206)) (node (lf 105565935550622) (lf 7527172396562072010796) (lf 105565935550622) (lf 105565935550622)) (node (lf 14967070927) (lf 1117015861346893920) (lf 14967070927) (lf 14967070927)) (node (lf 3424567) (lf 6272559594774731063308) (lf 3424567) (lf 3424567))) (node (node (lf 6510092317) (lf 900805692213231644) (lf 6510092317) (lf 6510092317)) (node (lf 8486430125394151096454) (lf 981901273039798324) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257865) (lf 1130494776001740822) (lf 15638257865) (lf 15638257865)) (node (lf 3285391) (lf 7674584206371291693076) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221601413) (lf 126450682626059) (lf 909828290133966874) (lf 13221601413)) (node (lf 130304007577771) (lf 1008892086894460956) (lf 130304007577771) (lf 130304007577771)) (node (lf 6375989319) (lf 1117004865827602490) (lf 6375989319) (lf 6375989319)) (node (lf 2023607) (lf 1130525565414785092) (lf 2023607) (lf 2023607))) (node (node (lf 139277) (lf 100062672109579) (lf 8191264189316566958122) (lf 139277)) (node (lf 101717107957911) (lf 1117004865827602472) (lf 101717107957911) (lf 101717107957911)) (node (lf 1843401) (lf 9150593976835685220424) (lf 1843401) (lf 1843401)) (node (lf 3244301) (lf 101166210138120) (lf 3244301) (lf 3244301))) (node (node (lf 120407194837147) (lf 112158642372619) (lf 120407194837147) (lf 120407194837147)) (node (lf 9445602264933595545776) (lf 981879283881033772) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1859747) (lf 137998641561608) (lf 1859747) (lf 1859747)) (node (lf 3522881) (lf 7305604284502109274124) (lf 3522881) (lf 3522881))) (node (node (lf 12013854883) (lf 819740897712701468) (lf 12013854883) (lf 12013854883)) (node (lf 128106595147973) (lf 136347495776308) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315742765) (lf 1130500273828397082) (lf 7315742765) (lf 7315742765)) (node (lf 3391869) (lf 891813891221798932) (lf 3391869) (lf 3391869)))) (node (node (node (lf 4899282953) (lf 954857688331354156) (lf 7305676355290286866468) (lf 4899282953)) (node (lf 3288719399) (lf 105557411659816) (lf 3288719399) (lf 3288719399)) (node (lf 5436416017) (lf 126450951569466) (lf 5436416017) (lf 5436416017)) (node (lf 1040507) (lf 855760899175186440) (lf 1040507) (lf 1040507))) (node (node (lf 1812127763) (lf 126452897726522) (lf 909831590682116158) (lf 1812127763)) (node (lf 9076653869361651826838) (lf 126452293746728) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765696388194831515674) (lf 8486511192379956658252) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3293467) (lf 936845484885409800) (lf 3293467) (lf 3293467))) (node (node (lf 121506572181645) (lf 1117012563684425818) (lf 121506572181645) (lf 121506572181645)) (node (lf 14161584323) (lf 100062672109620) (lf 14161584323) (lf 14161584323)) (node (lf 129757942939812) (lf 138002668584968) (lf 129757942939812) (lf 129757942939812)) (node (lf 3244363) (lf 8560081960708442816524) (lf 3244363) (lf 3244363))) (node (node (lf 56628540153895) (lf 8043600157037493141532) (lf 56628540153895) (lf 56628540153895)) (node (lf 99740291179273090748661770) (lf 8486367065097252634678) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7181492303) (lf 1130517866685792292) (lf 7181492303) (lf 7181492303)) (node (lf 123154362793995) (lf 8560199058696801173524) (lf 123154362793995) (lf 123154362793995))))) (node (node (node (node (lf 1106053) (lf 1008892084880637963) (lf 936849887629803542) (lf 1106053)) (node (lf 57727112224777) (lf 864776897476165660) (lf 57727112224777) (lf 57727112224777)) (node (lf 12249124497688531386436) (lf 8486484158687564480566) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 679987) (lf 1130531061228175402) (lf 679987) (lf 679987))) (node (node (lf 95118293082253) (lf 116553870114827) (lf 7305703377987562766374) (lf 95118293082253)) (node (lf 11879678096) (lf 105557411708968) (lf 11879678096) (lf 11879678096)) (node (lf 1744981) (lf 954868682575216704) (lf 1744981) (lf 1744981)) (node (lf 8523604031) (lf 747680004065902600) (lf 8523604031) (lf 8523604031))) (node (node (lf 85771907383428) (lf 1116998270033264704) (lf 7674755366246876266558) (lf 85771907383428)) (node (lf 1564735) (lf 900814488306401324) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 1008926170412744794) (lf 1826911) (lf 1826911)) (node (lf 3309867) (lf 936857579513495560) (lf 3309867) (lf 3309867))) (node (node (lf 14966579355) (lf 136348770959466) (lf 14966579355) (lf 14966579355)) (node (lf 13758931077) (lf 918844280247222324) (lf 13758931077) (lf 13758931077)) (node (lf 1908841) (lf 1130496974890811412) (lf 1908841) (lf 1908841)) (node (lf 3490139) (lf 8191029990041315360788) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1089541) (lf 9328607272) (lf 8560226081394077073430) (lf 1089541)) (node (lf 1417261) (lf 8486457122796149047324) (lf 1417261) (lf 1417261)) (node (lf 8707800064226900869260) (lf 1116998268757737530) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023543) (lf 114361558278224) (lf 2023543) (lf 2023543))) (node (node (lf 1187979) (lf 864791188308672523) (lf 8191264187117543702566) (lf 1187979)) (node (lf 1499191) (lf 918844280247222312) (lf 1499191) (lf 1499191)) (node (lf 2023647) (lf 918844282260521032) (lf 2023647) (lf 2023647)) (node (lf 3416479) (lf 936833390257324040) (lf 3416479) (lf 3416479))) (node (node (lf 172041) (lf 109960223506504) (lf 172041) (lf 172041)) (node (lf 12819284126) (lf 900814491930394668) (lf 12819284126) (lf 12819284126)) (node (lf 6510338129) (lf 16845283336) (lf 6510338129) (lf 6510338129)) (node (lf 3440955) (lf 7231790286609372577804) (lf 3440955) (lf 3440955))) (node (node (lf 10625756967207314882576) (lf 1008892084880736284) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 40136939708425) (lf 1117009263874179124) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742795) (lf 138001058545686) (lf 7315742795) (lf 7315742795)) (node (lf 3391859) (lf 7010510426915794632724) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1105927) (lf 136348502523944) (lf 7674728324857902694426) (lf 1105927)) (node (lf 97318390243469) (lf 85770363551772) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448519) (lf 116555346772026) (lf 14027448519) (lf 14027448519)) (node (lf 206716307161204) (lf 1130517869235929162) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 3288473609) (lf 100064014286859) (lf 882806693846089776) (lf 3288473609)) (node (lf 101717107859607) (lf 116555346772008) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711950549) (lf 1117002666804592712) (lf 16711950549) (lf 16711950549)) (node (lf 3162383) (lf 936839987327189000) (lf 3162383) (lf 3162383))) (node (node (lf 981871590655615114) (lf 1035944471588290644) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1153027620096901296) (lf 1008900882987483180) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15638225093) (lf 137999044263944) (lf 15638225093) (lf 15638225093)) (node (lf 3342661) (lf 7305649320498383061004) (lf 3342661) (lf 3342661))) (node (node (lf 8338730055520019054755) (lf 918820090991247388) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027399365) (lf 900819985864540214) (lf 14027399365) (lf 14027399365)) (node (lf 1941709) (lf 1130511268944838682) (lf 1941709) (lf 1941709)) (node (lf 3506557) (lf 1044936278552674324) (lf 3506557) (lf 3506557)))) (node (node (node (lf 221195) (lf 1008900880973791243) (lf 828759099465662500) (lf 221195)) (node (lf 4228243499) (lf 119852807651368) (lf 4228243499) (lf 4228243499)) (node (lf 8265082710607389065360) (lf 136347898544186) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2056411) (lf 936825693675814920) (lf 2056411) (lf 2056411))) (node (node (lf 14161191059) (lf 7114014731) (lf 936856486981271620) (lf 14161191059)) (node (lf 136352328261814) (lf 864785690750517292) (lf 136352328261814) (lf 136352328261814)) (node (lf 9224371956933029675210) (lf 1035940071595622476) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178785) (lf 108863999754248) (lf 3178785) (lf 3178785))) (node (node (lf 990895282651873420) (lf 1035951068926492768) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 15235342531) (lf 109955995090996) (lf 15235342531) (lf 15235342531)) (node (lf 57731273252903) (lf 1130485979237498892) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375437) (lf 936849886958714892) (lf 3375437) (lf 3375437))) (node (node (lf 88859811120685952419553286) (lf 819740902544556060) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 120410416455883) (lf 7822320307239519846454) (lf 120410416455883) (lf 120410416455883)) (node (lf 893009) (lf 138001058676774) (lf 893009) (lf 893009)) (node (lf 774704907143184412) (lf 7010456384819777716246) (lf 774704907143184412) (lf 774704907143184412)))))) (node (node (node (node (node (lf 155653) (lf 85765799510027) (lf 828753600967917590) (lf 155653)) (node (lf 1035927981061849222) (lf 981870486714007580) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 927853687049044106) (lf 9150485880549023481910) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7315726417) (lf 1130517866820010022) (lf 7315726417) (lf 7315726417))) (node (node (lf 1400971) (lf 94566456066059) (lf 855785095276511268) (lf 1400971)) (node (lf 1450033) (lf 8456142888) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 9150485886046581620800) (lf 1728595) (lf 1728595)) (node (lf 2056381) (lf 792714901499052040) (lf 2056381) (lf 2056381))) (node (node (lf 14161240211) (lf 8456192011) (lf 999907981276201030) (lf 14161240211)) (node (lf 34638576115755) (lf 1116987273641361452) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101305051) (lf 981901275455766612) (lf 15101305051) (lf 15101305051)) (node (lf 3211559) (lf 882809985133166600) (lf 3211559) (lf 3211559))) (node (node (lf 253975) (lf 123154363039840) (lf 253975) (lf 253975)) (node (lf 97926090784102505085681668) (lf 136347495383092) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108608643271) (lf 1130500272888872972) (lf 128108608643271) (lf 128108608643271)) (node (lf 3178833) (lf 8191264172823892541452) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1138823) (lf 1116978478555529244) (lf 7305793441184017317910) (lf 1138823)) (node (lf 58826892337187) (lf 8486403079600620503068) (lf 58826892337187) (lf 58826892337187)) (node (lf 114912724082829) (lf 1035927978309894198) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023603) (lf 1130514568956166192) (lf 2023603) (lf 2023603))) (node (node (lf 6346382602072256233604) (lf 123154631229492) (lf 882806693175001126) (lf 6346382602072256233604)) (node (lf 3959857203) (lf 126450682773544) (lf 3959857203) (lf 3959857203)) (node (lf 14295916741) (lf 981890280339488832) (lf 14295916741) (lf 14295916741)) (node (lf 141303889002688) (lf 882787994900283400) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 116558702747780) (lf 954873081494143048) (lf 8560199085085080240196) (lf 116558702747780)) (node (lf 69823216705591) (lf 94566456180780) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364451407) (lf 1117012562409242714) (lf 69825364451407) (lf 69825364451407)) (node (lf 3391797) (lf 999913472794427400) (lf 3391797) (lf 3391797))) (node (node (lf 253981) (lf 136348502573176) (lf 253981) (lf 253981)) (node (lf 12027628456416746422278) (lf 109958276907060) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 66527500754985) (lf 1130511268542185492) (lf 66527500754985) (lf 66527500754985)) (node (lf 3342687) (lf 828747003763834900) (lf 3342687) (lf 3342687)))) (node (node (node (lf 2483134469) (lf 116553870016519) (lf 7305658335394219212826) (lf 2483134469)) (node (lf 26941055082509) (lf 8486484144393913319452) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465227) (lf 109958276907066) (lf 5436465227) (lf 5436465227)) (node (lf 8523800631) (lf 1130512370872401982) (lf 8523800631) (lf 8523800631))) (node (node (lf 1695883) (lf 954863185889493046) (lf 891813892698193962) (lf 1695883)) (node (lf 65425170161687) (lf 109958276907048) (lf 65425170161687) (lf 65425170161687)) (node (lf 14967005383) (lf 954873079279550536) (lf 14967005383) (lf 14967005383)) (node (lf 3383707) (lf 101166075904008) (lf 3383707) (lf 3383707))) (node (node (lf 50031738740763) (lf 1008918476045942860) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691421873) (lf 918828890439909420) (lf 106115691421873) (lf 106115691421873)) (node (lf 15101305041) (lf 138000118751274) (lf 15101305041) (lf 15101305041)) (node (lf 3244351) (lf 8559955859918876213260) (lf 3244351) (lf 3244351))) (node (node (lf 3422904355) (lf 774704901304713244) (lf 3422904355) (lf 3422904355)) (node (lf 44535120437257) (lf 119855223881780) (lf 44535120437257) (lf 44535120437257)) (node (lf 7181459499) (lf 1130517865746268182) (lf 7181459499) (lf 7181459499)) (node (lf 3449251) (lf 7453250299084138692628) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1237127) (lf 819749699509993516) (lf 8560226083593100328986) (lf 1237127)) (node (lf 6936768500368374268044) (lf 954857684640038952) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 999913480378728646) (lf 119853881704506) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 16712130745) (lf 675616911396012040) (lf 16712130745) (lf 16712130745))) (node (node (lf 11879456909) (lf 112155286781963) (lf 8191210149419573297200) (lf 11879456909)) (node (lf 100617327796375) (lf 119853881704488) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232909905995) (lf 954875278302806092) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326223) (lf 855777391849848840) (lf 3326223) (lf 3326223))) (node (node (lf 1946378253) (lf 116557293273172) (lf 1946378253) (lf 1946378253)) (node (lf 5033746499) (lf 100059450884148) (lf 5033746499) (lf 5033746499)) (node (lf 15906709669) (lf 12348989448) (lf 15906709669) (lf 15906709669)) (node (lf 3293511) (lf 7453232280287582666764) (lf 3293511) (lf 3293511))) (node (node (lf 88253503491431971867082756) (lf 85769020932124) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1663051) (lf 100062672142390) (lf 1663051) (lf 1663051)) (node (lf 876623) (lf 1130494776941264932) (lf 876623) (lf 876623)) (node (lf 3441023) (lf 7453367392674450538516) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 155659) (lf 900805696709787676) (lf 7453250300183650320406) (lf 155659)) (node (lf 22542605918217) (lf 1116978477548388380) (lf 22542605918217) (lf 22542605918217)) (node (lf 1679437) (lf 8265060179407863906358) (lf 1679437) (lf 1679437)) (node (lf 974965) (lf 138001058709546) (lf 974965) (lf 974965))) (node (node (lf 24740957888517) (lf 3892740107) (lf 1044936279626416164) (lf 24740957888517)) (node (lf 4362477613) (lf 918834384642424872) (lf 4362477613) (lf 4362477613)) (node (lf 14295916739) (lf 918839884214009920) (lf 14295916739) (lf 14295916739)) (node (lf 1941725) (lf 891794094777597960) (lf 1941725) (lf 1941725))) (node (node (lf 3557007381) (lf 1008911876090232839) (lf 1044946176573243466) (lf 3557007381)) (node (lf 11585104751532957909034) (lf 7379517379178834346028) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101305045) (lf 1008922873220038740) (lf 15101305045) (lf 15101305045)) (node (lf 3326247) (lf 1044939574134423560) (lf 3326247) (lf 3326247))) (node (node (lf 4228112411) (lf 126450951569419) (lf 4228112411) (lf 4228112411)) (node (lf 13758931139) (lf 954868679756480564) (lf 13758931139) (lf 13758931139)) (node (lf 127008828350631) (lf 1130514566540247052) (lf 127008828350631) (lf 127008828350631)) (node (lf 3424597) (lf 6272568606372032331796) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1204363) (lf 94567328481320) (lf 7453376400973216923670) (lf 1204363)) (node (lf 90067113590792198824411146) (lf 8265060165114212745244) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724033677) (lf 900825483422728250) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859795) (lf 1130531061630828592) (lf 1859795) (lf 1859795))) (node (node (lf 7527046286980775231620) (lf 7113965579) (lf 999900283486847014) (lf 7527046286980775231620)) (node (lf 12282388643) (lf 900825483422728232) (lf 12282388643) (lf 12282388643)) (node (lf 14832804037) (lf 1035933475868033088) (lf 14832804037) (lf 14832804037)) (node (lf 3219847) (lf 999881586956746760) (lf 3219847) (lf 3219847))) (node (node (lf 10256632915856606773254) (lf 1008916277022687304) (lf 7674755370644922777670) (lf 10256632915856606773254)) (node (lf 96114251527134608588390430) (lf 8486367059599694495788) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 12913288357932668928030) (lf 1035951068054077536) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3522869) (lf 5682263784414951669772) (lf 3522869) (lf 3522869))) (node (node (lf 532509) (lf 819740897712603164) (lf 532509) (lf 532509)) (node (lf 15503794375) (lf 112157300195380) (lf 15503794375) (lf 15503794375)) (node (lf 7047028777) (lf 1130525562193559572) (lf 7047028777) (lf 7047028777)) (node (lf 3514795) (lf 7674539170375017906196) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630814725) (lf 123154362794024) (lf 7453277323980437848090) (lf 4630814725)) (node (lf 11068532859376786243596) (lf 8486511165991677591580) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5302214727) (lf 1008918473160097850) (lf 5302214727) (lf 5302214727)) (node (lf 16712130743) (lf 1130531062570352702) (lf 16712130743) (lf 16712130743))) (node (node (lf 927828394321723526) (lf 1035927979182309430) (lf 7453367404769078444074) (lf 927828394321723526)) (node (lf 11437512780695877238806) (lf 981896874993221672) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1843413) (lf 981894678385999944) (lf 1843413) (lf 1843413)) (node (lf 3326217) (lf 1044925280483049480) (lf 3326217) (lf 3326217))) (node (node (lf 85232590957989897477251082) (lf 112159515033676) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115557171377) (lf 954857687458938924) (lf 106115557171377) (lf 106115557171377)) (node (lf 6913024035) (lf 137998104625160) (lf 6913024035) (lf 6913024035)) (node (lf 3408193) (lf 6272586616372495335436) (lf 3408193) (lf 3408193))) (node (node (lf 12013838499) (lf 8043555121041219354652) (lf 12013838499) (lf 12013838499)) (node (lf 12101532530700077006856) (lf 123153758814260) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1941613) (lf 1130494776270176282) (lf 1941613) (lf 1941613)) (node (lf 3187075) (lf 8560081965106489327636) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4899020805) (lf 900814492534374444) (lf 7674593222366639472676) (lf 4899020805)) (node (lf 8707709974640019669132) (lf 94565113888808) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436448841) (lf 123152416636986) (lf 5436448841) (lf 5436448841)) (node (lf 16712016057) (lf 765688905285599240) (lf 16712016057) (lf 16712016057))) (node (node (lf 1204243) (lf 119852807700491) (lf 8560199074089963962416) (lf 1204243)) (node (lf 9076653869361651925158) (lf 123152416636968) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765696389844703002698) (lf 981896876067078220) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3293463) (lf 855780690384781320) (lf 3293463) (lf 3293463))) (node (node (lf 86322065875085) (lf 1035947770391609434) (lf 86322065875085) (lf 86322065875085)) (node (lf 6644392003) (lf 954863182198259764) (lf 6644392003) (lf 6644392003)) (node (lf 129757943185572) (lf 138001863180296) (lf 129757943185572) (lf 129757943185572)) (node (lf 3490121) (lf 8560054939110678544396) (lf 3490121) (lf 3490121))) (node (node (lf 94569074278532) (lf 7379517370382741323804) (lf 94569074278532) (lf 94569074278532)) (node (lf 58829979639883) (lf 7822284278442500816950) (lf 58829979639883) (lf 58829979639883)) (node (lf 1040463) (lf 1130507971080994852) (lf 1040463) (lf 1040463)) (node (lf 100064886702087) (lf 8560181044298291658772) (lf 100064886702087) (lf 100064886702087))))) (node (node (node (node (lf 548883) (lf 954848892238331932) (lf 882806692101259286) (lf 548883)) (node (lf 57727112241161) (lf 8043645193033766928412) (lf 57727112241161) (lf 57727112241161)) (node (lf 42336231399437) (lf 954863183674900534) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007699) (lf 1130514568553513002) (lf 1007699) (lf 1007699))) (node (node (lf 81000833945388945089052676) (lf 109960223064116) (lf 7305676356389798494246) (lf 81000833945388945089052676)) (node (lf 106114751766673) (lf 1035927976698888232) (lf 106114751766673) (lf 106114751766673)) (node (lf 1728659) (lf 8486457142587358347328) (lf 1728659) (lf 1728659)) (node (lf 8523800671) (lf 1044916484389896200) (lf 8523800671) (lf 8523800671))) (node (node (lf 46732801187861) (lf 105560230330379) (lf 7674728344649111994430) (lf 46732801187861)) (node (lf 12953559213) (lf 819749697295401004) (lf 12953559213) (lf 12953559213)) (node (lf 14832803997) (lf 116556689129556) (lf 14832803997) (lf 14832803997)) (node (lf 3195179) (lf 999906875724562440) (lf 3195179) (lf 3195179))) (node (node (lf 6375858207) (lf 126452293746699) (lf 6375858207) (lf 6375858207)) (node (lf 13490495621) (lf 105560230330420) (lf 13490495621) (lf 13490495621)) (node (lf 9076843046387410583718) (lf 1130485979774369812) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359067) (lf 7305586274501646270484) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1597587) (lf 9328558120) (lf 7674755344256643710998) (lf 1597587)) (node (lf 11544125578) (lf 918820094346887196) (lf 11544125578) (lf 11544125578)) (node (lf 130305886822541) (lf 1008911876090232890) (lf 130305886822541) (lf 130305886822541)) (node (lf 991349) (lf 111063023394890) (lf 991349) (lf 991349))) (node (node (lf 385055) (lf 9060728884) (lf 7674728331454972461094) (lf 385055)) (node (lf 1387172460461703188) (lf 1035933474257109032) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1728711) (lf 7822338331533634011208) (lf 1728711) (lf 1728711)) (node (lf 3293443) (lf 882790193923571720) (lf 3293443) (lf 3293443))) (node (node (lf 188437) (lf 109960491778120) (lf 8560226109981379395658) (lf 188437)) (node (lf 12886466742) (lf 7822320301741961707564) (lf 12886466742) (lf 12886466742)) (node (lf 14967070879) (lf 1117019159479009382) (lf 14967070879) (lf 14967070879)) (node (lf 3522871) (lf 6493920523659648335884) (lf 3522871) (lf 3522871))) (node (node (lf 532497) (lf 918820090991149084) (lf 532497) (lf 532497)) (node (lf 1646665) (lf 1008922871206674484) (lf 1646665) (lf 1646665)) (node (lf 136904835915977) (lf 1130496975025029142) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457393) (lf 8560027921910960783380) (lf 3457393) (lf 3457393)))) (node (node (node (lf 11074183301) (lf 126453166161960) (lf 1044936278955327514) (lf 11074183301)) (node (lf 95119232770189) (lf 1035913683316555804) (lf 95119232770189) (lf 95119232770189)) (node (lf 647239) (lf 112158642372666) (lf 647239) (lf 647239)) (node (lf 2039929) (lf 1130514570432561222) (lf 2039929) (lf 2039929))) (node (node (lf 3288473613) (lf 100064887128118) (lf 8560199070791429079082) (lf 3288473613)) (node (lf 105015777091751) (lf 981901273039798312) (lf 105015777091751) (lf 105015777091751)) (node (lf 2040033) (lf 1008916276150272072) (lf 2040033) (lf 2040033)) (node (lf 3260685) (lf 882796790993436680) (lf 3260685) (lf 3260685))) (node (node (lf 120407060603027) (lf 981901276059746388) (lf 120407060603027) (lf 120407060603027)) (node (lf 1153027620231151800) (lf 9150566939844758159404) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15504007363) (lf 82471224000520) (lf 15504007363) (lf 15504007363)) (node (lf 3547567) (lf 7453178237092054122508) (lf 3547567) (lf 3547567))) (node (node (lf 15235080355) (lf 85765799706652) (lf 15235080355) (lf 15235080355)) (node (lf 14027399367) (lf 8456585268) (lf 14027399367) (lf 14027399367)) (node (lf 893005) (lf 101165405528090) (lf 893005) (lf 893005)) (node (lf 3416479) (lf 909828289731313684) (lf 3416479) (lf 3416479)))) (node (node (node (lf 79791760605864921497911300) (lf 981879282806915079) (lf 7453250307880231714852) (lf 79791760605864921497911300)) (node (lf 4228259887) (lf 109955995041832) (lf 4228259887) (lf 4228259887)) (node (lf 101553310987325458780586000) (lf 126452293746746) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1007723) (lf 882782497342062600) (lf 1007723) (lf 1007723))) (node (node (lf 10134659219) (lf 126453166161978) (lf 936853188446388286) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 136347495776296) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245066907) (lf 1008918473831350348) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326235) (lf 1044931877552914440) (lf 3326235) (lf 3326235))) (node (node (lf 846763051944411276) (lf 119855828156506) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15235326147) (lf 1116992771199516724) (lf 15235326147) (lf 15235326147)) (node (lf 1892455) (lf 138003608223752) (lf 1892455) (lf 1892455)) (node (lf 3260747) (lf 882806691430170636) (lf 3260747) (lf 3260747))) (node (node (lf 56628540137507) (lf 8264961085922410414108) (lf 56628540137507) (lf 56628540137507)) (node (lf 99740291233317385855918090) (lf 864791191127326774) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8523702351) (lf 1130525563267301412) (lf 8523702351) (lf 8523702351)) (node (lf 136348770959367) (lf 8560226080294565445652) (lf 136348770959367) (lf 136348770959367))))) (node (node (node (node (lf 1138821) (lf 1008892087766876188) (lf 1044936278686892054) (lf 1138821)) (node (lf 57727649128457) (lf 9150449837458353291292) (lf 57727649128457) (lf 57727649128457)) (node (lf 12249124497688531386380) (lf 981884781439172662) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 111830139851395718072385586) (lf 138001058758704) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 95118293049477) (lf 116557561364532) (lf 7453277330577507614758) (lf 95118293049477)) (node (lf 12886352016) (lf 109955995090984) (lf 12886352016) (lf 12886352016)) (node (lf 1531287650685304900) (lf 8265123235300205346880) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 14093884496544902398014) (lf 765694402843820040) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 954848892909928580) (lf 105562176995392) (lf 8191264200311683235902) (lf 954848892909928580)) (node (lf 35738356244535) (lf 954857684640153644) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690034767) (lf 9150593986731289870426) (lf 53332690034767) (lf 53332690034767)) (node (lf 3457325) (lf 1044943972181000200) (lf 3457325) (lf 3457325))) (node (node (lf 12819095703) (lf 8456585223) (lf 12819095703) (lf 12819095703)) (node (lf 14295801989) (lf 954873077803057204) (lf 14295801989) (lf 14295801989)) (node (lf 8121032807) (lf 1130500273425743892) (lf 8121032807) (lf 8121032807)) (node (lf 3539291) (lf 8559964871516177481748) (lf 3539291) (lf 3539291)))) (node (node (node (lf 872488965) (lf 105562176487464) (lf 8560289131788860375062) (lf 872488965)) (node (lf 26941055131685) (lf 954848890023739420) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898132620) (lf 105561572507706) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523817079) (lf 114361558327376) (lf 8523817079) (lf 8523817079))) (node (node (lf 1187975) (lf 900819990092513334) (lf 8560226090190170095654) (lf 1187975)) (node (lf 34638307680295) (lf 954873077803057192) (lf 34638307680295) (lf 34638307680295)) (node (lf 1826967) (lf 9150503904843137646664) (lf 1826967) (lf 1826967)) (node (lf 3449251) (lf 1044919782924828680) (lf 3449251) (lf 3449251))) (node (node (lf 1269787) (lf 954875280517398604) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 8043699245025388494892) (lf 1581121) (lf 1581121)) (node (lf 193520556818512) (lf 137998105485324) (lf 193520556818512) (lf 193520556818512)) (node (lf 3473723) (lf 7305577262904345001996) (lf 3473723) (lf 3473723))) (node (node (lf 1335331) (lf 1035913683047612444) (lf 1335331) (lf 1335331)) (node (lf 57729796874311) (lf 116556688949300) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315742763) (lf 1130507970141470742) (lf 7315742763) (lf 7315742763)) (node (lf 3252619) (lf 7453232284685629177876) (lf 3252619) (lf 3252619)))) (node (node (node (lf 73735) (lf 136348770959400) (lf 8560172040397571784730) (lf 73735)) (node (lf 130304007577765) (lf 1116978477951549468) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966989007) (lf 1117009263874179130) (lf 14966989007) (lf 14966989007)) (node (lf 206716307144808) (lf 1130525565817438282) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 5435957257) (lf 105557411708939) (lf 891813893100847152) (lf 5435957257)) (node (lf 135802102669479) (lf 1117009263874179112) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711852233) (lf 109959619362888) (lf 16711852233) (lf 16711852233)) (node (lf 3211535) (lf 999890383049900040) (lf 3211535) (lf 3211535))) (node (node (lf 981870491076804746) (lf 116555346771979) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1597507) (lf 1035922479409578028) (lf 1597507) (lf 1597507)) (node (lf 15638225061) (lf 137999715434504) (lf 15638225061) (lf 15638225061)) (node (lf 3162439) (lf 7453223273088327909388) (lf 3162439) (lf 3162439))) (node (node (lf 1351717) (lf 954848888547082268) (lf 1351717) (lf 1351717)) (node (lf 128107132035269) (lf 954863182198292534) (lf 128107132035269) (lf 128107132035269)) (node (lf 1941677) (lf 1130512368456482842) (lf 1941677) (lf 1941677)) (node (lf 3539325) (lf 7305766418486741418004) (lf 3539325) (lf 3539325)))) (node (node (node (lf 352267) (lf 1008900883859898412) (lf 7010555471708161441828) (lf 352267)) (node (lf 385067) (lf 123151745187880) (lf 385067) (lf 385067)) (node (lf 941365585509941392) (lf 8043681241621995257920) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 208915397509228) (lf 675621309442588680) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 10403111059) (lf 9329000506) (lf 999906881764573252) (lf 10403111059)) (node (lf 136352328261814) (lf 918828887084269612) (lf 136352328261814) (lf 136352328261814)) (node (lf 9224371956933029675162) (lf 1035940072937799756) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3277089) (lf 111063023042568) (lf 3277089) (lf 3277089))) (node (node (lf 8117414155484147122316) (lf 123152416636939) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15235375299) (lf 112155286782004) (lf 15235375299) (lf 15235375299)) (node (lf 6913024071) (lf 1130488178260787212) (lf 6913024071) (lf 6913024071)) (node (lf 3391821) (lf 1044936278015803404) (lf 3391821) (lf 3391821))) (node (node (lf 88859811120685952352403462) (lf 864776894657544220) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410282221763) (lf 8043681236124437119030) (lf 120410282221763) (lf 120410282221763)) (node (lf 892977) (lf 1130507971215212582) (lf 892977) (lf 892977)) (node (lf 85770967089180) (lf 7453178242589612261398) (lf 85770967089180) (lf 85770967089180)))))) (node (node (node (node (node (lf 286725) (lf 85771235573788) (lf 7453232285785140805654) (lf 286725)) (node (lf 126456052375686) (lf 1008892084880883740) (lf 126456052375686) (lf 126456052375686)) (node (lf 981897982156300426) (lf 900819989488533558) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7315529777) (lf 1130525563401519142) (lf 7315529777) (lf 7315529777))) (node (node (lf 1663115) (lf 100064618266676) (lf 891813892295540772) (lf 1663115)) (node (lf 3288719401) (lf 100059450884136) (lf 3288719401) (lf 3288719401)) (node (lf 6107603027) (lf 7822338327135587500096) (lf 6107603027) (lf 6107603027)) (node (lf 2105581) (lf 101165002031112) (lf 2105581) (lf 2105581))) (node (node (lf 7748434236364146507923) (lf 9329164346) (lf 1044943977549987910) (lf 7748434236364146507923)) (node (lf 34638576115739) (lf 94566456131628) (lf 34638576115739) (lf 34638576115739)) (node (lf 14832853205) (lf 8486511196778003169364) (lf 14832853205) (lf 14832853205)) (node (lf 3227943) (lf 891817184522125320) (lf 3227943) (lf 3227943))) (node (node (lf 516127) (lf 123153758814219) (lf 516127) (lf 516127)) (node (lf 11953832472922519257092) (lf 8456192052) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 135805324288199) (lf 1130507969470382092) (lf 135805324288199) (lf 135805324288199)) (node (lf 3244369) (lf 5682272796012252938260) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1204359) (lf 1116978478823964700) (lf 7453367393773962166294) (lf 1204359)) (node (lf 58827831877675) (lf 900805694495195164) (lf 58827831877675) (lf 58827831877675)) (node (lf 112713566560397) (lf 1116992771199942710) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056419) (lf 936845487368699952) (lf 2056419) (lf 2056419))) (node (node (lf 7526974222789667537028) (lf 126452897726516) (lf 891813892429758502) (lf 7526974222789667537028)) (node (lf 3959873587) (lf 7114014760) (lf 3959873587) (lf 3959873587)) (node (lf 14295916693) (lf 8486511185782886891584) (lf 14295916693) (lf 14295916693)) (node (lf 3162371) (lf 891795194289242120) (lf 3162371) (lf 3162371))) (node (node (lf 1237015) (lf 981894678989979720) (lf 8191291225207982391364) (lf 1237015)) (node (lf 69823216705583) (lf 7379562415175108132908) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825364451359) (lf 119855224012890) (lf 69825364451359) (lf 69825364451359)) (node (lf 3424565) (lf 1044949469739221000) (lf 3424565) (lf 3424565))) (node (node (lf 6509813789) (lf 136347898544139) (lf 6509813789) (lf 6509813789)) (node (lf 98531217785703672605851654) (lf 109959619084340) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273269289) (lf 1130512368053829652) (lf 57731273269289) (lf 57731273269289)) (node (lf 3408225) (lf 7010456383720266088468) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4630618117) (lf 116557292929064) (lf 7453232287984164061210) (lf 4630618117)) (node (lf 59926403915789) (lf 981870487788011548) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436465223) (lf 109959619084346) (lf 5436465223) (lf 5436465223)) (node (lf 7986798647) (lf 1130514569895690302) (lf 7986798647) (lf 7986798647))) (node (node (lf 1302663) (lf 981884783653765174) (lf 909828291207708714) (lf 1302663)) (node (lf 65424633159703) (lf 1117002666804314152) (lf 65424633159703) (lf 65424633159703)) (node (lf 14161600663) (lf 8265123239698251857992) (lf 14161600663) (lf 14161600663)) (node (lf 3178761) (lf 891802890870751240) (lf 3178761) (lf 3178761))) (node (node (lf 50031738707987) (lf 1035940073541779532) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115691389105) (lf 8043735273822407524396) (lf 106115691389105) (lf 106115691389105)) (node (lf 17248821457) (lf 138001460928574) (lf 17248821457) (lf 17248821457)) (node (lf 3277119) (lf 7231799293808627335180) (lf 3277119) (lf 3277119))) (node (node (lf 6644129827) (lf 6715389547731715719196) (lf 6644129827) (lf 6644129827)) (node (lf 57729259970569) (lf 1035951066443415604) (lf 57729259970569) (lf 57729259970569)) (node (lf 7181262891) (lf 1130525562327777302) (lf 7181262891) (lf 7181262891)) (node (lf 3473785) (lf 8560054943508725055508) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1368199) (lf 94561892663307) (lf 6494001601647080685604) (lf 1368199)) (node (lf 8707709976289488486564) (lf 981879282806915112) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1712209) (lf 1117012562409111610) (lf 1712209) (lf 1712209)) (node (lf 17249018089) (lf 693631310173929480) (lf 17249018089) (lf 17249018089))) (node (node (lf 14026940557) (lf 116557292929082) (lf 8560145030894435418160) (lf 14026940557)) (node (lf 105015642742935) (lf 1117012562409111592) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909905947) (lf 954875279644983372) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211543) (lf 891806189405683720) (lf 3211543) (lf 3211543))) (node (node (lf 15944730714125) (lf 116556688949259) (lf 15944730714125) (lf 15944730714125)) (node (lf 5570617411) (lf 864791188308672564) (lf 5570617411) (lf 5570617411)) (node (lf 15637979301) (lf 12349038600) (lf 15637979301) (lf 15637979301)) (node (lf 3342663) (lf 828755799320117260) (lf 3342663) (lf 3342663))) (node (node (lf 10773096719422698307588) (lf 1116978477548339228) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 50032947060803) (lf 1116992771199549494) (lf 50032947060803) (lf 50032947060803)) (node (lf 876591) (lf 1130496975964553252) (lf 876591) (lf 876591)) (node (lf 3506559) (lf 7674728321559367811092) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 286731) (lf 918820090991050763) (lf 828759098526138390) (lf 286731)) (node (lf 57727112241189) (lf 7379562406379015110684) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535388921925) (lf 918834386655871030) (lf 44535388921925) (lf 44535388921925)) (node (lf 1007735) (lf 1130507971483648042) (lf 1007735) (lf 1007735))) (node (node (lf 42333143932933) (lf 9328607284) (lf 7453340379872779288612) (lf 42333143932933)) (node (lf 35737416572945) (lf 954863182198259752) (lf 35737416572945) (lf 35737416572945)) (node (lf 14295916691) (lf 9150503900445091135552) (lf 14295916691) (lf 14295916691)) (node (lf 1941693) (lf 909808493555515400) (lf 1941693) (lf 1941693))) (node (node (lf 5704491029) (lf 1008911878976176192) (lf 999913478834339920) (lf 5704491029)) (node (lf 11585104751532957909018) (lf 7527091331768779194412) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101305037) (lf 1035944469642133588) (lf 15101305037) (lf 15101305037)) (node (lf 3408169) (lf 891820483057057800) (lf 3408169) (lf 3408169))) (node (node (lf 6375596059) (lf 126453166194790) (lf 6375596059) (lf 6375596059)) (node (lf 14295802051) (lf 981890277923356724) (lf 14295802051) (lf 14295802051)) (node (lf 1108013067185963206) (lf 936825696159399948) (lf 1108013067185963206) (lf 1108013067185963206)) (node (lf 3473749) (lf 6493929535256949604372) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1335435) (lf 3489988615) (lf 7674737329858134196246) (lf 1335435)) (node (lf 90068884478223274941366282) (lf 8486421093999130017820) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121510062301325) (lf 918839882200645690) (lf 121510062301325) (lf 121510062301325)) (node (lf 1859763) (lf 138001461477438) (lf 1859763) (lf 1859763))) (node (node (lf 253969) (lf 9329000500) (lf 1044936279760633894) (lf 253969)) (node (lf 12282388627) (lf 954868679756480552) (lf 12282388627) (lf 12282388627)) (node (lf 14832803989) (lf 1116998268758081600) (lf 14832803989) (lf 14832803989)) (node (lf 3227907) (lf 1044917583901540360) (lf 3227907) (lf 3227907))) (node (node (lf 12282159251) (lf 1035937874518523976) (lf 8191264204709729747014) (lf 12282159251)) (node (lf 96114251522628260181950494) (lf 864785693569187884) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 12913288357382577569822) (lf 1117015860944126048) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3359031) (lf 6051198665889813790732) (lf 3359031) (lf 3359031))) (node (node (lf 794653) (lf 85765799608348) (lf 794653) (lf 794653)) (node (lf 15503777987) (lf 1117004865827602484) (lf 15503777987) (lf 15503777987)) (node (lf 66527500509225) (lf 1130488178931875862) (lf 66527500509225) (lf 66527500509225)) (node (lf 3359083) (lf 6125057704176870785044) (lf 3359083) (lf 3359083)))) (node (node (node (lf 10000375941) (lf 123151745089547) (lf 882806692369694746) (lf 10000375941)) (node (lf 97318390292645) (lf 1008892085552283676) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989323) (lf 1035940071326974010) (lf 6375989323) (lf 6375989323)) (node (lf 2023655) (lf 1130512371275055172) (lf 2023655) (lf 2023655))) (node (node (lf 1187857) (lf 100062672109575) (lf 7453376411968333201450) (lf 1187857)) (node (lf 105015777091763) (lf 1008918473160097832) (lf 105015777091763) (lf 105015777091763)) (node (lf 1745097) (lf 8486511190180933402696) (lf 1745097) (lf 1745097)) (node (lf 3178765) (lf 765703198936973320) (lf 3178765) (lf 3178765))) (node (node (lf 85232590957989897410068490) (lf 1117004866834595916) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 141300197695665) (lf 8265123224305089069100) (lf 141300197695665) (lf 141300197695665)) (node (lf 1892579) (lf 81371712356360) (lf 1892579) (lf 1892579)) (node (lf 3440961) (lf 828747003226963980) (lf 3440961) (lf 3440961))) (node (node (lf 15235063971) (lf 8264916049926136627228) (lf 15235063971) (lf 15235063971)) (node (lf 114912455614661) (lf 126450951569460) (lf 114912455614661) (lf 114912455614661)) (node (lf 893035) (lf 765696606900404250) (lf 893035) (lf 893035)) (node (lf 3219847) (lf 855785094202769428) (lf 3219847) (lf 3219847)))) (node (node (node (lf 40134925950981) (lf 900814492802809900) (lf 8560036937906308562980) (lf 40134925950981)) (node (lf 8707709976289488437388) (lf 94566456066088) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6510223437) (lf 1117015860944044090) (lf 6510223437) (lf 6510223437)) (node (lf 1153058410315186360) (lf 792710503452475400) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1543675923) (lf 119856096297018) (lf 882809992917844030) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 123153758814248) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765696389844703002650) (lf 9150566957436944203852) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3195163) (lf 891809487940616200) (lf 3195163) (lf 3195163))) (node (node (lf 103914386186381) (lf 119856096428122) (lf 103914386186381) (lf 103914386186381)) (node (lf 13356277955) (lf 1008906378532012084) (lf 13356277955) (lf 13356277955)) (node (lf 127558517031076) (lf 138001997414408) (lf 127558517031076) (lf 127558517031076)) (node (lf 3162443) (lf 7305703363693911605260) (lf 3162443) (lf 3162443))) (node (node (lf 1368103) (lf 7527091322972686172188) (lf 1368103) (lf 1368103)) (node (lf 58829979607107) (lf 8043645207327418089526) (lf 58829979607107) (lf 58829979607107)) (node (lf 1040431) (lf 1130512369127571492) (lf 1040431) (lf 1040431)) (node (lf 9328607239) (lf 7674755343157132083220) (lf 9328607239) (lf 9328607239))))) (node (node (node (node (lf 548899) (lf 981870490002604060) (lf 891813891356016662) (lf 548899)) (node (lf 26940786647049) (lf 8265006121918684200988) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928551710733) (lf 954863185017077814) (lf 59928551710733) (lf 59928551710733)) (node (lf 1007667) (lf 1130517867088445482) (lf 1007667) (lf 1007667))) (node (node (lf 81000834017446539126980612) (lf 112159514787892) (lf 7453250308979743342630) (lf 81000834017446539126980612)) (node (lf 105564995944592) (lf 100062672109608) (lf 105564995944592) (lf 105564995944592)) (node (lf 14698569923) (lf 954868681233039424) (lf 14698569923) (lf 14698569923)) (node (lf 8523800639) (lf 693636807732150280) (lf 8523800639) (lf 8523800639))) (node (node (lf 117108525670547) (lf 105562445267008) (lf 7453376422963449479230) (lf 117108525670547)) (node (lf 12953559197) (lf 819749698637578284) (lf 12953559197) (lf 12953559197)) (node (lf 14832738461) (lf 1117009264277127252) (lf 14832738461) (lf 14832738461)) (node (lf 3244331) (lf 1044942872669356040) (lf 3244331) (lf 3244331))) (node (node (lf 10671579287) (lf 126453166358630) (lf 10671579287) (lf 10671579287)) (node (lf 14295867589) (lf 1116998268757737524) (lf 14295867589) (lf 14295867589)) (node (lf 1108013067185733798) (lf 1130488178797658132) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3391835) (lf 7453160227091591118868) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597603) (lf 100059182333959) (lf 8191264178321450680342) (lf 1597603)) (node (lf 94569476931722) (lf 8043735265026314502172) (lf 94569476931722) (lf 94569476931722)) (node (lf 8707854109071898132676) (lf 1035933474257109050) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 958549) (lf 111063023444042) (lf 958549) (lf 958549))) (node (node (lf 647199) (lf 8456142859) (lf 7453376409769309945894) (lf 647199)) (node (lf 11363716796102272647188) (lf 105560230330408) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1728663) (lf 8043699260418551283784) (lf 1728663) (lf 1728663)) (node (lf 3318163) (lf 891797393312530440) (lf 3318163) (lf 3318163))) (node (node (lf 1543675913) (lf 1117002667811340360) (lf 8560289163674697580624) (lf 1543675913)) (node (lf 12886466718) (lf 8486403088396713525292) (lf 12886466718) (lf 12886466718)) (node (lf 1008928926708908190) (lf 1117019159881777254) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3359035) (lf 828743704692031500) (lf 3359035) (lf 3359035))) (node (node (lf 794641) (lf 954848888546983964) (lf 794641) (lf 794641)) (node (lf 44535120453701) (lf 1035944469373550644) (lf 44535120453701) (lf 44535120453701)) (node (lf 16712016073) (lf 1130500273559961622) (lf 16712016073) (lf 16712016073)) (node (lf 3482023) (lf 6494001592850987663380) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221666949) (lf 9060565032) (lf 7453340374375221149722) (lf 13221666949)) (node (lf 103915460059277) (lf 1035913684658733084) (lf 103915460059277) (lf 103915460059277)) (node (lf 778319) (lf 981901273039798330) (lf 778319) (lf 778319)) (node (lf 1693419988264583272) (lf 1130517868967493702) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 5435957261) (lf 1116992772206690358) (lf 8560226092389193351210) (lf 5435957261)) (node (lf 105015777091735) (lf 1008922871206674472) (lf 105015777091735) (lf 105015777091735)) (node (lf 2040009) (lf 1035937872572366920) (lf 2040009) (lf 2040009)) (node (lf 3293453) (lf 891803990382395400) (lf 3293453) (lf 3293453))) (node (node (lf 711654513434574986) (lf 981901273039798283) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1153027620231151792) (lf 981879285223211052) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15504007331) (lf 82471626653704) (lf 15504007331) (lf 15504007331)) (node (lf 3178821) (lf 7674539165976971395084) (lf 3178821) (lf 3178821))) (node (node (lf 12013887651) (lf 864776894657495068) (lf 12013887651) (lf 12013887651)) (node (lf 128107132035271) (lf 136347898544180) (lf 128107132035271) (lf 128107132035271)) (node (lf 892973) (lf 138001058578458) (lf 892973) (lf 892973)) (node (lf 3441021) (lf 936849887495585812) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1138699) (lf 981879286095626284) (lf 7674611236765148987428) (lf 1138699)) (node (lf 401455) (lf 112155286732840) (lf 401455) (lf 401455)) (node (lf 114912724066449) (lf 136347495776314) (lf 114912724066449) (lf 114912724066449)) (node (lf 1007707) (lf 891789696731021320) (lf 1007707) (lf 1007707))) (node (node (lf 10403094675) (lf 7114014727) (lf 891820490707484740) (lf 10403094675)) (node (lf 136902151184567) (lf 8456585256) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610245001371) (lf 9150593979034708475980) (lf 122610245001371) (lf 122610245001371)) (node (lf 3490077) (lf 104465953177608) (lf 3490077) (lf 3490077))) (node (node (lf 990878240020267148) (lf 119856096591962) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13624729795) (lf 100064014286900) (lf 13624729795) (lf 13624729795)) (node (lf 7047274567) (lf 138004279394312) (lf 7047274567) (lf 7047274567)) (node (lf 3293515) (lf 891813890684928012) (lf 3293515) (lf 3293515))) (node (node (lf 88858040197222780681601030) (lf 8486322014807327686684) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99740291233317385788735498) (lf 9150449851752004452406) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8523669583) (lf 1130496976098770982) (lf 8523669583) (lf 8523669583)) (node (lf 85771235426332) (lf 8560289130689348747284) (lf 85771235426332) (lf 85771235426332))))) (node (node (node (node (lf 1204357) (lf 1035913685531148316) (lf 7453340372176197894166) (lf 1204357)) (node (lf 10920940892388331929636) (lf 864776898818342940) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 12249124497688531337228) (lf 981884782781349942) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2056439) (lf 1130507971886301232) (lf 2056439) (lf 2056439))) (node (node (lf 112710479093893) (lf 119855827861556) (lf 7674638259462424887334) (lf 112710479093893)) (node (lf 105564995944592) (lf 116553870164008) (lf 105564995944592) (lf 105564995944592)) (node (lf 1531287650685304852) (lf 8486484164185122619456) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 17249018081) (lf 792716001010696200) (lf 17249018081) (lf 17249018081))) (node (node (lf 116558702747794) (lf 105561572507659) (lf 7674737355146901635140) (lf 116558702747794)) (node (lf 69823350956091) (lf 1008900880973905964) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825498701915) (lf 1008926171754922074) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178801) (lf 936859778536783880) (lf 3178801) (lf 3178801))) (node (node (lf 14966579351) (lf 9060728938) (lf 14966579351) (lf 14966579351)) (node (lf 7822338331541218279556) (lf 981894675969933364) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047274569) (lf 101165002874900) (lf 7047274569) (lf 7047274569)) (node (lf 3244383) (lf 6051225691885624573972) (lf 3244383) (lf 3244383)))) (node (node (node (lf 2483101701) (lf 105557411561483) (lf 6493992588950267789338) (lf 2483101701)) (node (lf 26941055131661) (lf 9150539909450900865052) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854107422429315212) (lf 918844280247222330) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8121147495) (lf 138002669437008) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302673) (lf 900819990360948790) (lf 7305703380186586021930) (lf 1302673)) (node (lf 30239992635415) (lf 981894675969933352) (lf 30239992635415) (lf 30239992635415)) (node (lf 2023623) (lf 918844283602698312) (lf 2023623) (lf 2023623)) (node (lf 3482023) (lf 747687700647411720) (lf 3482023) (lf 3482023))) (node (node (lf 32437539397651) (lf 981896878281670732) (lf 32437539397651) (lf 32437539397651)) (node (lf 4362592305) (lf 8265060173910305767468) (lf 4362592305) (lf 4362592305)) (node (lf 15101321437) (lf 137998776573974) (lf 15101321437) (lf 15101321437)) (node (lf 3506491) (lf 7453151215494289850380) (lf 3506491) (lf 3506491))) (node (node (lf 2617548835) (lf 85769020833820) (lf 2617548835) (lf 2617548835)) (node (lf 44535120453641) (lf 1035947767908483124) (lf 44535120453641) (lf 44535120453641)) (node (lf 59930565173291) (lf 1130511268676403222) (lf 59930565173291) (lf 59930565173291)) (node (lf 3375481) (lf 7674593213570546450452) (lf 3375481) (lf 3375481)))) (node (node (node (lf 188423) (lf 8456044555) (lf 7453376403172240179226) (lf 188423)) (node (lf 130304007577741) (lf 94561490010152) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893198023) (lf 116556688949306) (lf 13893198023) (lf 13893198023)) (node (lf 141303956300009) (lf 1130531063375659082) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 401425) (lf 105562444922938) (lf 909828291610361904) (lf 401425)) (node (lf 135802102669463) (lf 116556688949288) (lf 135802102669463) (lf 135802102669463)) (node (lf 16711950537) (lf 1117002667207360584) (lf 16711950537) (lf 16711950537)) (node (lf 3244303) (lf 1044926379994693640) (lf 3244303) (lf 3244303))) (node (node (lf 981871590588432522) (lf 116557561544788) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 4765294659) (lf 1035922480751755308) (lf 4765294659) (lf 4765294659)) (node (lf 15906660549) (lf 137999849668616) (lf 15906660549) (lf 15906660549)) (node (lf 3211591) (lf 8560027917512914272268) (lf 3211591) (lf 3211591))) (node (node (lf 29139809902627) (lf 981870486713958428) (lf 29139809902627) (lf 29139809902627)) (node (lf 15638012101) (lf 981884780365168694) (lf 15638012101) (lf 15638012101)) (node (lf 15906480301) (lf 1130514567479771162) (lf 15906480301) (lf 15906480301)) (node (lf 3359103) (lf 7453340371076686266388) (lf 3359103) (lf 3359103)))) (node (node (node (lf 614411) (lf 1035922481624170540) (lf 7305703376888051138596) (lf 614411)) (node (lf 4228243495) (lf 126450682724392) (lf 4228243495) (lf 4228243495)) (node (lf 1008921229322190992) (lf 8265042170506912530496) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2105595) (lf 693635708220506120) (lf 2105595) (lf 2105595))) (node (node (lf 12013723795) (lf 136348502523962) (lf 1044942878038360132) (lf 12013723795)) (node (lf 16644513974) (lf 954857684640104492) (lf 16644513974) (lf 16644513974)) (node (lf 9224371956933029609626) (lf 1117004865827848268) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293473) (lf 114361557975048) (lf 3293473) (lf 3293473))) (node (node (lf 990895282651824268) (lf 123154631311456) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 8338874188302428700867) (lf 116553870164020) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7986798663) (lf 1130493675819008012) (lf 7986798663) (lf 7986798663)) (node (lf 3440973) (lf 7453340366678639755276) (lf 3440973) (lf 3440973))) (node (node (lf 127005875298467) (lf 900805692213379100) (lf 127005875298467) (lf 127005875298467)) (node (lf 120410416439491) (lf 8265042165009354391606) (lf 120410416439491) (lf 120410416439491)) (node (lf 860241) (lf 1130511269750145062) (lf 860241) (lf 860241)) (node (lf 85765396856843) (lf 8191048005539336503318) (lf 85765396856843) (lf 85765396856843)))))) (node (node (node (node (node (lf 548869) (lf 864776899690758172) (lf 7674593214670058078230) (lf 548869)) (node (lf 1035927981061849222) (lf 1035913683047759900) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 981896882577490058) (lf 7822338321638029361206) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7047094321) (lf 1130500274902138922) (lf 7047094321) (lf 7047094321))) (node (node (lf 1155085) (lf 100064886702132) (lf 936849888569327652) (lf 1155085)) (node (lf 35737416605737) (lf 864791188308672552) (lf 35737416605737) (lf 35737416605737)) (node (lf 1745107) (lf 8043699256020504772672) (lf 1745107) (lf 1745107)) (node (lf 2105565) (lf 855765297221763080) (lf 2105565) (lf 2105565))) (node (node (lf 1220629) (lf 900825487650652224) (lf 936859785516154954) (lf 1220629)) (node (lf 34638576050203) (lf 819749694074175532) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853197) (lf 1008922871877861460) (lf 14832853197) (lf 14832853197)) (node (lf 3260711) (lf 909831583300042760) (lf 3260711) (lf 3260711))) (node (node (lf 778271) (lf 123154631475296) (lf 778271) (lf 778271)) (node (lf 13490495683) (lf 900825483422728244) (lf 13490495683) (lf 13490495683)) (node (lf 135805324288167) (lf 1130511268005314572) (lf 135805324288167) (lf 135805324288167)) (node (lf 3375445) (lf 6051207677487115059220) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1335431) (lf 85770362912779) (lf 7674728322658879438870) (lf 1335431)) (node (lf 58827831894059) (lf 900805695837372444) (lf 58827831894059) (lf 58827831894059)) (node (lf 121510062301381) (lf 100064014712886) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056403) (lf 1130517867491098672) (lf 2056403) (lf 2056403))) (node (node (lf 7527046280383705464964) (lf 126453166161972) (lf 909828290939273254) (lf 7527046280383705464964)) (node (lf 3959840803) (lf 136347495383080) (lf 3959840803) (lf 3959840803)) (node (lf 121510330785989) (lf 9150593972437638709312) (lf 121510330785989) (lf 121510330785989)) (node (lf 3187075) (lf 909809593067159560) (lf 3187075) (lf 3187075))) (node (node (lf 3691175955) (lf 981894679258415176) (lf 8560226106682844512324) (lf 3691175955)) (node (lf 96111964126363120197550110) (lf 7822284272944942678060) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12913153249393756454942) (lf 1117012562812010586) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3473717) (lf 1044957166320730120) (lf 3473717) (lf 3473717))) (node (node (lf 794655) (lf 136348771008632) (lf 794655) (lf 794655)) (node (lf 12027736546106405347334) (lf 981896874993221684) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 8121032777) (lf 1130514567077117972) (lf 8121032777) (lf 8121032777)) (node (lf 3440993) (lf 7305604288900155785236) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2483200005) (lf 116557561364520) (lf 828755800259641370) (lf 2483200005)) (node (lf 11068532859376786292772) (lf 9150566931048665137180) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6376005711) (lf 954875276826345530) (lf 6376005711) (lf 6376005711)) (node (lf 16712130791) (lf 1130517868430622782) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695879) (lf 1008906381149601846) (lf 1044936280029069354) (lf 1695879)) (node (lf 11437512784544503578662) (lf 109959619084328) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14966907031) (lf 8486484168583169130568) (lf 14966907031) (lf 14966907031)) (node (lf 3211529) (lf 909817289648668680) (lf 3211529) (lf 3211529))) (node (node (lf 85231410240267290920763402) (lf 1035940073810214988) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 141300197744825) (lf 8265096202707324796972) (lf 141300197744825) (lf 141300197744825)) (node (lf 1153045214564942032) (lf 138002266234954) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3309887) (lf 7453160222693544607756) (lf 3309887) (lf 3309887))) (node (node (lf 11208532131) (lf 7527046286976412385308) (lf 11208532131) (lf 11208532131)) (node (lf 57729796874249) (lf 123152416636980) (lf 57729796874249) (lf 57729796874249)) (node (lf 58830516477995) (lf 1130531059885998102) (lf 58830516477995) (lf 58830516477995)) (node (lf 3506553) (lf 7453277320681902964756) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1630343) (lf 94567328596012) (lf 828753601907441700) (lf 1630343)) (node (lf 8707655931444491223180) (lf 1008900880973791272) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436465225) (lf 119855223881786) (lf 5436465225) (lf 5436465225)) (node (lf 141303956185273) (lf 738667307118723080) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14027202705) (lf 116553870163979) (lf 7453376415266868084784) (lf 14027202705)) (node (lf 135802505322647) (lf 119855223881768) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232909840411) (lf 8265123241897275113548) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227927) (lf 909820588183601160) (lf 3227927) (lf 3227927))) (node (node (lf 1946329101) (lf 1008926169741606923) (lf 1946329101) (lf 1946329101)) (node (lf 6644359235) (lf 900819985864507444) (lf 6644359235) (lf 6644359235)) (node (lf 15906414757) (lf 16845832200) (lf 15906414757) (lf 15906414757)) (node (lf 3408201) (lf 7305676342096147333132) (lf 3408201) (lf 3408201))) (node (node (lf 11611185315) (lf 85770363109404) (lf 11611185315) (lf 11611185315)) (node (lf 58829040083011) (lf 100064014319670) (lf 58829040083011) (lf 58829040083011)) (node (lf 1040487) (lf 1130500274499485732) (lf 1040487) (lf 1040487)) (node (lf 3539327) (lf 7453376399873705295892) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 548875) (lf 954848888546885639) (lf 7453277321781414592534) (lf 548875)) (node (lf 26940786663433) (lf 7527136358968959959068) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928820162635) (lf 8043735279319965663286) (lf 59928820162635) (lf 59928820162635)) (node (lf 974931) (lf 1130511270018580522) (lf 974931) (lf 974931))) (node (node (lf 42334217805837) (lf 105557411659787) (lf 6494019617145101828134) (lf 42334217805837)) (node (lf 4362477609) (lf 981884780365135912) (lf 4362477609) (lf 4362477609)) (node (lf 1794259) (lf 8043735284817523802176) (lf 1794259) (lf 1794259)) (node (lf 1810621) (lf 936830091722391560) (lf 1810621) (lf 1810621))) (node (node (lf 5704687637) (lf 1035933476472012864) (lf 1044949475108126800) (lf 5704687637)) (node (lf 11585104751532957843482) (lf 7822239236948668891180) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15101304989) (lf 1035944470984310868) (lf 15101304989) (lf 15101304989)) (node (lf 3457321) (lf 909834881834975240) (lf 3457321) (lf 3457321))) (node (node (lf 4228112407) (lf 1117019160485757030) (lf 4228112407) (lf 4228112407)) (node (lf 13758963909) (lf 1008911876090232884) (lf 13758963909) (lf 13758963909)) (node (lf 1108013067185963174) (lf 1130517865075179532) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3490133) (lf 828744804740546580) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597579) (lf 9060122664) (lf 8191246163922941165590) (lf 1597579)) (node (lf 90068884532267570048622602) (lf 918820093004709916) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 130306155323533) (lf 954868679756480570) (lf 130306155323533) (lf 130306155323533)) (node (lf 1728691) (lf 107764488560708) (lf 1728691) (lf 1728691))) (node (node (lf 253963) (lf 136348502523956) (lf 7453340380972290916390) (lf 253963)) (node (lf 100067571941522) (lf 981890277923356712) (lf 100067571941522) (lf 100067571941522)) (node (lf 14295802005) (lf 105561572851776) (lf 14295802005) (lf 14295802005)) (node (lf 3252619) (lf 101165404733448) (lf 3252619) (lf 3252619))) (node (node (lf 12282224791) (lf 1035937874786959432) (lf 8560226107782356140102) (lf 12282224791)) (node (lf 106115691372703) (lf 864785694911365164) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101321435) (lf 123153758896224) (lf 15101321435) (lf 15101321435)) (node (lf 3408183) (lf 6124985642184786214924) (lf 3408183) (lf 3408183))) (node (node (lf 6509797393) (lf 864776894657396764) (lf 6509797393) (lf 6509797393)) (node (lf 15503843527) (lf 112158642372660) (lf 15503843527) (lf 15503843527)) (node (lf 16712016103) (lf 1130493676490096662) (lf 16712016103) (lf 16712016103)) (node (lf 3211631) (lf 6493992585651732906004) (lf 3211631) (lf 3211631)))) (node (node (node (lf 11074117765) (lf 126452897726504) (lf 891813891624452122) (lf 11074117765)) (node (lf 97318390292621) (lf 9150593952646429409308) (lf 97318390292621) (lf 97318390292621)) (node (lf 647243) (lf 112157300195386) (lf 647243) (lf 647243)) (node (lf 16577781943) (lf 1130517868833275972) (lf 16577781943) (lf 16577781943))) (node (node (lf 1140957193) (lf 100064618692662) (lf 7674755355251759988778) (lf 1140957193)) (node (lf 101717107957927) (lf 112157300195368) (lf 101717107957927) (lf 101717107957927)) (node (lf 2040021) (lf 1008916274808094792) (lf 2040021) (lf 2040021)) (node (lf 3195149) (lf 792724797103849480) (lf 3195149) (lf 3195149))) (node (node (lf 87421711769747) (lf 1117004867103031372) (lf 87421711769747) (lf 87421711769747)) (node (lf 869299194305118384) (lf 8486484153190006341676) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1859779) (lf 81372115009544) (lf 1859779) (lf 1859779)) (node (lf 3473729) (lf 7010456379322219577356) (lf 3473729) (lf 3473729))) (node (node (lf 11476983971) (lf 774704904928591900) (lf 11476983971) (lf 11476983971)) (node (lf 13490512069) (lf 126452293746740) (lf 13490512069) (lf 13490512069)) (node (lf 7315742797) (lf 1130496975293464602) (lf 7315742797) (lf 7315742797)) (node (lf 3375485) (lf 882806691967041556) (lf 3375485) (lf 3375485)))) (node (node (node (lf 2751602697) (lf 918828891312324652) (lf 6494019616045590200356) (lf 2751602697)) (node (lf 3288719403) (lf 100059182432296) (lf 3288719403) (lf 3288719403)) (node (lf 6510223433) (lf 123153758814266) (lf 6510223433) (lf 6510223433)) (node (lf 2056315) (lf 101164465094664) (lf 2056315) (lf 2056315))) (node (node (lf 1812111379) (lf 123154631229498) (lf 891817192172601406) (lf 1812111379)) (node (lf 9076626847213796245654) (lf 126450951569448) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12765696389844702937114) (lf 981896877409255500) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3277083) (lf 909823886718533640) (lf 3277083) (lf 3277083))) (node (node (lf 103914386137229) (lf 1117012563415990362) (lf 103914386137229) (lf 103914386137229)) (node (lf 13624713411) (lf 1035927976698888244) (lf 13624713411) (lf 13624713411)) (node (lf 129757540286628) (lf 138002265882632) (lf 129757540286628) (lf 129757540286628)) (node (lf 3195211) (lf 7453277316283856453644) (lf 3195211) (lf 3195211))) (node (node (lf 30239724216359) (lf 7822239228152575868956) (lf 30239724216359) (lf 30239724216359)) (node (lf 99739700883462732043010058) (lf 8265006136212335362102) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8523702375) (lf 1130514568150859812) (lf 8523702375) (lf 8523702375)) (node (lf 109960223064075) (lf 8191264177221939052564) (lf 109960223064075) (lf 109960223064075))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008892087498440732) (lf 909828289865531414) (lf 77978150488493595035746308)) (node (lf 57727649128485) (lf 8486367050803601473564) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535388872717) (lf 8265123229802647207990) (lf 44535388872717) (lf 44535388872717)) (node (lf 811059) (lf 1130525563669954602) (lf 811059) (lf 811059))) (node (node (lf 81000834017453136398098442) (lf 116557292929076) (lf 828759099599880230) (lf 81000834017453136398098442)) (node (lf 12886352044) (lf 100064014286888) (lf 12886352044) (lf 12886352044)) (node (lf 14698569875) (lf 9150539929242110165056) (lf 14698569875) (lf 14698569875)) (node (lf 69826975096895) (lf 738672804676943880) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 117108525670533) (lf 1116998268757737479) (lf 7674737351848366751806) (lf 117108525670533)) (node (lf 12684992669) (lf 864785690750566444) (lf 12684992669) (lf 12684992669)) (node (lf 8265136760400524181660) (lf 8486511200076538052698) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3260715) (lf 909835981346619400) (lf 3260715) (lf 3260715))) (node (node (lf 12819095707) (lf 136347495776267) (lf 12819095707) (lf 12819095707)) (node (lf 117111747289221) (lf 105561572507700) (lf 117111747289221) (lf 117111747289221)) (node (lf 1108012517094375590) (lf 1130494775867523092) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3440987) (lf 7674521155976508391444) (lf 3440987) (lf 3440987)))) (node (node (node (lf 7158066364012550996100) (lf 100059182333963) (lf 8560199059796312801302) (lf 7158066364012550996100)) (node (lf 11476942986) (lf 8265096193911231774748) (lf 11476942986) (lf 11476942986)) (node (lf 8117504253868195217548) (lf 105560230330426) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 958517) (lf 138002266783818) (lf 958517) (lf 958517))) (node (node (lf 81605370723245044590002182) (lf 100064886734902) (lf 7674737338654227218470) (lf 81605370723245044590002182)) (node (lf 1387172460461588500) (lf 105561572507688) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1827015) (lf 8486421118188385828936) (lf 1827015) (lf 1827015)) (node (lf 3350935) (lf 909811792090447880) (lf 3350935) (lf 3350935))) (node (node (lf 188425) (lf 1117002668079775816) (lf 188425) (lf 188425)) (node (lf 105565935550622) (lf 900814490588217388) (lf 105565935550622) (lf 105565935550622)) (node (lf 1843297) (lf 136347898544234) (lf 1843297) (lf 1843297)) (node (lf 3391803) (lf 7010429357724455305228) (lf 3391803) (lf 3391803))) (node (node (lf 794689) (lf 981870486713860124) (lf 794689) (lf 794689)) (node (lf 57729259987013) (lf 116555346772020) (lf 57729259987013) (lf 57729259987013)) (node (lf 136355080093896) (lf 101165137092630) (lf 136355080093896) (lf 136355080093896)) (node (lf 3359091) (lf 828753600833699860) (lf 3359091) (lf 3359091)))) (node (node (node (lf 13221798021) (lf 9329000488) (lf 8191210137324945391642) (lf 13221798021)) (node (lf 103915728511141) (lf 1116978477548781596) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027448523) (lf 1008922871206674490) (lf 14027448523) (lf 14027448523)) (node (lf 1693419988264583272) (lf 1130525565549002822) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 139273) (lf 1116992772475125814) (lf 855785096081817648) (lf 139273)) (node (lf 135802505339063) (lf 1035944469373550632) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101239497) (lf 1035937873914544200) (lf 15101239497) (lf 15101239497)) (node (lf 3326221) (lf 909818389160312840) (lf 3326221) (lf 3326221))) (node (node (lf 8043492070650799079562) (lf 1008922874092453972) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1153027620231119024) (lf 1008900881645305900) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15906709731) (lf 137998775795720) (lf 15906709731) (lf 15906709731)) (node (lf 3195205) (lf 6493992581253686394892) (lf 3195205) (lf 3195205))) (node (node (lf 15235113123) (lf 900805692213329948) (lf 15235113123) (lf 15235113123)) (node (lf 15638012103) (lf 864791188308705334) (lf 15638012103) (lf 15638012103)) (node (lf 7315497005) (lf 1130507970409906202) (lf 7315497005) (lf 7315497005)) (node (lf 3473789) (lf 999900282278887444) (lf 3473789) (lf 3473789)))) (node (node (node (lf 106507) (lf 1008900883591462956) (lf 8560054952304818077732) (lf 106507)) (node (lf 3154468903) (lf 116553870114856) (lf 3154468903) (lf 3154468903)) (node (lf 1008921229322191048) (lf 8456585274) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1007675) (lf 909804095508938760) (lf 1007675) (lf 1007675))) (node (node (lf 12013707411) (lf 9060565050) (lf 909834889216999492) (lf 12013707411)) (node (lf 12886417590) (lf 819749693805723692) (lf 12886417590) (lf 12886417590)) (node (lf 120410684874907) (lf 1008918475173527628) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522845) (lf 107764488110088) (lf 3522845) (lf 3522845))) (node (node (lf 990895282651873428) (lf 1035951068658057312) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 14161600707) (lf 105557411708980) (lf 14161600707) (lf 14161600707)) (node (lf 7047274535) (lf 1130484879725854732) (lf 7047274535) (lf 7047274535)) (node (lf 3342667) (lf 909828289194442764) (lf 3342667) (lf 3342667))) (node (node (lf 88859811084653856798556166) (lf 819740901202378780) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 113813212455107) (lf 7527172402059630149686) (lf 113813212455107) (lf 113813212455107)) (node (lf 13503584173789402480686) (lf 1130500274633703462) (lf 13503584173789402480686) (lf 13503584173789402480686)) (node (lf 774704900767711243) (lf 6272586621870053474326) (lf 774704900767711243) (lf 774704900767711243))))) (node (node (node (node (lf 1335429) (lf 85769020735499) (lf 8191210135125922136086) (lf 1335429)) (node (lf 10920940892388331913224) (lf 7822320292945868685340) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 114912724082885) (lf 1008906379203444790) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023651) (lf 1130511270421233712) (lf 2023651) (lf 2023651))) (node (node (lf 112711552835717) (lf 119852807651339) (lf 8560081975002093977638) (lf 112711552835717)) (node (lf 1466419) (lf 119852807700520) (lf 1466419) (lf 1466419)) (node (lf 12544308434414017740820) (lf 981890278997311552) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17249018049) (lf 101165136265224) (lf 17249018049) (lf 17249018049))) (node (node (lf 116558232961156) (lf 918844284206678088) (lf 8560181070686570725444) (lf 116558232961156)) (node (lf 69823350956087) (lf 94565114003500) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332690034719) (lf 1035947768177016922) (lf 53332690034719) (lf 53332690034719)) (node (lf 3211569) (lf 999910174259494920) (lf 3211569) (lf 3211569))) (node (node (lf 14966841503) (lf 8456585227) (lf 14966841503) (lf 14966841503)) (node (lf 1630279) (lf 1008916274136809524) (lf 1630279) (lf 1630279)) (node (lf 7047274537) (lf 138001058529300) (lf 7047274537) (lf 7047274537)) (node (lf 3277151) (lf 6125012668180596998164) (lf 3277151) (lf 3277151)))) (node (node (node (lf 4630585349) (lf 105562444922920) (lf 7453223280784909303834) (lf 4630585349)) (node (lf 24741897609229) (lf 954848891365916700) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898083468) (lf 1008916274136809530) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8121147447) (lf 138003608961118) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695889) (lf 918834388870463542) (lf 7453277332776530870314) (lf 1695889)) (node (lf 34638307581975) (lf 1008916274136809512) (lf 34638307581975) (lf 34638307581975)) (node (lf 1630359) (lf 8265096218100487585864) (lf 1630359) (lf 1630359)) (node (lf 3514795) (lf 765702099425329160) (lf 3514795) (lf 3514795))) (node (node (lf 50029725442067) (lf 1008918475777507404) (lf 50029725442067) (lf 50029725442067)) (node (lf 175926223028272) (lf 918828889097732140) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321425) (lf 137999716098084) (lf 15101321425) (lf 15101321425)) (node (lf 3522875) (lf 7674512144379207122956) (lf 3522875) (lf 3522875))) (node (node (lf 2885984291) (lf 1116978477548240924) (lf 2885984291) (lf 2885984291)) (node (lf 57729259986953) (lf 119853881704500) (lf 57729259986953) (lf 57729259986953)) (node (lf 59930564976683) (lf 1130512368188047382) (lf 59930564976683) (lf 59930564976683)) (node (lf 3408249) (lf 8191102047635353419796) (lf 3408249) (lf 3408249)))) (node (node (node (lf 319495) (lf 9329164328) (lf 7674755346455666966554) (lf 319495)) (node (lf 103915460010125) (lf 819749693805658152) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972619) (lf 1008926169741606970) (lf 14966972619) (lf 14966972619)) (node (lf 16712130793) (lf 1130525566220091472) (lf 16712130793) (lf 16712130793))) (node (node (lf 663569) (lf 109960223064122) (lf 1044936280431722544) (lf 663569)) (node (lf 105015642841255) (lf 1008926169741606952) (lf 105015642841255) (lf 105015642841255)) (node (lf 136354475966664) (lf 8043735291414593568844) (lf 136354475966664) (lf 136354475966664)) (node (lf 3260687) (lf 792726996127137800) (lf 3260687) (lf 3260687))) (node (node (lf 1286173) (lf 1117009264881107028) (lf 1286173) (lf 1286173)) (node (lf 5033730115) (lf 1116987273641803820) (lf 5033730115) (lf 5033730115)) (node (lf 15235326117) (lf 138000118136840) (lf 15235326117) (lf 15235326117)) (node (lf 3227975) (lf 828753600296828940) (lf 3227975) (lf 3227975))) (node (node (lf 29140078370853) (lf 1008892084880834588) (lf 29140078370853) (lf 29140078370853)) (node (lf 15638077641) (lf 1008906378532044854) (lf 15638077641) (lf 15638077641)) (node (lf 876647) (lf 1130517866014703642) (lf 876647) (lf 876647)) (node (lf 3383707) (lf 8560145015501272629268) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1155211) (lf 94567328989228) (lf 7453277329477995986980) (lf 1155211)) (node (lf 385063) (lf 7113965608) (lf 385063) (lf 385063)) (node (lf 1008921229322158224) (lf 8486403099391829803072) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2056429) (lf 738671705165299720) (lf 2056429) (lf 2056429))) (node (node (lf 14161207443) (lf 136348770959418) (lf 909835988728627270) (lf 14161207443)) (node (lf 136352328261814) (lf 981879282806980652) (lf 136352328261814) (lf 136352328261814)) (node (lf 9224362949183415074970) (lf 112158642618444) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178789) (lf 122058139484168) (lf 3178789) (lf 3178789))) (node (node (lf 1302559) (lf 1117015861950873696) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 123151745237044) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 1130494775330652172) (lf 6912794663) (lf 6912794663)) (node (lf 3457357) (lf 7674728317161321299980) (lf 3457357) (lf 3457357))) (node (node (lf 100066766635142) (lf 918820090991296540) (lf 100066766635142) (lf 100066766635142)) (node (lf 981897982156300482) (lf 8486403093894271664182) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 860209) (lf 1130512369261789222) (lf 860209) (lf 860209)) (node (lf 85771235524636) (lf 6493992586751244533782) (lf 85771235524636) (lf 85771235524636)))))))
set_option maxRecDepth 524288 in
private def p36464 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x483e907870496bb017c90d4b5b96ba2d6a918c18102c602dc049922f8db21f2c366520398e6178463846a780761ad403981f70d8a0054353875b07492d762f08b5ca387115c8e14701889e114c72946b78eca02dc35b86e28d6b1c0438486a70d6a1b143b19202a45b1abc915c6dd016d48a63008e14a44f02dc36c86dd0d4e1abc362875f2407480c03952258f761d7a911c7090f421d8a910c05f00c237fa90fc2750c02380c72a921b08a61c2435a8763074d48760dd8236a43707040fb52198afe485a8e1c07f0cf2470a90bc363075148560188236a41b017c0fa91b7037608dc70351fd8cf2113c22991f79c4645d471051f18b8a0d8c27383f4a36b02048da51a5a2ea395a6c1c0eb01e247346e746b18d62360c341867d06b20ccc172920c9c37024414886cf0e3f1f3438f4de9810a115c0654d83a3c6471c03286830d0219e41698333067207fc19d80c1019205fc0cf8197006a06ec0e38179081237a470d8dd11b06379c7038e291c46058c273823f1395386e02e91a523e2386c11d823d1af947c602e8def23fa47c28d2c6830d0205e433c8d811bca373c7098e170486058c27389ca9bd3066c06091c723ee36ca358c0650d62071c6f491a503364832909c7bb0dcd484655a85e1156d483e3dd86dca41b36e409b8d66a34b1a0c33e91a4a41702dc36e86af0dce04aa904c6011ae1481e3008ddea40b06240c68dc4a407001c1d252018b8a37028fdc07900f6373a358c6830cfa1ac419a833905a60d628f7cdd1031236d2358c19b0d6236bc09b8d5a8d63066c3588db5026e358235cc5c509ce2b8a358c07f23da1ac435c81bf033605fc0648065047637a403f86790c0236e471e805d1c36470c71b4de985a607fa35cc06503fe0b4c70546b18d0619fc03f91ed04ca19e400f8031006a473435c8de9017a03240bf819f014e028c204840b02be1ac40cd91ee8d6300c48e681bb00f609ec8fd805d0d6247f46e88e291c4603c422a84e70b8a0fcc8ea8148a3ff1ec437751fd842a08ec6b78e1b84f601ec22785c5045a1c4c35586db01ba02da358cde71b9237cc6f780f101ba1ac26f4c33905a637a470d82151acd47ee341867f23da09948fb833905a60b946dc51f78062473401a86790192067c0cd84091b6a36bc6d68dc11b8a08ec2e284e716a147be8f78db28d731a0c33f807f23da099435c82d303fa21cc8fb91f31c1547e6341867d017a46928fbcaef23eb179c57a51f3844a2aa42f78aa290e729ac53685ef14d11ae601891cd006a007c341867f00fe47b413281ed0cf20c6419991ab06720cec05380a3019205fc0cf819b0816057c20486b91b6a36cc6e28daf1b5a370413a807b01ba1154273823b10e646ca35cc6830cfe099402e91ef23e2171435c8a94a3e309ec03d8e231bde396c11d80dd08aa46ca35cc6790cde17145358aa515c62bd41528643058e1cbc35c8737061a139c6f9823b1c5147be7038dcf1c2e384c06e827500f203c4358c45509ce1ac28f6c1cf046d47ae1a282d3066547a615c833b22e5479e138805f016e46cc36e833b0d5e0ccc38282b903e947268e48700a2e70a448b981f4a3cb1f2c38051e38d0619fc134826d23c3020c0e48236a3bf1f2c3ad51dd888a01840c691db816e1b748ecc6af0ebe0e8a8ebc6ed0ee71f3436d46b182921bb437786ab0d621b6c3b980b700120fba8eac6ef0f621dca8d8c0b723621be28e9c67923a302040ac51ad8c521874031806505de46b28e7c345066a02f414a51cd832e46728e5c0f3026147263e586c4a38f020c11951c582c61fe28e1c423080945960429164a3831ad438451bf85aa04c28dec0e3053146ee38480b70d6a1b828dac679236946e604091b4a36f07040fa51b581f605728d9c291016e1c748d8c7cb0db146be02680a2a35b031419c51ab817a0ce28d4c1c703fd469e257811e8f6701940e382008d7b1af43d951a586b20cd28d1c021234300d40f5519f8fba1b0c3e7c7cf0cf5467633c919b810205723d3c0c906691cce23785a70f4d1b063608732a30f461c39a41d183a2074c3185199893a1e3c32c86bf8d7e1f1a8cbc63b231546563df87238fa61c8a35dc7c10d761d3419f5193a2d200da8c8c6430d351cb63ef872ca31f14ec8c6c7890fa61e928c5c6710d3546263ee91878fbe1c828b5c2b30e4b19ec8b58724a30b18cc32c478b8f861e2a8c1c7870f271f7c3c951818d761cc4164517f8f861c928aac62522a945f618a8690a2f714442ec839508691e9e32a84818a761f043e187a688ef11dc05f8480a2f30074019839c8987131c2618104a2ef03dc08c5175810a11741ba8408a2e71c048b8c7cb0e3945be18986908dd31ec437445858762160e2c185850c6145b606180c7006d45ae3e187d4a2d3072c0e68630a2cf02146b9916588be10228b1c66b09bd4586286843ea2bf116c23f515d9ade139c6b9515b810a0dbc8ad43cd88b2019c1e6836d0761456e20f84570801456633d833f0fa21f4c3a551578a2a0c5c3485155862a454e28a8690a2a313ac33d8793229f1f7c3e7514d8cf61c6c3da87d6a297143434851498fbe1f728a3c6330b5a196a8a2c633228718fc32c448d8916123401b51418bc6179405b513f8baa0a2c304513d8cee0a9418d830aa277174c20c513983e2087232ac6330ca944de235846f19e9) (ReplayFast.packedGroup 6 0x6646e2814f1b6208148f691a903fe15cc6d98daf006a06ec5e981df081208b46e08713089a1f342fb414fa36a1ebc95b80bd0646020433e868322e24a8c18c83550d0219e40a7815b02fa493c33e868322e24a8c18c83552577096414c414f817a46d46c98081003a053c9278a5902ce35e412c80a2a56f46d43d7867d0d0645c4951831906aa233c8ce803103fe36c495c924f9b5e082c6ab47af919e0afc3d7919d006207fc92746578cae4a7e33d87bf0fa61f423d7c199236a0afc92788cf040a233c8d487aea5331c9c387c7b50e1d1ebe312861d0cfe189c2b58589099117de3d785f6a363133c17e499ba5521cd44678659133602048da928f01ea46740cc91b1026e1a0c33f8d4b25320afc6ae91a923da356c6af826b047e4a7a94ccd730d32309a8d8c61d0c4e37146ab807109921a6466d84d107a634bc29c8dc2933b46c40dc48cf933a0c8c467499ba5764aa403180f3026205fc0ce8de125321964341868105021a6422a899f133634bc29c81ad036a377c52c80b7097e05e436e8ddb23861eec6ee875f1ab20d8c03883a2a5333784954865909a21a646ac807119b51cd694c92b71b5a4b1c39a52c989963162963cc770d324aa295bd1b5253231dc95492b701ea4674962c19925871a646e252b7a5324adc26782fd25614ade62c91b52532364c0878b80a33318cc24291988d7f1afc3c75299a55245c495183190cb24a6433c8c6318ee1a0c33e92b701ea46740cc835305fa13542698c4318d601c428e8d72a56f4adc960c1371aa14ade5c08135021e316426792b6a57f0d1419952bd8c76195a954d2a906724aa40cb819b25774a646d652b9810219e40ae81590d061a04018801d01ea07ac12c817c8f2b1f4c3ca52b785fa359a95ac5af0ad54a9e147833e8f831f0c3e052658dc202da42acdd7236a36ea39ac4bb1bc119665528af50d0619f439a8319063a0c8c55a8a9506a60bd45798a7f0c6618ec15188550cb21a0c3408107021604e44de8177236a355a42ac2f515e618cc53f92a7232a499232cc2b30e561d4c3e486588e6b1cd4954885525624ad409c92b705aa355a95bcaa515ea19bc54a82a50c860b2439787d30e6e0c3295ad2b3033646d416a813101e63652959cdad237e364a958cdb9255f46d46ea47898fa61e22932c63702660aca39acaa524ca1cd43ef872114fe4ab609992ab8c6e0a8c15952a99bae46d46dd81371ad14a9e17a8af30c761962932caa50cde499294ec4091c894a6e11b8e0ca2e30cec94e929b18ed1c46388917105214a9658f8b61063a2cb2951d29d186d4a7e94f8b1ea5430d146ea529f96c20c8c589529da53a0c6c1918caea53b309c18e8bf2a5370c7c5f15299826e356294bc2a305614a562278e44a52702041195291832e0ce28dac19523694a3e040867901ea05ac0ad528d854a0c8c1865265861a0a8c53f47dd8fbe1f748cb404980924992945cdcf0b8a3772024c2830d6201246fc820f1acd45768ae8d588a4b050c2928de0a51309bc1388df49b07017470b8d83032204aa024c04905064952927c1331b2d46fe07a91cca35f02f406091ae94db29b46bb81611af529b60b381631b2902be31b80ae90e704cc6a846ad80c6066c8df40af8546493a024c6ab015e05fc138805f238e19e44398b5114d62c7c5b0820f0422498c0a185251abe35d46ac81c1233a08b401980eb01ea1c548b38d510f7615946b786ad1ad60d7c024801690e71aac0bf8873250e4674018801d03d6498c5365287830606046d64873a38e1aac94285c502fe46d40c081ed0cf2189430e8d591bba083c8ba859710e54a160bf81810306373c8da8db294db178453646ab85061aaa940c22d24eb02dc3b98712a3cf1f2c3884b5b8a7e14d2355d25524b649d4355844f08a64972355d25524b649d406e805f04ea1ac48f38d5f00f602dc35786db0d561c4c94082750512070403d86790c4a187411685c51ade49748ba857f0b2e2d6a940c1c100f609d411c91e3045a17146b791c32411479e0418233046e08e48f18253006206ec93191cd23ce01e46ac527581ba083c93a8083046608dc8f18027006200d48e6928124e201e4941c1371b594a0633c84410892113c22a84091cb2396c0729277833e032a93ad27724ea113c229927d24ff04dc6e0527d8cf245d493dc1371b7d49e633c8e1322ea384293bc07b23e949d610780dd0d5e47d609b8db28d5f017c13a80b70dba1abc38281c12436479c2b991f323e949ce57785e115e149c60418233046e08e40dd91e6a4df19e42029249081600ec049526d838215fc0fd526b80be46dc0fc857f1c2149a63dd8704a4cf03c4905526594da178453552638412083c6ad46c98f761b22930cd9524bf04e46ac525d8cf235bc8ba8d6ca4ab495492dc19b24b30b5419c52558d6249546d852578572482a92ac1371ab9494e2e28e00a4a319e422784531c0245d46ff520b80ba482a927c2b1230e0c32926c7df0e69492e0648338a49319e40429175080a36242118e54a48f179c65752458c6e0ac48ca8656a48738042bf8e528d9f1f343675241857246da91fc6791b9637742bf91751bb5453e30d867b229e1eda34dd19f0d3548f6319919f232d1b0e36187dd231548ee72a84c71cbd48e62ef8d24a46f013c051523580f6017c0e0921b045a1c0c919c7cd0e25)) (q (ReplayFast.packedGroup 6 0xe943af87bb0dba1d0e06b80b68be304dc0f686290c3a067c0ce82f31b7636b46d885f1041e082c6da8daf258e36cc183874303e22f9c2f78be28e8704dc0ce8db10be2083c6da81ed1b5a067c6dd820b1b5e4b1c6d98307228201e413e80d702fe016c8b887430bc231ca8b8c6790c4a18741188c710e26165c3e691750db6370422780b68e8719e4312861d0b2e17148ba8dc08be304dc0ce8db1033e36ec314861d05e617c48b88bdd228207b46d6807904fa035c0bf805b0e861c243d086e1016e0fac229927d1b811d0e13e81f506360c7c55445f1826e06746d8914103da36b403c819f1b7609f406b86290c3a0bcc0bf805b0cf21d0c0fb85f11b6a15fc6df91751b82113c05b86d90db61f2c3e686cd0e264c346d983070b8a08c22f8d14103da36b403c8dbb02fe1a0c33e828306aa4a8c2f89246a28303040dd81c1046e36ca3a1c05b026e06740cf8dbb03da36b406b80790c521874179817f0d0619f438487a10dc21d0c1aa914125451d0e0ce813701ae07b46d680791b62067c6dd827d02fe016c38487a10dc202dc38287bb0e861c5436a930d1b66070418383290be608c2986c1ed033a36b403c80d7018208cc96b823925f235e2985c5c51c19491e13f805b01b202dc36e87bb0e0a07dc2ef9246a6130ec41d980728f731f4c3dc861a8dd71c243d086eb02554c1e0e4826c950b0c74542530583820c1c981c23904552f7633c8bdd06360c7c63353018cf22fb4651832318614bfe0298118a5fb178c60d52fb860e0c9a94dc0c10376070494d52f980764bde0b18090a5df09e41378e1c83db04dc0f64de58b8a396a45cd2cb1bca081e06291a883db07b409d86590332065c8da817f00b636c46dd8dc52596035c9758db300f609e405b86dd0f761d7c45c82b92402032406280c100b619e48ba84091b7e00d41ad836f040e36f42b992e987720e92954c573040122e68da81991b8a4bac0cb8dbb03da36c49658db304f2035c0bf805b00f602dc36f87b10e8a22e46da833d0d320caa45cd1b50332371497581971b7607b46d892cb1b6609e406b817f00b601ec05b86df0f621d140bf80bd0d3217de19583e786760a6a0f6c13b0cb206640cb91b502fe030402d86790c5218740f682f325d204dc6dd8dc501ae09f497585f725de4aa405b8d790db21b6c36e803b0f961f343dd86cd0d521c1445c820b1b5e4b1c6d981c107ce056c0af8091044a1a645f348b9818246dc0fa921d1b6517de8da8197026e36ec13e80d725d218a430e81ed05e604ec32c805b0d0619f41aa8db5041e0cf445c85f6a41f483c0fc4bdd8cf2307418e8bdca5eb1ec43a252e9826e04ec32c8197236a016c341867d1b76035c13e92f506aa4ba4107833d0bee236c191891c8bef46d40cb8dbb067a06646e292eb02fe46cc11c92931b6608942fb8c3aa5eb46d40cc8dc525d6065c6dd827d01ae04ec32c817f0192030402d867925de02dc36c87cb0d9a4aa46bc803b0272364c07a815b02be024c048840b0472101494992f39b8217146d952f1867608e414a43e7a36a03240608679006603ac07a8409002e364c6e083e702ce024a954d1b5251e4aa2977c07b00ee36cc976d2d71af14bae33c844d08a237048ba8dbea5d3387415f8db48ee7005c05b87730d514b9e3d08718a5cb016c09b8db92562060425d8e3f097e38c422892e3816e1b743dd875f25c315fc1d34de79bce478470352c783924b1a96fc4091bdd4b560c5807925a94b7607986aca5b70d5418047658e921d9296cc34505354b5e03f824f04654b5619381470e8e1e8437852d3a45e02da968c04f04a607240f552cf8db602da8ebc307016e475c0a352cd9c0e0c1c70e52cb810647b2963c083049a08d2962c307028d367e09a8d9ea5870c1c11552c180ca46a295ec07b04554aee31992bc82b3020434186810cf20a5405e80e302b2266e8ce80f502f91bf618e833e8cb3016c46891b50102053c15c86590cf218a430e899b06764aec0bf819703320bcc8f6806f258234944cf8139026e364c42a8dc51b6603d413c815b0656057c3a387a10dc21bf405b851b03714b068da8197033204dc9618854a5774acc46847378fa61cda95bc7b10e2d4ace8ce80f5236a04dc954c1391b254a0e2d7866c933723448da814f0c5218744cd82ed24bf065c19a499b91a2053c32c91b501021a0c33c86290c4a187433f924f027204dc6c992b31b6a4a3c07a82f302ba02f48f6829504d6014c4cd811f0b32497a930c0bd0535497e2578568a49f086c4cdc1371336371a468c14f0cb223446e88d59041e37546e582d9250536562668bb691a33564941925f1b2a03cc32c86830d0223446e5820b1b92014c08c817901c64aea4cdc66b060123460a782d91ba9233e38c87a10da92336071825905291ebe31d851d0e651cd603f80e304b248da359c1e1176e04344f141e18216043c51d41dd877237620a7c14f133649820a7d2a913361cd432c814f258219649548735133604cc0a7c14f184e0c948da81dd258a19f4341917125460c6495c835483bb19e460d88d1184e23348da80810cfa1a0c8b892a306320d543408daf16e207740f081df162617dc0ac919d02fa028401980eb049e30342038db31b8208b41f28719002e1e8435945f7a36a4b120a7d1b50102233c33c83210646267c3d792b70192) (q (ReplayFast.packedGroup 6 0x4c648dd5327a62a4c740f6806d259647ec229817f00b60a0405b86db0f9a1c4c183932b045608e4993532ba62a4c7418381ed00da4b2c8fd845302fe016c14080b70dbe1ec43a28207017a03140dd8281265307fc15c83e7064d4c9e1039325817a0a62991c1ed00da4b2c8fd845302fe016c14080b70dbe1ec43a286dd0f761d7c10380bd018a0e942b99321840a0a5415c833b064d4bc602d80b70dbe1ec43a286dd0f761d7c36d87cd0e260ee41ae83a50ae6080410281bb057208ac9788326a63f0cec14a531d80da4b2c0f6931ba51619621fac5c507e94c6603692cb033a47d298bc6790d32139c52451bba376385a98ac45303da01b496591fb02fe032406280c100b619e42028409083e470c20593151c1e0a0498680b6a62b114c0f6806d259647ec0bf80c500b609e405b930d1bb2361c01d9230a6271464988c39f261f187431384c8a61b1b743dd875f06b600d402d83b925520e9294ed1eb1c7d493e8f58db8840f081c9278e1d03364a72927c20723fa493a984c1c503864b7e2eb914ea54709e41838013002a05341f68230a49f07b403692cb23f6081c703827902fe016c05b86df0f621d140f682071ba201b40bf80c9018a03049278e29033a4a7609b8db4a49f4b2c7038279060e19e434c8c67065a139c15c8e23081200d40ff522780b6489a0eec35b06de07741d15211a4ce36ca657d1751cb522e603692cb1c1a07b48fd80c90182016c33c803d037e005c116835b0b8a4a72103c06d2596032406086830cf219f433f86b106aa4844103833d051e383471688b9006a071c20482651c8a171453548b980da03140ff82d92611081e03686b10cfa1a0c1aa92112596491c10381ed00da4b2c8fd817f01920314060805b0cf232bc8d98215249e07fc45c92a3006a071c2e292dea49f07b403692cb23f605fc02d8caf016e1b7c3d8874505720cac19385e111a20c1c70582d9249d081e0f6806d259647ec0bf805b195e081c8d94caf8bc617ac657521185120a2c9084207842a081c984c1371b754be6724819d1b754bb636c80b6a5d3470c722526f867a0c1c58b42079bd638b416c8206a48f4bbc1398e0c9a7b0c1c29c8c32923b47ec6e781c122e101b669e819b00da17c613f82811bf50b0601e81e480db035c69e819b0be207b433c806d1c0a39246f082c11c2e0c1c48e844f08a646968d28e5a923b0b0470b81c103da378403c817f0192030402d8679016e1b6c36e87cd0f761c4c3af82310b8a396c8ba84091cae0d6c1b7857f25d23942160c1ed1bc201e40bf80c9018a030402d8679046e00d40dd81c9081237cc72d820b007a113c8b880b70ae615fc36c8e570f964baa036c0d71a7a066c0bf805b0d0619e433e845524de0d54036891d00f202dc36e87bb0ebe0b049238dfb1c0237dc34c92eca5370cf46515247a536491c107820b1bcd4a6e33e868303360d540608679037606f494d82371bce1a6470992ed867a139c651524788aa05fc02d8079016e1b7c3d8879f0dba1eec382867d0d06066c1aa917103ea0ae4923845502fe391427385e70a59491e34c9247067a4bb45ee524780f2115433c8ca3248e4bb62738e22923b19f43418d3d03360d5422a81ed02fe03046e58dd71ba2373c34c820f067a08dc48e81bb248d01b633e86831a7a066c937835508aa07b40bf807b00da372c6eb8dd10382083c19e9246a4df115406b81ed02fe0324060805b0cf249bc32c8dcb25da47ec6e7928b016e17148ba84090dba48fc6ed835b06de1eec6ec875f25d14bb60f6817f01920314060805b046e4b5c9638035037635ec6e480770076082c05b91710db215cc2bf87cb1bb64bae3629308a4df115406b817f00b601e405b86dd0f761d7c03682c10dbe1ec43cf86d90f961b3469e819b01824bac34c926f09ce384c11992d704724be46c552eb80f20304706823325ae08e497c8d84a4df05fc29651bb8d32139c29651418cf23834709869909ce3482160c0c90182016c33c83e3081200d41ad836f046e383c6fa91bb24f101b622a80d702fe016c03c80b70dbe1ec43a286dd0f761c143af86db0f9a1dbc38986d90f961b3469e819b0192030433c86250c3a0b048ba84050812165c205835b22820dbc23291c324fa01b46c4816324dd49f603c8dfd1afe00fc0b1809280db01e402d857f24360e9403683b92462361a8ddc57f25d145062f88d3d0cfa1a042a380c10cf203240cd845502fe016c03c80b70db61f34389876f0dbe1ec43a282c1080a102c8ba86d90f961e0c36691410d320c1c1948c7318de06c429c926f0afe380a8a0ce471c8614e41de8472858301e422a817f0cf219bc1608dfb2536351472284e70b8a318c1168d2507e60fd4184869324f90b0633c866f0d320c1c633832d18ee139c27285c30b7638046a382bb85820aec8a74dc78b8a318a69ec5f1026e07b40bf80c100b636b46d88dc500f245049758d3d1b6608dc01a81c91b5e082c13f8dc722e2036406792ed1b69371e06480c50ae615fc2bb8dbf1b8e0f5c1d85171a37607da69ec1371b6209dc2f88dc525d645040f68dad00f234f40bf805b0cf219bc8b88dc109ce17146928c630d260c2406b80b70db61f34389876f045a0fcc1fa927d8bae0da41b5914ea2e307b46d6807902fe0324060805b0cf245d42048dbf06b60dbc2bf8dbd0772) (ReplayFast.packedGroup 6 0x368a974d25b1c7d47e607191f8a3bb039413651af810a032a6dec07901b60ef48ee4dab816e082c01e8d938dba1b2403942079b22470c72f41ed9c92391c6c284e725d1049670b8d811c2a139c8e18e1280db035c0f68679024a01b46ed91752639052e183814c80db364c0f6806d259647ec0bf805b0cf236ac0cf819d23e2081c6de91752632052c37687cd0db64b1405b414b8292052c07883071b75081e6d5819d024a032433c820725f21c0422481632491081e984806d024a36ac0cf91f1033a364c10381ed259647ec0bf805b0cf202dc36d87cd0dda1c4c3b791af22ea04dc6dd8dc125460fd28d7ce43060e46ba984d3191b5701b49658dab23e209ec1039303a3d6382a6d5c06d040e04946d58d9303da4b2c8fd817f00b602dc98191eb033636e2981c6df0f621e7c36d87cd0ede1c4c37691fb02fe032405e86792606052c0a4801326120c1c721917507ea3912984c6df0f621e7c36d87cd0ede383470892791c2e0fbc34c840b0a5214dc29c8e1507a611e2981c17f017a030433c815f26064c24721917502c2058c7228da11b0a171402683f308160292984c679060e46bc6338c6322ea379634c8de4a607383470b8699035a14a2371c6e3016d3526183866f0b8a139c27492a318ee08bc11883f11a921a549844da39b8a139c6e04d9380da19e46d1819f033a47c46c98dbd25f345d4962c1372403113c6e04dbd833a36f28f8c27b25960a047064d939b26368c0ce819f024a07b403692cb23f605fc02d8679016e1b6c3e686ed0e264b148ba931923e2051c00880f1240208c28f8cda32632067c28c830723e14b166df8e111c8603c49624d939b4606746c981250192058c224844f249249fa927c44f24f1364e6d1819f00da4b2c6c991bb85024caa6c9cda303da01b496591fb02fe016c05b86db0f9a1c4c0a0815f033a081c0f6806d259647ec0b08163026e364c6bc8735265146be0af816102c636946c48735235e4c0c6f64da39b4646ec09b8dc4a377368c33c84e71b7a45d493f4dbd824a49ea6d1c06d024a36ac965813d03da47ec0bf805b0cf2066c536830704f202dc6d186db0f9a1bb43898147002208ac11882391b7a395c8ba8de49b7b07b403692cb23f605fc02d80b70dbe1ec43a28207017a1a6498f83289b5719e422a8e57089e32ba6d1c15f00da4b2c092813d033629b413c830703da47ec0bf805b0cf202dc36d86df0f9a1ec438987451b46395c8ba816102c6396c6d58d910b8a46bc11c822e9b4729b413c83070d3206ac1944a6d8cf2390c724917509ce391209ed27909ce385a092c1ed00da4b2c8fd817f00b6114c0928dcf1b4609ec05b412594da01b49658679027a36f46318125033e38348dd85c51c8904960929310827b04f40928a6d08a607b403692cb23f605fc02d8dbd249e02dc9969310a49f0494536820703da01b496591fb02fe1b6c3e686ed029203c49278dba9b7b049422981ed00da4b2c8fd817f00b636f497c80b6a65b067c995c27b1c194be603692cb04f647d26deca6d1b7a14640cf91f1826e4be26dec137024a114c03680c9018a030433c8dc509ce3704204930d06de36f2092ca6d08a607b403692cb23f605fc02d812503364be4706827b016e1b6c3e6876f237647c472251bb83da01b496591fb08a605fc02d8a6d1c1a09ec05b80c9018a030433c88b988124c341b78e40827b04f445c819b040e01b48f58db9826e36e245cc15f14da114c10381ed00da4b2c8fd817f00b6383413d816102c602dc6d08d850db61cd48d787cd1bd608e43548713117114b634c852c94db01b40f692cb23f6114c0bf805b050202dc5368da388a601b40f680c9018a030433c931d08124c341b78dd894db46ec0f6806d259647ec229817f00b60a0405b86df0f621e7c5368e151b464c6470b93238d3214e42944a6d94da07b403692cb23f6114c0bf805b050202dc36d87cd0e261bb410380bd060e051c008822b262b08e414c52f1895e137a6d1d1bb03da01b496591fb08a605fc02d8281016e1b643e587830192030433c8e15077a4c6470b84e70a72384c2398d8788161012536c1ed00da4b2c8fd845302fe016c14080b70db61f3438986ed040e02f406280c102be4c546c38a6d26460c1c978814d002203bc1158da304720144051532382c236626c3d31502be46ec0f6806d259647ec229817f00b60a0405b86db0f9a1c4c37680bd01824cac183814d02c6004c0088d87045608e40519323077a363a995c15f237607b403692cb23f6114c0bf805b050202dc36c87cb0f0602f40608e15077a058c6c0804d014a4c9e20581ad08e54c568dd86810cfa4c9c2a3819d265a46ec33e8681264e151c0ce806d259607b48fd828108a605fc02d80b70db61f343898141040e1b7c3d88745262a058c0af932aa64f01b496581ed23f60a04229817f00b602dc36d87cd0e26050410386df0f621d1498a816302be4c9c0ce932b265b058409b8d92a65707b403692cb23f604dc994cdb31af236bc8d79303837e4c0a993c1ed237605040af8319034205840b193271b5236ac29c869918dd4c9e07981191b0f01b4965828108a6081c0f691fb02fe02f40628055009a36049788d86a62b01b4140817f017a03140e39328a37707b403692cb23f6114c0bf805b050202dc36f87b10f3e4c5498e93271c26)))) (q (q (ReplayFast.packedGroup 6 0x6ec01d81ed9b4602441f2813f827e005a037c0d70bee0aec6c1806f04f6021422a818d00f2016c33c80b70db21f2c36684750d6238743008e4724fa07b226dc23d1b0d11d622a8079031a17dc15d8d8300de09ec02d80b70dba1eec3af86d90f961e0c036874308ea136c03687430d0219f437385c28af7177c994447580da1d0c03c818d04f613940a0830908ea136e72391eb1c7911d602d80b70db21f2c37c867922ea01b4916805b016e1b643e586f90f061b743dd875f08ea0ef4937857d0af619bc2ef85f919b6453c31986351a6e136c689447580da1d0c28e86e71b7a391a037c18d00f20c1c23a869900de2aa223ac27900ca088433c9175010a1154036805b0d0619fc05b86dd0dbe1eec3d8875f0e8a46a434c832926324be48e1915b08ae09a420280cb164611d41458e1f188a0ee471052f9a5f2389a98ccc770cf245d422a805b0bbe180498f8e20a5f30a3c554527d847a115c6c3cd871b4546a622a805b016e1b7c3d887450d320cb419482b906760194341867f0536038c8d4826b052d49be02d80b70dba1eec3af932a9b07035c2fb8d8304f619e415d9175010a11540c6807900b602dc36c86dd0f961eec366870524de4c6499992f92386456c22b84050812102c1ad932d0afe49f2999c45500f2063413d805b016e1b743dd875f266615fc99553339bf6495692a8df8a633390c6ff93331c4149be22a8079031a17dc6c1827b00b602dc36e87bb0e0a1d7c36c87cb0f06187433c82bb22ea18942cb806d0e864cec373926f00f2063413d805b016e050498c93348dcf19e48ba806d0dce4cf67218335068a38c299dd2f91ca94c6636c87cb0df201b498c922d8a7248b299ac06d120337ec4808334a6331b743dd875f0afe4ca2986c2b906711d0e04286790e854be613d806d00b6380c72381c10afe0ce415c81faa45b390c6dec335067606e26c1c61d0cf20aec8ba86250b2e17dc183869924dd29b61b780e3087d1d0e22b80e726321022373c05b077a021433c851d074611cc1ad840b080d17de33c82bb22ea01b430e86270bee1b9c9658e0d06720b9426446e78dce0aec03681250e8617c413a827f066a37dc480c3451bf11d0e33c8085046e00d4203840b0812115c0e48233047218748ba86250b2e11540c6807900b602dc36c87cb0d9a368c480842501421d0c2f085e72406050452946e78bee0aec22a818d00f2016c6fa8e0d04fe049491686e700da0ce415c8d831b66496c7054a558f961d563aa83848e871a0433f843f01424be452a45f78576021422a818d00f2016c33c81250e860194965813d050202dc2fb915b08ae383c98684088bef4b2c14080850cf238542fb80bf1b790f9e14083e7065117de9658e1508aa01e40c6805b050202dc36f87b10e8a1b743dd875f0d324ca42b985f70c02381a2fbc065040a0ae42fb4125810a01b406680d9019e036c0928237004e032c22b8e2725ae363a3a1c3190be2187433c82bb22ea18942cb808508aa063403c86990e8608cc11b803503921024203845714da4be60a0926f98ee177c6394da380760252536c40b0472016c05b86d90f961b3430e86250b2e025c48080a114ab29642ef8a549203363c6bf8d891afa0ef42bf820b244d1d0e34c845500f2063418c85f100b602dc36e87bb0ebe1b643e586cd0c3a19e415d91750c4a165c042813d1bea15fc63981412652385409284570076361c04942bb94da139c2728455031a01e4036805b1b46384c13d87431202391419c80d7016e1b6c36e86df0f9a1eec3d887130e0a1d1497c82ba9203384c1838699120a240406580e724dd1d0e2738da31c2609ec22a818d00f2016c3a184e71b46384c13d806d0dba1eec382933b1c8a0ce419a82b9266a4be4700533b8dbe1ec43a2827b031a0c1c34c832906764ce419e8e22a67302fc14d4da389ce11540c680792672368c975533981b2033c71192d71b154cce10786ae94db139c72c80db09ca11540c6807900da016c53692eb1c2609ec05b86db0dba1b7c3e687bb0f621c4c382874505764ccc72292f906714cce183869926654cde3008e22a6673964340867d0b87151c29c8c6e857709ec0368e010576391419c833505724cd215dce01038209ec6a3818d00f219bc1838699045608c419685d10b860aea975c05b010647b411b8e01004e00d40dd81c904fe37bc05b820b007a1b648b887cb0ae64bac9214a6d89ce396406d8455031a01e4036805b017e118c1cf8da31c2609ec05b86dd0dbe1eec3d887050e8a4ccc5368339066a0ae499a8e0105a638da99ac05b236e083c71b83451c454cce273827b1cb20634183869906520cec300829b1c45368e06380c309ce11540c6807900da016c8f682371c0200c40dd81c904fe37bc05b820b0dba1eec38281f5057204c419c8da3057e3912974c44300b60d8c974533180b64ba61de83a4a40b4ba4902532f868a38fa97cc2e525f136ae02d91ed046e38140e4827d1b5637ca996c05b0ebe1c141d283b91bfa387c0e0820f03ed36f6204835b1b79364e6c980b6a3bb020c11b802723b949be7118e1306321a0c33e867f01ca0d546c58269047a49ba8eec6830cfe020c1198237019607248ee532b888e4ca602d931f877a0e9a98ec01307454aa602d81bb002a07041d292a91c014c6601480caa61308ec02452f9826e) (ReplayFast.packedGroup 6 0x110403c806d00b6050c05b86dd0f761d7c3829335038215fc97481fb261a391209fc2c1027e2d6c96586b11c192d6e037845b027e117c23084410c4a18742cb8b5b1afe050c6c1d2030afe18046fb4d7f989a360c99b4c4d84ea09fc6fb4b5ba452381a09fc2c1027e4b2c9818e0c827f01bc22f846108b6110403c805b0c4a18742cb8d7f1a82313409f92d71bea09fc5ad92850d6d04fe0c0813e989b1a0433f8087082210ec6278c530bde31326bfc2c1088201e40368143028246a46c3813f25ae383419a83451c1504fe037845f0882360409f8d7ea35301bc22f84411c26380409fc27f027d361e01d83630822024c36887bb0ebe361a160c0d70581394615f85c517c537ce22d84611ca9363e03280ca8afb363c96b8e1483871bb4389876f03850b06037806d0d0619e433f82c104420c1c2be917508be14d46f991a922b6388422492491ca2021c11e85f304d22c8a902c6c70f9a1d5c1c251a988a637ce33c806f00da15f422f85350a6e0214204836f06b610142059175058209e40c5807900b602dc36c86dd0f961eec36687830ebe37cc726803f22b638848d49249047a02528d4c3c308e5456e042867908120dbc01484050cfe1d0c06580e322c1454609284bb1b7d37ce02d8d8707460ee429f8e4e8afb01bc2be8df31a8e113c2be4e5186321a0c33e8e2106aa37f619e8c369be719e403684410a6a112c2228d3e8afb0b0413c818b00de01e402d80b70db61f3437687130ede15f40e18d47896e394a2ddd23b1b8504960c58079024915f6160827900f2062c02d80b70dba1eec3af86db0f9a1dbc38986ed060e01bc28c806d0cf219bc0e18d470afa14d46de85bb074536f61de8d3f8a7e39622ddc71300f200541b282310b7645422bec2c104f201e40c5805b016e1b6c3e686ed0e261dbc0e1857d00ca1b743dd875f060e01bc22d8e59077a4aa41158239266e34ee05f829883870c1c13c818b00f219bc27492a30b8a0fc411888fb045e31dc20585d7002206fc0e281c304721a540a3815f011e453c69d8d3f009e02aa2bec39f058209e403c818b00b602dc36d87cd0ede1c4c37683070c4a18742cb857d1a83490c901457d8c3a0e7c3128597060e09e40c580790cde13a495185c507e208c4638822f0bae07040e281c30afa35048a74d8780b6361a160c18b00de01e433c82c1010a117c20480351b7a08dc1f1845324f136f633c845f010a102401a82370cf2117c042840906b60f8c02d92791b7a1d7c3dd86dd050202da160c06f05821c0426392c485830a040c5806f00f2016c05b86dd0f761d7c16092cb1c2636ac6f1c4b71c2136ae965805b06c636ac6dec06d00b619e429a83a3077a081a6d5c45b1c2a361e1de83a285830a040c5806f057604fc6c3806f031601e41608da3896e37fa160c28100b602dc0418233046e08e40dd81c9096e1b643e586ff1c4237b410782c09b0f0a0403c818b00b602dc36e87bb0e0a1d7c1cf8d831c02490c711820f03ee00541d44d8380f2016c05b836303da11d46fb4d498a7e380a23ac0830db61f3435486d90f961b1403c805b046e007c01881bb0392378c01e8215002e01cc07783b91b2e469c6fe41ed86c6016c05b86dd0f761d7c23a413f810601e402d80b700de4b1c96b8233046e08e40dd813f096e394c36d87cd0d521b643e586cd00f2016c6f68d89007a07b209fc07900b602dc36d87cd0d521b643e586cd1a9200f46be8e011afe0d8c09f4d7d80b615fc10591709a931b6c3e686a90db21f2c366807900b637bc6be8363007604fe09f809085770a0403c818b00b602dc36e87bb0ebe384c6fa8b5b1c22131c15d4b5b80b64862373c45b16b51abe139827d1bed0aee0928db2840f14fc70a412581e20afc905406f8cf201bc15d91751cae049410383e71c9248142fbc6af04f6114c03c805b03821b842bf8d8322e10f9e103807903160c1c1f34207819e036c10343e784f619e48ba8e5708a6021402d80b70db21f2c36683e71c52180472f91c308ae136c6c843e78cf245d46a48e5708a609ec02d80b70dba1eec3af85f700ca1b7c3d887450db61f34389806d0e86397c1f393310ae6080410281bb057208c42f7832c87cf09ec042867906b600542048231017e17841f345f79cae114c02d92e11c0904960378679057645d472b8453010a01e470b91ed1c0a09fc2bf81250bee39240c586e6824b049415d46e7810a47b47028d490cf245d472b86e7244e360e1078e289a9319e48ba8e5707720ef4728915b1cbd1b9e33c91751cae02140368dab0e860ef472f42bb81ae0aea292c57f18e10aee0378e5b089e0aec72485f71c2e171429286af9c0a4a74358452580de17dc70b807902761b84714820f15ea1abc2928aa48dc301b499783348bef01e4036805b010647b47028237067209fc0dd81c9057237cc10581f50e121e8437083e5830202da15dc06f089e01e402d818b050202dc36d87cd0dda1c4c3b782bb2596352470b42bb80de113c03c818b00b60a0405b86db0f9a1c4c70282bb1c2e171418381c104610aee0378e05089e01e40c5805b050202dc15d8e290c020f9472f45c3816e1b743dd875f243111d62bf83a887cb38a4107808300da016c11b91dd037611648b8857f1cad0aee04186db0f9a1aa436c87cb0d9a01bc03c805b25ae08cc11b8d910472)) (q (ReplayFast.packedGroup 6 0x1bc1f283bd1ca617b41f983ef0b8a001c48043e580f2062c02d80b70db61f343b787130dda1b643e586c508c2117c03785291ca617b41f283ee8a5301e40c5805b016e1b743dd875f0db61f34376806f0a520c1c98e814c8a5301e40c5805b016e1b743dd875f057615fc963922725d2082c6f7413f80de01e402d8679027e360c6c485291c9237ec721818d00ce45d472285f1016e1b6436d87cb0f9a1b143b78e4b06b600546f583b31a7d362633c844708864692294c18b1b0604fc037807900b617c405b86df0f621e7c90f852926463812294c67922ea01e40c5805b016e1b6c3e6876f00de14a46f68d890dbe1ec43cf86db0f9a1dbc0c5806f00f236426f6c3b300ce01e40c5805b06b6005469fc3b10ae601c48b845298cf245d436d87cd0ede01bc03c8d3f0a5236261838c6707ea37b2294c67922ea1b7c3d8879f0db61f343b7818b00de01e46c486990a52332c70792eb08da0fba707d27907de0f3c2068e0e9a7f1b6c3e686ed031601bc03c80131a7e052290fc6790c4a187472b85970d32480e91c8d209c9f038c0654e4d80b602dc36c87cb0d8a01cc00291709b0704fc037807900b619e433780c30882360c7248d451c8606348ba8e450be202dc36c86db0f961f3436686ed0e261dbc7258007002600541b4836b029a393470683090b8a349411683f30d264b7a726d2d70466361411c84110129392e1fa83ef1c1a104496b8d849bd719e48ba8e4500b6001c1af80731c82084c1058e4b0aca37aa6f6c6991cb5364623286810cf219fc6c486990a5211a41f78cef24f24b5c21d4d899cb6385c1f792d7082236426c1c13f00b601bc2208079031617c405b89a10dbe1ec43cf8d8303161104092852d097e37126c1c18b088236062968e049a7f119434086790cfa151c0d68c439a3a178468c49a180de19e472b8dff0d32319c1838e11258e37b41058ae69203384496b82331b1208e404a45ed84fa02fc0618079081610342088e4d1b124b5c0288e11260a029a1f2c18b00f2016c00392a300e6384410592c71bd904fe03c805b088a0ef409f85f10bda39240c683e48bdb04fc2f883bd088a01e402d818b07cb02dc36e87bb0ebe0b061cf83a3074e0d6c1b1923b248504fe1de844500f2016c09f8e491bf606342f892e2827f11141cf846500f2016c0c585f108c602dc36e87bb0ebe1b6c3e686ed0db21f2c3c1818b01860ef4222806f00f2016c33c83a306b6004c2039327029101be06b82c107ca19e4037806d027e14d429f84b71ca90b06037806d07ca17b422492cb00f20b0419c82b905ca060425b8e111b7e09ec93345ed87ca01bc03682c10bda12dc91445ed8c52187419a8339068a12ec17742c187ca01bc16083ff896e390a1f2c06f0cf201b409f8535058217b41ff83e50d6224021f2c3ff0bda04fc037807900b6114c6a48c4d07c9240629f8e4687ff17b4160921f077a11142f6867900de01b409f85350a6e01e402d8c4d1202050c05b8d7f07fd240630e839f0c4a165c6c145ed873e19e4037806d027e14d403c805b1202456c2f68701040e09ec0c080b71a7e17141b1806500da016c36d86dd0f9a1eec3b7875f07e20e8c1d4840b07660ee42b98201003e00b401a8d8f01ce393c265839c840f4b2c33c82070a6917b6480806d0cf201bc09f853522b64b2c1608079088a17b47228e13067209ec15c82e50302499c6e045ed80b604fc037867900da14d429b8901077a111403c836307461d6c3af87cb0f761e0c36e847308220fa42f680b70286134462145eda59609ec2f68d811342038c6c74901827e01bc03c806d00b6114c48092031a920f963af87bb0dba0f926a4c453073e19e4036853500b635241ad83632476490c6de83a6a47719e4916c0850811480e13d827f0be20cd46fa8e03068a020c07391ad01953526229867900da14d402d83a90afe3522480c13f08a619e4037806d0a6a14dc03c805b077a48b41ff8901247609ec1f2490180b604fc037867900da14d429b82c1073e0ef491683ff08a61874312859700f22404901523b873e19e4921857f010a10246fa8035046d0ffe229839f0cf21b6436e87cb0f761e0c3af847307460e9c205835b07fe490a916c3bd05820e7c09f84530c3a18942cb867900de01b429a853700f2016c1b183a30eb61d7c3e587bb0f061b7423983e9235224060a180b704fe4cd209fc06f08c204fc6f9890124531804710490180da0b040378461267a04fe160806f08c2116c312861d027e391c4808e270d62380c2cb857f041e49ca480c06d058201bc22d813f1c8e0cd41a28e3c827f0b04480813f243f1ac48ecc6011c3904fe037845b120204fc13d83bd08be1184220807900b6189430e85971b0e17146bf80b7028646a690185e718ed361e02d8e231c02490c107921e9aff1b743dd875f16b70ef402d8b5a92030b04037845f120235fc72291eb1c6d35fe6bf8901027e09ec1de8441017e031c03c805b06c617146c38201037608c48ec87149b0f15cc974875d05321f3411c8713045d35fe480806f08be0b040368d7f1c8a0ce4172927e9aff110403c813f04f6016c0a180b70dba1eec3af83bd16b70d8c1d14901858201bc09f845f00da2d6c4808e45066a0d1471b490180de187423086250b2e0b0403685c518e215fc4804b5b858201bc09f827b08be) (q (ReplayFast.packedGroup 6 0x1b433c813f00ca052c220844908aa113c1b480e7019625d42f9896c86d319e472f8e5922b614d20a5c18106d204fc965806500de04ec03686830d0219e40a5869306720b944b591f51172039c3a180cb00fe25b40bc85c5102a058c6c5496b9172116493d48b9826e370a349c14b06d204fc965806500de01b410388b912d60ffc34948b99c8e039c3a18d3e8d2719e47068e150d32039c6c442079be6081c20783ff0ee1103e72384591c850ffe33c8b5a840f385422c8e1082970da409f92cb00f201b40a5833905720b941ff869301e24c4c207820704f6482a1ffc14b027e01b419c82e506d24b2c037807900b64c4c207845b08be385472c827b07fd0dae1b580b68d27052c09f806d06720b941b492cb00de01e402d8dc31b661d0c13d8dc107ff02dc2fb836b8bda1b6a0a5c369027e4b2c037807900da016c33c83ff237602dc36d87cd0ede0dac349814b07ce14d48ad8dab0bee36f2349c07900b604fc96591bb12e50ffe1b4813f259601e402d83ff237602dc3498e4708b63922349c6db0f9a1dbc1b4813f259601bc03c8de507ce116c22f85f71cb10ffe1b4813f259601bc03c806d00b646ec05b86db0f9a1dbc621836b9c1a391c3a185f71c890da60c08369027e01b4349436986d604fc45c836912d60ffc724496ba59601bc03686790ee214d48ad8de3060e318c2e28d468ee319e472b8e1722ea0c1c6e38e5a86d301e402d813f117247c405b86db0f9a1dbc965806f0cf219bc3b88d451c1a390c8ba83691c8922e61b5813f259601bc03c806d00b619e41de88b9237602dc36d87cd0ede052c7068e490bee14d48ad8e4482971b743dd875f0db61f343b786ed027e4b2c037807900da016c33c83e70a6a456c1d18dab0026052a1f3c06f00f2385c1f385f71cb522e61b5813f25960194037807900b619e48dd80b70db61f343b787711c1a17dc722808511711dc636f87b10f3e01bc991436b827e01b41b58693867247ac1728db88bef0d8c1fa440f8bee385a1b5c77106d6062c37084611c850dae3b8813f259646ec037807900b619e433780b70db61f343b7896b1a8a3834721917508c2391472483698b8a392c6318d2507e60da41b583090d26103c8a7496b827e4b2c8dd807900b602dc36f87b10f3e1dc403786790a5a25ac1838d9198c61784633496b9c2e11847084771827e01bc03c805b077a36440c581890dc236ec22f8e4506c6392c3b887bb0ebe25aa6c8c13f259646ec037807900b602dc6c886db0f9a1dbc6f58e4908be39141b18e4a9bd704fc96591bb00f2016c05b86df0f621d1436e87bb0ebe1b6c3e687130dda364405f806500de3794183814d00260044998822b0ae608e49904de5a596385c22f8dab8dba1eec3af92cb1b56384a6c8c3bd027e01e402d80b70dba1eec3af8c43262625ae4b58e2c988701e402d897392e602da5adc3070d32319a4b9c6df0f621e7c5ad496b80ca0b641028573074d1b860c5818d1c9104fe09f806d066a0d148d6806f0cf225cc370896b1c06039c3a180cb1c02020c4b685c51be925ae09f806f12e61b840368335068a46b433c896b1c6238f48ba80e71c6e032c041896d0b8a382a4b5c6e112e604fc0368335068a46b403786790c4a18741cf85970afe38f44b580e7019525ce370813f00da0cd41a289731c62116471e4973827e01b419a83451bf21874312839f0b2e01bc33c83e48dc325cc09f806d066a0d1437084b71c611b8623286810cfa151c370806f0cf214e46214973877a04fc0368335068a25cc6fc4d839a3217bc68b497380da04fc19a834500f209fc972457da41e02da0f1c277236d04fe09f81e31c8e039c037806d0cf215f44b98e4300ce45d469fce45019632be33c8083261625b24b9cd831bf515f609f81e31c8e37ec03786790c4a187422c8d3f1c85078e09f806f0cf218a430e81e30afa114c2dd9175098e0bcc9009251057e4bf22ddc679088201b429a853f1ca915f633c845508a6113c657921e83c7062c09f807900b6078c2be85f1016e1b743dd875f1a92368c0f1813f0afa062c03c805b00da17c405b86dd0f761d7c6a486790a6a1464092853f0b7515f603786790c4a187422d84611be634fc70141e3827e01bc036867903c615f47028e030d32039c4b98d8992ea032a2bec18b00f2016c09f81e30be202dc36f87b10f3e01bc33c857d22ea36241838c631bca319a6c4c06700da362472f8e1701ce24026c4c18b16b701bc29649a182c64c5a2bec06f0cf2189430e8597243e0f962bf8b5a83c7062c09f806f00f2016c33c80c30be202dc36c87cb0d9a1bfc1f289a108b2397c701869918ce0c1c70a857d258e08dc119803b1be2007c01881bb0472082c0f180910216057c08c8da887cb062c03c805b016e1b7c3d8879f00de189430e839f0b2e36040c5807900b602dc36e87bb0e0a030c03786790afe3184690830706461a6470b921d03f504fe1f28dfb027e01bc1ff8d838cf2189430e839f1a7f15fc2cb8b5b9a42178468f45ed8f9a1dba1f2c449027e0f942f884b70bd9240604180ca8bdb01e40c5805b016e1b743dd875f058245446ff4529810a1012160c05b077a0b021f2c18b027e01e402d846108be17c405b86dd0f761d7c1f28dff16b638021f2c0790316016c05b86db0f9a1dbc38986d90f961b3422f84610186) (ReplayFast.packedGroup 6 0x4b1c96b823300fa37246bd8239016e00f4208922f012915ee06380c300de196403686790af646d40ae803101ea08dc14088b9040215cc353845f12e61dc2353c6a70af522e6061867900da0574018823701ea46d403786590d4e117c45c8973831e4bca45cc28100de19643b886930afe494a3b8c0db088204fc373cdc1026a369a353d1b526211a4e2bf8df48af7036c220806f0cb2016c1408693259647ec945845f029602dc36e87bb0ebe15ea349c06f05020ef406d84410cb2372c2bf86932516117c2f9469380de016c96392d71b9235ec10586a68be701bc6e5857f073e187431285970502036c220805b0296378434c89930b7702dc36e87bb0ebe4ca226dc8551bae19e4040806d08eb057407a81351b410f9e1f38dde881f376c8da815d1b7e03d41fac1351b490f9e8da84c885830b046d943e584fa37d21e8c08123a6057401280f50196038c0be42c1826a366215dd1df0d8908ae037806d0cf2376c708921502b9052e0c781931b8a46d46f0413f80b601f435b92e880df035c03740a99bf619e4312861d0b2e390c2bf8d1e80df01bc09f80a902961ac48fe9251041e08aa0a5c0a9027e01bc34186790cfa0aec8fe814b060e0d5419e8c30829702a422a814b0cf24a54724917508a616ea15dc0a9029604fc03786830cf218a430e867d08aa47f4229844f249e020c8f682bb0b760d548ba84c705e6391419e9300857719e48d240a9827e01bc1e880a90d620b04115c67915ce1784571420780b6083c2f940a987a2052c09f806f00f2016c33c8181040e4b2c92380b70db61f3437687130ede08ac1f282bb1c8e390c8ba8e45195e17141fa83f3002600542058149045a057c11c823d1b0a039405443e58456052c0c0807900b60f4409f82072596491c05b86db0f9a1dbc36c87cb0d9a01bc33c83e51c8e17dc72280852386115c26d8d8487cb08ac03782bb860e19e46c8422b840e4b2c7058207259638340c083d1027e491c03786830cfa08ac5ee8355260108ae965807905720b649084207829606041e8806f00f2016c33c85f1016e1b6c36e87cd0f761bb4389876f0e0a0f9415d82071c8e390c6fd9175041e391490d83f50ae60d7c1e68e40840f01bc0a58221040e17c40c080790cf20c1c631814d002208ac11e924924a601bc183867918ce016c10785e724350aee1f2814b027e01b415d8e47081e477470642bb87ca060403c805b0be202dc36f87b10f3e01bc15d8da31b010aee0c0807900b617c41e8806f0cf2083c15d83e70bce2b9a15dc3e507a204fc03786830cf219f493c83e305761dc434c835525350f9e04180b70db21f2c38e857d22e20ae40dd8bdd046a08e414843e5830201e402d85f1016e1b743dd870507a20e7c1f283e7060e37ec107857f24350f9e30e86250b2e01bc33c8c6318ce17bc63043e58c3a18941cf859700de19e41f383e51bf50f9e037814b0dce060403c805b0be202dc36f87b10f3e1b743dd875f07a20f9c6fa84751a92360223ac45708ea0d8c70043e780de04fc0a586e70c3a18941cf8597030201e402d85f1016e1b743dd870507a201b410783e723ba0e7c33c926b0afe31841918d2087cf01bc0a586e70c3a18941cf8597030201e402d85f1016e1b6c3e6876f07a2030c22d845707ce08dc349823287cf0f9c2bf91408dcf1874312839f0b2e19e41f28e028d2706ec11c869287a3052c09f806f00da19e471386e70d6237dc45c8e2107a211648ee8e070b8a2b8c1098e2b07aa01c466448b98d6237dc34186790c4a187433f839f0afe165c68f8c6115c2082c6f382210b8a08947118b4f238609a2373c13f00f2016c70e818b050202dc36f87b10f3e1b9c7108e1d031601bc25b852d1c511b9e09f8e1d031601e402d8281016e1b743dd875f0db61f343b7814b1c4e01bc036867912e64b2c70388b90dce0f9a4b9ce2712ea116c6a4414b8892052a1e8c67923ed052e300814a8583083c92a414b829604fc16086b12452313403c813b00b637dc1e880b7031a47bc2638e2887a301b402d86db0dba1f343dd876f0e0a0f447038083046e0ce46f381bb0572082c0fa43d18cf245d4711806f00f217141fa83f315c60d7c109846b1c3e38ac1e88cc885831804160469380f2016c05b86dd0f761c14037820f236607d415c8bdc858304fc0a58e1d1c4212dc714818b00f2016c1408972829704fc03786790c4a18741cf814b0d62165c30083e51bed052e0a592cb00de04fc349414b827e052c03c805b0be20b0405b818b23b10b0636e87bb0ebe0b024bac39f0c3a18942cb86791c3a37dc714896b8d3215fc690414b80de04fc0a592cb0d621a4e3008679259a36420a5c3bd073e119409f806f0cf2189430e8597189a1a4c0c5818d0c0238746fb8e29029615fc22f8d1f0b8a361a0a5c05b1bee379c0a5857f04161ad2349c13f189a01e4036805b016e1a4c36e87bb0e0a25ac19c82b924da49524b5c13f189a1a4c110807900b602dc1cf861d0c4a165c1de806f12ea2d6c4b58e051bf6117c1838d7f1a812d6e1cf861d0c4a165c33c8df7259a15fc6304975827e313403788b912d60ffc6fd496b80f2083c2bf8e4c91730ffc70e4693827e01e43008df71bce06f46be45f3818608dc11981bb047245ca1b4d28904ee37da0a5c06d06720ae40618df71bce082c906413f80de))))) (q (q (q (ReplayFast.packedGroup 6 0x1164065413d80da113c6ae805f027907b603c818b0e0248840378083046e009c119823925ae4b1c10381ed0583039c22d80ca840f1874312859700da19e46ae8d6d22ba25ac6b941ed80da35bc09ec06d1aba35c46ad8d4b04fa010c20880d501534b4c04a406f8c4a18740378207031606243708e451bf638346dd84c70b8a165c72180a90afe050c638406f80da07b4103813d1ad218a430e82f300de0c1c1608e011b82017c0e080f1057e2f9c5f185ef0dd607ea160c3070c521874179825380da35747288d56827b081c314861d03da0bcc7068e131bea36cc15f8253073e12dc33c8e17027a1a6460e42539a8619e4312861d0cde38442cb869317c230646118c21060a13a434a85c10b72453a115c697060611d20f6c0b303da081e94588d083db01b433c86250c3a35746b48d6f060e1714631915d098e165c2928d6c83bb01b46b7414b80da037c6b840b380da357a037c06f04f209dc6fd406f87ca3832036c06d029607b4037833905ca02cc0ee928704a6117c1e841dd80de1ac40a540b3829601bc036833905ca4b2c353406f80da19e4115808500de0574019840908be094a037c22b010a07740f680ad0166052c037806d0cf2372c6e882c11b9e0cd419c823706760ae401a820708110b060ee806f1ba2372c1078679045645d46ed83e303da02d405680b30cb2016c312861d0b2e48fc8f98a692436478c35a91c3077a377a115c06d0cf208ac040815d006208dc3ad822a84a746d40f68137030e3712115c1dd03da02b4059814b00de01b402d8dcb1ba2083c1f38083238e08dc11c8335067206ec8f441ed845601b40a580d704a608ac0f681dd0cf245d40a5806f00b6189430e8dcb1bb6374410782710b2e114c2bf891d10a249c20f6c14b03da0b048df814b00da0ce41698d9f029601b419c82d300de4ac2160c14b03da01b4129c33905a601bc6ea41ed81ae052c03686790c5218740f683350672094c04091b502ba0bbc0188345046e0da48fa4253829601b419a806f1b9609c49508dd083db07b4115c06d256507b60ee806f1ba237746e5844f041e01bc6ee807d029601b402d80b724e21b746e787bb0e0a490419c41dd829601bc03686290c3a0cd419c8345255e0bba0a5c06f09b608ac0a581ed25960fd40c2867922ea0214037806d0c3a189c0ee82c11bb5077633c9175010a01b430e8627080a094c037805b03b91016037805b236a07766e891fb01b2114c05b86dd0f761d7c20281dd247510160378dd108ae481a0f6c1850cf2052c8ba808500de01b4207822b029619e48ba808500da187431381ed058346d4129c15d0066102422f84c883db1abc1f1806f00b637446e5923f08a6036410781ed24760dbc6ec83b91c9a1ad400681f683db01bc22b845f0be6377a0a5c14b25960f9c33c808100da057407a91b50dce052c96583e70cf20204036815d01ea46d4037865925960b020a5c185045607b42f8814b0cf20204036815d01ea46d437385f1045607b40a591b50c5218741798743089e4a4c33c808100da057407a80d7236a138c202807d00b602dc36e87bb0e0a1b643e586cd047201bc32c820f2366177c5ee917103f20fa400281bd057e02546d782531af1052e0378dd11bba376c6e5807d089e118c0c7814b098e36b2231c20f01b201bc32c805b097e36b415f85df0af907b60f692cb0eb60f9a0f6c22b0be207b433c808100da118a0f6c39f0e0201bc6ee8dcb030a01f40378dd101b207b2271cdb5026a366a23ac4e3229d10166d881351b2d0fd697792471c0d08ae037806d0cf208ac6eb8855010211d2115c06d0d0219e433f822b07ea4b2c1e8857b07ce11940428405081229b46c743f5845601bc036867907ea1c2404291750812376c019815c8e130fd42f8822b00da0f44384475b8cf20204036815d01ea46d437387438cf20204036815d01ea46d4037865905831714160470980de196402d8ddb1b9637741f3807d089e4b1c96b84b71b9235ec0a581bd0416033c2ef917087eb08ac037806d00b619e41fa83e3010a1014204840b00660d6c1b7919d1bb248fc01f83b908a60ea452a875a87eb01b42f892b3073e1c04037805b1b9637741f3857f06c64b1c1d48dc90ec606f410587a10e1207da1e8c6830d0219e41e843e780de4c6a115c06f04560fd40a583e70502031c965857b236a19e4061806d02ba00c4075844103fe0ae4353874301ae370c70a807b24151a9e037865923ea171493f457b80de19640368ddf0e864a2a1f3c06f04560fd4061806d0cf20f9c2bd91b502ba00c407a82370ee245d43a18e548af7377c22c8dda87eb030c037865900da19e422d845f1bbe39640ae85c5006208dc70a43e78c3a0e7c115806f00da189c1fa874307cd0fd6037814b0be2030c036867907ea118e8da815d006203d411b877087eb1104061806f0cb2372c6ee928b00fa4b1c96b82371b9235ec0dd80cf1af908ae06380c300de01b433c857b0456052c45c82810d4e46d40ae803101ea08041fa92cb00de119432c84630b1225cc2e285fd1cb925ce2fe8e18917301bc2bd822b029617c445c422b818601bc32c84b708be08ac2e28e529173030c03686790d4e46d40ae803101ea08dc3b883f5a2ea0fd46df477180de196416085c50dcd1a9e06d8441018601bc32c805b0cf2376c8ba928b1bba) (ReplayFast.packedGroup 6 0x20c11b46e780da4972370c06d1ae51b7e0368d708dbb01b46b646db80da35aa36cc06d1ab91abe0368d5a8d4f01b46ab469780da35422e0c06d1a9508ce0368d74845710bc34840b7845608cc85790e120aa060486480791e0e04e405b8fdc8af71c4411640b781e603740318131033a446c05b823b0d2e423205bc1c104e2017c11687130f9a1b6c05b840f88a212fc88a4233845608cc207904b1dde426c85f8f6f00f2062c13e83070382033c11887190f421bc40b186590afa3f1c11f869720fd103e139840f208a3adc7a99049041e01dc11e81c1045a15ec148440f84e601e420785c11dce3da406c820f00760cf40b181391c363f0c12190730d2f014c07980630262030425f84b50982047c8b484af006e153c1be45c180be062c03c827300c60c1c0e080eb046204c4389819d0f9a1b6c2e080d9016e1abc34b86a68d5f058c353cf8308a212fc7c045c184e6170473b4697847a15f2207c07904e6425476b840f1ec5059674681651ced1a5603191ca846708ac119904b1dde426c85f807903160c1c02d827d038208c438987190f9a1e8436d86f101ae02dc32c8fc701e6018c098819d21d2114425f90e68cb301e40778161028d08ce11582332092425477380790316017c10781391f8603cc026833d04e6018c09880bd0cb200fc349d1a7219519be215847a8cb3036403f84bf097643348688451016e46cc36c82390f96029c3628073077a0ee4867842b219517ce39384758f6a1c6a119c22b00c608cc02f85f31d6e04e47d480f30262067483080c9017a03cc026833d030a036403d827308ea057c08f8659016e1b643e586f9037214dc29c905f099a11fa32cc451097e41722f9c1c100be01ec139806303160c1c11887150e261eec3e687050db61d0432c85f301e604c433780d9041e02dc90d833d031609cc2fa83288cdf06740c582731e3e037405b8451097e3c5a32cc273038203bc0b083568be709cc03d81c1060e08c438987cd0db61c543dd87050316017c74680d9041e02dc2f4921a846701ec13980631dae411406c818b060e04e47dd80f3026202f40ce90b90be61f3437687130462136c00882328be7016c36d80b70be3114425f90b48bd712ec83041758bb21a420b9c1750d1e05ca2e3c5dd04c91706069823d02c615f2075c0eb01e60d5c2dcc16302c23cf22bec07b060e08c438c87a10daa0d5c0018090852309cc06e833d05210d5e03d818b060e0d5c0a3457b8e3e1c4a115c22b1e0e149609b901c89d300cc8bd8120829b01e40a6422b84563b5c271c1372009136e03d807f046208bc0df8239246e41a2115c05f04fa08ac15f8ffb201e3a9c80580790316036418381c104621c4c3e686db0e8202dc19e85eb065111d60268118845708ac231ceb7081304dc7fd422b84fa017c03c818b08120c1c0e082310e2a1c4c3dd87cd0e0a1d048db92fb04560cec17b440f860e036401d823d045e1c643d086d525ed102680581371dcd05360a6835786ae08c2202c535091e13fa1abd2b70ddd0d3e3d08746845743741078efa83870d5c344834e82bb1d243bb415987ce01bc0a7c34524c20cd2037c3e700da35a40368d6f029e0564965867d0d060d5403791b500da35846ab833d10e601b46af8d611a721a0c33c866f0cfe4a3c07a8d4b04d2467411e92a5165206645978b170b7e171c1158d7282b301bc8da86290c3a0bcc33e8683029e0d5417b414f827a01bc09d8159029e070c965806d1ade17146af415983864b2c037806d1ade357c0ac80e70536113c13c806d236a355c02e818500fa057405b813301a235449478d4a87ff02040cc82c082b301b49658d5f0b8a113c13c91b51aae01740c2807d1ae2052c05b86db0f9a1c4c3b7815d02b208e41168015037e0fc46ad8411119a352a0aec6df0f621d1436d87cd0d5209e403691b51aae01740c2807d0572020433c833b06561a646b98199096e057495c8d6d01d603d46ad83631aa206fc023801687cf01b46b341c3827a01bc8da86290c3a0bcc0e1430580ba017c6d841c38276053c8da808100da19e46ae8d6f1aae017c13e807d030a0afc22785c51abe4a4c96392d7046e08e46ad8d4b0062034402180a9233a0fa40cc8c1d0d3235ca037c1ed00da35a40368d6f00de070c33e868306aa4b2c03683051ac1070e09e81dd00de4b2c8fd818b259646ec03686791abe113c2e2830718c623d40e187cd0db61d7405b80cd01a2352c1f38d6d00da4b2c6af83070b8a46a42c486250cfe0a6412c856a87cf113c1b188f518ee179c1d443e5a4ea08c2037c1ed00de04f21b4c30300da4822037c06d1ade01bc18183690d5e01b46ae818b00f2037402f844f016e1b743dd875f00da04946ab84c7243235b21b4c67d0d0601bc1aa806d0cf245746b9833d0d32328a182c06d1abe17141838dfc860701b46b042538dbe02da119c15f028d01be0368d5900da35a40368d6f0be21a0c34086290c3a01bc1798233258e4b5c0bc807900da19e46ae8d571ab6352c02f82bf089e010c0b180d113ee48c41f489f0846718a430e806f05e608ca037c06f033a01b4341868122ba35cc1ff8d5f25ae05e44d08d4a846701b46af830704a501be03781ed80da3562037c06f027b01b46b4406f80f201bc0418237004e08cc11c92d7258e062c0f6820700da04f46b7420781ce)) (q (ReplayFast.packedGroup 6 0x3c7c78b819f00ce032a263c4c71d4d21562208fed088e49dc7f7485181ba060402f826f00f6214405e80e51d1a3c740b081331d4e0b5419884bf09760cec78b8f1f08a214e44ce4851838209bc428822d047208ec7468ec70266013c75380a3014e0b5428a8177062a0cca428c0dd0302017c137807b24664b3c74681331d4e12ec3efc4551e3d1f6693292e70fb11f6e01381ea8fb30a241164741a3821d023e8c42f0fa11f5e15c828d03c51f5623381748fa7013c38380a50246098412f85110fa3119c34847cd857201cc3e5d1c903c51f0e1b683b08bd717ac38a47b78f6e1a423ddc35d07491ede130842f014d1eae0cd869484cf0ae40fa426384ce1a3413147498f0611ca3a0c45124c908ae6e0822b2065138e27180b68cc31bb408c855b01f218c416b866105f9138e76b90a702723eec96e84e28e3b039421580a68e0f013409180a3015603948bd4467868e0cca1b9c091119e08b2193c2d505ed0b762e9914e8377119c039416586e60dc431840b780de02dc15c832700be06ec0b290e1209642fc7b78279060e062c03c81c104621c5438b923324d24bd40fd832d01a217d4967416583760c9c03780b702ca432416e90c48cb31c4426dc75b0a750b767b4833d2092058c32c90731dce04dc09c900b1f86018c16e82d101e6014c08c811f0a2612940bc91690c620c5426d465984e20824069804304861eaa290c7490e21136e2a78915006d0a3638386e9025505961938271037601bc05b82b90382136c32c81c104e2148438a871724d24bd40fa820f1e0e083c10481c10e020a1c1468e771d8e15f40af81650df703cc97f44db864e070413881bb00de02dc15c84db0cb33d4c11e822d1d6e1c5410785eba4d2078a26dc1c104e2148438a921324d207d41078f07041e062c26d8ea68a4308c41168307047a3df20ddc32700de02dc15c81bb21c2412c85f8eef04f20c1c0e082310e2a1c5c93491ff25ea07d4380820b0426437419d907f21d6013c32c8fc7026e403c079811f02320c04289816f0cce0a462b1869083770c9c03780b70bd641248648ee700f2062c09c8fc3057204dc805804d21920cf406c820f04e201fc02f806f218a12ec868829103ea06ec0de90730e82433422891b304721dc2148c33d0e0e47048f286fb25ea499438e832b088e0a4429090cf047206e4072815f01451ed633585b68f6312fc86645eb864e09c402f806f016e0ae403d81c10bd63c1c82a820f01b204dc0c0813903c640747ee8703238248cc932822d04764234026807f00de12ec88d8451222a43c43a0c0f300c60b74168811f094a18c48b48379006d17ae0e08271057217ac1078eb7067a0c1c380823124661d022f5c1c100f609c402f82b903c61c0c38391c124661bec97a8231045a0c1c11d8eb7207e036409c833d026e06147d4832b1ff649943d8815f037214842f547b181e6013c08c47ad8ca20baa178c0ef06ad0ba6174862305e113a691183a4864f01bc05b82b9208a42bc84a909b060e09e41938f63047a08bc38b92f5067a1c0226dc0f102550c9e82290af0316425413c8307213601bc05b82b900fe3b5c09b900500c60cf419381390e823eec919804d01e608c411781bb002208e401b92d502be136c05580e509d115ee137857a8afb09e42be44e9804213a23d5c0771c3502a603b80a88f53017c8b8469b8ce21a6a3d1c0d1246116160338584827f112c09f46b580c21ad21abc27906ad1e8603d92c28bef01f42fb452d88aa14b2092c27d02491e7e030926c8f33113490b478f8ce248f2103c067040d1e0622293308eff09dc91a40af8cee02ba3bdc67725191dde036915c8ee3014c0f5476f8ce246423b6c67922cd01ce02d80728b9319cc2e444ef8cea13ba275c67509d5051e03c814683eb017c0fa409580ee0252116c07b0459052603c8148874b01841d2409180ee02421f8c07d07e10e8e03083a2875301841d443a780c20e9a0fdc05f03f507de02f81f683f3017c0fc412b80ba04aa1f7c07d07dd0fce03e83f2812701dc049409780ee025a3b5c46d22750ad631b82b4856718dc15942b78c6e0ada250c6350941127e31a849e893b18d424e42b18c6e0ac2118c07b04610c2e33b830a89e319d427844ed8cea13b2188c67706210c3e33b830e861b19dc186465b8c66196a24dc635093508be03d822e8e631f0c39847098fa61c223b4c7d30ef51d7e3e592ec8d4b1f2c35247538f961db23a8c7530ea11cfe3a9873e8e571d4c39546f78ea61bda3adc7ab0f511d663d587988eaf1eac3c747498f561e023a3c7ab0ed51bd63d586f48e8b1ed43bf47438f6a1da230dc7df0c351c9e3ef87ac8e3f1d243d1471b8e921d6238cc7b10f3d1bee3d886fa802f1f3400b47138f9a1d5a33dc7db0cf51c463ec867a8e131f4433d47058fae19ea354c7d50cf5186e3db861a802f1aa400b46a58d4a005a380c307031609e419341e380be078a32cc1810cb11bbe31b92968ddb014c8bb4401810a1002055c07f0155029e03f80a683ff01940ff4403810a100a203c085080d080e032820284030194100420580ca081211ac083046913ee33c84fa89fb19e427e44ff8cf213fa27cc67909f10ec603383b08263018c09840a580fe0292051c07f0145055e040815682ab02040aa415b8102056a280c6790a011bae1f18158846f) (q (ReplayFast.packedGroup 6 0x8e409b91cf202d131e07582770382017c03d81810afa02f4263819d0be2446488d844707b3499497383d88be3070402f83e5097e17c42238451225517c689884452259131e075857d0302070402f8525098e06822bec18104ee017c03d857d01e604c415c84bb065a446488d844724ca12fc8e0879f222915f60c081c100be14941f2857d026e0b5a2bec1c10a4a060402f84c787ca0c9e09b9033088a12dc81540eb84ee070402f80eb0bd6017c0e0827701d619842f88327030217d41f281390be212ec26340eb8cc217c41a281810bea03ac0ce81390af9198609c8fd2898f131c7f645f582723f72075c33b00c60c1c1f2823108821c5c97a8701057204c40158e4f01d517c609b81391f290cb613b81c100be0c1c0c583e504621c5438b926925ea07ec2fa832c879b4b9c1e6457d9fba3fbc0c5845507c9131e2238fee85af40cc2239034829f0d1c01c8efb1d6e053c07382d725b23c1a16bc14f01ce06040e0805f07ca0d5c75382d71cee058c98a857c8813144c34842d780c61104073807f05ad053e77d8f1d0812053c78344098302070402f83e5088e111478f8f17098e0d5e0e08277060e08c438b92f501e20afc1ab81ab0e010bc674686610266102417843478072411476b805b01ae04e409b90a71f76401496e84bb215e42e42f8834686ef0de41bb8630868f06041f28011037e1f34834815f0e6a0d1a3e6c07b04f2475a1f2c07b04f20c1c1f247b7a39207da3bfc3450bd51d0622c83b08e0f047c356c51302f10bc678382f11d1919860b08e8c853b038c14e45eb81ce0a6a2f4d2e7045a08e414b457b888e1d7a2b3c0630336032a271c77108c700c408c442d86961a421a3c5b9068e058c7a3434782be1bec0b18f5a853b1cd412c804f014e145414e834702e90a761a6829c88133a9c1988efa879b0f3414a433183360d1416a833087b34c5411643cd847208b21a3c34b05390b5e065819d0fbd098612e86908377144434840b786ba0e8a01cc03921ba00e405b90c482e30b9c1708630816f00e4828818101ba01ec271827100be00e405b8efb041e04e409b8fd3202e066c079813109760ae425f910903c61d0487f4039816e09840b880b709c609c401c90491ea607040dd8fa925ba118a0ddc0dd02ce010416b403980720d1c0dd437385460c2a1a3c27103820dcc01d834686e704e479e92dd026e3d1a01cc0391dcd03a620b809280730f341b983cd007207040c0807901ba09c402f81331cee3a3411e8163008a08b4787923325ce12bc96786d5023e025c015803308160e741ec80e910e63c721e6c1c104e20d1c73b43739cee3a9c02092dd1d190d1e06e816305af08f41b94171816e05c4130c2611ddd0a4615887230e960cfa130c139026e3f1c96e900e8457116423c4171816e05c477381bb82723f0c96e8137201505c60ee80b709c606ec072822b0412083c1088ec71e42013c14881710cc205bc3358301068e1eda12fc26104be1a420b8c0e502e210b405242919d8e077474681331d4e1ab407f80fd0982156c318422b816e10240dd80e501ba119427180b70bd20b5c02692dd026e0f3481b83df0cd60a4411c80a3014e05bc0b8822b08cf0d1c180429185221dfa1e6d2dd009a039423283cd0472028c053816f02e210ac115902508ce00fc1e287cc879b0704137822d0efe1c542b985790b3a1b248158073079a00fc81242d7830203740e0826f00f604e409b8f95097612fc7f78fe708a215fc3d442918ae616da0ddc4e303ba02dc2f580bd0376082410782111d8e3c8402782d71d1a19840b781710cd60a4418042f9868e1a4216bc13324b23a9a0ddc0b703761022133d24d0f9d06ee2f584e303ba02dc2f48181019a070402f826f0fa6013496e8137206606ec80082f904721c1c0b7817105ae409401f8607078601cc81b86c50cd6479413382fc85af12bc08f80f901ee157c2b386310d220b5c23342f9838209bc03d822d0af61c54303833b24d240dc0fa866b05720be23eac36d07391f4e0c080cd00be09bc03d87d3027204dc7ca84bf1fce11141de875f0dc61b143b287d48fa704e47f645eb89c6070402f826f00f601fc05b85eb041e3adc78e818101c221cc3ec45eb816e17ac204ceb702723ea496e84088bd7138c0ee80b70bd2060406e81c100be09bc3e987d725ba04dc819866b037640042f5830102de05c4148c347052106ee137807b047600f4116871524661b240dd92ce8faf060406e805f04de01ec03f8139026e3fb47ca806310aa12fc3af86e31fce1b143b283bd0fab01cc00383a28fa71f4c96e87d5026e40da3ead2dd026e181c81947d38fa604e47f847d3830203740e0826f00f601fc09c81371f2a018c42a84bf0f5215e47f347d18a7e11fa2f4c4e3016e17a405e80e51e3a03740c081c100be09bc03d87d124ca470498681f48fa3111c2228f1f096e3c5a2f4c0b709c621440ee804d01ba06040e0805f04de01ec3ea8f1d0bd249948e092e703ea08b415c82390146029c0b781710fa117a63ea8f1d25ba3a9c07881dd009a09bc45c8ec70bd605bc0b885e90472029c21786910fae119a2f5c04d0382028c3e98239057217ac11648b9847617a62f4877e8fab0774026807f0382017c137807b10e649948e092e703ea08b415c82390146029c0b781710fa921ce2208447088a) (ReplayFast.packedGroup 6 0x35863ff810f10250b261648813035a134c4ab42c98056006c08c802d03fe35d406080830102358440287ff054a0acc39087290e5a1d5c1648e811cf60afc19c8e8685930a9409b8db10592183c24e4d619ac2223415082b30e521d5c6d9808501d623b46dcc485093936ce0d688ee9ac300ac00d81191aea01fc0408d6109a636cc6da8141026e39f26dac1ad12d136ce7c281631e5136c67c583071f0935866bd802b0036046428181ad01820ce44c383231ac136be24e8dad856636ae39587908e0f01fc015801b01021c1c0b94da7891213fa6d2c01b005a07aa6d1c29b04c5368631b88b09b371a7c6cd4d9f8cee020c04083111b9a099a6cdc8d70646269a6ccc07f010602047a581671f41365e1348d9381720a6a6c8c54d0c61362e2e685d31295359e33b870890ff17342ea887e9ab719dc6ad4d6180fe02046b08d668d8318fc3604d89a3021f8a6b4c72b1ad1361e03f80811e9a059c7d146c18592461436087c89b0b17444694d8188fe10ea6bfc2a322d535f628e84ec9af702140408d79891e13fa6bac02b018204c26b9c6bf093935c60b381611ea935be05c82988f071e0c3544d6d92ea126a6b5c68f06b135a63e486549acf3e940b38f4e9ac305840b18f369abf073c1004d5d80a2029a6adc5d1044a1f3c926830a9ab307540eb86309aaf264c18b80a49aa3113c1b18d4b8afe0ea26a4c57f074d351e28386ac9a8b065c0aa47dd8fba1ef26a1c411081a3ce26a0c633253e451269fc28b22b134e635e87c485770aec1d34d2189ce0fba207c23d081d233e029811e881f024446792bc846317141f84009889e171413d80d50822024c36691e70ea60fc41f98009002a103c0a18230999304048cd4caf80ae00da638c56f0bb2176c0554a6d88ba29b2621c4cb09a20e7212ec25d1843038c0534c198a2a02840be4be783e242825eec78b0fc52d6e34f8690969f18ec8cc412381ea055208ec123003a0472570c0e508f929b61ba83b094ab1bdc0b449a18bb61a424cec7050d7a18224c9c0e5014d262e1b7839c92eb1d5c3884973891212c2187c31d061d25ae2e986a8923b174c2c04915872a12c247ac6510991233632882ec91730a8418f82c886e318ac2b5856900ae0dc41ce4873872a15ba42ac73922fe4aaa428c51909f51f7e4c985e113151f662a880368faf147427747d380f201f429287b1890a1e5c3c1c78b09391dfe31d91848e2f1efc8c2471588da174c20d414f8aa2053a380c4650a751b5624484f88d5b123c27d4693822605a2330c67b0c1a46122fac7cf0546493418845f185460c422c0c07d00ee16022f4d29f23091606236841a8afb1f048c24525890a13c2263c05f0ec648948e0922b001a07da207c07d089e1d7a1f2c01d03d50f6628384fe87a7014405243578a5248b41b79160868f0d5c0c4834686af0d5c7fc819120ad0d5e0c7818b03263ff21a3c18d0316407a194c6cf0eb90c9e1d282bb857601ca184c27505023baa178c413008a02a2173c50f02f90b76298848f09f10b5e0ca80fb02a90a762ee843c83430654098414f8a9e00da075c48f0a0614bc27c40ad81aa011420b8094807300e405690951c263b9c09c8137218a3f0c80580f301d6082c109907321a6014c37d866b053a0c0408f834b0d5903ae25d90d125ba432413e80d72092060403c805f029e3da401d816301d6433c07384bf219a11443af86cd262a0242075c4bb21a2111c0758d92829f03cc25d90d125ba432413e80d72092060403c805f1c2612fc86684510ebe1b140a78073007a0a74839414f809a0ee434940eb877a1ec2056c0eb01ae3adc07583470072053c0d08efb015a09dc0e081b305ae3a9c96e80f31e0e0c1c118871725ea1c0419482b90262067434c8f1e85af0d5c3bf8f0683430704178414f81d6037c78e40eb868e09dc0e0805f00f600e40a780eb027204dc8288fa91ff64b7425d905520c206140d0905f097e417422883d28343414409c8fa9026e3fec96e9055030a12ec83082770382017c03d844724ca4704973822d04724c94079806d02620ae432884b503c6082c193903e81d7053c1a382770382017c03d803901d60b5c07381a105ce0b7496e9109097e061c87f845107b10b9e25d82dd826e1dfc80b41a180720d1c0a782d701d609dc0e0805f00f6060416e82e703420c2488d840f07a74994973822d04720cb21e6c3df0f690cb6073829886130b5c07582e7034206040e0805f07ca12fc22a845322590b9e0c0806d04ee070402f807b05ce03cc09882b90ca20c241f2926523824b9c25a81e3045a082c11c908d064f45a43b84309865a103c88d42e78302039c13b81c100be149418383e50462110497386d5026e40d4228902b040e0f4c03f847b1e8e102c01d816301250b760c08039068e053c16b81c100be0b740ce852507ca04dc25b845320550b76036853f08b6039c29a84050a0e11f216bc2770382017c03d84c705ba02f40bf819b033e04dc80b82d724ca0d141e642dd898e03ac03682770382017c03d83270afa03cc96e81312212441c71a8e3305c20b9c25a8187088e14e425f863124ca48ac3af90ff0a924b9c9128783077a0e9c2c083a3046211cc1b2830905b915f613b81c100be01ec0c08137202e0b5c93283450bd10c9e25d84c704ee070402f807b03020c9c93292e7045a)))) (q (q (ReplayFast.packedGroup 6 0x13e453684c885531534154476b8ad615a402b898a89d7147427545218a421daa412c3170bba028413447eb870e0e4c01b41ef80a202aa045c08b10a6179c42f408b81161fac465408b807207bc33b831300fe020c04585db131a09ac45385cd03b6204e31b8dd681170b2401c808b005a07fc18980c300fe00bc04181f10bb6204c135821d0aca16d41d885df1266208676890a307724292409c6490117022c0f78039062601fc04185db04d209ac14181db102626442ef89989027376432a87bf0f8a1c8c38786ef110e229c89c88328fd7177c469408b8592166404587eb043a204c40ac9910b3e216a3f5c08b0fd6204e2d4859b10a51fae04587eb0c92216a3f5c5ab0b3e264426a892e81171fac323808b100316a442f85e110ad1fb62a683ab0b251fae0f7867700720c4c03f80830fd618cc2d485db10ae09ac41985cd03b6375a3f5c2c90b3208740f7867700720c4c03f808311ae0a942ed899904d622c42e6814d83b618dc0a641ef859207bc2cc88390b3e16a447988ff07d7191c10ec69f0cd907be3f581db116e00e41898239059237246ba808500fe00ac041802d03fe20e440082af111a0a842ed88fb04d20a0c10e81ef03e223cc2a683eb1d3e406c03885b111c10fae44687ed00fe00ac00d81290c9a18c4243848f11d2047c476810f1e6a0fa41f58e85019e00ec054421da006087476881350e1a1c8c15a4801a02e04dc77d47eb80720c4c03f80830bb609aa0a6c6a922fe0ac2044c7090c26127201cc039011223fc16488b70c7e35d43f583191bd618fc31988671bc6020c04087bf0f7a1cb438486750c2a19cc7048db71ba60b1c13b81c1031203c40a647eb80720b2445b88671aea02e401687eb10711ede3db80728fd70a240ff829906a3403484b82bf21ad0a9e31985e8811300e445b82c90d3e0fb4324866d0b5e23cc43380b9010a020c41c8299051207c484d908f0b8a23ea01cc03909a60224045c9a70bc2266201cc08b054a02241648dc9010a020c01c8881054e369c4b88351129e36cc4cc4351933222046d085d1044a14446d389711ab6367c6cd8141104a0c540ba42a7811200e4440808b12c2266415389a6855316c42b442a78c6a0a94120c3231ab500e616480c3017201fc017801b0d3e00e41a884cf0c920aa426a866d048211e41ce82a712ae24ac4b48943090a0e0424d8f730f0e1e4c275841121f10a9e164869f09aa00e41a884cf005e006c324866d04820e7406180b908f20aa418a86771b92204c40082a710de252c3f5893c900321b449388010fd712143f5481390e2248c49d880108d214ec3d28e390e1120062e591531bed1fae31a807f01021c443ab8173020e12721a8c4cf007219dc1a8881b09aa204c31a87f910421964237880a86a30b24015801b0552046c6c381411b6900e615482c91aea0d443f5896d07da02140408083007200ac00d84e7099e046c6c38de10ff11fae3f584cf10f60894015801b0236366440d851d10511fae015801b10ea133c08d881486a30c5434f82c9018202e419c829906a117962f28f49081a3d122f2c4110826409a120c51504810fb601681fe8483021403f824107be0f7421b4241818602e4042807f0bb23602045c0890592235c0458241118a0aa634f82c9018235ec347833906a509062678db11002218c46183151192030c05c802f0036135445e82410a2a22fc23c839d054f11a41c090f8848318d46c2867700fe02040bd810712ea36e2045c2c90116370c4008141130e218a045c0851ac102261648d75010a218412088a310fe20044648dc11ac2230c6c286330cee050424287cf0f261494276844d028236143f5807f00ea020c04088d3044a0fb47a58ff71b3e0224045819105520a9c00b85e5259d37066d388c50282261e0418081208e0894469487f8cee18fc319887f0bd1228e6e188c91146370c0428083130e1454284894312d225f46d9c22507d243124c3c31500fe00ac00d8081023e05ea451c2a51b860c5403f80810a2605ec08388a325561c84926897d044a0c2c1918986848321840d682409043174441042419b820902122c515087509061648db30c7e18cc33b807f01061ffc8c287bf0e461c24377824504823d926fbc5d7129536ce40083151b6537ce2ea870890c3218c6f9886310c2144c285887a90c32184265887b8ff206b443d48618c6601fc040831502f6041c8a188611beb1efc39192aa9be72184152863310e2043c159872b0f92450a6f8c2b31bdf1cac3e491849bdb01fc04185db04d137ae6e288389bcf0a8408582b29bcb0a841594dc3862a01fc0408dc29bc7174447d4dd183be0a846e882b09b6719dc3198d85110e36cc6bf4de18106020441082251fee04cc7d04ddf82c63cb252aca550cf5376631f863d1195375e39286ee9bab1efc39186ee9ba31cac3e48dc485930b2417e4dcd8c7e371e3198dc6902b20544b682251b3336640b18d9900fe020c0b08f309b930304042833900dd371e94f8dc58b5219526e1c50f02f1252e2e8894a85930b246e0c3150e0d36fe08782b31b7b36ac6dc4dbb821e36e26d9c07f0102041c087817b0a26230a164c4cf0591369e04280810a0a369a164c89b059222dc400888711860a8c15987290eae12740428485118a03ac6d8c1ad1191358607588c491373584086810b1135) (ReplayFast.packedGroup 6 0x168409283b3018e02ec6a6861b10ed353649f87e5076616da49fc0670c9a01942a6859690ef3c541da847f1e491fc610590868b2b16543f283b309bd16562ca87f090970c5c43b47f1824a1fc405887e500ce25fc1d985a71e3612b406380bb08fe3c64235893f0bb2009400c80271c1207ac6e481188fe337d409247d18c220aca30dc3b325e116560588560824b049429ec0671d16018c1b2c1371f2504961d980c7017604941de83bf06ca3fcc3e88ff486cb049405883b306ca230c1dc83bd0a7a3f922b0c071109514f629e85418aca3ec229ec0651f7a082c4254365824a0ef4031836506cf04dc7cc436580c614fc4a74125824a134c3f241259d2202c409242bd88fe3a3a092c0651d02018c73d8e850d2e0af4297853d0a7e1504747818301be269c6d88445058a15846db86911cfa01e4078812524163a1c15c8db4857b25fc6f08e8f088a0eec1b280df0fe20af21b2c063030639ea15ecd4f00ca3a040318e7b1a9a016415e42c580ca3a0405d827d04e23a1c96c8e82857b15fc13f922b244a0ea4009836706ca482c16282bd0caa186c3de40b18a6e11bc2ca80b11bc23a3a058c5370b2a11bc1d980c70176019c058847f1e3102c62ca846f07661f947068deb0afe02c2706c06700ca16642ba8591131e16b44274e0b876e3c42701ce030d2137ae06380bb00ca11fc76c40b18fca11bc2ca80b10766031c05d806700ca37ac23f8f231d9216dc25c855b0b2d37ae3f2846f00ce01942c88dea816316541d980c7017611fc05849878a9a15aa3a3c9871db91c0e3a387c6816311bc79181db07661f949788f1106ba012c1db8f250e0602c477887e91c1316dc2a6856e8fd302ec2ed82988163018c754818300ca3b640de820901ba02c4093470380ee01e473c8eb9035a05ac3f4412784e2016493291c1024e07d2058c0651db209c40318ea9018e031402c80b10742112c0fb8f1d0e06005c0788eb91bff13d429a459588de0ecc3f280630b2a4bc46ff83b91c0f230c09b90269c0b01e43d14e038232380618a83009bff031c05d806700c611fc6fec137205937d61d987e525e137ae6f5898e8b2b11bc1d980c7017637d42ca83bf1bf711fc7f94df78e460ada2cac46f0766031c05d80671bed16462ca861f0b2137d623783b3018e02ec0338df51bef11fc7f44df588de0ecc1dc88c31fca01947de85990fca15947d8820b10b237ae240865a9bc70ee487c4de18766230a6ecc16f0145375e0b381611ea1374e2438511122937262ee80a1087d370618e91969b6f0314012919a9b6b03141a083369b3f1efc39182b091db37d432d48c782ce058473247e58fca367c463866b004a006409488ed077a0ed48d38ef69b67250c77c48c789aa231c4ab4d9f918e1f9426a84cf1b3d36c60338db09b3f019c0128019023e255c6cf8da1026636c674983bb1d150c9e00a8005064d368603380631d5a0eec7524d9f80ce018c1e383bd1b3d231e0128019118e19ac267811f0251269e03389a7077a0f0c7f049a780ce3a2c1da8e888253018c4d341278252049c3b94943877a0f0c87a43298652024a463c93b09aa231a49dc64b05ea0872463c69f0fca009400c89431b3636841de83bb118e20bc267811f12762112463c663119236841dd8065077a231c76e4da180ce368478d85ab00ce009400c882f099e047c422810f1d1536860338063078e367e09b90309b37192433649439176366c0328063004a006432484cf1242224c08f810f12863e226cdc065004a006432484cf1242224c08f810f128604dc7404943908207c44a14d87821e1282148c2a10521231e23788c69b0b031c05d8d84918f231c0f889769b0b16d423f4d61905e043c42247e580c6133c3f28c199296269e4958e8500c624f60998e9e925704dc09c8f8e8fcb135406387e50972133c05d894b08fe24aa146c28d03f524ae3358063125624f44c8cea902663a3a4a5c0250032047a4a1c8c9125924f60338063026e252c4ab492b8cd60bd4495893d128621023f2c4cf09aa1f94461910c8fcb135433587e5004a006408f898b026e26424c5c06313163aaa4c8c06700c640ec81783bf042621024c5c1331d211f960328063004a006476d9009026a047c7df44dba316136c3f247e7863e1dbc19f87510fcd261e1048ef292e30c5c60c49618e460aca4abc929036e241a4a7c13702723e5a4a5d02d077e40e24a1c82f00ce009400c8845023e043c7f483bf1fe524f603380651e323c9476c85791192213a49dc10f1d2524ce2bc8e809257019c03288c912563c647928ed90af216ac496492b80ca018c03888bb125a07c409b9006924f02ec14d48e591ca043c44449238a121a42479cdab255523b60338063202a04dc77c48e9841e082c83c48e18f5200541d448d3a03204dc77e48cb8bb615c2464c06700ca23162a685929187031c05d847e917f09c43d446b58d6a07da45bc50902f9229e0de86f184fe07da369d16d076113ce1b78400881f13cc8cd414783a207fa001c307047a1b4c0a380030022103a369c6f123fe4b9c36987a1000a0242207c26f081d228e02e819124c9225e248837b0c61223613b81fa910f05ac091487f8a0e0fe416e487b90f61fec087881090f70434085889690eb121c438c6510c6121be350916e90c7183c3088dae90c3143c2a34829891e)) (q (ReplayFast.packedGroup 6 0x3be2288063017600643378d5709463a8c20584231d2a0d7475380ef02c2139c1f791d5029111c60318c43084210cc29f8eab030e114405883b3008203440b3806300ca3a6402c87e91d3a09c496786cf0fb6024474b823908e10d961d9868d1a9e0d926b0c2550176018c02c80190946029c74a842501de3a9c1b181810ee50956031802700f601dc74d8e6304aa08d2210cc431b62018c7548da10866352c21085651d2d10860318c431b620ecc4d386a70866352c21080b1057a3a740328e990412132c6b04db18866018c0588107077a253a6a5c0630e060ee41de90269a8b14442584c43826602c249fc485093522fe0de88be82eb14540ba4545885a0c022a1c5430a8a1a42461c07900ee01ec0628025004e230c7328e6b046a0c5c0aa48c380f201f405d80190946355c2118eb68fd324fc06380bb0bd61fa423f88c30531269e0588107025119be06380bb0cdd1506014801908621502461c54310dd1f6e1218090824f144c09347998bae1c2238fc71f07860f14897471fa23a0f1c88f4433816204e4219454189560e72295c46f102d128e062802502da0552238c0190fb510ce03380b100c604cc752442f82ce03440494421805200642858e0c874315a4162c62b096102c61d980c701760e8423f80b083e71444093c487096102c6162812700ce02c477c8ef7076a3bf2058c127058a02c403381f31e1a3c641e08f1a83e714f478a83b51e4902c6058851900c60b14093854107420ecc033866b22c612940f943a187420b1409380b10766019c0c3842107ce3a1477c8ef708a20ed41ae8efd0a8610cc2518e6f08e210ba251c6d7018e02ec02c802500ee034402286e304fa11ec77a840b0126057c0b18d451d5d10ce0338ef908a21d946a5442187420b1409380b10766019c38f84331e1a3a2c2108f1b0a32128a217c545085e1a42210c0670dba0ecc1e08f190a8a108473a842f0d2211c66f78dd88843019c1e08f190a8a1b740c383b301a20114210852b0d21108606380bb00ce0164013847b0816177421082351e2e3b942268277015208f414c8eec885f031c05d842f08f510ce0588519024e0b1438f8433076611c238fc0250032150c285850f02361502381c0631d4616561da8ea88a7b0eec70544338162049c162853d08661a442a285950a83269c747453d8a32019c031930e88e31a1434584710a8d0d961d980630d4e3a8c1da8ea90a8615141b2443388660edc744852b9c2215044a544338a5610cc34786830d1a0064013866b03d621bc180452b8d1a0ecc219866b1c1110ce2ca8e9287430b1403285951d010d962388690858b0e841e282c5086614ac29e836500c6019c2b0c13720290d962a2854300da019c012801906ca3fac348894b0232150626c8e0086cb15142a1806700c60d94335806d004a0064701453d9bc214ae1d083c507860b1405885190766019c8808fe9225e128e335806700c6009400c811f094a16dc32684c888670e841e182c5076610cc238c0c701761582219c06700c637f21d0c067024e0b14709434b8a9a15a2162c3b9024e018c16281371f210b162ca83bd0772049c1d980631c0d049e1d980c7017600a400c853d024e0e7425782c507420ef41df834b1fe50e861d9802900320e7425780c7017636c4747834b988611e2162c019076600a40938e190cd60e7425180b10a32019c03181f38992194417e4127804a00648d380b10a7a3864238812703e60b1409b819108a2019402c8e8f1d0214ac749841f085615e47468e610f320344912827f24550b16058853d1c3211c4093853708a20d2c747852b0856398406882c50aca39fa1a5ce19016214f42388127026e07ca15ec7e91bf507ce286869708160ecc0318f971a9e10ac2a28f290d22061c0f9834b1f1907ce0318e7b019e00ec1df8f9b00ca3e2402c820f074215947c3412788e21a5c058853d08a238641d9806500c60af41df870311863e5c7de81910a823cfc218842508663fb41b18dfb1f9201f4138820f01b20164915806b244a049c1d4801103e6482a2a0c6970766230c20585411f921fa438f8dfb924e10b61a6842c8e3f12ac8b14541819e00ec0328fbd00b2083c1d085408e07031c05d8dfa857b031c05d82bc88e302c429e84511c320ecc1de83bb1d260e54238853722c511c629585651cfe11c4162452b80ee01f473084251d190b160328e81037a0b140318e7b0322016491586e324d21c7c29585e70f5207ec10482bf1d063a1c1a289268d7f1afc32d461b80ce018c315861f099114f630d853c87931c0c1e44e1d8e560ada70cc1291c32252a70dc4e71f45386670c83b3018e02ec265847e9c33019c70c84af1d0a3f441de8fd49c33386430d8fd49c33386c1de8e189c37019c30d8fd09c33252c7424e178caa46541594e1583821ea26f7c025003237ba5aec27716b9353e06380bb1a9d384e03181372045384601280190231383e3ee92ba9c1b14341ce43a184e206f412183a09bb302ec00c8dd8874302a404a83a10da249a40fb4df5808602a26f7c31702310d2e1a585ea917f082445f4deb927e0c0a6dacd691bc9353e214847a9a9b4c24059493f818e00a491d8158824b3c742098e78816304942ca80b090ef37bc955461b895e252a2cac4cb129515862ec847a816302c42b080b10b2a24fc4bb87e512fe) (q (ReplayFast.packedGroup 6 0x360603f80850172030c6c04fc38c3237c27dfc63b0c7e18f46114fbd88da11bc5cc4fb18b4e16a45394fa58b4e2e8a7d1c63315813e862eb8baa9f3318dc8b54e59a2ea14a472c84c89f2f19d43398d228cc31f243304e5f9cbe10f27cac39506de100a7c9c63b1be12d0e7c985cf0ba22d0a7c9cb610bae33fa7adc5cd1eb53e462d3865a9f17183c2784b518b9a17545a84f638b9a3d8a7c4cf890b9e17445a04f8996be175c67e4b3f8b9a2cfa7c3c5d516253e160ef82b09f0715442a686d29c6717647194f81a2d207aa7bec13b09e13dbe33886751a493da62d38dca9ecb077c74d4e7b8c7e39ea7b1c5d516bd3d6e2ea8b609eab0dbc2034b3f8ba6175459f4f518c7618fc6134f4f84ea46ca6eccdd90c1a18546f84f4d8c9e15543184f4b8ce61aa26ecc6331bb13d26234853a8caf18cc32b4c438c66310a6ecce7b0d5218446ec4f458c7618f467d48bf81ba22fa78fc5050912015c02984b09e2f174438446bb8d761952777c10f1bed3b263958ec89ddb18f473d4ee7a2fe3b2630882b09d8f043c7154dad9b5a12823ecc5710ad60e643ec4eb78c9e0bba6c8c6511b2135b631a8d6c9b3f367c8a24eab89aa2e8a754c63b0ce239ea753c04f01553a6e15082b09c3b387433d4afb8ba2173c57d4e91822638ae4318e2a9d1b1ca439587570cf6184c24f4e89822635266a4849e9cf718dc2f4497592ea128273cc37508ba100a6cfc2a11b3d39be2a68e658c9a18c2731c45708fd37de6fb91849cbf48b422b843e8afb1ce431d857c9cbb0c4c5ad4935808224d2483c041120d396e70485709cb303240984e57806208da71bc0c91c6d39560198021023d394e15082b49ca3043c1594e4f8c763922725c69d0d213926087919886f70dec9164e478c9a165a6bfc6770c6e35fa722d2ab232a4aea721c37b06de15a2720c1d7039215aa71bc237006a48b271ac5a70ca938ce1c782a89c63065407d81569c5746146a5c7bf0e461e246a54e298c321272713c10f0939388e38486a90f7e45fc3e886549c4316bc2a68e18869716bc1a54e1f92ea127a70cc6470b19384e2f38d0c9c2345fc15b4df79bee1efa275c48509d5383624986309c17121429291830935381e07d84c89c07124c09688f49c0318ac09681049bff04b424981049bfb34b428e8d229bf7009c11b45f18be2461c3774def8bbe343a3eec7dd230937ae3ab85cd0e2137861cc8ddd83d215ba6edc7391bb345fc1594dcf8c6618d45dc46178c2e0c42057c31d015d372e3388dc98e121efc95d4db78082224a6d8c6710c76371a6d0c28f133935863248630901301044044d57894236ac15b4d55808224826a9c46f0c11353e05e823700620552637cc690bde31ba6a5c49d1a93186415945f58cee17d252ac6350226295266ac671188718ec2f44ac1a53e196a4d3c2d7099125fe338867317a5000e13980028f9b062c3e6413f81b604fa2a0c4650a8114f61df853c81d3114c6a440d581aa03a23d0c2790f4117de22585f68a5b064c296479f84f61e7a12ac44304a903be0cc80ee92a314546e44949863e1dba0d0c0fb03411db6036876c8b0301e433c807d1bba45d46ed807b1b9e4b2c6e586250c3a1602498c67902b600cc8e880c9245a065c03748c3804e08dc01280c5233a47ec03186a703da03c403386dd005219e4063922d03ba112c6f580650db209c40c4806f01ba495c19c440f8332103a446c529080612241b784b08fb715fc193477d80f201ec2f845818afe165c3ef42498fb61df4124441b88da14ea124c249111a172c2c0841b12f51df63a2877c915718dc33b87048efb092431b85cb0e0a19c44cf441b849222342e584cb12b6106c2688930883701f403b846b0702106c3be878b1b0d09262e5888d049217842ed8882849319cc31b807d00ee01ec8a682490c021c143a2841a911b1764425c9490bc2254240bd14d04911fa614183588fb722ac2f088b48f47071c10147038c1234e432d46b58c5e0bba193c3270d691bc60cf85348da30704446466fa216171486346058baa2d222a0c3bd0e3d14fe2958cd70bbe336a295c5e70bc23352251c64f08e315342c644338b3616a4560440f8206103a217c48909f510860cc812286cb035422480a8857b155401b425586be10341f740ef88be37fa058c64d0b1902b61ae8445015a1b4491283a2808f15fc3784041816204e402080ef188610cc05881070766031c05d8063005200640238e6302ce095423c8d4b1d520e7429584ab02f909560588c4300c6011c7318167008203bc08383b3018e02ec12a852b08fe3aa212ac51502f9011e62180631aa6355407786a7134e10cc1d98de11a963aa42a083bb1b4211bc33582bd12fe3a7432d87bf0c0a1c22020c0ef188610cc1d980c7017601041bf83b908fe1c0a020c0ef00c6310c21980b10766031c05d806500b2009c1b28e9904aa3a8c0238ea908f219bc205841f1cc63a9c020844b06c610bc366875307de13846db8e950f4609dc11b8e9a808f310c03180651d32269c21980b1088a368423780df0aca3a5c02381bd08423a7413884711cc6128c6b08e95062e058440b447188de02c40b38243109614aa210c68f0d1a018c3538dfa86cb018c08383bd1bc2253a077c0b10272108429f806318861a9c21980b107663aac0c383650a8603bc46184711cc5) (ReplayFast.packedGroup 6 0x2f9e0c8812a931704e409b8f8c885f1414217436780c6262c09c83669347174c290498f863622ba47bc57f21dd235633b867311ed23060898de4915f0a8c186488982761dea442c3b9224d18e644286390c92133449a46398ca2221444480410c72133445d82a1115e23040f981071be123064428041099a247c2e988850ca222242668041127222ec3388e7a915f010426689390ce2194445d83951cf6174c48f4889899a36da442c64d0ca21924442898f115e257c0128019023e043c46a89a3018a019c03288fd06720c8c7dc857f1fb5221632686510c92031403288c1110a22cc452833911120c8c41782fd17cd230632890011d8e2302800c6390c9a40048c287bf0e4639444ac5001854240042f38962a00318e48004d399a72195290dc62d0c3e0bba874ced10afe3be26b9cd730ca9260e033806500c6193c8e9862d05e525de2a6806700ca43a2494c92912ee179c4c152198bb60b142b7492980ca019c2c880410b6224a290bcd59046d439e05090e6a3971a844304de18bba3782439c5d910e546de28191b698ef176c8e544398ce231da21bc4390d1610da90ac57f1aa2488c0fc49758c6a25d2908c2930195483e02a91790235483608592aaa413044c955520780aa0e72900c2a323fb042c6f851fb8b9a174c67e51f7846e09aa8fac51d0edd47ce040807f02f147c603f8085087947be040808509fd47b65368741086947ae09682eea2bb45448ae51e9810201fc0b951dd8c5e23328ecc54f071a15a216ec50905b9475e2b8856b0a9e0e7274ec13902663a728eac62d0c3e0bb28dfc509237d0b9e18a82e6a1c3067c19a42dda1c213fc16e81990195474e3278592a39f101c03751cb8aa2079c2b54e419c8208da8e4c17d02f203d446751bf9af6442401b5119a23232c281dd0a104163bd23cbc651207513ae3cb84ea848f089412351b78a5e1ab2495c92b127a3a12560c5ad1581012618180490b8146661519198a35b08ec19f4c778cee19cc63b51a98cea19dc63351a7871a122c25851a584420dca706c64d1c194686344817c850f0c74143486d905601c44365183810a460a8cac67923292c1e18f831d160d466618e830c9a9b0c0c0378d4d0d5d46568a88871891e21c24cdc691133605e28c8c40509f9462e02b85688093471c024823d0165035602280d4a0a318b40e59050a313065c8cd43e580620f928c3c8c302f205f4040916f01ea46fc02a806f23070dbc01b51818c66372a8bbc4070a9e0dbc2b7517395aa07c46825165a2ca2c0a6a6d1c71a9945c62e2822ca2df00d4018867923364734064916ba47601ba272c7370f7213941864dcf8c6e373a8a0c6431171446663c831b18514426284849702a644247fc84fea213142487084fb0806054c8b64ab782a213ea554c64f22a218c254cd1092281175e2eb824a952f2a5c554831b156d2a1e0ef85f0950b2a645428a8691d3446476188e920cd459e0ef86eea2cb2e0c1128bd0a2c70eec1e38ef8a2bb194470651518556454238ec0510e39456e1688630a2a7130425a8630a277123c8705119a27644628a8c2ad006d2a6618f83231531453e0208840a29b18d437785cf0e49450e18083e6a28330e41918bf4a27f33dc1f48d1c98df31bc6354feb8b9e3faa89dc21504123b4289cc469079544c6780912da1be083c856512b8fd6447e3288493055a18c288dcf01026e406a122c0a1048917d631b85f4a233425c4748ee8a22b015408f510d985e0c8c5f55109863e0c745f250f1825e23d23f1c7310fc5392e2878e4aa1d703dc07c8630a1d316bc3238592a047408c84b82131dd1022631a8088a1cf145414e50e18a1213e286ec49106f9434e6ea92baa04f11ac81350d18ba619ea867c09902f1409e2e9899ca047084410d8ed099bb174c6e34cb588de11b465a43f78bc233721abc43b06ae0fdc8b24ea3a04e3a8c1de9022a19b010443550cb8c9e163a864c6710ce6344a862c31f067d39668228e58a17f193431882bd8aa60af21c4c389096142e630c84ec8fbb18ec3ee50af8922154c732509b8c5a02c284ac7530d99405e2f090169ca30a84728508f827605da846c10f1c531aa47cc878b1c5141ce4a491891d351d3e145913f0e9e0cfa20cc3e9083141a6236899ca0c311ac20c505f82ee05e482ec04d023d415e1508dbea0ab043c6d650518ad2015c0f5474f8d7a1d3a825c5a9051e1c0a824c5a91511411e1478b2499ab18cc66a504588be14a281fc37f1c1140ee2488630a06f115c29450358b520a243815031803e00c408f502f870211a48c7893e8f2f1e5c3c5893ea05701440bd501f8fd615a280ed1a107390e4e1c9856ca02f177c695500f8f1636ea806c10f1f31402e08782b6a00b0a245405001821e37c27fec6710ce634da044c53b0f4a1e240444ffb891e18c27fcc45f08053fde33987089fdf15347f74ff599aa2f4a3aac2a11f311a9635287549fe315342b64fef875602c23c6c78d09353fae24283e9070211a424d84190f1b1d143c64fa18ce639ea240c48123092bee57d8fa11601321e00f8035073931ee63d8381190d3dbe3398f6e8bd3198439582b10c2a18442f44d7d890a35f27f3ccf70702334a7f0c5d50cad3f762d4859b15d1027628a85d9004202741cc8e5e8c0b173430246bf8d7e127a7e3c2a10c7e0b1a143c287067d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x226c1f680030cda1a14344829b0af20522001c3a501720a6c1d282f7045e006c015811b11360fb41838697000a021403f8083005a02040a481eb246a35e425f84b3096e364414f82cd059e0cdc1a3821b1cfa3a0c75f8e870006398210dc21304363ed20a4c07f0106098c0a4886d052a48821f6cd99100e06dc40d4149810601fc13180811cfa05248e28e60874b166449d82c907d50cde41988471b7e2122183c3ab00090a5611f823d1f5d08be2698222845317748ab4223902a00141d589370b56216a090c5d51a7d008e09b9010800f16641df871e800b001405c81210452088c003829b1bd9001e0038023045202e414a82190436016c042807f00ea006c041802d010207ac117907920fe40f483e8f5720de080416c82d308960d8c1df80cf0ae63ffc83d83a5031209e435b4223800e086410d80230c9608a405c801b010600b404085990d1219b41118337052a07ac117903d20de0b4c183907a866f192c2cc86890cda086c109831707da095c19b801b0056046403f80811122201c0858f9f05b2262a1f6c01b0056046410c807f01020cdc44888070216377c7ce4337835601c426a880a8447088c18b88dd03562012111c2190436016c05c808500fe01d400d8083005a020414a81eb045e40f483e8f5720de41fc16c82d308960d8c067803b1ffe41ec47d818901e2219c13c82230ee5001e11485990056006c19b81190e0e1a340034337907e01fc04081ab02e61fd2011c22905ee008a117c0b9003600b414a81eb044d008e01180c1018602e41f682290b320cdc6cd859900da030c06080b9010a01fc04180810d0a1a1c344869d080a0a6c27e8269045e02e414d883f10be20e44b6882a8453166449d82c907d6022a113c21304360864832412191fe216c4cc8673000a08642e688131161001e03f802b003600b40408173118e1dc408f84af0ae100163f9802d04021fe4003807f0056006c0408815000a137426c811f024205cc114881c8243214c2d5892e800b166449d802d040201fc015801b0106001446b92350a2a14440f581210292089c43e48d78bb2235a002c02d0402030c05c847d000a214c4888979128e0a3c2368ef091af36041c791f0800b020c46b8085216a01fc04085770aea001482148d78aee15d484947f98fe61fe400348c7862e1c1a114c07f0102231c49982288ff302e42cc829b127620523f9c0070b32128a2bcc26903d5001e2cc9251000d089e03f80830102089c3fc85791dca3b143f98e8a8ff301fc04180811d9a3af474087f3847e231c3fc40078116364c00342299bae3e9a113ce750af239a2003c00701820ce20a4c07f01060236735808d1cce08ec736408d847a08fc7604007810a01fc03a80830102494c4be87f311ae266448c8d7511fe3ad418d8eb11dc639c47838eeb1d42089c112822901a6112c1b1818901e2001c129877307d247fc046814892fb38844ca802d040625f49244eb581060204772924f1d6925f62bc8ed6903b1fd440e85a5101525b618e828b0bc2438c4be851d12d9494e03f80830072176c1898268a4a302e401180c101860fb42c8522180fe020c7988f2d04763cca4cac98d0bc2265276bc02d0406021476b8083244215d44c652218b8a3b3276fc7652441000e0b180029d7f01fc06880dd1cd939ae7358ebf04863b7a927c3071e0949262bb8ed48fb317643ec4ca9806a00cc157443b8bb215a2162c511072a0b1443943f98ce6173c38443d9806612541ec8ca909f1054e18b80a10bba054c0a8803707f24c1c41243f98bba48441fc84f9058210ea6eec5db07363772923c26b2487038c05252418aa2079c439523f8ce61734153523d8c7e35a474d515d8846039422b847a83ef00540fb509f947a043c4f250998cee4562204c317081123b608388ec8843108427c40ab809a02aa836c6750d513d862ed856a9d97457401b47479ec21d1c7654f619ec2083c10590809ec341b410a909e800b42dc84c80051ec148e602d9238a4771a0c33f82651a99119e3348466a47301740308ea4837314e40dc52378cf2141434852358d161a3c1344993809e264a918d16b06de01ba917c5d90ae148a607a80f909f530d628984b097e332ac61a832317e11f6e22987daa40b00fc1af8413240a488e0678072a443061406f86e2a43f18d438450b58aee15d485a4fa79f4e3cea7cfcf9f1e5d3e9e0b18fa69f3f058c7cf4d399a7218224cec5d513390fb61f680caa43b176c43742db840a080416d81d0a3cf03c40a4518d862a05e2896cd590469055e2708156a00343ac08c4fdb926207b274ec0bd019211ea6c4c2a5061932a60cc815495c3262c74e8e828e37015c1c680368daf1c6c36b4a17949606dc50b4acf8a9a4ad20e7c1cf03fd003e00780150f511ed63da8ca9035a28723dac1b7035629423bac3dd0f69112622a84490a750b2e02e805f05951d4e33c86908937154c1d6859287930f2432a43f380ae460a1f8c42315c10fbe3d285fd0a7508be811912c845b15fc2bb9104812f17342e98ace812b190c6c4876e8013463424d400786c6112c030807d03121b8c967815d24661b3c1f792bd0282025a002c5c504ea113c2088009047a001c00283f1045a4b9c3ba4009882208f42e2827501c2113c00480950d9a479c3a9822f02820fca7dcc1d104053e3622583630745) (ReplayFast.packedGroup 6 0x73c960826a843307dc730420785321104730805b008e000411c82070d1a0a6c128825b1e623cb403d81bf1e6a0d140be8f3701ae06143694207853635dc2168f34831f0a6c0068f43040e063c1eb8f3a831f063c2bf8f2e840f063c79782070afe3cea103c00d0ae6063c79782071e7e0004536821908c23d0479e844300fa036c19d8e6100b609fc42f8f370d32064c932834f065607c42ef8af48433019c10c80ca840f15cc7a180010afe3cec22c820707aa086601783b0831f15cc10c400d9cc200342b9818f0dd108661988e60831f15dc006ce61001a01947978213109e3cd400692d91cc21664023800113062282006ce61001a084c10c8f2f1e5a07dc960400d800600040068f2f031e032a006c00d0006166473080011b1e11041d78f3b21360d8c79f845708b6211c79e8f4105ca4b0479680d705750b96730807d077e0b9406b922686c739841df8003008e35dc06d82bb1e5a4b040e3864f10ce3ce41b1803f0eca1b2c429400d9cc20034374c3311e5d130e0e88200857739841df803d08820aea006ce61000209fc0c789011e62130c5ae91e50d8a003479d84530dc50036730800d1cc201cc01f8f3906da0f3c1d8418f84fe000c73080010882130c3718f3b040e063a371c3bf064d1ae615c88a08a5b3ccc4638f2c8a0309d491543a9853208e4488428d851a3cf21b1c445076a1eea172c19103260b92198c20503ef3cd416c81f6850304c425a84c122b5062e1ef847b01f63cd407385eb085a177414c40fb88f6143423f40b18afe1edc007c4c7001e0ea2023c58711ae02c401580250002011c06580cd0dc63cbc07d8f2b00f20a042bf84530302131c47040ff89763d02023c04701631b8c79780b11e6e39841078f3506623cca023ce571e6203ec79580ff008e3cec230845d1e82140435c8f3c808f14b479f86e31e5e130c72b8f310382110407d8f2b0502011c2bf870b0fb61d940c6818b1e820d8c22f8f3c8a5b130c72b8f3108821b8c79780fb1e560a0422c845b1e763d042bf818d0fb5130e06b8e6083171e0473040e9a45a100c28384fa816303ec79586e31e5e0094015800101d2033406d80cb1e7e116422d84571e763d0479e84e71aa202c429640e981f63cac0c586e31e5e017c03c8281098648ac91284bf1e7615fc07483a9002a1ea40388e60898703f407d845508a63d042618f3a8dc7212401881fe85031b8c01881ff0dc60a043b046e39e5e09dc72b8f308b77000492c45b9832620e416a8f368a4f061479b425389c2149a0fdc187077a036c229806104f601ec129875f0dc61ba4362876510fa16ec2bf8f2f0f66081479682b9007a01cc0fd8f290b722f9a2ddc07b04f6114c03080db0b7521f603080db0dc61d9443e491184f645c2005c27d0015036e06d8e6091bb0ed405b483f883e11ea06cc0d91cc100060008e608ec320fc79b47198b1208022c3ce6103ef04dc79440b18e321d82000c0011e8635dc09b8f291e6a02c479782d9040a07fc2c384b503a102c646e81371e5212fc79d80d702fe016c0cd8f37050206547958079245649a491280b101d20ea403881f6816315fc46b40019e6a23742cc80011e5e04dc79482d903fe08140e984bf0161237622984551e7612dc7a04001842609fc0bf81371e52035c00083bf11af12fc79d48c7849a0a62423c2811e6e09ec4238f3090fb15cc994428d88be3d020fdc7b3040a21f4796418f8bfa3cfa006c3b3078a0ec41b68f388017063c02e82bf001648ac9059269002207ea005c00b001a0a32172cf2905ca3cda450c1370b1704c479442df8c9e0b7c2c58630912b0614139875e912301ec13c922a90fb082c436cf3505b23cba433c165195d217e1a28f348da709e40aa92cf0da63caa429c0db00e5212616c8f34908f073c41fc2d31e691f6e03d8e148f6f083c73040e181c209fc10786b7877a1f6a000c5770d6e000400687b6907306040d08f2a906715fc1ae8453075120ae42a88ae903b16c42ed8e08902b2fc4639831b1845202e5f8831f063a2f82402c4bd096618c2400c80116122c5c1918b2e90032c1c58a831b16451ffe54c91188ff3325c50d811317291fd68a888cc8fe71fcc4e4810f13851fce085810d15f91dc62848ab68e8f350c7f2471f8e3e3fb42098f3e8e3f105c2068f3c8da748cc3d044e988a61e7c2bf84e88d6f09fc1098e4c8b73004c1d1420d841a422c856820b1e0108362dc8213041a3b0a2dcd06704323b422bcd003026e3b4227eca39021e278224ed02322611016087810d13cd089e11381b7035a26ba113cab1035626e210bc535000a032a080c10102a908463a38217044e08443a38217044e3b021f6cc1518ba0c6c64c42178e8e085c10c820d1d9d08461088ebc874b2f7449f4347877a0ed478a4337863a4262183c4871cc90a56152831b1ab5098e0898f988007200400140c18bb20302117c485021a12720b3c8a10ffe225445683e9010a01fc04085b9045e059c7a9422f810a01fc04085b91f51088e0858dd8818314441ca91f0805b0a8c6df40038006088a002c6790186030404280812321000e002802f0056006c016800309aa1b4a001c003003601fc04081730056133c08f421b8d0e1a248f94003899e000a0a4c07f01061a14344826a8007006c015811b074a02e411783070c8e01fc041802d0b32)) (q (ReplayFast.packedGroup 6 0x2f4c2698bd109ba229c53f85db10be2e4c189887d25761f1435e86090506143c348886d06b21b840c386aa914f134c5e884dd160240d453f487d89a621f242fc4d317a2137442f48a3862e02848e4826c908f174c423850d1755212641f8848914304346b948498c66228458085db10de14344248dca914317548c0487d909e2f42146cfa51c660a32436c28305120d541898b0090cf25fc41f8847243d217e8258a7e89bb119426e8bab0a1a151a42bc5d50d5113765e9897f0ba611ac5d184dd18862f42429c5ab14fd213e2d48a7e9093174c5d548478b9617544378b00907f278c33c893111a22e040a08bbe907316bc49d47e1822612823edc9b10b3e288a3e8c5e717411eee2f085e71a651ede69a85df1a6d008e0118ef48f53141c2ec83fb071610f23cfcc99022628723c0c5330ee11d9603d92808ec739bc2db476199520dda3acc055095e45e408f472f85460ad2388c4c305dd1c2e31a87828dd318fc32b46458c8a0b1a36bc677054a1ee21c1c04507061b5c0494095812a1f8439192ac8dc7190c15086370ce21c247cc872f026622e2369cdd50efd1b4631b908c8d970f7c23b46b98216043c50846b78dde0adc2fbc10b021e28022f6c38f245d170e8cb85bb8fc21cdc3ca90b906190dbe22f836e8b7305540ad819909f1011e22780468b433c442088f0e8b17179481244fd89fa04340858bb4886f10fc283922d086d161e22b84008af71134690455382f201340bb452d8ad2153c72f4421884235e2293c52d0a4e142c26781ad1a6114b6293850b0a5a06b4697452d8a4e1414288850b0a5a06b489f452d8a4e14b42888553099a173c1118ba48aa7133465e452d8a0a3dbc29685cd095614442828cef0c661a2c2a987110cae1d6430784f10282314a2a9c5990b4215a42a68cfa8a5b14147b781ad0b9e142c3198ac115d9149e2828f6f14b2149c2668a268a4f133c52d86330a2228cc2e78ac11381140654c8c288433187410c447b829e15b2230c63722b1116e76d85391db10e5e1cb8d44872715342d8839288970c5c0bb44258aa60eb42c644238c76347431d8bc30c762b9c2d4865b0f7e1c8c2658d03021e1f421edc0711e010f560858f9886df0dbc91643a98c1a3e8a1b1c033004204621a7c10d021e277a198c32b146a042c5d8432b821a043c4ee432787ae162453642e588ae108c29440d981b23dc47ae823b1ed50b2680c8fd5026a3bf2160c19923350aee350831506a50a362cd8bcc801f0194007425b81ce457a128c2a123f90936089824591e61282118c5db0add081e3928f6483f71cac2ea867a83ef08541e541d181ca028a0e3c5dd0489063e316861f05d5062e08e892a81ff10947aa40e181ba140206dc31506a9036606c90c1047e420206cc243047a41da05ac687234102c606f857a808f0d7c11840018002161a007c1c710cd003626a8300800339846bb80011e5e0cc432684b503a207fc43680019cc20034109820b1e863cb479a8047000235dc2ad8280801b003405880e71e7e12fc25d8f3b1e8211140c3800f04fa3cd42dd8f368163235c79980b11e5e03fc1388e61041e11440c3800f801a03342bf800e8163011c0008849026100362c388d7001a02d4058400d808e000400682b90b16060c058400d81c23cfc730800d01b2036c7978271041e15fc371832707723ce47a192151e7a04fe22b82068163161c03180b1089604fc79e40b1801a036c797827101b202c209fc0e11e7e00046f440e181b63cbc73080e10019036e7308047000207dc450400d9cc23ccc0068f43027e036c79785890661036e0c58f3f1e6604fc0338001049a036c221825a81b7094412681fb1e6209dc03d8e611e6a062c79f80db1e6604fc033818f00b6000491592690da20ae414d82c90195096e8d78f3c84a33cd479992d90a4d09360fd8f31038209dc7308f3503163cfc06d8f33027e016c220846108ba3d0479e824d0b720644794424d80f6499497383a883f739840fd820b0a5907ee0c58f3f01b63ccc09f8067031e000479a824d120207ec220846108ba3cb47a08f3d037a01f4453827f238209443d4424d9e6a062c79f80db1e6604fc033818f1cc2016c0008f3100f609dc5ae91c1049a032c220846124ca3d04128c5b911463ca2126cf31010a3cf42e2885683f7231c799418b9e660a6c0068f43027e11641ea8d7701f60a6209fc00d1e8635dc0fd818b027d03ee23d80fb08fe08662ee886e840f0f6c41f413f83f63cec0c780011e7e081c79e82191e62020c4808d8f1e5e09440318f291cc2060c09f827d0499086679d818f1cc23cfc1038f3d25d21d8c8e0829b04b63cbc13b86d1043204fc15c88391e51096e79d818f1cc23cfc1038f3d25d21d742f681fb0002363c040827b0b8a17dc795813f028623ea103cf3f040e0a6a128c001124e2402103c1fb000202146c78f2f040e3cea10cc4451cc2036c02d8f35068a3cdc29382bf112249a43684207888a398406d805b008e000413f825104163cb479a83451e6e06144638f31112249a435c879e83f73cec103829b0532063c10c8f2f04b607ec79f424d90be3cda0fdce6104fe09441058f2d1e6a09341a28f310a4e07ec09f828c84b7398406b8441018e030c02d80010582115c13f8f411e7a061c03e85c284a3398406d86b684330a64347868b0432) (q (ReplayFast.packedGroup 6 0x2dec4638bae803b0b0c2978257003a137a1f6ca331d223392193cb8916f62ebc5d6831d1c1d02be6c88710803b1a3c18b88a904ae123c346811d003a00cc2a783d90b720c9c3b5401d862e095c08e82c30a5e14643f2868f1152025432885d3091e47bc18986830d121a3400e9151232a053c6c88711020a19ac09d84f507da076c12f855f087a17340a98c8b189e02bc67f43ed8d1a15c41bf8317062617340a983ed143230dc1268c9487db06ac0db8a4c803b1a3c18b88a905860254328848f0d061a3400e81e90b722b3c1f6862d0e223fe43358399245d0fb618b8257023a1a3c454868d0ad60c9e335892a85870254328848f0d1e47bc18b86830d1a1ab427c82d711ea019c1ba82c309aa20a46c8845d159d0b0e161848f0d1e13e404a83170d5a0b5c47a831307da0c9c18082e887db123c34784f9062e1ab416b88f506ea019c8f786830d1a0fb46c8898708bb07a48a843ed891e1a3c27c83170d5a0b5c47a845d06ea1944189868d076222e418091d485f715f48cc42c38d1e1ab4189925e812b095c18b831305861fe4428809506360c744fc83ed022638ac28084d30f690256189831704ae0ccc34788a9012a134c17d811d0971025618983170f6a21443fc8313062e095c161868f036e0a8c44480950a321ab409d898f0e7245fc39882b302664502444c1ab13e521463fc8313062e095c161833311122dd44e8831d10a206c45b6485193a22dac269811d10a1222618b8257023a1fe418982c306661a3c454831b12651fe618983170ff227544448b9509a624be0d68b8e91130c4c3fc8b65172e0c5c12b82c30c860c8c34787dd230a14643df86ad0e6e2222428c2fb021a3f323fcc313062e095c161848f0d1e214418983170ff22fd44f484d3035a2fba3fcc313062e095c161892f126e134c6588a990ff124de347831704ae0c4c161833311521ed418b831306460474499c2f7097124be18b8257023a0c4c16183330d1e22a429782f70f6a0c8c25c47f98626095c18b87f917ea0a8c34786ad0276376c6c4485190a227a47488bea90a318fc8c288770f7e1ef43cf873722920c8c3bd88510edd0b0e34788a9058630ec5eb864316ee27ec15091fd1872134c0d68c3285870b0c488492793a624660d88b7e922306dc480c1ab14090b0e19984d305f60b0c5b18bdb17ca229e2fb8e2a85870b0c0d589d28587047415085f71f1e3f34161831f114e31e2470c5cd18d5025618d82a5012a252246ec5cd14b11e8e2e6815289733f34099901084fb28c464681b119e909e613e82792121095e12b868f062e133c45484af06260c044954257891e0c5c34784b104ae187c25c88dc84af1a3c2668317099e123c25884cb1152095c3d183170d06377480047a38a9a16da12bc3170626123c341868d0ae215a412b86ed0c3e153418087110f46127411348dd9bba48a408c48d7941a06dc51048d19b560ad2463c31d0fb922e626483d7079e15a2456cb7f171e37045e548a989760b5c356485182762142453cdf1170916e62dc84fe8793169c1e445d188de11ac67345278a26149a1d3c451074d0d1e1dd834687b30fec1ec42478ba2091a3b8c0310ee10866286821890ff111446e44258c9a10921c4c511071101268f1804890fb00ec911449b8c9a126a1f8c45707e11b5628286d490e306548dc44e58cee1392056c3b501590b7624782dc90db0c4c8fb45e98c6e17a2330c6330cc1214e31a8e8c8ee3007488447678d06461a3a9c5d520691ad633c88708d4b153c7c1464185563d322a5c6330c6e2f02290c05323250d0e1a183490d21137631086b487ff36cc8804357871e10d20a9c357178e054c0db8b92851b152c352415387fe14845e8828d0a422f44319897f17a64aec3df81531be62c020a9c52117a2137443e89e3062a0ffc5e992bb0f7e1e243ca8641177e123c3b8913b07f6145427d887f115222b42ee80a12422054c0f4826c8c8318ec28a8357178e14743998ba310da3652290c4d510a621f44f183ff1746133c5db852106fe17641a58bcd0bce2f4a290c357178e11bc34f8515062a14843b383cb00da04e45ad85cb12fe25d2290c789127e2efc2ec875287ff2eac4538bd117a6148428c864107fd14865e9897f1756229c5e88357178e14845df851d09aa2e8c81784cf176d14865d588a717a20d5c5e385d310fa278c89d83e309aa133c5d18bb70c6a0e0429048a78ba618cc7fa46418c82190c5e6883916e1214e4298eaa90fb0d5c0d68bc6909f08043d985510ad5211e28e84da907f191c46292c1130d137628c8bd30c760ffe5e98357178e0ffc5e884dd0bce2f342d8883e89bb2f4c26e83ff17a219342388357178e0eac41fc73317450ffe5e983ff09bb179c5e643ff896e38820ecc1fd03b10d5e1ab84d317a10d5e5e9884f0c66137428c92bb1c1e1efc18c8b81063a2e4c350883f01b6372c18a850f09ba22a42e585d50ba6211c5808bab0cf202841ab83ff02f120fe319883f108e359a436c4851b7213b4433c107211d217e2a6887289bb137434e8bd117a618ec3508b9314fe0a3c6e287c90ea21bf45c044dd97a6134c5e8863b09ba172c2ea85d316022eac28684d109962e8c5db8e350f7e1e2442f89e310ce06ac5c9485fa2ae19e45df8db9020e25c2424c071079513765e9887d09a62f4442f8b931092) (ReplayFast.packedGroup 6 0x18cc7114327822202bc14681091c56315a146c313062e0a34165c1ad13f50a3618b80af122109f6308896082230444057831304fa06b4088c317003a277405789df13a60c4c16541098212007418b828d02220cc2146c317015e0a340848327062606dc5c54111851a0c5c0578109064e0444189810d0597275416589e6864f0d3c5d941098d061a3c1898317003a02bc0838109051a13346db84870962469c6e9839b09ca059c19344e596da27440d88b64851b0424083801d062e0c4c3478683051a146c24384b1099a469c1cd84e5120e0c9c08589e889cb042c4034327890e454443a8d91029e0c9c8e880c903320ec48784311862213c427284ee8a370c4c14683170d7113c62df8c9489cb147464c43618b62261a185c5b10d061a3463b82a90a9a44aa17dc54d04610b2e28e88c6851b06dc0578317021e24a408886770212041c189868f0d06042c4f98a371036121c258839b234e0e548a88a2b1b22285c77685cf149907162e68fa2822302bc18b831302220714146810b14090a3618b8313036e04420e2c317015e249a084c313062e042408880af038a06dc50241c586260c5c0848111015e042c48c411193f6042c5bb41098c7e18cc00e83130cee0a9427282fb038a0ecc1539185247e174c3df87bd0f121cb418582cb0212044c0888b8d111e2e24242893f1c661b5c1b0828d1721071618980af09ca0bec00e82a50c7e18cc8c2923f0f7e1ef439b87890e5a0b2c1858109022604445c78b8d111e2e1c0a08485127e1ccc6c483110dae0d8428d851f064207140d7877286170c5c1898a1885f702bc00e8313062e139433b863f020e1a3c15385d305f6121c29184f085f70ae46488c8f14220c2c17d457d8b9a3252185d10d0a3a0c2a291c63f230a1efc39b82a50a461dec8fe8b968a4705048fe8b8c89e3284448a8a0e89cb0a9418d81330d8112e62e6921e880b0a3c37e43ef880a28fc0858bba87b3174c392402b80560462195c8ff0656173447d432b8006460448243278c5a3802192cc77203d0c2e0a085c285f7328c5cb8c990f3e068a0d9c44f241506a6085810d16f902be00e83170472134c2658dcf015e06a419283270366291c1ea8a3d0346282a0d9c63b230a1efc39186b70366229c50041b38c7646143e487510f7e1cdc39182a3063a4aac17d88c70dfa0c2c0878331028606cc2918275037e203c2728ea90b7a1d92193c67113ca274c31d82a7230a1f243a885fb0df90c960d580ae835302bc0d5831713ce134c18b84cb003a06a451f422f8b4e3e8a0d4c5370352291c5018423065621da0d4c1a9114e282a0d4c1a31d8e0f520d1c8f31b7102be26584d3003a0c5c18981a3015e132c5cb81a91d2232620d4c4d31961068e1898317064e08e40d18b8d17162e540868b4e83470c9c3388dcf07b2328464b83d51872245c0a08485045e1e0c3c38791034606a43c9924d0dee1cac27884ed115e1a4c397844d064a10546fa43d9864e18ec1ec40a981a202a21ecc10b10ee38ac61743279426284450d8e4f13a902be50e8a1b13f6275415186b91f25007618b80af003a132c8db831306020c9a1ead09f021a042c5dc4327823a0f6200ec4b9064e02bc189831707de17dc347848f09f614640578313062e00742be831d07aa18dc2dc43d58ce21a6c30881b717920f5452745f7994e06b450d43ef8bee18cc338868f091e0c9c27d8519003a1c241f791808bef17dc31d8313062e28546199201171d17de31986710d1e123c19384fb0a320c4c00e85f70e72467c45647398bee1a3c247832709f6146418b801d0e720c743c747398362274a2fbc01d1d510c9e25c8327003a335225cc31706261ed2193c317015e0c4c1938a5b1a6206c46584327862e04ec0578313003a15f41938b95054612e2193c3270b732f240d889e4864f0c743388637064d15f66368c390362282a25cc6710c6e1f3c92684b91436466450544b98ce20f5221bc31b1b110f6616b892a864f099c45742c399120e0463e4257854619dc80640af803a0c5c189868d099e134c21c80af04ae097c40981db159d097e12f81ad04fb06ac5c7425f93be06dc4ea425784ae2444617425784ae24445bb42578c6a17dc71440af862e133c189801d09a61ed412f80af021610e47cc82a3035a31ba057c439015e0b0c12b425f82a609f42f7825e85870a8c806427d972e2e442f7815284bf2f140d889e084af28ec2f78a38815f28242f78a06812b18d431b8a76803b007426a82c30a5e146418b82570ba60c4c057809504fa097c1938c85036228a212fcc8904be312a193c599064e3a4425c4095815e0074161852f0a320c5c04a865104ae174c247868f23de0c4c63b843707b114062e68ce288bb18b4156901e87b312e413e8f45230a1efc39183d9185a48345c444378d061a341548d9111920ab43f543d984be06c4625425f88ba231c1f640af862e1a3c00e80950ca2123c18986830d1a14041c7825f0ade18b445480ae84bf00741c786830d1e0c5c1ec82c30a621a24346825f07be10da280c313062e02541618533003a38cc347848f0d061a342be85011af2107c2b488a90c5a1944057c301015d140632885008afb007434786830d121a341c785ed04be10fa280c2d702020c0438844b993fe283c4ec8a3314620a8c31d88c71be2311c08989fe88bb)))) (q (q (ReplayFast.packedGroup 6 0x3eea031c0c50252076c012806700c6134c26786490fca146426484830082248445d8893021e389c0d3cdab1ca5031601284d3004a03143f2412989aa0092044c3b921650096044802510b220bc2668ec7108903be1bf8d86818b14642de4089804a453a02cc6a1062a0d62012c089126a01640628025003204a202cc0410112031445d91450f7e1c8c02c90cd1eca36da02cc0410112031445d84cb125218fc3f780c7017611fc02c891f072a254419340598b5245143e3875b0082019c02c841b0ba611b428c84550e06069c07780e1041e07c491283a71e310c9e40482511b6d031604483270082019c031848711ea146406283190fba24e2062c0410112194446f8063064e019c265848711ea019417482f3053e18b46db84870082022406380c5127214d429686d31f2614140ed81df020e12c443587751ec10c9e0208d5511be24e46db863b021e21da044c4d1004a0064266811f01120c9c44e8929018e03141ab88b2864f13440448019004a133408f8929018e0314193895312c60d5e29a851d06cd0c9e0878e2b11fa068c4b74089899a02242688509064d0d361a6834881131334044434d80ca018c1a6820b0af10d368448539210d0d2677f85391df9022604484d1064f24a419381ad10450c9e43d8327035a2042193c1ad1c561fea044c02500320224094c11f05fa04a2130c019004e1b5c0f540ef80ca03bc09b845a81df019403190090a72401a044c4d1004a006408f808907be031c05d80650032009c23e897105321502044c00d062a0064012811f09a2417c31c8929018a019c032806301de25c413081db0dae466c24788f50a3210541a482f3053e0d342f280890b460c9a044c95f129a47ec087846d01110c9e32d863d0f7e0c9c39188e505690d3645985e711490d26233812884c3003418a817d00ca018c1a482610d6e2b8409981390b710986461826086930034032806306ae0d341a482e886af1a146fd826481df003418a8019004a047c0be905f0176029c062806700c600948cd848f11ea03bc2ec83568d6f019435b86f71d02082474146f7841608547da46d7801a0c4c46189a08d83174c7d146b780ca3eb473f820f1f5d1a6e00682f50082019c03187e50c72146426a84c91aaa22ec6db848f20ae24922fdc50512e516e674c82091d2d15060f58210801b17ec05d829b0b720034031828f0602150457044098bb61022297c52f105117ee02088410bf6135442c468f863646b489e45fb8b72194c18045f78bbe054a2f2c8d512b22514478914d1311042615081088b870c5c05085dd04d916fe18b85db1c9516e62dc84cd00c630622dec06700ca018c26e88f48b7304a40128019023e010426589568b1712bc88a457f8afe42122a0c4cf12950036483800d121e179c48d400d8b62003405d806510760a6c24e400d801a241a296c06700ca391a292c05520550d1e1a38f25110a44ba0a3c62d0c4618a431781470b250d1e2a083471e35148e237846d18790e862ec83950a220e8228fc8530566185430c8e1e8a37187c2b644f182c6058400044ef8d6245aa1cec39d0bb2261a276c7e102262342272c48d0961128e3cb8eca892b19e43188497092a00da24fc5e50b163d1c20b9032889312bc08e44378302060c74a44158b62128a1f6c0bd019211fa193cdd50ca90c461888172864305cc0be850923110c4645b887084df01ec137922a851b039c23f41698f761eda088d299043d02be1b1888c803b0c5c05780d1022200740b481b7149d05a60d58110803b04440db801d015e0c5c0888169051a0b0e0d58a40851b133c48081ab051904460b480d1015e007418b83130d1e1a340888c33193628546538141099e324426a92090226121439087290f261bd43ab85250d26127c1f1808706fe10f41614111822200741898317059706b4509411186260c5c06882cb035a044450d42cb86260c5c0b48dbb0f221cac08792ab0595040e0ad91d11c62040c01980c907621322186c19923a10c2e13a8449236505a60b480af062624bc0d58169803a0c5c0b48313142602bc0db8a4082d30c4c18b80af01a20c2c0db8168861728144ef8a4f099e0a360168a3682d327ec4ea8a1b054627546df8111899e2842084c63f1c2d03460888109051a4aac39587c91f2203440db816885e31334665419388da18220b4c01d06260c5c0688111051a04240b484cd035a28320b4ce2b25561c849268793054619dc7cc8c8f1422050418840d182220a341518109015e007418b831304720c9c63e8c9b142a242c2668141192212141858bef25561c843948793249a1bd43ab852509da0c340b4849f089a064c19080d105e10c2e18980af051a2434494811102120c2c652863d05460c4c70b85a315610c9e088828d0546042400e832707da05042118df087db044408480af062e28842668e2b146d0c9e0888109051a4aac390924d015e0c5c8cc83ed064e29421f6c11102120a349558721249a0a8c21b80af1252007466289690846305c70b830b1fb90c9e0888109051a4aac390924d0546466439486f50f2619dc0578f9902d2021c66984cd064e10542928d0a864f0444084828d25561c8492682a323321e4c00e8317099a0fb4347868d071e14b414e859907c63e2c70b428d864e0444057828d003a317c33a8109099a30fc2d388e1069f) (ReplayFast.packedGroup 6 0x19cc0e247e58ce61ba23eec117022a053a3ecc2c510e6045c08a80c1029d1ede10790d68f3f01c489c47979bce29623c9c5cd0d511e3e1dc8f008f0f379c0a947718c6e0fe22ddc6230b7506e618990ce81bf037c0dc4261874e0982254c5b11fdd11c62d8847081f312a407c476780661dc2245c6810ecd0e9e2a783a68713122c1c447838c6e359a3c0c6331ed1154e2d7883e84a318fc128442181ba2252058c187016106e60c381b8880719dc409431b86362c7a091c4210806032409185528ee70eb42cb476b8c2619cc86488a114b10dbe037917506de13222cdc4391f450b9e3519236820b143c17380f5231902ee1bf80ba818f166c2d4876b004a2a4c012876b0b4204142d485990b361dcc2668a8d018e29ba3bacec702a51dae082859b0b521dcc3b54151817a05423b9c5cd15de38cc04b476b8b521adc6a0425984b230823abc1131b3a098a39cc1070bf51cbe13f81c10b8a1d92394c80b10291ade33b867315491986315872f029d168e0cf84c88b4319c43398c2688e319343f6410588e204121a0c395068113160898dac88e313142d385990a9a3d840ed84711f6115c617e83e68a7b14642d044c58b4e12540138d410b4e13120ddc5dd037514062a68366800f001c29e8f0d07823c6226ed1631dfa0efc8804101890e141427c84ff0bca14cc08040c78bd2076c063837f1fe113160129048892b17342ea8b3688e300946cf90488867048452e440f8cee19cc58f43d1862e26821d3c38b0875046e875811a8727174c2804387809e014c0be4367872a10ea1a0c5130b3217641d0922f022a1ce2153c6b50aa20d9a0cbc50f0d4245f2068c5cd0ba633e2012c0d1099616a40124165919e44542b64025804a041426880d0804b034426883410a9a034432980031f62059418086a1004a172c33f868b0d1a17642ed82a723460f948e4905f1326013c2a3840f08010096068865302ca0c0435083410a9a16642b48057004a321c0f58393062619e428189a0804b0d042cc854d0ad2015c327800307160c9c1c98025092905967d8854d0b3205940cb856882cb0d041f3854d0c9e16641c3836d1caa059446282e312550e4e7d885a715762af4016c02d153500962a68024870f000c02b83270b320f9c200838703fa12321c3c4c509b903e607c9114868316647f889870cfe1534001834107260e1c193802509190d067d881978b96065a153c5a7044626c20cbc5a71d522b1a068c0d1020a13342d482a70b52065c1bf80d1074e19cc2e68340832f16a42cc85710b9603441d38673032d0c962ed83248757157c24642a781a20e9c33981db0b9a0a9a1d3c59b15dd0a9e1538cd50cc10d0666a8728832f3354153863d15e104162d3843281a303443278599075611c2068c34101a21dac2cc854d1ec207a400185db23b2121c200834d0ad20e54203806f18ee00dc0968681064e193c25783a70d6e041447a8197075e0f44358858e874f12dc23843418a9a193c00185990eae0f948d1876b090e0d0401283a68683000c2cc85690cfe1a2c2d142f986820be23abc54d000616642b58ff10cfe1dac1c6830705561d5a3b5c65309bd1d5e2a6839b0b791bde37b87398b32476400185690c56189430f85a280930124037472f822a30d2394c2a70c1e18f46b68d0e8cc31984308863d0e560ac45e747258356285a38dc32710e91bf628e8cc68d8718b436146f7800616642b8856b0daf0e6c0a746d38c5a1b4a361c61f0d851b4e828856a8d87213c17746b7864e00dc24684931262041234dc5030d21130e8ee84c28aa710bc22f842082a30c5428481510aa6029c8c64639891e1e0230dce7900dd108624485050841179633c84890c6101260ac80488b7b05ec20045bb8c5e0b8c26445b9803a09aa240c63b0a3a1202262c62b098a474a2d1c483096116861f186d48b0b174c8364541892211f2031c063196514d61418d388a5b0c8c8fa851d028216ea290c6c30e4113b618b840d814214540bc40db8d42036a05dc515017502be0578ff886ef0ddc2c2412589da0494208840d1ee5049687b84171eed006600c8125081a105c73b44ed9ef2441c20990f889cb466c8c64065862e0192251c1a102ed065e0cb8176801b00342724495801a1252246c00d0945120e0068520864b0034192445d801a117223dc00d08f50af600682bc88fb003485f445b801a37a21f9c00d07e5105600687f488030034554414f801a053a10bc00d042d0e9e006871a86cf00348df42dd801a0b721abc00d23050d360069194864f00348a84261801a1f62110c00d0fd5032e00680ca806f003401b417b801a12320a2ce9d10c1050e19f822105062092094c0271f45031e6b6860f054d03162ee8e5c81770c5c05090e702f60f8c7be406786320482032c5dd014209aa031c46d197d01060a181450ee500a6894912309ce416a013c6730ce2336a012c1fd219500662d08e72801b0094269802509aa00943f285191252003400c8d85004e0d348a740278cd6009200cc0250fca146400680bb00ca453c30d82111ec20a62006c02500c60034267869a801b00944bb8041001a1354496400d804a135400c88c3004e0034012806303d616fc05d869f04c21434052850b129621ec00080c70052140c200804105ea076c0328db7108222ec4048921123e0a840f884ed0826)) (q (ReplayFast.packedGroup 6 0x176c18d83130ca6396c1cd88a7039e0dfc2658477035e06941bd871f0a6a083e23783cb0e060854107906a8e3f1c7c2e68cb88e3f031c32d87bf0e463a6c3e287430ca6176c72d837f08ee11bc1e5806d042a082c854891121390dee31f81f7099648fc67941f7818e196c3df87690446176c18d8313034a132c0fb837b0ba604a432d87c50d7a1efc3b4865308d20c2c141860886f7194c5fe846b06f51b0632d87c50e861e7a0fbc5d3035e07dc29ac0271cf507de3298223035e176c72d80c70cb61efc2e987c50e861c8c1bf81a50c7e3a6c23581f71a7106be0d2831b04460c4c26581af16d22db45b3914708d21efc3b485db018e194c1bdc5d30e060a0c18541af818e18fc32a87c50e86132c0d282230bb6194c72d837f035e275c1bd8848835f06b40d7441d8a6a0c2e1368265010e073c20e903f042106be063863f0caa132c0d2822306360c4c5d487bf0ed2176c06386531202243c381828302a609b413285df010e073c5e2841d04220dfc40e41a584460c2c38f823909960c6c19d80c70d82223432d882d0f8a1f1c5458837135620d435e875b0ba63d2430481a5035e11547a746c1804e1b0455c482d818e18fc32a87c50d7a0c2c38f882d0506025c4188d53157120c6063863f0caa1f1435e8192905b18fc18582a10996088c2ed831b062609b40438097105a47f44d9482d818e18fc32a87bf0ed21c8c3e086331bca1dc4094906d020e223447f837f08391c7e26580c715222b3431f86550f7e1dc4575430b8996088c11c831b0676031c53d882d106229cc4d48a75034a06bc32d87c70eb611a42e9830b0e05088e06384cb167e1c7c485847704451c7e485871f0baa243248ac63f1ad23d92488c4ab0859243e2358fbd173d088e111812908de194c7d182fd1c75088e2658223139924360ef85e89217031c483cafb11e524062e98ba891ff17ec571471f818e132c38f479992fe1e6238fc65305fa1c7c47f479994ba1e6453a48ff88ee3e8c094888d1c7523f65d2846b175d23ce4bf8fa282470d8c09148f18b9a174c472c153145e379c60648e18c661c248c0867319fd237e669846b19ed0d9613f83648adb16dc2b648d58d4218e2468c5cd1f0d232681d908289ef17ac27b81c6918f074c10048c3810601fc05c8da2857f0afc78548bb87161e1a40bc5df18d5096602782588fdb041c006c7ed00191c7e2ea85d314c10dee237846b145507464a789908147397c02681d1014610d405f837a893f460432b863d195606dc695448199c2120466f4135811e205a00cc71f003204d424f4747826e4082099c74702663a4a45ccf0b02723f7a21ece63087912462488d60916722cc2f08e12916f19e449148b39bde344a456c5e11a29229e923826490f7220411288fe8d3744dc43d46398cf21a6a1fec7ab24961bc426442dd8c720ff416e48a59f7e1952430c6810cf219fc037923110c10a3669d828c9143193415e8596913b060c06d86ab0605060e0c0818303da46d435346d5896e39e436a48959cb200cc20345d7811e175a37cc4e71e41037e37c80de8e8f04e409b8f9a876b1d1c1da83b90786445a3a3d1131e060ef488845419c1a150401b471f8e3e1d1c7f14893875e032a446c46f08d62b32444cf15026e40a2442c45908fd21ee65d846d19a104ce0998eac857f3ab415f8edc876b3c141da8f0887fb0ff4065487790ee3b42428c1352029165675188510b2921be2a68d910cfe15a22cac5951d49142e285886e90ef42941de90a8868f419c7af823f21210226044834690d711ac1c0808f1efd218621f852886730fb419c485988b20a321a3ced91da60ed476a408981120f0c1de90b08113022485b4007800e0d1a428c3c3077240b2422c6df0db60ed436e4841908221141e383c11ded211678083c321f9137626e885087ff0ffc4228de31df9214e1ca847690a33c0488783bd22090fae2d783ea908b250c1da8ef69083443c77e83c521f120fe1ac8353264a0ce241dc6790a122682417c14f0e3520a61cd81170bf5198606083950cc1003616280c1072a14442ec91a71cbe013c0069241014602fc072922d22f5208e2e98c0c82c346640b092aa9037077c5474815939e044c5a44813810601fc6cb4811a192195a407c2c5072a49040f4800c817736e449f81070175202e041807f04d5202632985b68fdb0e542fd47eb8ce63c5a3cbc6730b9a195a3c3c5d91c1248ba35dc5cd23011a3e8c08c14894719cc2e686e886371fac18d8bf317c6031c54a865b0f921d442028c2686370c6c3f584a3018e18fc32a87bd0e5a1efc39181531bce26f435d831f0f2d128e18d80c70c7e19543df87230fd61e1c50c431b89461fb4063863f0caa1f243a887bd0e5a1efc39b87230fd6054c74d80c70d1e1aec7b2831a8d1f29ac3478aa489471fac2518152900f0ccc71644a38fda031c31f86550f921d443df87230fd639442518ad9051e431468944a38ca6031c31f86550f7e1c8c17f84a28fdb031c31f86550f7e1c8c3f58ab50fda2cb47b281528fdb1fac55a80c70c7e19543e287430f7e1c8c0a98e511bca3a6c64a810703b6144c90c82c506fe0e4464587ed19011fee31987f98b9a3fda3fac6730c661aa23f7c54d060d1aee31f8e9b0d7608247e344a39bca041c2898317094624aa3f6c07108d60f2a3f5c0c7038b) (q (ReplayFast.packedGroup 6 0x10b40e74151879600dc7b081d90b6d05262ed826b029216dc72041278bb6396c1c6839b0cf21d9c6d38489079610041a140a78ca6083c149809b00c6054412e80e31aba029c08b812684bb4c942898315231a05f408a919a82a335bc41482a7071a396c12e8d6f02a20a9c244838d0ece20a40a785130daa43742b6864f1cb61a1433c91c7062a0a048c684f506a605c426442a790520c9c15342818ece20a40a784890cf2144c216918d069e15b432781d908020a0436a837b09ea437221bc06f068a0f9a1e9c439086d0a4e329820f0632176c72d917909be176c18a850f032e235424580ff00de473482f420f8136018c107854d06320a4c11883d3088605262ed831304d6020c2a682310c9e37741c6832710da4b2c2f2917702b23564253814888870c642ed8313041e1534118809b05260f4c207826a886f3e8c1c98ec70f45083e04d86530632176c18982931cb616dc1e98e4104d5026e031820f0a9a193c21b83150632176c132826d046237b404d840f071a4b2c19385e51eaa112c23b857310ea0c0c35781dd0db21b7c03e8183088622fa225c5130a1608dc3ac916f089510de031820f0a9a0c642ed831304ca09b41188ded07a6014405f840f071a3e541938d4f060e01b4181806f23f2496c21b86aa881f321c11b4123824617ea0ecc2ab03b10dee2a080370c5e0eb4264434f8cfe0e341cd855d0e35083e32983190bb60c4c1078264868716dc7b04319818e0c2e59f859a85d715ac312869084a345dc03742158b6e396c02891d6841f16dc63b8236839f1b0c2b541058a1e041427241af825a0696281852e82930d0c21682ea80c7018c11185a1032503be2e6830a80c710e4031863f018e025c32b406386f603bc18d831500c6073c31f80c70caa1efc3de876922921cb412885db22ee0c647b78409029210741c881a5035e371c7b7863f0b9a0d3c67f820f19d5069607781cf00c606941bd80c704a2176c8bb863f0caa1ef439683190812052420e8391081e176c18d83150ca609949658214883b144c11887dd243106be2e9846d035d103e141840f19ee1784679440f8ba61c0c46f846b0bc2333a128cb3f122a103c6e641a58996018e1288063046215341bd8f6f1166031c31f86550f7e18cc0e782a104a2018c11885490f7215341bd84850349018e1bf837b01de0c6c12885db039e45dc063863f0caa1ef43968319032e3dbc0318987116618fc32a87bf0f1224fc0d2c1a519d2177c67541a58c7e3372031c0c70caa1efc3b485db01de0c5c20e83930c120d840318cb319ca3384237848080c706bc0d280628c13194c1ee85b6883b0dfc06386550f7e1e2449f841d19d61784677441d9ede337218cc06f06323f1c1f39263257e0c0a1e5c5db0aa2053c04d886c86f7073c06380ef04a2142421c863f0caa1efc39b8db5020e112c09d837b0ef6371c91f85d319fd0dee21c834f9b8e48fc185c5d3189d09460e7863f1ba2073c59f840f1cf5083e19191f4838b044c4318d4b0ca9064e0638fa281df064c06380ef041e07142d08223018e09441858153018e0c2c2f08b748617044c1a742518b42088c063863313ee27444f689ab04a22714354865703be3b9a128c31b0626176c46a89f1090a0fa412885df13e909462ed854d06c208c44f5837f0f1a4182107c0ef0446064c063820f0d1d088e2e68822841f083c0638e9111e5083e077831b018e194c4fb89ed13e626ac2e6846d0cb60dec38187bf0626176c14187690616177c1b089f481df064c06386330c7e19543e080ef0726432435440ef818e18fc32a87bf0e46073c4608129039e031c31f86550f7e1c8c46087c10c6603bc7a589bc81df073c063863f0caa1efc39188c1063603bc35087c1054218cc7c2820f139e0c4c2ed863920da2912107c0c70fc903be063863f032603bc1c9881081df031c31f86550f7e1c8c0e788c101de04a62e685d3145d03be0e780c70c7e19543df8723118203bc51785e1146503be0e780c70c7e19543df8723118203bc91f89bc81df073c063863f0caa1efc3c480ef018e18fc32a87bf0e4623043e082230a9a0f2c1188129041e0e0436042238fea07de52985e714b1073e0a985cd018e18fc4bf8656838b301c2e9868e834b11ac0d74193834a0e441e584cb018e194c0fb82310c56189430f8fb904460854141865b0f7e1f1439186bd04a210740e781c5181a23c40c941cf839e302a20ec5f716dd094632d87c50d7a1efc39183f9083a18242e685df03260944516460991ca14d62e98192883b094452585df14990fe60e28152844706941c883cb018e196c3df822307f22a2c3b88a9487f3031c0d283910796196c3df82230e4623c47d082511379088e0a985df14f907de06384cb034a0e441bd863f0caa1efc0fb83cb0ca6088c1028214879716c47f8437b967e18cc32d87bf06f60f2c4868b130ee22c321e5caf70fd6054a1bdca5f0fd62a52111c2830c7e19543e286bd0f7e2cfc1078907121a18242368251138d085617e88e8841f18cc107890d16ae1dc459e420f97520fe40a941f78e4618fc59f86330f32379432b81070cea19cc47f41cf8ee2307a0d7c6530839069611185db06360c4c3298e5b0736229c0e7837f099611dc0d280c70cb61f143a181f7035e302c5fb820f0b9a30320d7c1f7018e196c3e287430446) (ReplayFast.packedGroup 6 0x5fc02280331cbe45ac9168735033e159c36d80b306061a9c37081dd09de313402380dd00ba11541b540458bb61a042b291f103ce0194341861d0c4e08e438d80450e6a030c21a80a906ea0d641aa925b0b45030e0bf80c9017a189431391c306fa01bc0ee80b306061c642b3844f01ba0c1439786d88153159439a80c9017a1a048f889310b0210d41f183750152030c07d85671fb602cc181813d0dc21b7c19e8d3c81f724c42c085650e6a4c3c061c0c90cf21bc40ce83f50dce1b6c09e92390dbe111476f887e81531a0420585370a8e067487086e7060604f491c88450dbe052c22284210e9101162b2868100ca102c14e83e30b821b9c36d8fdb01660184229804504f63812032c317014202a44b8840d01ea01941148149081e46248b780c910c208dc2ae406592e20c5c20680f5010202a40508065018619f44b88317081a03d404080a101f61c6c1c587a921ce225c71b8cc881f725c418b840d01ea02a42e180fb0b860c5c20680c30cfa02a427b9216818719f44b88317081a03d404086210c46187c6f080c304c208c432e838f08fa16da07dd2612335030e0618971062e103407a808101421c6c1c587a921ce38dc8cd40c392e20c5c20680f5010202a4050806580ca209438d92610f52466a054c30b038e15944a890e708ae079c061851501420c5c2ed8971081a03d438d87a906ea0b748cd8871231202f40cc83cb01f6086415d8629006a1b8405482f28617030c20e831701420c2c2a441c786e6030e04280b90186370c0e34373874e0c5c292897101ea10320e3c1c721ce0e3c23f414392e2041c95587210e4649343a5814306e5147e31a851e8ed31444407457b8f7634d21d2c3a523e904fe7cc85cb116d02a6287851905a60b64350831501b6472c073832d247208e44d0814900de11540c18237237640dc09f915d08161b6c2e080450151118e2b7867f0c610f362e685d319710d7e1af84130af642540494387803e118a152c38703d5070615182a514dd00d61f3876f0ed2008433c86250c3a00cc01a81c102b21bac8ba83570dce165c42286db076e0f320e0c76f0db209fc02f8769006a0c0c3b981dd046e113c059923b01ba07042e291a3030608e43b247738cf2189430e8021006600d48ba83570b2e21142ff83cd879a08ca3b7c03503fd1da601a81ff0c4a18743b9853e8ecf189430e81ff0b1e14fa3adc653117601423a1c50f23911cb633d8ec90cad190e3239282858f190c16387e30edd17ce144824783be091c2f991668e4b1cac39f81608e3f2e943778c448e3707a40f380368e070bdc32583008daf19c41f78d9c8dab1a145674281942e0a040d68ca482df16bc7b0416d82de05b425346c39df63bfc2738eae84df18dc70e40d381a609ba360d0eb119d1aa65428a968d1f17648a5467591ae06b40d58c7c8c7b016c0308ef88c731154229910281a30344307c395245d182616280d08b771a1c6b54451a14a1144855458987de179c27e455580be15522b6c87b1331002630780088abb17ac412422189ea08822aac1c104ee1d922a4c4e50a79150618b85dd014214544cd44f189e235c47d5453d8bb647da297c62b0c4a153c107452598ee00dc0f48260841f1944193820f006d13d6100838889d7176c0f4839b1cb513962ed855103ce15ba0bdc62b1bba05ea261c51d231e36e2062c6790a0e03121c4c651071110761ca841c894f0ab46ff414182261ec40a0449f8baa1e02240c489090112361ca8786890319e478f8f8088bf196429e89a2847f08fc85e445d8dae0542225c55902a1110e2e685d5165910f62b4856b00ae1232207c5150bb2266a200c5d50b9a29aa1efc38b07320c9a1eeca57022634421e9c951038e0dfc1f184ea879710f423b43a98c96130c1744171896a05c21c4c2ad23d50d3e1b183888687144c08b852518690cbe18a832f06a50cc62f081528633020c03f82688617028418b851512e205e407a911485bb0f741ef8950854f4aac43388ae828b06640a2429b9d36054a0a0c1411af90a4e33886a8805f00bc16e41d98aaa0762020c079008102be22f80ae85030cec392425d82be0cc204dc2ab08b902668d5835480c70c5445b40518ca6018c04d80d1063201442a68ddd04620e34461832722861fba028c0d10a9a0c6411885db06c2026c00e8c8723ee014420788a704ca026414d4149862e20ea093c5890b75034609380d106320c5c0a483910e0e1072107c12d0e21034610781270136194c35180d10632144c2ed83170b6e0baa068c653041e026c06381270d460c2c18b883b0cb61efc3c48f6f0bb63e8c068863d04ba0dfc72d425d872624fc91f85d319d5083e26584d1041d085631d8656841f049c06386530616176c72d85db062e143c8bc9115042a05f2093c127099a083c04d80c7024e097432986a30cb61efc47085cb167e034400e92370502177c67f42818b9a33cc65c87af19d50976107809b018e174c3da8671093d083e2658126839f18942b74127818e073c09341a58ca2140c45481a4839f0e4c3d180d1038a18f42e9923f145d026e04d84cd0291054631587dd1869052606383d2824f0ea47d191810ed5029e1cd838d105d026e10783150136018c06386530526144c05385db1cb60e6c1c6812722ee052403f824f064e054409681cf086e1fba0e7c5b70466))))) (q (q (q (ReplayFast.packedGroup 6 0x315c33b8075051e06ac8ac8a370ba6050c670407598ae0124648831d1a1501260248075107234142f38d0a8093341c02485df1a090126056807501362d1c02485db017b0d2c567855300ae1f52024cad5015a32fc2d580bd00ea191c04d8b470bba0d2c56785af00ea1a7c04d8b47008632fc56a8071009200be0178e92819f0d2c1e78552817b304456a8c91051e02f45d9809b168e176c03a82910542076c19f8acf0e9a34148b987310c8902f618f8d0a816f1d1c78540ad89aa01d668480c71a0e173403a409b9a0e315c5d985f315a9020e31b820680eb4604685403b8b9a17545ab4015816e11c400a802509aa00442bb857a802b00ec05b801105720ecc7808083002a3dec06990c680770f9c05b80ad00ea0e24328804f029e0c948d1832722a60bba00ac0831e0202dc23880ad00ea004415c83b303924b441108f7b21fa00ec43e92c7240a1b1436390df22164794389827103f207d400a8385081639e4116408381060f9c056809b039a072c8a9409b80ea02dc1c48471015a026c0f4852f0649026e05b84710106127405681eb052e013c02984cd1fb2162418a8310810702dc23880ad00ea0e24328921b05de0c94155809b03d61a2c3468053054a13342c48fd880eb02dc00882b90102020c03a807f010a000c7bd8f01218e442c82980cf04ee02f480d818901e206ca069c7cb10f902f605b8471017a004425f822c817b021400180830cde263205bc4a90f6602b625485ed00a213540b440a58bb616e2048c00300fe020c6b780d9110101ce1168010808b179c2f08aee807f04a44ec840313fd00be2af86c0802703cc2c540119da215e425f813d215604e47db857901e6035c85280912082004c008811d093212bc21790a3104200fc1ae811906c601347af816306be0e0c20b90a70816161c85440118336057c855818701e6035c2c58821214642848208451214a016c6fc84b5098201147af92170021004e048813d002604e47db857901e637e48a9802f1ebe01fc026814e805f410422890a52156035c0b1803b01e601cc2c5817f214602dc1af875d005e429a048c13d08a204e47db857901e6035c0ca88871ebe02440af815481234294079803b0122429c2c5817f21463e3420983288123065407980730b1605fc85180b70eba00be36780d508b642a2009c13d02723edc2bc80f300e637e4317862300263d7c05282e10556162c851817f097e429422880912082020443882d7032a44ec017845b046e120c854834701590246855818701ae058c04840a580263d7c09e90ab030e04e47db857901e6035c3d581a1097e4104852845102c60564048c181008b428401d807700b601cc05b875d244a1b3c915809104e608e414c9096802718b4311813d2156061c09c8fb70af203cc06b805b00e637e402680450336065482084bf0026029437688730235004e22890a500f24284026807f02be00440ea803706b6004c1d19225245609cc84b824f0469004e1d98877104210ac74e4011a14a01e484882790f9a224493280130022489497387a1074608e443b871d10410116026807f027a15e407980fb05c20aac02284bf2142047c1ad90a508a212bc41083a3244a224411b909080e704f403990a9215614e405e40cd87ae12f42598376817b42ac06990a501c63d7c768818700e642a422380bd019a02fc0c687850f3a11cc2058411082e429c851825309e5063603990a9244a15e409c8fb701e621fc0c0c58b2145038e071909700e6180485440bd817a034e25f8578817b21dc039ced100b603947af803b00ee039c84b80bd017237e42bc813901f63edc07984bf097612d426090a508a242ac0c3818100e61b1436491df0842034c05b83a321424244851835b02e2075c02a803683033b442bc81391f6e05fe25f80f302b3162c410407380b6039c06680b900e623a4241835b050a476a09ec4bb0af103ee768857902721a547db40cb8e960a1a061c4e518ee16d464340a98bb2192c33c834b0a9a0f7c7fd40498086019408383a1074e226c292803d00921534326911f2582163a024c107074201942c4403d8bb601944c3860f0b1200f2023c9b5021629da01ed22f0bb631dc021803d06261a44218886c807b176c0218f61130e48bc032860f023a0dfc30f862b008e0ae402485db130e31dc7d98e9301523ecc749803d047208047e081bd03ca1bfc8f281e3046e3f12054c20b109e3f02024c0490b56167c3ed8cc1188209345d04049812a1adc02480c301522b5c2ce8aba818726c42ce89ba815309342508deb02a5012654d859d1545011e08e8fb905ee0c6c106866d154e2a045798adb137e07042e68756808b0c9c3d640438c4a01942ed80431ec215a41c780450e6a10ac18186df0c0e08ca022c6790c4a1874119804907c645d420f86e70dbe0eec2c6853e8087011402181e7046d010e02292cb00ca1a0c31486250c3a189c20585db0472118c1c58fdb0d5e1b6402f804704da17040ac8043083e1db436f818d06c9011e215824f06d101163128de10d0619e403285db008a09ac63885c701fe0562022c6830d02176c2b291f1008a011c134829d087e115c07380ca808f019411c80470e6a0da2023c735238601bc7ed80b3060607740c080dd0d62171422785550db101162ed86810aca47c403289310b0219e420580bd0192) (ReplayFast.packedGroup 6 0x1944005848700fe39bc388812d10ea15442a784cf0b6e13ac10781e30d4a01cc4ca407f80fe021426680430cf2176c26784070b6e390a042c625008619e4328848707ce01fc042840706ea411429490f1099202fc16c827680ff0f9c03781dd0dd600fe18181830d55002e26784cd0c5a01fc2ed85691bba027c26582ad0c5200742db800b102620bc1d682bb05ce03ea005c07f0c5a176c2b784cd0ad216dc2b98ddd0b32076c04f84cb055a0a7c314801d090e00fc61a8707020e20bc1d682bb01f6002c04491fb0662178467e81431a59022632d87bf0e460ad4198400b88ee0a7c080865b0f7e1c8c38f82b507fe058c0a982d1059e0b340da85e30b2a022400583b4820347ec5ea840318f103ee8228126807f01fc31685db0ade13342b48ddd0b32076c04f84cb055a0a7c00e8487024604640ad84b101f600fc29340fb8d0e03ec2dd403f8506490c080865b0c761efc3e287230d7a0b5c2f0853502a647f401f410188ee1a6c27885e114ad027e03f82ad0556040428885dd23e2027c0f9803702320dd4873410180fe0ab4155862d090e14442ee91f1013e07cc01b811921ba13b41fd82c080ff0ab4314810100fe029a080c4af1ba60aac15682dd06ae18b4328801d095e12ac0be81010c5214f40ed80a702ce362c20189050bc223ea04fc01d090e177404f839700a647da16ec62d1bb9049e15582ad006e0eb421281271141070e0e186a285830ab416090f123350b5e1588162858f0f7c1d540d581aa43a215dc54f21b90a7633d8f990e560a8c15b8aa703be2c8214ccec70c090a468a988cc850f47ec0328f62850b0474001889b1fb109e608e88cf07ca010c11440bb817627bc08789d084ef224c2cb420b802242241058efe84e70a242eb427186462c6a136d2ab0001028e1a780a284d700b4144904684d31fc477e426583e2302a104c2a120e60c7c3f38209058d094e087851e849b1bbc0004237a02e34a2118c7fb0c761c5a117c2f507cd08b60ef84028443175404142198c6e1184201867b0506076c39f91a504c908362e68c42808f011c086810f1351081e2ac90ea83f3143c1e841f583b6041c162805083df0144307885f099a16da0f2cdbd1bc9078e2a688c683af0c5c867416f8a9a05ba0eac18923cd07360608768839319341bd41c7913a0162081c30d0205067e2e78418827f16bc7f8413b8baa08ba016c13b155600b4563831d153504ee53981c7033e009c34f8315099e2a6c55d82a31b7e043c09f8abc805b067c0e48a73038e043c0168abd0a1204ec28c8ac715364aac4318520805b00b4539413b94e61ab409d8a9a8393133c55d40358cf200d48e741c7833e134c4d881ad157d06ce2e781a78c661cb20cfcac5018e2b1456392bb0f8218cc01387931585010e33e8042832b175459c418d980a06342cc8195033e300c02892bb0f7e1c8c0d34195832a067e2d7819e832b06544f58599180616dc95d854d0f7e1f0439187890366076c3c3813d06fe3a245fc41b393d622f431b8027056e041c0898bf90ed2215c585419583662a220c6cc051512063460182fd0c7616a46e287bf0e46065402881a783b61bbc5ec4195832a01940698b0b17f2077c777419593d6042c7ec82b7023a076c28080d0831b2a24013818d032a069c0d989eb0216071c0e08b0a838f010c189868f035a2ff20e0c63710ae077c70841b380ca2c2c5ec85f31801069e0ca8c0505ee190c0cfc5e717fd06360c681958d3e1a745f481b717f906365fb85d3004e06344f5810b1f320a8c5ec418d97ee2a240c68b0b03be174c2018bd8831b18dc63b81490ece2fec2048585201e2fe204dc7890f2a026a0b1c1530bc22f2a09dc13b1055044609982d5117102ae08886ee805f0a240ef81111f0900060178c6d09aa0002017c02f099a0002017c0751d8e2dfa000c16300ea30fc000802f18da169c5bf81c5140a17a42e985d51896019458e402f8002058c03a8c3f01562a840178b1d051201c410f870d0e46402c5bf402f954202ac0b18075187e176c63786470b5e2b3c1a58b7f00e2043c119802e815730fc2d58aa080032dfc00081db102e31a42a68aa103be2c740b7806500a231b2000cb7f000228140ed818d18da067c0ca400182c601d45028113187e176c2ec8001163a312c90780ab08ee21aa000ca0502c601d461f85db0bb22c746258477011e0e04235800103de3f920cfcc3f159e31a42d28aa0832b058c03a8a05022630fc0ca819f154201c4749419f940a0634636816300ea044c0ca866b154230fc0cec0711d0906663358fd4832b058c08e418d82c601d406381c516fd058e63784cf18da30fc55085ad0cb61efc3918b7f099e31b461f8aa10b5a196c2678c6d0a9a04f40ed81630c9e18cc47787c105620adc30a829f020e179462f858510ae312c3b48b1c82c7133c6368c3f154216b45ef863f0caa1efc391881718d215340b1813c83033ba43358ef282ff043c0d38d8682c7076c74d8b7e82b332e461e8b310be62e620aac6b913a9050e23686371ffa31d422f82a306fe1ce47cc413d90e60142094c28f066d046e25c815281f70bf416692da81e7014c27140f1a03a038e8c5856a81b31edc77a40d5841615fa069c367072a03040a840bb821a042c5b540ad83e2004204dc485017501d65d9809b168e2b5431b80491922)) (q (ReplayFast.packedGroup 6 0x9360a980c7004e1ba491e8109079a076c0838065058a28941168cc28493031c31980270b9a1fe4122c6570f7e18fc03c818c8487001c66141f98b6e034a06dc3f719b1032e02186a1029207e406d8259019508b60638e9107f108ae06383f8844b17542e68b1e841f1e8c384420180f21efc3c4802505323e8c3098e27219107ce0ed870901df1e8c37780ee83d3223401641e3801a03cc051c5d910be04f42888609072a028a0eec54d0b221f542b441d7849a058a0eac7a31b3e23420d3c1a7170e2e345c48feb02a503a62a6859301d220120e1c079114906360c68b6681a30344225813c837715f45c581c30376324c617840303b605ba0e1cb27155a2e2c0d98c2e8377179c64c41b99932178464a41b38baa08b20d3c2a1021e415c63d8dac83133e6430c870a82d7288c66681b118fd059e03a81630002043c12240438a1a010c90e415d8bc22c120adc0790f7e00943198709230246a20acc1db02a3069c3068615248903865d2832316f100ae01580e0816300ac05840178056005a0a2c02b0ebd050e01591b2824f056401641238a460002081ccfd1682089462840158b620052080cfcb02723bca07dd0fd0f1e4412074c39f0dce45ac37582d506061a9c92f81ed03121aaa065c5db0086094205cc6370b5611bc05c40bf83be09ca05cc2891339029e36a8642814b29147488d00813f19543df8723014a0adc3f6809e814b19543df87230dde280c7488c54813f031c32a87bf0e461bbc63187711891023e04f8d27011e1354665409f9786031c04f8b550baa3dbc7d1409f813e16a4573409f813e340c0528065038a2922052c05103b633bc7b781b31a49027e178808fa4062f0c573808f1a4e16b432d87bf0e46027c0ed86ef18cd027e2a68ae7011e349c2d6865b0f7e0ecc028813d0f0e340c1bf810f0d7e09f47e1408f95ce01c4901808f10722f0c60e82a1013e176c5aa802f8b5600ba04fc08f1786480c41c8c1d05420d2c1bf84cf20aa340a047cca309a6023a04dc051013a198409e408f836e3472045c23d048641c2044c5df15e5021628786a1231a0514082407d81360f4c3d2870080f72eb44f2808f160501de07a858a805700ac03d80770c7e18ec46c4077805601dc8c2407b805601dc03cc0250cb501de3df807700f21efc03b815280f31efc39b877d11f101de39b85e1116a1df4481402b80f6240c03d807d104e01ec044802b00ee13644c2407780f601e403b8965010a1cf437a86931169021604f807b80fa022c01585e1103d00ae0d8802b00f201ec46d89130b9a0212045c5e10112134c4bd407d811200ac269807d014e022c05240a780fa21a446d807900f6029a045c08b00f201ec0db8001061e1cdc065884c814f223c2f881df1079029643c81b710d1022e03e8883120601e403d88b5150e217203ec065099e022c03e807900f625044c2800100ea174c338830f0c6a099a04fc77d1169022e03c807b1212236c2e980858bea223a03ec84b00f201f403b807b0e2a1de4926808511f2244c187899e810b01f403b87150ef21c9c92685d300f201ec2f085c90c2e240a015c02b09a60222015c02b014a022c4d2802b014a0214045c0b9013e022c03e8079014e1f5c2678964814f1e6c39f877d014d027e124807900fa382c1bf809f02a622d42f7834b0fbd02e644f84cf12aa043c47588550ef90296015898112ce133c0b18049013f043c3e9402b81121a7c01589030ce2027c05280a7899e239a052c88b00f201dc52a824900c6200a04fc5d50ba6219406288e280571a7c04f824900c600ac0b181ad0ff900ae03c807700f61df439d873d0e8a1bd43498819123a17d42ea802a813f133c4ad85e112c9022e267889881132694042c5e1132d00ae40680c50fed006e00d802a80d71fa4834406980d601a4016407f84da058a039c0730a26007403f8176810312fc164407f800e020403f83328103020403fc5db00fe12bc08a8007010a153418384e5055d0216039801d090e0d0c08a80070116053c003808b095e01fc08a84cf090e00740398343099a001c2728569006e0abc85785b6810312bc26584cd0a2601cc243807f099e001c17f831b0ffe43b477a808107860ee487990ef03ae08ac22c84bd096e1d8407490e68103320c0db8cd080ff133c0398513099a001c24384cb095e01fc17f831b0ffe201a03fc6790c3a06e403f83fd00de13b444a407f8db607b433c815f073e12fc25b91750dce1a9c3bb90e703aa08ac37986df02ba0952039c4cf00e605ac08a81170102001c243807f010a193415e83e7060e0abc0e58d59014902160428089099a027c29f4089899601fc039816b022a144c2668007003a0fb423b8089233a06ec94881c2813f133404285b700fe2102044c0e708ee17741e54085895e01ca03fc00705f901ce00381a1099e001c17e892a80170adc3d1400780fe133400385db003a202c005812d014e0212005c01d001601fc43a80730aa2121c7378651011212ac4d0820108ce0bca044c4cd000e176c042c4cf1cb5001e005807f10ea157c265855b03d21334039854f0aa2121c73784cf003a02240428dd30bf6027c38d916d0d4a02e423c80070a7d027e3288103094d02262af85db0a2605442a28318810b01cc2678301001601fc2438e6f0bb6194437d84ad05f21ecc1794073899a) (q (ReplayFast.packedGroup 6 0x18a033c0670b5606dc56f4067811e19c431b8067014a023c145867104720cec14b80a921c90296047867100c616642da85af000a0294054c31d000202e454f40a58e9e11bc6c140a389a6018a041c139043d018e031808f018e4aec3e080830c662d441494083811e0cc4031808f0bc20094032805103b618ec0398eef1a01018e0318d2280fb11ac0024025810601f400284d7011e028c3198671014a0314012805103b63b1c15b83d919bd009603e8005004a38cc52185df148900960d58024814b00940d589dc804b009404780a30ce2083464f407d814a01f401280a903562e32054c07d010614dc054837f0146108c047877f24021efc3c487e118a9028e03e80a3004a0382054c07d0146009405480e18356328206dc5cd031102a603e825d010614dc21180a31bee076c1d9878700a1029626580828147134c041409f818e23b41624083804a027c1658082813f020c0d8807c810700941618c9a80fb2914031c5e1011d0096012807d0152020c03c87bf0a961fe2012c0db004a01f4054808f0ce2020c03c87bf16a2028c0314025814a01f4054808f0ce2020c03c87c10a96010c012896b174d009603e80a9014a010c02881db011e18ec0418025013d0296052807d0a96020c05480790f7e1fe468c40a380fa02a4047863b0106009404f81db01460142052c0db00fa02a4047867101c200142f0813b014a020c00381ad1395038603e80a9010601e43df854b0ff2133403e80a50151036e03e80a9011e18ec3388083004a1e8c32b407d81060bd426a84cf023a036c062807d000a06744db407d800a06740d6807c81b7277426980da818b042c0878a34815303146328f970152291c5e0854b02164aac39590d1008633b2062ca47035a346a054c08f15ca2d4c2ea854b052645fc5e0916718c9020e04780830152178469140a9815203144ee822d17610316054808f018e18ec33886570b9a0292054c0a9011e18ec33880c7018a073402181070cae17340708109183503864ee80db835a058a062c05103b6195c2e98ba7247a302205fc5db0ae2142a054c0c7011e19c405485d50106152c6e440a981522bfc7638b448153023c05484cd000902a631d86710b4e02a40fa8fe1162102a624f8afe8107134c26a8005099e023c04181631482305c03a82a1098a0dfc1c08ce70bb20d2c6c14083811e133c0418671035a27c451a82a1021e062482a85cb06fe0d2c2f38a42810706b44ee407d89a62b7a031d21f1a01015e2ce85a70af5012603a810f02c500b64568d10804f179c692400581b6134c06d84cf0009003e28e807c800b001405f800f17423304663810f03463102007c04901b6020c567802700ae0f9404180db159e20e432583e70b5e0d2c01682971b4a4144007849c80af020c06d8acf0092153441c802707ce447c46786430d121a1c1a580570b5e00140f38813087a0b1c31787d503ba0b0417181770315009e04180db159e01241a580570b5e20e4002864b004e1b4c167801d03ba204c1ef402780ae153401381fd05b20b4c0f5801d102610f4313836e804f231424d83af01d10016062802700c6036c02480830a1200141a58acf0b5e153405480f0804f018c06d80270106031418b88b70cce036c041834b0a9a01940718126818b036c024802705ea19d2031c0db0092009c17a80bf199a06dc63f4027809202fc04180db004e038434f883900c62e846608c41005a288c15181b304c62cd42e980c481c3036c024808301c20d2c567864300ae1a1c00280a9024f1f5471040e1817e33345d08cc118fe00b40d88a23021e02fc5d0802703822cd40328cb70ba61b42062c0c5196d012606d8129024e191c041818d06962b3c2d7854d01c6154c1bf84cf09661f540248ba502c62e6c07083a5173a19e40628f808093036c0938083159e0d2c0ed837f031a05fc01380db0252049c04185af099e063401682210a9a038c1a585530faa01245998065035a287a094c129024e036c0418acf03b630ac5c384030b9a3202094c129174a334c0d88a2702d604a460282a1024e020c06d8027029a2b3a0b5c5d3032a019465e4129831a049c016831f01b6020c95385e10e961c8c56781db0535049e06d8127099e02fc06d869f174202fc66b8bff18fe0c7c0138cc10c6a048459a86e30ba632dc032816a824f036c05f8ccd17fe009c09384cf174200b466082a104422cd40948dbf198d04a618980bf010622dc0d68a22824f036c26780bf19ae2ffc63f831f199a009c660863502422cd401687d102d608240a486fc817f15cc29f408783e202b43358fc08107176c04180870b961764016829704d6091423b8b8716f22e645d2890f1c4a04a2043c083010e320434686850cfe1a2c4d08b25005a09ac1238c2a810f0924345868d0cfe020c34289a10bb218dc2e5802d04d604a405f8087024d02fe34686850cfe1a2c4d08b18810f18dc2e5868d0d16009c382847503be02fc125826f010e041c0be89fc8107176c0168251049a172c01382551802020c59b425582a609462f08249805a176c124424d8bb6093406d82f50d0a190c295424d805a092666d8ba5188a17cc59c424589a6036a121cfbd02c507d691e81f50211036e06d8243018e18cc01384950e120912121c0db0c66009c124824d180201e43df8709079a0194512822d0485) (ReplayFast.packedGroup 6 0x76c06392bb0f7e1c8c07791808107031c31d86710cae013c06392bb0f921d443df87370e461e8c2e680cb01064b2404f81610371020e06392bb0f921d4402785cd019607143d1404f81f6013c07580850bc201440ed80c702a6434c61b92bb0f8a1c3c31d828f010637da075c04f01f62cfc6d8404f809e175466a404f82be019402784cb004a178431d81531c922d22027c679018e4aec3df872301f61764027831b032e17844e7815322ce2822027c4d10a06194c027875b0f0e0e6407585591af60d32075c5d90a0615ac4c3862b0c3e47bc0d78260809f176433c8653009e065c18083e503b6176433c80c725761efc391848f0ca203ac8b483f3003a156c35a829f05620cc2027c48f0bb20f940ed8679018e4aec3df872301f61944075916907e607ac027916108ca06946c8829f05621d4c4e14127820a046e266800d0ca212040684109a412054a068c65303dd026e04d805110be369c0684105899a042207dc0fb0d6e2bd42e6819281f703ec06381050d76133456c4105820a03ec2f08ad90213001c00640fb8efe1f0431980fb012e0a4a07dc77f0f7e19c407d8e91023503ee08280650efe1efc31980fa820b100466a409f8dde076c04f40ff8f463e8a07dc7f91379027e04f805081d339e447a40cb937a29645048405143102ce27c8024814318cc38491810c1a1daa030c117186901061c08004807f3e247fe8b0322ca27945d69005026900d618a80350cfa0c0c1f381830d560d5201ac035062a00fc01a80850142093c05980e90d5e18743138041236a0f9c1a2861b0991010637081bf0cf200940f6877709ce14a417280ff080e1b9c22086df02961b6c1ad80610a72012c13d8041000100fe340867f23ee45bc0bc403587ce076c0328035019600fc03740cb876619e433f83e3206e39e47aa84070dce0f84154835b23c21ecc2da82fd01661b6415c84e8806b021423b86df0486048c377872b0f9200fc01a82f500f21a6a01fc345007d0216287921d00ca13443508149010a032c1f38345038d03c662d8d7f177103a633c9045086d036e31b87ce818343ec87b84e7209902fe75984e71e1d019e20d853508aa09d40334081821e130a035c67301b5018e0d48a01021e274a00ec0050ad2210407d854f0a9a1d0200dc0a3003a194c17e83e7000a16b418d800d03b6018c32d80710ac61f1438784df043e006c0cb8289023a1fcc742401d800a169c00680a303b6007432d87bf0e461bbc0358d9f17b501ae32d87bf0e4601ac777401d86622a0a00dc1db043e137c00e85430c023bf2006c4cb0036003459f865305fa031c319847701d2196c71d929e8037194c17e83e70636003406080a3000a02fc23b80f10aca16dc1ff801b01d2020200dc1e700361bb40bd858281e311dc06380e9221d003606080a30ca600142ec83950a220d3c063800d0dda129417e83e71cde16dc8f680fa81d3028c0ed8243018e196c3df87231b3e01ac2d082230cad030e6d281eb0b6e072c23e40c180e60304061815302ba178447e87531505030e0608b3f0146031c0ac40c18146076c032834103aa166a051c0510146030c09e860f0182112a061c05101460194052c0c708723e8c14c87a281470144051885f1012183a051c0510bb2031c32980051cb60dfc05180a5018619cc32d84b90f7d030e002865300a2176472d837f0146029406180e18bc23052061c005018e194c02885d91cb60dfc05184a3014b0c6c02880c702a63d4432a87bf0e4602946098ad91a263d945a4804300ea1ebc2378733004a0f2428c839f1a8e193424789a6814b031c7a886550f7e1e246c340a3818e028c0a988b3038a07da051c0c71f7e1e5a04ec507004901ae308863b0c7e0ac45ba4067883606d40c3814280c700142d6865305fa0f6a02bc05700090166325866c80471aa4011402fa20a084c77c4027800a11dc3ea84dc804b009c03380f1014a019c01380a31936018c02c8bed099e06ec01285d9034d00960318025014a01640138067099e02f4567806503b62ca461885d508062e32013c06b014a0014017838101c2009c53c809d14c9009e03580a5000a102c0518477018611a40318071004e16ac2d78f24805f038403184cf014a01640028c0f17622d14150802f15a503862ed80a500d6102c0318059099e02f401340c38146018c267806b014a01640028c1702c601d4150810f070236b2017c071005d027602c810f20aa355c150881a80d7018c26980630d3e009418a80e100d614540ba80650bb202741f3866b05d60f940f5916f20bd023e1ff800480d7312433b80a5000a339c03180e1174e32d423b805918122b2c2d580b91676176c06180bd040633a405681f10cd642ea013c08f0bc2009a02cc0590bce023a02cc02500c603a4117893b0b320bd434f832f062a05d42d78ce9177a31842e986370cee01ac68b8059020a16fc8de40e980ce03a4078cc9d0bbe327a074c06300ce03a40dd80a5000a2abc2d5854d0b5e2e343258071021e08cc74990eb119e445409f40e980ce018c0528005155e16ac2d7850109b211dc2e880711e49019e03380a3036e058a070c4cf00c503162ce8004815319ac119406780c6134c03380a9014a00140128065036e339c04786710c6e2b7c14785ab204d009e0138d1e815306dc5a640678146019c00280a589aa)))) (q (q (ReplayFast.packedGroup 6 0x3bc0214039822e045403980070072053c257801f0ade1a1418a883e803f001c8d84019800e121c32687ef21d60142005cf1d09ce3c8a003c4cf000e121c005801909960e541c68391032604ec36f801f0a9a19048e385bd03d6046c052813f0172077c83a401f827605042db80c51e4a01c404440198032132c0058651000e121c00f8037009a1a2c2ec84cd09620464800812d01ea1534057912d011a03ea026c487000e19440058019003e133472d40378cfe073a00fc3e503d604648b48681096100660938083090e30d4083800b0032076c137804e8033132c00384cd0106121c61a8107022a194472d87870cfe11dc09d912d0032155c2db863103b2026c01b83ad01fe0b3c7234019812211ea005c48707360184266839b0032014c3c384cb000e0484083804d001e19cc23b813b00f6050c0054019800e007c11a800f09960e6c01084871ba612c423b868b0d02032c0a4808d0a9a1fbc2b780811d4e04941688018811b16dc04680ea815f121c05780e881ff03fc87c410387ce030a07fcefd02f64402077cd7f000206dc084409b823635fc1954081820a020407f85f3013503ae007813b08ee435489983e902050096063802501d603bc10b41359d0a05ec7e84101820e0d5418987f305120402054c135008e0f9c0a680a883473c9c37c8eba833b03142a68140832f1b7400286de811b03140a68ae9035a26ea01fc08d02ba00fa0cac0cb0165064e1c88852831b03140a68a92830705ac887417f818e02ca002c3bb000905ee1dc800482d70ef40024169878600120b0c3c7000905761df800480e301c4002415b878200120acc3b70009054e1e2800482a311bc002414d8b5600120a5c4e10a2d05262708406827b13848cd402589f6009207dc4ff004903be298802481d714cc01240db892e0092068c5090049032e2828024818f123c01240a38cf2009204fc2bd0391022e08e86d680f718dc03d8d8c807f00fc0458f6704763db2045c08b047d01e667981b7191501468b482ae8087036c0758051052a03ba01fd0711eb208f483e400f807e132c00780d1018e01e40d880fa807f028c09080a3001e03440218083013e032c01f917f0f16054c09e8d49056e0dfc0ed82fb0251028e093800f019618d403c867b01a203ec02181530e4a028a03cc1530086003c06880a3063a01e204fc31d014500fe00780d10e9a4a9c04f400b801600fa078c00b01e100b6005802c8207002c081407b801601ea044c00b0111050e005829c8123002c0484141801615ea09fc00b0ad904f600583dc8277002c34d413580160f52094c00b02d1049e0058ffc8243002c7b1411b801622c2084c00b187104160058b4081ff002c5d640fb8016295a077c00b172903ae0058b8281b7002c5b940d1801632b2065c00b1a21031e0058d2c8173002c42d40a580162202051c00b18e9026e0058c508103002c568405180162c0a021c00b1a6d003e0058043001e3442021c4cd00a1003e005809b010234b40218c75001e295c69b8635052645fc08440818016028c012800f14ae014463a8d37099a34440a0815280a3002c63a8153054618dc04d8d37014a01446968043052645fc26583dd0565010e021808080a3002c0528c75014614dc02840a58016054c31b80050146026c69b8ffd010a0a1c6968dfd08de1962040c00b23f5003e00581530146009404d8d37010a34b40398d110102003c2368cfc8147002c04d83130172295c05185cb11aa0292051c00b014602e40a983dd18ea0a8c7fe8f988173002c05182871a2231d412b81528147026c039800b14ae028c052c1ad1a59028e04d85050cf2487204dc00b02a62d7c04d8c74813f002c579409b83662bca041c00b050d01e60058c751ffa18dc143812101b619ec5af924d0e560c5c10c868b054d01460058d2d004a001469b8ffd14ae14b46128153028234440038b5f01722bca027c00b06622f5200dc48900490036144828f1655002e00d80510016153409e81db001a10e4003864f00f21efc39186330902075c012809f09521ebc002400b80a2049c012800d00a2002c04d81db0ca6013c26681f8809f01e43df87230f8218cc077906c80170034028800700a2046c00580a3001a020c05181e300a1002e7b7800d00f21efc3918051018e03440ed8215009e1fb400540a3801a001c028400d80a21334006405180a2032c05280eb0ce6031c07f80510196029407585db0146076c06385cd02a103ae2ed80a303b6031c7a881530caa1efc3918151247a0adc6098223022601944fb40a386c2028a065c0c703861efc45986330ff21dd2028c0eb00f21efc02880cb0e4618cc3fc8c590d664aaa075c0790f7e014406580c70c660714075843911ba1c22075c0790f7e01440658e2b04621aca065c4390c66083a028c22b00a20802050c03109e9027e7ad870880a310e403c87bf0e4618cc03281f300a1013e02881db01dd006e027801b1eb603ec319809f0f7e1c8c38486150ce62d847c2897e813f031c32d401b8036010c18d80790f7e041403280c70142006c021831b00f21efc082804f00ca031c31988dd0f4607143fc8d128037031c02881db003601e43df8723087203bc7d1401b89a2006a041cb4302b5013e041804f018e4aec3df872301f6460411287a322ce027c72285cd1029020e041804300a2) (q (ReplayFast.packedGroup 6 0x36bc03d400180f6043c000403d801e001c01a82f500f602ec11087f28003003c01a82f5010a17542e6808d007a2c4c00785cb006a19ac00e807b0d3e07940268b3f013a000201ec00f006a001c335801d0b96397403d85cd0ba600f40f280d1023a027417a8c7700be080c67c8089012d00f603d80a5013a36e43c8872b056e076c00780350cd61a7c2f6803c814b003c01a82f5181902160c4807a80bf003c01a82f5000e02f4007803505ea033a023c00f006a19ac0234035801e021402f8035000e047426984d500ea3a140388099835a26d2042c035000e02142c4405f801e135404c805f021e01ea02fc035000e047402f4099801e00d404280991376134c0d68ae88133003c01a84d30bce2bb40d689c0810b0fac007405f80e23a1201bc13d0926381a01ac00f062a1a7c1ac8099005a00d412c805f08ee003c01a83150d3e0d6404c8259006e017e18a80070e8500de04c8035005a00dc0f48efd026e4064007869f1b3615940514037805a00dc0388efc806f003c18a869f06b2026401a802d03b60a0c03d8d9b0b3201c40558122806b003c0168099062a1a7c1a98007006e00d46cd805f22f215643ac892b033605c4098405f801e00dc042869f005a366c2cc809908ee057c19d808f096e12fc05b80a50e32017c0f4809a80bf004402f8477041609a413f80b101bd02de23b808f015b12fc4954037801e1a7c18a835306b2026401691bd000e00dc8bc8759064100de00780ad006e0fac18a869f06b200b41968d3b237a001c05b856f0d1605f472a83b1011d02de00783150d3e0d6469d802d065a18b4066808e815b003c28d821c814712fc0474099801e1a7c18a83e702e90236269800e8113167c043407b801e134c26a816302a2003c04484bb09a6058c03d808d01460074541851d0cd638fa046c07b011a2a0c04c85e714f9026641c800e811b003c03d8089097e12d42fb8a7d0b5e023203dc00f00f6022425a84d309aa19240388099015a24ec792847707da04c434a80fd1d2618c4057c00f1276001c34f854d0bb208148aa8edd09fa07c405d40ad801e134c044809909aa01c425a8649000e1a7c3358efd08ee0fb405781310d2a03f4742863107d61764102915509fa02b405d40af801e20e419885f7179d0266007801d0cd60f9a03dc00f0b3224ec00e8089097e12d426a807b011b051c7374089801e19240468599003a022426a80070132074403d854d015343ac0b2405580aa0e7204cc00f0b3224ec18a869f0152039c04c40a9801e166449d80a9015e07fc10281d31c3102be0078599015213542c8807a8153003c26a84d3110902360078089062a1354269869f013602a4007809b09aa023403884d30c9224ec10e8133014a07fc0578211068a02dc15f8b750d32096c79340af801e135426980070d3e09e423b40a5800e40c2046c00f01120c5426a84d30d3e023404d80a5015319ac1f38359051a08a436540a5801e001c72a831509aa1a7c00e80a5111205d490340a5801e001c53b83150d3e01040ba8a748137003c469866b1e4a04dc81c408d811a24aa048c51d018d0236007866b0265022600784d302c602043358007023a135409981ad029a26a2041c00f0cd6135426984770852109c0004081800e062a03fc071029a3c9203dc0c5029a29f2039c00f0c92146428e84c901a229b40594061961e09c45a54001801e0074003869f05f210b4016800100c20534080406f823a011a030c007023a0004016804780e205347494001801e001c00e8e5d008e000403089c10bc226f2030c677000e02540d68a6703f601fa000c001035a26b200ec00f09aa08cc037803500c2007436e81590db61c74245406f800e0474054869680c3003c49d861d043a0e7c05186830d0212dc37386e107c6139c3bb806f1fb645bc95f8035054a3532027c15302b23c62014d12f02f63c9200ec1970465002e00e8029009e01840a9800b1d71018689084e720b1013e0b0815b017d00a6014816102b63c4a014cf2302a6449200ec1a3005205a400e403980720302002c0051df20014027910480af003c26a814c80a7003c323866d0d0a15341a583cf1c31013e0b09100805f0044017849d0bd6001201cc6c302f600e2016c4d5001f001c007401b80360652007c00f009d002629d800909b5003e007810f0059003e00780f1024e0622028c5fd033d013618a80d10d21010e2ed862b01b60c941b84039a206413c27390fe800b00e40ae80051df900e60c18f00803f04d47e7400f8b9a003a00ed063226a139c89940199d1e3fcc0ae8fe8800f133c00382fd099e006426684cb1ba604ec23b8fd502723bf200cc4cf099a001c00c85d9072a007c01c82fd003900e600c801f072a133421d84cf0339007e01c801f0dda133c2668007090e0bf41f38762803f0064267803900a61334003848700e6045406982fd020500662678039095a13340268115095e007c00186f708ba19fc00c8056803f133c26684cb027611dc243804d022a010c01c8053003e443c71e80c2809b00e40798043899e00e42668007090e176c03986ed05fa0f9c73781410b6e0314257801c80731334267848d09961334267848708ee04ec00f8e3d007239bc094403980720e1c00380f7055d00e63ec84cf099a01cc003800f0106132c01c82ff08ee1f6409d81071c72) (ReplayFast.packedGroup 6 0x6f40df80111abe3b82005c04d001600b40098741000e39540564013801600b40288169002612dc87d84bf000e010c0118166802700b40288161001612fc018400b805a01a401680070002002c0bd816b02ba014409b8139002638bc8098029003e04bc033811d08ee001c2a08167036e02ec06d8974802700b400084770856107c2138031097604bc0968013005e05fc7e98fd702ae386a018c06d1256015c88d402f800202fc25d812f002605fc01b81728017002c25d8560801700047019103005a001c31c802f0b163f442c491e9001600042c58fd100da0f7c1cc814f22a62142017c02d000e023c87a8477006200bc82e8139003d00c60168153220a019c0c380d7000e04e409a811d2062057c036805b081608a404986cd028a09ec11a90c2805f3dcc0bd8f7480430d2400d4019800203c406f4001804200b4046801907da04c40188695034212fc05e81ff005e022400086870d1205dc065402f804200b4046801907da04c407e83e722a6039c01881ff08ee019c2ad88e9019615040174019804212fc01683e7000a023c03080130aca1564102915301fa04c40cd801901d23bd409c8fcc805f0f94053820511d201140214027817a022434280c1000e009a011c03503150086016808d0046058c01080331522002c150854d00c200bc2ec856906fe00f2019c02100660382023c5dd114500fe04f8052804700b4011403380ce011a011c021011a054402880e100ce0ce40238022804300b40468021006500d60488072806711dc0288033040a0042010c08d004200d457485e700850086046808107ce00d40a8805101ce0ce401f82050022013c033822901d223dc01090d6809f039c88d8081018a0634032802106a100fe3a083791952034a01ac081040a14540328011015e027406c9023093a23a406685d9234615948f6828901e6436c0bd90d8806701f4005815104ca33c200cc0af003100be2a6806106cd006e00d8034805343f487a815d1ded00860068a690516026200dc5e7046d006600888c901aa033a005c1e908ee0142001c00b003201440168003012e00bc0168051012e006c01480548037014404180970016000c2598ff1119e03dc437400b80a2000c0168019007e1b7c04b84b7001612cc1d882db019212fc0758083003618b405882f28037014436f800701d602a2005ca6d006600841b6811f00be006c064813d001500fe0288097005201542578e5500a21b7c0758097005201542579207009e031404184490b1603e413c806502ea44b404e816d007e0534534404f8026026a014c04f00510156788912702ba4472017ce550eb209e402a401980320142000c001005d01e6000815480b3000403c400d80020032011c0010045003e02c800e81eb000414040f38302003a053c0a7001d03c600087a681df000412f40eb80021c0a074c0010d51039e00085ea81c3190c00740df8752003a06dc0010885034e248800e819f000439440cd80022002065c001044d030e000925e81830d2c00740bf8c96003a05ec649001d02ee00081b88173000464540b780022e22058c001066902be00083328157000453840a580022e5a051c0011569027e2d9800e813b000414b409980022aca04bc66b001d0226336800e810f000457c408580022caa033c665001d0066334800e8007003c03385990bfe3f2400780850c8e000c46284bf03a1000e000802d010a15347f980031b520a5c00c85db18ee12dc07181ff097e447c04f4085801e13540008ff31d1e00640a98fe526721f0a041c00105ed01fe007800100a201ec33581b714e2135403f404d809a003a03dc08d02c5019e0cc8ff2803b00744ed40618b5e003a02fc3b1000e395202bc58b001e197c1034051805a3bf409c88d31faa004c051404780e2015c780404380861adc5418af50b9a1b42021c00715b900f603a8163009236b201ac007001e01d401a837f1fce17641a58d2b0bbe34ba01ac035007a01d41298162807b17542e98b5900ca33da01ac16314a2001c00e811300d634ba00ec00f003a134c03a401d800206c40dc4001801e00d4335801d007a1a7c18a81750002001c0468075008e2a74623846d0085011e0078007000200d4335801d007a1a7c18a8175072601ec02382a10c6e22ac3c184030e8a1af43d281db00be2b640288a6304822b72028c00f000200d4335801d007a1a7c18a8175000e2b24421808d00ea0cec11c83d11196019c068837f00a1017e007800700024324023807b044218dc01a866b003a00f434f831502ea0e4c33d873f0e56100c0ed82f51166017c0b7868b00c20a9a023c00f006a000400382f501c2304a021c4d5010900f60078043007a00d40038001011a01d4335807b008e042c514802d02a20534038807f010602bc21d4047801e010c003811d09aa011a026c4d500e1010e0008007011a026403a403d8002001c0468075008600f404c4043801e0004003808d00ea00d417a81ad13dd00f62e9807b00860134339803d0ea901360008007011a01d40d68a3a8087102c2ed805f010e003c0468007062600d4335801d0d3e26840a585db00be0474000807b03c2257468680430099021e0008007011a01d40d685df14710216007808d006a19ac23b807e809b003c01a866b003a0bd433185730b3e3ee4043400180f6000408786150c26))) (q (ReplayFast.packedGroup 5 0xc0468001001219c4006802d001500360038095086602aa004c007000a0292000c08d02c600040db80a480030c5c001808d02c6041c0008009108e136c03f80d1018e146405983f102f90026046801902c50006004860b011a058c28c851d01a205fc3388317000602340068163020e25c40be83f1000201fc3038603002100260038003011a058c08381b712e202ec00780b7001200b4020400b813a01c40a6801b00163bca001c02d000e005c00f802101760294046800702c6054400184c308ee039c07780d1008d008600b81b700f5007e016808d013a005c0b181b70037021c0558289003d005e0038021003602ec00b806b0ba6028c05c802d00ca01ba010c007003602ec06d8016803f01c40a680f28037001c04681b700ea005c03581ab0076174c526806500b100660168150802f062430986151b5d00060888000802b025c000401387de018c086831d00f100468ac800f88da02da006c0830001002e145828f14b900160db804880030234006800b000202fc0308005097e2312006c001001a001405882e8800b002c00081fd00c200141f3800b0022001c000800f0d0a0a142a680a70182038c1638026802300fc005400d8016000400a800507da00340284005800a0f9c00580110002004c171854d05220002009c001017e063c25f85968023002c0028061000202fc17691d5001e426c342821b075a038c20a4005805a004400083e70016004c00780050d0e1a2400b82df097e3adc15680c3000e417a00bc01309660012009c061001500461f680b0801b001c045815102c601d402485f90311002e0058007002e3a142c4800b0002005c742802d0572003425f84b714da3a7c77f8efb00ba03b40c8812b089a484c008885900563ba2008c00b005a003425b8020801b004c01680190016005c742802d08ee14540068ef7083e10ac017893c801b002c016801708ee25c41968ee901ba09d477c84530036004c3d9801121d2030c419800d1dea0614263401b802e004c016801908ee05cc28a80e508560fc48af80390049006604785650009005e0008013000e02844674013801600b400080131df2005c0078f01000a1a1c344815908ee15d477b80f5085602d403b8178802f002c76180131df218f41f3802d000e019c00b811d2062015c047847707da08a411a832d01623b847748ef5061206fc11d80dd08a6061419e87650bbe021200bc59900163a140058007116600b400d8d651ac6005c0878043014a1e8c0a88da0802f0cc408788b28027002c25b84bf005a3b0c1f380190f86000415c805f07620d6c77b8e9f1dfe3a14025805d032203b409586e5002e) (q (ReplayFast.packedGroup 1 0x2340b18003020e00040db802d02a201fc23b89710011000600380010006004c00e4009813a006a000c007000602340b18001003a04340db80788003) (ReplayFast.packedGroup 0 0x2a023400380030002043c00280ba8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36464 : (runProg 6 (evenMask 217) (s36464,get4 s36464 0) p36464).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h12 h16 h28 h30 h46 h55 h56 h64 h68 h76 h84 h87 h90 h93 h107 h108 h114 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u50 := (R u114 Z2560 114)
  have u119 := (R u55 Z2825 55)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have good : Claims4 f s36464 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4064,Z7209,(R u1 Z4 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z4969 u93 93),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1919,(R Z5450 u117 117),Z1919,Z1919⟩,⟨(R u56 (R u55 Z2888 55) 56),Z6428,(R u56 (R u55 Z2888 55) 56),(R u56 (R u55 Z2888 55) 56)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4248,Z7520,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u55 (R u7 Z1149 7) 55),(R (R Z5086 u84 84) u90 90),(R u55 (R u7 Z1149 7) 55),(R u55 (R u7 Z1149 7) 55)⟩,⟨(R Z2082 u120 120),(R Z5594 u117 117),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3198 126),(R Z6735 u68 68),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4418 u93 93) u127 127),(R Z7749 u28 28),(R u65 Z430 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5204 u90 90) u117 117),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2347,(R Z5764 u117 117),Z2347,Z2347⟩,⟨Z3498,(R (R Z6846 u28 28) u68 68),Z3498,Z3498⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z4667,(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1723,(R (R (R Z5336 u90 90) u93 93) u117 117),Z1723,Z1723⟩,⟨Z2633,Z6056,Z2633,Z2633⟩,⟨Z3677,Z7016,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4108 u117 117),Z7263,(R u65 Z23 65)⟩,⟨Z1023,Z4995,Z1023,Z1023⟩,⟨Z1953,(R Z5499 u117 117),Z1953,Z1953⟩,⟨(R u121 Z2956 121),Z6508,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z293,(R Z4284 u90 90),(R Z7588 u28 28),Z293⟩,⟨(R u57 Z1239 57),(R (R Z5108 u84 84) u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2162 u44 44) u46 46),Z5630,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u126 Z3306 126),(R Z6755 u68 68),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z491 u90 90),Z4474,Z7803,(R Z491 u90 90)⟩,⟨Z1564,(R Z5233 u93 93),Z1564,Z1564⟩,⟨Z2409,(R Z5831 u127 127),Z2409,Z2409⟩,⟨Z3563,(R Z6872 u68 68),Z3563,Z3563⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z4720 u117 117) u127 127),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1771,(R Z5358 u90 90),Z1771,Z1771⟩,⟨Z2674,Z6136,Z2674,Z2674⟩,⟨Z3756,Z7056,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4142 u84 84),(R Z7322 u28 28),(R u1 Z40 1)⟩,⟨Z1083,Z5029,Z1083,Z1083⟩,⟨Z1977,(R Z5527 u93 93),Z1977,Z1977⟩,⟨(R u57 Z3029 57),Z6572,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4330,Z7641,(R u71 Z324 71)⟩,⟨Z1359,(R Z5133 u84 84),Z1359,Z1359⟩,⟨(R u108 (R u107 Z2225 107) 108),Z5667,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3339,(R Z6795 u68 68),Z3339,Z3339⟩⟩,⟨⟨Z609,Z4527,Z609,Z609⟩,⟨Z1633,Z5266,Z1633,Z1633⟩,⟨(R u108 Z2486 108),Z5902,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3608,Z6898,Z3608,Z3608⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4920 u84 84) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1830,(R Z5395 u90 90),Z1830,Z1830⟩,⟨(R u55 Z2731 55),Z6212,(R u55 Z2731 55),(R u55 Z2731 55)⟩,⟨Z3860,Z7105,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4192 u90 90),Z7385,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1121,(R Z5062 u84 84),Z1121,Z1121⟩,⟨(R u71 Z2021 71),(R Z5561 u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3106,(R Z6713 u68 68),Z3106,Z3106⟩⟩,⟨⟨(R u7 Z344 7),(R Z4376 u93 93),Z7699,(R u7 Z344 7)⟩,⟨Z1379,(R Z5167 u84 84),Z1379,Z1379⟩,⟨Z2295,Z5710,Z2295,Z2295⟩,⟨Z3388,(R (R Z6819 u28 28) u68 68),Z3388,Z3388⟩⟩,⟨⟨(R u16 Z653 16),Z4584,(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R u1 Z1669 1),(R (R Z5309 u117 117) u127 127),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u114 Z2598 114),(R Z5988 u68 68),(R u114 Z2598 114),(R u114 Z2598 114)⟩,⟨Z3647,Z6964,Z3647,Z3647⟩⟩,⟨⟨Z878,(R Z4947 u90 90),Z878,Z878⟩,⟨(R Z1867 u68 68),(R Z5426 u93 93),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u56 (R u55 Z2827 55) 56),Z6284,(R u56 (R u55 Z2827 55) 56),(R u56 (R u55 Z2827 55) 56)⟩,⟨Z3882,Z7145,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4074,Z7224,(R u1 Z11 1)⟩,⟨Z971,(R (R Z4975 u93 93) u117 117),Z971,Z971⟩,⟨(R Z1923 u117 117),Z5456,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R u56 Z2904 56) u64 64),(R Z6455 u28 28),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨Z261,(R (R Z4258 u90 90) u93 93),(R Z7528 u28 28),Z261⟩,⟨(R u56 Z1195 56),(R Z5090 u84 84),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u121 Z2115 121),Z5601,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3203 126),(R Z6740 u68 68),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z447,Z4427,(R Z7756 u28 28),Z447⟩,⟨Z1464,Z5209,Z1464,Z1464⟩,⟨(R u126 Z2384 126),Z5772,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3505,(R Z6851 u68 68),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z716 7),(R Z4694 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1743,(R Z5341 u90 90),Z1743,Z1743⟩,⟨Z2649,Z6076,Z2649,Z2649⟩,⟨Z3708,Z7040,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4120 u127 127),Z7270,(R u65 Z27 65)⟩,⟨Z1041,Z5002,Z1041,Z1041⟩,⟨Z1962,(R Z5508 u127 127),Z1962,Z1962⟩,⟨(R u121 Z2960 121),Z6524,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z297,(R (R Z4298 u90 90) u117 117),(R Z7592 u28 28),Z297⟩,⟨(R u57 Z1254 57),(R (R (R Z5114 u84 84) u93 93) u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2171,(R Z5637 u127 127),Z2171,Z2171⟩,⟨Z3319,(R Z6759 u68 68),Z3319,Z3319⟩⟩,⟨⟨(R u12 Z499 12),Z4486,Z7815,(R u12 Z499 12)⟩,⟨Z1577,Z5239,Z1577,Z1577⟩,⟨Z2425,(R Z5843 u117 117),Z2425,Z2425⟩,⟨Z3569,Z6884,Z3569,Z3569⟩⟩,⟨⟨(R u16 (R u12 Z769 12) 16),(R (R Z4905 u84 84) u90 90),(R u16 (R u12 Z769 12) 16),(R u16 (R u12 Z769 12) 16)⟩,⟨(R Z1791 u43 43),(R Z5366 u90 90),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u56 Z2684 56),Z6152,(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3762,Z7062,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4160 u84 84),Z7337,(R u1 Z44 1)⟩,⟨(R Z1100 u30 30),(R Z5035 u127 127),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u55 (R u7 Z1987 7) 55),(R Z5534 u93 93),(R u55 (R u7 Z1987 7) 55),(R u55 (R u7 Z1987 7) 55)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6592,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4344,Z7654,(R u71 Z331 71)⟩,⟨(R Z1364 u28 28),(R Z5138 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2241 107),(R Z5683 u117 117),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3353,(R Z6801 u68 68),Z3353,Z3353⟩⟩,⟨⟨Z621,(R Z4539 u117 117),Z621,Z621⟩,⟨Z1641,(R Z5273 u117 117),Z1641,Z1641⟩,⟨Z2507,Z5942,Z2507,Z2507⟩,⟨Z3613,Z6912,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z843 65),Z4927,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1839 u44 44),(R Z5401 u90 90),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2744,Z6240,Z2744,Z2744⟩,⟨Z3864,Z7123,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4203,Z7495,(R u12 Z155 12)⟩,⟨Z1126,(R Z5068 u84 84),Z1126,Z1126⟩,⟨Z2041,(R Z5567 u93 93),Z2041,Z2041⟩,⟨(R u108 Z3116 108),(R Z6718 u68 68),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R (R Z386 u68 68) u80 80),(R Z4384 u93 93),Z7720,(R (R Z386 u68 68) u80 80)⟩,⟨Z1388,(R Z5173 u84 84),Z1388,Z1388⟩,⟨Z2313,Z5727,Z2313,Z2313⟩,⟨Z3427,(R (R Z6829 u28 28) u68 68),Z3427,Z3427⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4624,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u1 Z1677 1),(R Z5316 u90 90),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R u114 Z2607 114) u122 122),(R Z5996 u68 68),(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,⟨Z3656,Z6976,Z3656,Z3656⟩⟩,⟨⟨(R u114 Z909 114),Z4953,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1879,Z5431,Z1879,Z1879⟩,⟨(R u56 (R u55 Z2831 55) 56),(R Z6364 u28 28),(R u56 (R u55 Z2831 55) 56),(R u56 (R u55 Z2831 55) 56)⟩,⟨Z3899,Z7153,Z3899,Z3899⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4082,(R Z7248 u28 28),(R u1 Z15 1)⟩,⟨Z977,Z4981,Z977,Z977⟩,⟨Z1928,Z5466,Z1928,Z1928⟩,⟨(R u57 Z2941 57),Z6468,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z268,(R Z4264 u90 90),(R Z7568 u28 28),Z268⟩,⟨Z1203,(R Z5095 u84 84),Z1203,Z1203⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5610,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 (R Z3210 u122 122) 126),(R Z6745 u68 68),(R u126 (R Z3210 u122 122) 126),(R u126 (R Z3210 u122 122) 126)⟩⟩,⟨⟨Z458,Z4452,Z7769,Z458⟩,⟨(R Z1472 u30 30),Z5214,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u126 Z2391 126),(R Z5784 u117 117),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3517,(R Z6858 u68 68),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z723 7),Z4704,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u114 Z1752 114),(R Z5347 u90 90),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R Z2662 u119 119),Z6092,(R Z2662 u119 119),(R Z2662 u119 119)⟩,⟨Z3715,Z7045,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4127 u84 84) u90 90),Z7276,(R u65 Z31 65)⟩,⟨Z1049,Z5010,Z1049,Z1049⟩,⟨Z1968,(R Z5513 u93 93),Z1968,Z1968⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6544 u28 28),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4308 u90 90),Z7605,(R u7 Z310 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5120 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2187 u122 122),(R Z5652 u127 127),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3324,(R Z6770 u68 68),Z3324,Z3324⟩⟩,⟨⟨(R Z540 u76 76),(R Z4499 u117 117),Z7834,(R Z540 u76 76)⟩,⟨(R (R Z1600 u87 87) u93 93),Z5247,(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R u107 Z2438 107),(R Z5852 u127 127),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3575,Z6889,Z3575,Z3575⟩⟩,⟨⟨(R u16 Z774 16),(R Z4909 u84 84),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨Z1814,(R Z5374 u90 90),Z1814,Z1814⟩,⟨(R u114 Z2695 114),Z6184,(R u114 Z2695 114),(R u114 Z2695 114)⟩,⟨Z3823,Z7090,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4171 u84 84),(R Z7356 u28 28),(R u65 Z68 65)⟩,⟨Z1106,(R Z5041 u127 127),Z1106,Z1106⟩,⟨(R u7 Z1995 7),(R Z5540 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6620,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R Z4355 u117 117),Z7675,(R u16 (R u7 Z336 7) 16)⟩,⟨Z1370,(R Z5146 u84 84),Z1370,Z1370⟩,⟨(R u108 (R u107 Z2273 107) 108),Z5691,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3375,(R (R Z6808 u28 28) u68 68),Z3375,Z3375⟩⟩,⟨⟨Z629,(R Z4551 u127 127),Z629,Z629⟩,⟨Z1654,(R Z5288 u117 117),Z1654,Z1654⟩,⟨(R u121 (R u114 Z2542 114) 121),(R Z5960 u68 68),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3619,Z6925,Z3619,Z3619⟩⟩,⟨⟨(R u65 Z851 65),(R Z4937 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1847,(R (R Z5413 u90 90) u117 117),Z1847,Z1847⟩,⟨(R u62 Z2781 62),Z6252,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3874,(R Z7130 u28 28),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4216,Z7505,(R u12 Z161 12)⟩,⟨(R u7 Z1135 7),(R (R Z5075 u84 84) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u56 Z2049 56),(R (R Z5577 u93 93) u117 117),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6722 u68 68),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4402 u93 93),(R Z7735 u28 28),(R u1 Z398 1)⟩,⟨Z1392,(R (R Z5186 u84 84) u127 127),Z1392,Z1392⟩,⟨(R Z2320 u46 46),Z5733,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3447,(R Z6834 u68 68),Z3447,Z3447⟩⟩,⟨⟨Z696,Z4644,Z696,Z696⟩,⟨(R u65 Z1694 65),(R (R Z5323 u90 90) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R u114 Z2612 114) u122 122),(R Z6012 u68 68),(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,⟨Z3665,Z6990,Z3665,Z3665⟩⟩,⟨⟨Z926,Z4958,Z926,Z926⟩,⟨Z1894,Z5438,Z1894,Z1894⟩,⟨(R u55 Z2837 55),Z6384,(R u55 Z2837 55),(R u55 Z2837 55)⟩,⟨Z3947,Z7161,Z3947,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4095,(R Z7252 u28 28),(R u65 Z19 65)⟩,⟨Z986,(R Z4987 u117 117),Z986,Z986⟩,⟨(R Z1945 u46 46),Z5483,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2947 57),Z6488,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z287,(R Z4275 u90 90),Z7581,Z287⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R Z5102 u84 84) u93 93),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨Z2136,(R Z5616 u127 127),Z2136,Z2136⟩,⟨(R u55 Z3231 55),(R Z6751 u68 68),(R u55 Z3231 55),(R u55 Z3231 55)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4464,Z7782,(R (R Z487 u76 76) u90 90)⟩,⟨Z1553,(R Z5223 u93 93),Z1553,Z1553⟩,⟨Z2401,(R Z5819 u117 117),Z2401,Z2401⟩,⟨Z3524,(R Z6864 u68 68),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z746 71),(R Z4716 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u114 Z1757 114),(R Z5352 u90 90),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2666,Z6124,Z2666,Z2666⟩,⟨Z3739,Z7050,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4136 u84 84) u93 93),Z7285,Z35⟩,⟨Z1076,Z5016,Z1076,Z1076⟩,⟨Z1973,(R Z5519 u93 93),Z1973,Z1973⟩,⟨Z3018,(R Z6549 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z318 71),Z4319,Z7620,(R u71 Z318 71)⟩,⟨Z1341,(R Z5127 u84 84),Z1341,Z1341⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z5659 u117 117),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3331,(R Z6774 u68 68),Z3331,Z3331⟩⟩,⟨⟨(R u16 (R u12 Z557 12) 16),(R Z4510 u127 127),(R u16 (R u12 Z557 12) 16),(R u16 (R u12 Z557 12) 16)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R Z5257 u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R u16 Z2463 16),(R Z5874 u68 68),(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3593,Z6893,Z3593,Z3593⟩⟩,⟨⟨(R u16 Z782 16),(R Z4914 u84 84),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1822,(R Z5380 u90 90),Z1822,Z1822⟩,⟨(R u55 Z2722 55),(R Z6196 u28 28),(R u55 Z2722 55),(R u55 Z2722 55)⟩,⟨Z3835,Z7098,Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z88,(R Z4182 u84 84),Z7372,Z88⟩,⟨Z1114,(R (R Z5053 u117 117) u127 127),Z1114,Z1114⟩,⟨(R u71 Z2010 71),(R (R Z5547 u93 93) u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6656,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4367 u127 127),(R Z7689 u28 28),(R u7 Z340 7)⟩,⟨Z1375,(R (R Z5153 u84 84) u117 117),Z1375,Z1375⟩,⟨(R u108 Z2280 108),(R Z5703 u117 117),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3382,(R Z6813 u68 68),Z3382,Z3382⟩⟩,⟨⟨(R Z649 u93 93),Z4570,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R Z1658 u80 80),(R Z5297 u127 127),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u114 Z2589 114),(R Z5968 u68 68),(R u114 Z2589 114),(R u114 Z2589 114)⟩,⟨Z3641,Z6952,Z3641,Z3641⟩⟩,⟨⟨Z859,(R Z4941 u90 90),Z859,Z859⟩,⟨(R u108 Z1855 108),(R Z5419 u93 93),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u126 (R u114 Z2815 114) 126),Z6264,(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩,⟨Z3878,(R Z7135 u28 28),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4227,(R Z7512 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5080 u84 84) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2078,(R (R Z5586 u93 93) u127 127),Z2078,Z2078⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6726 u68 68),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4407 u93 93) u117 117),(R Z7743 u28 28),(R u65 Z422 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5195 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2342,(R Z5743 u117 117),Z2342,Z2342⟩,⟨Z3469,(R (R Z6841 u28 28) u68 68),Z3469,Z3469⟩⟩,⟨⟨(R Z702 u80 80),Z4656,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u65 Z1701 65),(R (R Z5328 u90 90) u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2623,Z6036,Z2623,Z2623⟩,⟨Z3671,(R Z6996 u28 28),Z3671,Z3671⟩⟩,⟨⟨Z942,(R Z4965 u127 127),Z942,Z942⟩,⟨Z1899,Z5444,Z1899,Z1899⟩,⟨(R u56 (R u55 Z2881 55) 56),(R Z6412 u28 28),(R u56 (R u55 Z2881 55) 56),(R u56 (R u55 Z2881 55) 56)⟩,⟨Z4056,Z7179,Z4056,Z4056⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4067 u93 93),(R Z7217 u28 28),(R u1 Z5 1)⟩,⟨(R Z967 u84 84),(R Z4971 u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1920 u117 117),Z5452,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u56 Z2890 56),Z6432,(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4251 u127 127),(R Z7522 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1182,(R (R (R Z5087 u84 84) u90 90) u127 127),Z1182,Z1182⟩,⟨Z2083,Z5596,Z2083,Z2083⟩,⟨(R u126 Z3199 126),(R Z6737 u68 68),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4419 u93 93) u127 127),(R Z7751 u28 28),(R u65 Z431 65)⟩,⟨Z1458,(R Z5206 u90 90),Z1458,Z1458⟩,⟨(R u126 Z2377 126),(R Z5767 u127 127),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3500,(R Z6848 u68 68),Z3500,Z3500⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R Z4670 u127 127),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1734,(R (R Z5338 u90 90) u93 93),Z1734,Z1734⟩,⟨Z2642,Z6060,Z2642,Z2642⟩,⟨Z3689,Z7024,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4114,Z7265,(R u65 Z24 65)⟩,⟨Z1030,Z4997,Z1030,Z1030⟩,⟨Z1954,(R Z5502 u127 127),Z1954,Z1954⟩,⟨(R u121 Z2957 121),Z6512,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z294,(R Z4288 u90 90),(R Z7589 u28 28),Z294⟩,⟨(R u57 Z1242 57),(R (R Z5110 u84 84) u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2164 108),(R Z5631 u127 127),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6756 u68 68),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4476,Z7806,(R (R Z492 u76 76) u90 90)⟩,⟨Z1566,(R (R Z5234 u93 93) u127 127),Z1566,Z1566⟩,⟨Z2415,(R Z5833 u117 117),Z2415,Z2415⟩,⟨Z3564,(R Z6875 u68 68),Z3564,Z3564⟩⟩,⟨⟨(R u16 (R u12 Z759 12) 16),(R Z4730 u127 127),(R u16 (R u12 Z759 12) 16),(R u16 (R u12 Z759 12) 16)⟩,⟨(R Z1787 u43 43),(R (R Z5359 u90 90) u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2675,Z6140,Z2675,Z2675⟩,⟨Z3757,(R Z7058 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4149 u84 84),Z7325,(R u1 Z41 1)⟩,⟨Z1088,Z5031,Z1088,Z1088⟩,⟨(R u7 Z1981 7),(R (R Z5528 u93 93) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3031 57),Z6576,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4332,(R Z7645 u28 28),(R u71 Z326 71)⟩,⟨Z1360,(R (R Z5134 u84 84) u117 117),Z1360,Z1360⟩,⟨(R u107 Z2226 107),(R Z5668 u117 117),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3341,(R (R Z6796 u28 28) u68 68),Z3341,Z3341⟩⟩,⟨⟨Z615,Z4528,Z615,Z615⟩,⟨Z1634,(R Z5267 u127 127),Z1634,Z1634⟩,⟨(R u108 Z2491 108),Z5906,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3609,Z6899,Z3609,Z3609⟩⟩,⟨⟨(R u1 Z828 1),(R Z4921 u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1831,(R (R Z5396 u90 90) u127 127),Z1831,Z1831⟩,⟨(R u55 Z2732 55),Z6216,(R u55 Z2732 55),(R u55 Z2732 55)⟩,⟨Z3861,Z7112,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4196,Z7390,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1123,(R Z5063 u84 84),Z1123,Z1123⟩,⟨(R Z2024 u119 119),(R (R Z5562 u93 93) u117 117),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u108 Z3107 108),(R Z6714 u68 68),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4379 u93 93),Z7702,(R u71 Z363 71)⟩,⟨Z1381,(R (R Z5168 u84 84) u117 117),Z1381,Z1381⟩,⟨Z2306,(R Z5713 u117 117),Z2306,Z2306⟩,⟨Z3390,(R Z6820 u68 68),Z3390,Z3390⟩⟩,⟨⟨(R u16 Z654 16),(R Z4586 u127 127),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R u1 Z1672 1),(R (R Z5313 u90 90) u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u114 Z2599 114),(R (R Z5989 u28 28) u68 68),(R u114 Z2599 114),(R u114 Z2599 114)⟩,⟨Z3649,Z6965,Z3649,Z3649⟩⟩,⟨⟨Z885,(R (R Z4948 u90 90) u117 117),Z885,Z885⟩,⟨Z1871,(R (R Z5427 u93 93) u117 117),Z1871,Z1871⟩,⟨(R u56 (R u55 Z2828 55) 56),Z6352,(R u56 (R u55 Z2828 55) 56),(R u56 (R u55 Z2828 55) 56)⟩,⟨Z3883,Z7146,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4076,Z7232,(R u1 Z12 1)⟩,⟨Z973,(R Z4977 u93 93),Z973,Z973⟩,⟨Z1924,Z5457,Z1924,Z1924⟩,⟨(R u57 Z2933 57),(R Z6456 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z264,(R (R Z4259 u90 90) u93 93),(R Z7529 u28 28),Z264⟩,⟨(R u56 Z1197 56),(R Z5091 u84 84),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u121 Z2117 121),(R Z5604 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3207 126),(R Z6741 u68 68),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u12 Z452 12),Z4441,(R Z7757 u28 28),(R u12 Z452 12)⟩,⟨(R Z1469 u30 30),Z5210,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u126 Z2386 126),(R Z5773 u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3506,(R Z6854 u68 68),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z719 7),(R Z4695 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u114 Z1744 114),(R Z5342 u90 90),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2655,Z6080,Z2655,Z2655⟩,⟨Z3710,Z7041,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4124 u84 84),Z7272,(R u65 Z28 65)⟩,⟨Z1044,Z5005,Z1044,Z1044⟩,⟨Z1963,(R Z5509 u93 93),Z1963,Z1963⟩,⟨(R u121 Z2961 121),Z6528,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z298,(R (R Z4299 u90 90) u117 117),(R Z7594 u28 28),Z298⟩,⟨(R u121 Z1276 121),(R Z5115 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2173 108),(R Z5646 u127 127),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3320,(R Z6761 u68 68),Z3320,Z3320⟩⟩,⟨⟨(R Z519 u43 43),Z4488,Z7818,(R Z519 u43 43)⟩,⟨Z1578,Z5242,Z1578,Z1578⟩,⟨(R Z2426 u43 43),(R Z5846 u127 127),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3570,Z6885,Z3570,Z3570⟩⟩,⟨⟨(R u16 (R u12 Z770 12) 16),(R Z4906 u84 84),(R u16 (R u12 Z770 12) 16),(R u16 (R u12 Z770 12) 16)⟩,⟨(R u107 Z1799 107),(R (R Z5369 u90 90) u117 117),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u56 Z2685 56),Z6160,(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨Z3763,Z7063,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4162 u84 84),Z7347,(R u1 Z45 1)⟩,⟨(R Z1102 u30 30),Z5037,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1990 7),(R Z5535 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3048 121),Z6596,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4352,Z7661,(R (R u71 Z333 71) u87 87)⟩,⟨(R Z1365 u28 28),(R Z5140 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z5686 u127 127),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3359,(R Z6804 u68 68),Z3359,Z3359⟩⟩,⟨⟨Z623,(R Z4540 u117 117),Z623,Z623⟩,⟨Z1643,(R Z5276 u127 127),Z1643,Z1643⟩,⟨(R u57 Z2522 57),(R Z5956 u68 68),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3615,Z6920,Z3615,Z3615⟩⟩,⟨⟨(R u65 Z845 65),Z4929,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1844 u44 44),(R (R Z5402 u90 90) u127 127),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2772,Z6244,Z2772,Z2772⟩,⟨Z3866,Z7126,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4206,Z7496,(R u12 Z156 12)⟩,⟨Z1127,(R (R Z5069 u84 84) u117 117),Z1127,Z1127⟩,⟨(R u56 Z2042 56),(R (R Z5568 u93 93) u117 117),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u108 Z3117 108),(R Z6719 u68 68),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z387,(R Z4391 u93 93),Z7721,Z387⟩,⟨Z1389,(R (R Z5174 u84 84) u117 117),Z1389,Z1389⟩,⟨(R Z2316 u46 46),(R Z5728 u117 117),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3428,(R Z6830 u68 68),Z3428,Z3428⟩⟩,⟨⟨Z683,Z4632,Z683,Z683⟩,⟨(R u1 Z1678 1),(R Z5317 u90 90),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R u114 Z2608 114) u122 122),(R Z6000 u68 68),(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,⟨Z3658,Z6980,Z3658,Z3658⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z4954,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1885,Z5433,Z1885,Z1885⟩,⟨(R u56 (R u55 Z2833 55) 56),Z6368,(R u56 (R u55 Z2833 55) 56),(R u56 (R u55 Z2833 55) 56)⟩,⟨Z3914,Z7156,Z3914,Z3914⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4084,(R Z7249 u28 28),(R u1 Z16 1)⟩,⟨Z980,Z4983,Z980,Z980⟩,⟨Z1931,(R Z5469 u117 117),Z1931,Z1931⟩,⟨(R u57 Z2943 57),Z6472,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z269,(R Z4266 u90 90),Z7571,Z269⟩,⟨Z1222,(R Z5097 u84 84),Z1222,Z1222⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5612,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u55 Z3228 55),(R Z6746 u68 68),(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨Z459,(R Z4455 u117 117),Z7771,Z459⟩,⟨(R u126 Z1541 126),(R Z5218 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2393 126),(R (R Z5785 u117 117) u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3519,(R Z6860 u68 68),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z725 7),(R Z4707 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u114 Z1754 114),(R (R Z5348 u90 90) u117 117),(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨Z2663,Z6104,Z2663,Z2663⟩,⟨Z3733,Z7046,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4128 u84 84) u90 90),Z7278,(R u65 Z32 65)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z5011 u127 127),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z1969,(R Z5514 u93 93),Z1969,Z1969⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6545 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4310 u90 90) u127 127),Z7607,(R u7 Z314 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5122 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z5653,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3325,(R Z6771 u68 68),Z3325,Z3325⟩⟩,⟨⟨(R u16 (R u12 Z547 12) 16),(R Z4500 u117 117),Z7835,(R u16 (R u12 Z547 12) 16)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),Z5248,(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R u107 Z2440 107),(R Z5864 u117 117),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3579,Z6890,Z3579,Z3579⟩⟩,⟨⟨(R u16 (R u12 Z775 12) 16),(R Z4910 u84 84),(R u16 (R u12 Z775 12) 16),(R u16 (R u12 Z775 12) 16)⟩,⟨Z1818,(R Z5375 u90 90),Z1818,Z1818⟩,⟨Z2700,Z6188,Z2700,Z2700⟩,⟨Z3829,Z7093,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4172 u84 84),(R Z7360 u28 28),(R u65 Z69 65)⟩,⟨Z1108,(R Z5047 u117 117),Z1108,Z1108⟩,⟨(R u55 (R u7 Z1996 7) 55),(R (R Z5541 u93 93) u127 127),(R u55 (R u7 Z1996 7) 55),(R u55 (R u7 Z1996 7) 55)⟩,⟨Z3071,Z6632,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z337 7),(R Z4356 u117 117),Z7676,(R u7 Z337 7)⟩,⟨Z1372,(R Z5149 u84 84),Z1372,Z1372⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z5692 u127 127),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3376,(R Z6810 u68 68),Z3376,Z3376⟩⟩,⟨⟨Z632,Z4558,Z632,Z632⟩,⟨(R Z1655 u80 80),Z5290,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u121 Z2547 121),(R Z5961 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3620,Z6926,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4938 u90 90) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u108 Z1849 108),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6255 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3875,(R Z7131 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z164,Z4221,Z7506,Z164⟩,⟨(R u7 Z1137 7),(R (R Z5076 u84 84) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2052,(R (R Z5580 u93 93) u127 127),Z2052,Z2052⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6723 u68 68),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4404 u93 93),(R Z7736 u28 28),(R u65 Z415 65)⟩,⟨Z1393,(R (R Z5188 u84 84) u117 117),Z1393,Z1393⟩,⟨Z2334,(R Z5734 u117 117),Z2334,Z2334⟩,⟨Z3449,(R Z6837 u68 68),Z3449,Z3449⟩⟩,⟨⟨(R Z699 u80 80),(R Z4646 u127 127),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u65 Z1695 65),(R Z5325 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2613,(R Z6020 u68 68),Z2613,Z2613⟩,⟨Z3666,(R Z6993 u28 28),Z3666,Z3666⟩⟩,⟨⟨Z932,Z4959,Z932,Z932⟩,⟨Z1895,(R Z5439 u117 117),Z1895,Z1895⟩,⟨(R u55 Z2839 55),Z6392,(R u55 Z2839 55),(R u55 Z2839 55)⟩,⟨Z3966,Z7165,Z3966,Z3966⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4096,(R Z7255 u28 28),(R u65 Z20 65)⟩,⟨Z989,Z4989,Z989,Z989⟩,⟨(R Z1948 u46 46),(R Z5484 u117 117),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2948 57),(R Z6496 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z290,(R Z4276 u90 90),Z7582,Z290⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R Z5103 u84 84) u93 93),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R (R Z2157 u44 44) u46 46),Z5625,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R Z3234 u64 64),(R Z6752 u68 68),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4466 u127 127),Z7784,(R Z488 u76 76)⟩,⟨Z1554,(R Z5225 u93 93),Z1554,Z1554⟩,⟨Z2403,Z5821,Z2403,Z2403⟩,⟨Z3531,(R Z6867 u68 68),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4717 u117 117) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u114 Z1758 114),(R Z5353 u90 90),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R u56 Z2671 56),Z6128,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3741,Z7051,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4138 u84 84),Z7290,(R u1 Z36 1)⟩,⟨Z1077,(R Z5017 u117 117),Z1077,Z1077⟩,⟨Z1974,(R (R Z5520 u93 93) u127 127),Z1974,Z1974⟩,⟨(R u57 Z3019 57),(R Z6551 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4322,Z7625,(R u71 Z319 71)⟩,⟨Z1352,(R Z5128 u84 84),Z1352,Z1352⟩,⟨(R u108 (R u107 Z2222 107) 108),Z5661,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3333,(R Z6777 u68 68),Z3333,Z3333⟩⟩,⟨⟨Z599,Z4516,Z599,Z599⟩,⟨Z1606,Z5260,Z1606,Z1606⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z5878,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3594,Z6894,Z3594,Z3594⟩⟩,⟨⟨Z811,(R Z4916 u84 84),Z811,Z811⟩,⟨Z1824,(R (R Z5381 u90 90) u127 127),Z1824,Z1824⟩,⟨(R u55 Z2723 55),Z6200,(R u55 Z2723 55),(R u55 Z2723 55)⟩,⟨Z3854,Z7101,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4184 u84 84),Z7375,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1115,(R Z5056 u127 127),Z1115,Z1115⟩,⟨(R u71 Z2012 71),(R Z5549 u93 93),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z6664,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4371 u93 93),(R Z7690 u28 28),(R u7 Z341 7)⟩,⟨Z1376,(R Z5155 u84 84),Z1376,Z1376⟩,⟨(R u108 Z2282 108),(R (R Z5704 u117 117) u127 127),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3384,(R Z6815 u68 68),Z3384,Z3384⟩⟩,⟨⟨(R Z650 u93 93),(R Z4575 u117 117),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1659,(R Z5303 u117 117),Z1659,Z1659⟩,⟨(R u114 Z2590 114),(R Z5976 u68 68),(R u114 Z2590 114),(R u114 Z2590 114)⟩,⟨Z3642,Z6953,Z3642,Z3642⟩⟩,⟨⟨Z864,(R Z4942 u90 90),Z864,Z864⟩,⟨Z1856,(R Z5421 u93 93),Z1856,Z1856⟩,⟨(R u126 (R u114 Z2816 114) 126),Z6268,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩,⟨Z3879,Z7138,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4228,Z7513,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u55 (R u7 Z1145 7) 55),(R (R Z5081 u84 84) u90 90),(R u55 (R u7 Z1145 7) 55),(R u55 (R u7 Z1145 7) 55)⟩,⟨(R Z2079 u120 120),Z5590,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z6731 u68 68),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4408 u93 93) u117 117),(R Z7745 u28 28),(R u65 Z424 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5197 u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2344,(R Z5746 u127 127),Z2344,Z2344⟩,⟨Z3472,(R (R Z6842 u28 28) u68 68),Z3472,Z3472⟩⟩,⟨⟨Z703,(R Z4659 u117 117),Z703,Z703⟩,⟨(R u65 Z1704 65),(R (R Z5329 u90 90) u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u55 Z2625 55),Z6040,(R u55 Z2625 55),(R u55 Z2625 55)⟩,⟨Z3672,(R Z6999 u28 28),Z3672,Z3672⟩⟩,⟨⟨Z943,(R Z4966 u93 93),Z943,Z943⟩,⟨Z1902,Z5446,Z1902,Z1902⟩,⟨(R u56 (R u55 Z2882 55) 56),Z6416,(R u56 (R u55 Z2882 55) 56),(R u56 (R u55 Z2882 55) 56)⟩,⟨(R Z4058 u90 90),Z7182,(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4068 u93 93),Z7221,(R u1 Z6 1)⟩,⟨(R (R Z968 u84 84) u87 87),(R Z4972 u93 93),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R Z1921 u117 117),(R Z5453 u127 127),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u56 Z2894 56),Z6440,(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4254 u90 90),(R Z7524 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u56 Z1189 56),(R (R Z5088 u84 84) u93 93),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u57 Z2089 57),Z5598,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3201 126),(R (R Z6738 u28 28) u68 68),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z436,(R (R Z4420 u93 93) u127 127),(R Z7752 u28 28),Z436⟩,⟨Z1459,(R (R Z5207 u90 90) u127 127),Z1459,Z1459⟩,⟨(R u126 Z2380 126),Z5769,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3501,(R Z6849 u68 68),Z3501,Z3501⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R Z4671 u127 127),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨(R Z1735 u50 50),(R (R (R Z5339 u90 90) u93 93) u127 127),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2647,Z6068,Z2647,Z2647⟩,⟨Z3691,Z7037,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4116,Z7266,(R u65 Z25 65)⟩,⟨Z1032,(R Z4998 u117 117),Z1032,Z1032⟩,⟨Z1957,(R Z5504 u117 117),Z1957,Z1957⟩,⟨(R u121 Z2958 121),Z6513,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z295,(R Z4294 u90 90),(R Z7590 u28 28),Z295⟩,⟨(R u57 Z1248 57),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2166 108),Z5633,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3317,(R Z6757 u68 68),Z3317,Z3317⟩⟩,⟨⟨Z493,Z4482,Z7809,Z493⟩,⟨Z1568,Z5235,Z1568,Z1568⟩,⟨Z2417,(R (R Z5834 u117 117) u127 127),Z2417,Z2417⟩,⟨Z3566,(R Z6876 u68 68),Z3566,Z3566⟩⟩,⟨⟨(R u16 Z762 16),(R Z4731 u127 127),(R u16 Z762 16),(R u16 Z762 16)⟩,⟨Z1788,(R (R Z5362 u90 90) u127 127),Z1788,Z1788⟩,⟨Z2676,Z6144,Z2676,Z2676⟩,⟨Z3759,Z7059,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4150 u84 84),Z7326,(R u1 Z42 1)⟩,⟨Z1095,(R Z5032 u117 117),Z1095,Z1095⟩,⟨(R u7 Z1984 7),(R (R Z5531 u93 93) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3033 57),Z6580,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4340,(R Z7646 u28 28),(R u71 Z327 71)⟩,⟨Z1361,(R Z5136 u84 84),Z1361,Z1361⟩,⟨(R u107 Z2230 107),Z5680,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3351,(R Z6799 u68 68),Z3351,Z3351⟩⟩,⟨⟨Z618,Z4534,Z618,Z618⟩,⟨Z1637,Z5269,Z1637,Z1637⟩,⟨(R u108 Z2497 108),Z5918,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3610,Z6909,Z3610,Z3610⟩⟩,⟨⟨(R u1 Z830 1),Z4922,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1834,(R Z5398 u90 90),Z1834,Z1834⟩,⟨(R u55 Z2735 55),Z6224,(R u55 Z2735 55),(R u55 Z2735 55)⟩,⟨Z3862,Z7116,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4199 u93 93),Z7490,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1124,(R Z5065 u84 84),Z1124,Z1124⟩,⟨Z2030,(R Z5564 u93 93),Z2030,Z2030⟩,⟨(R u108 Z3114 108),(R Z6715 u68 68),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4382 u93 93),Z7703,(R u71 Z364 71)⟩,⟨Z1384,(R Z5170 u84 84),Z1384,Z1384⟩,⟨Z2308,(R Z5716 u127 127),Z2308,Z2308⟩,⟨Z3424,(R Z6822 u68 68),Z3424,Z3424⟩⟩,⟨⟨Z657,(R Z4587 u127 127),Z657,Z657⟩,⟨(R u1 Z1674 1),(R Z5314 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u114 Z2602 114),(R (R Z5991 u28 28) u68 68),(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3651,(R Z6972 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R Z887 u50 50),(R Z4950 u90 90),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1876,(R Z5429 u93 93),Z1876,Z1876⟩,⟨(R u56 (R u55 Z2829 55) 56),Z6356,(R u56 (R u55 Z2829 55) 56),(R u56 (R u55 Z2829 55) 56)⟩,⟨Z3885,Z7147,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4079,(R Z7238 u28 28),(R u1 Z13 1)⟩,⟨Z974,Z4979,Z974,Z974⟩,⟨Z1925,(R Z5460 u117 117),Z1925,Z1925⟩,⟨(R u57 Z2938 57),Z6460,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z265,(R (R Z4260 u90 90) u93 93),Z7533,Z265⟩,⟨Z1199,(R Z5092 u84 84),Z1199,Z1199⟩,⟨(R u121 Z2119 121),Z5606,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3208 126),(R Z6742 u68 68),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u12 Z453 12),Z4444,(R Z7760 u28 28),(R u12 Z453 12)⟩,⟨(R Z1470 u30 30),Z5211,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u126 Z2388 126),(R Z5779 u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3509,(R Z6856 u68 68),Z3509,Z3509⟩⟩,⟨⟨(R u7 Z720 7),(R Z4696 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u114 Z1746 114),(R Z5344 u90 90),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R Z2660 u119 119),Z6081,(R Z2660 u119 119),(R Z2660 u119 119)⟩,⟨Z3712,Z7042,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4125 u84 84) u90 90),Z7273,(R u65 Z29 65)⟩,⟨Z1046,Z5007,Z1046,Z1046⟩,⟨Z1965,(R Z5510 u93 93),Z1965,Z1965⟩,⟨(R u121 Z2962 121),(R Z6536 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4300 u90 90) u117 117),(R Z7595 u28 28),(R u7 Z304 7)⟩,⟨(R u121 Z1277 121),(R Z5117 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2175 108),(R Z5648 u117 117),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3321,(R Z6762 u68 68),Z3321,Z3321⟩⟩,⟨⟨(R u107 Z535 107),Z4494,Z7820,(R u107 Z535 107)⟩,⟨Z1579,(R Z5243 u117 117),Z1579,Z1579⟩,⟨(R Z2427 u43 43),(R Z5848 u117 117),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3572,Z6887,Z3572,Z3572⟩⟩,⟨⟨(R u16 (R u12 Z771 12) 16),(R (R Z4907 u84 84) u93 93),(R u16 (R u12 Z771 12) 16),(R u16 (R u12 Z771 12) 16)⟩,⟨(R u107 Z1805 107),(R Z5371 u90 90),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2686,Z6172,Z2686,Z2686⟩,⟨Z3801,Z7082,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4163 u84 84),(R Z7354 u28 28),(R u65 Z66 65)⟩,⟨Z1103,(R Z5038 u117 117),Z1103,Z1103⟩,⟨(R u7 Z1992 7),(R Z5537 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6604,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z334,(R Z4353 u117 117),Z7667,Z334⟩,⟨Z1368,(R Z5141 u84 84),Z1368,Z1368⟩,⟨(R u108 (R u107 Z2270 107) 108),Z5688,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3372,(R Z6806 u68 68),Z3372,Z3372⟩⟩,⟨⟨Z625,Z4546,Z625,Z625⟩,⟨Z1650,Z5285,Z1650,Z1650⟩,⟨(R u121 (R u114 Z2535 114) 121),(R Z5957 u68 68),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3616,(R Z6922 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u65 Z847 65),Z4930,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1845,(R (R Z5408 u90 90) u117 117),Z1845,Z1845⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6245,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3868,(R Z7128 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z157,Z4208,Z7499,Z157⟩,⟨Z1128,(R (R Z5072 u84 84) u127 127),Z1128,Z1128⟩,⟨(R u56 Z2044 56),(R Z5570 u93 93),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R Z3119 u122 122),(R Z6720 u68 68),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4392 u93 93),(R Z7733 u28 28),(R u1 Z389 1)⟩,⟨Z1390,(R (R Z5177 u84 84) u127 127),Z1390,Z1390⟩,⟨(R Z2318 u46 46),Z5730,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3443,(R Z6832 u68 68),Z3443,Z3443⟩⟩,⟨⟨Z686,(R Z4636 u117 117),Z686,Z686⟩,⟨(R u65 Z1689 65),(R Z5320 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R u114 Z2610 114) u122 122),(R Z6004 u68 68),(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,⟨Z3661,Z6985,Z3661,Z3661⟩⟩,⟨⟨Z917,Z4955,Z917,Z917⟩,⟨Z1888,Z5435,Z1888,Z1888⟩,⟨(R u56 (R u55 Z2834 55) 56),Z6376,(R u56 (R u55 Z2834 55) 56),(R u56 (R u55 Z2834 55) 56)⟩,⟨(R Z3918 u93 93),Z7158,(R Z3918 u93 93),(R Z3918 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4092,(R Z7250 u28 28),(R u1 Z17 1)⟩,⟨Z982,Z4984,Z982,Z982⟩,⟨Z1934,(R Z5472 u127 127),Z1934,Z1934⟩,⟨(R u57 Z2944 57),Z6476,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z270,(R Z4272 u90 90),Z7572,Z270⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R Z5098 u84 84) u117 117),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u121 Z2126 121),(R Z5613 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u55 Z3229 55),(R Z6748 u68 68),(R u55 Z3229 55),(R u55 Z3229 55)⟩⟩,⟨⟨Z473,(R Z4456 u117 117),Z7776,Z473⟩,⟨(R u126 Z1542 126),(R Z5221 u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2394 126),(R Z5788 u127 127),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3521,(R Z6861 u68 68),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z742 71),(R Z4708 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u114 Z1755 114),(R Z5350 u90 90),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R Z2664 u119 119),Z6108,(R Z2664 u119 119),(R Z2664 u119 119)⟩,⟨Z3735,Z7047,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4129 u84 84),Z7280,(R u65 Z33 65)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5013,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1971,(R Z5516 u93 93),Z1971,Z1971⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6547 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4311 u90 90) u127 127),Z7612,(R u7 Z315 7)⟩,⟨(R Z1312 u28 28),(R (R Z5123 u84 84) u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z5655,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3326,(R Z6772 u68 68),Z3326,Z3326⟩⟩,⟨⟨(R u12 Z548 12),Z4506,Z7846,(R u12 Z548 12)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),Z5253,(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R Z2451 u127 127),(R Z5868 u127 127),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3589,(R Z6891 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u16 (R u12 Z776 12) 16),(R Z4911 u84 84),(R u16 (R u12 Z776 12) 16),(R u16 (R u12 Z776 12) 16)⟩,⟨Z1819,(R Z5377 u90 90),Z1819,Z1819⟩,⟨(R u114 Z2706 114),Z6192,(R u114 Z2706 114),(R u114 Z2706 114)⟩,⟨Z3830,Z7096,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4174 u84 84) u117 117),Z7364,(R u65 Z70 65)⟩,⟨Z1110,(R Z5050 u127 127),Z1110,Z1110⟩,⟨(R u55 (R u7 Z1997 7) 55),(R Z5543 u93 93),(R u55 (R u7 Z1997 7) 55),(R u55 (R u7 Z1997 7) 55)⟩,⟨(R (R Z3092 u44 44) u64 64),Z6636,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z4362,Z7680,(R u7 Z338 7)⟩,⟨Z1373,(R Z5150 u84 84),Z1373,Z1373⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z5698 u117 117),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3378,(R Z6811 u68 68),Z3378,Z3378⟩⟩,⟨⟨(R Z646 u93 93),Z4559,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1656 u80 80),(R Z5291 u127 127),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u121 Z2548 121),(R Z5963 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3632,Z6927,Z3632,Z3632⟩⟩,⟨⟨(R u65 Z854 65),(R Z4939 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1850,(R (R Z5417 u90 90) u127 127),Z1850,Z1850⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6256 u28 28),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3876,(R Z7132 u28 28),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z194,Z4224,Z7507,Z194⟩,⟨(R u55 (R u7 Z1139 7) 55),(R (R Z5077 u84 84) u90 90),(R u55 (R u7 Z1139 7) 55),(R u55 (R u7 Z1139 7) 55)⟩,⟨Z2069,(R (R Z5582 u93 93) u117 117),Z2069,Z2069⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6724 u68 68),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4405 u93 93) u117 117),(R Z7741 u28 28),(R u65 Z418 65)⟩,⟨Z1427,(R (R (R Z5189 u84 84) u117 117) u127 127),Z1427,Z1427⟩,⟨Z2336,Z5736,Z2336,Z2336⟩,⟨Z3456,(R (R Z6839 u28 28) u68 68),Z3456,Z3456⟩⟩,⟨⟨(R Z700 u80 80),(R Z4648 u127 127),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u65 Z1698 65),(R (R Z5326 u90 90) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u55 Z2619 55),(R Z6024 u68 68),(R u55 Z2619 55),(R u55 Z2619 55)⟩,⟨Z3668,(R Z6994 u28 28),Z3668,Z3668⟩⟩,⟨⟨Z938,Z4961,Z938,Z938⟩,⟨Z1897,Z5441,Z1897,Z1897⟩,⟨(R u55 Z2842 55),Z6404,(R u55 Z2842 55),(R u55 Z2842 55)⟩,⟨(R Z4052 u84 84),Z7170,(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4104,Z7259,(R u65 Z21 65)⟩,⟨(R Z992 u28 28),(R Z4990 u127 127),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z1950 u46 46),(R Z5487 u127 127),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u121 Z2954 121),Z6500,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z291,(R Z4282 u90 90),Z7583,Z291⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5105 u84 84) u93 93),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R Z2159 u44 44) u46 46),Z5627,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u126 Z3302 126),(R Z6753 u68 68),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4467 u127 127),Z7798,(R (R Z489 u76 76) u90 90)⟩,⟨Z1557,(R Z5228 u93 93),Z1557,Z1557⟩,⟨Z2404,(R Z5822 u127 127),Z2404,Z2404⟩,⟨Z3545,(R Z6869 u68 68),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4718 u117 117) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1760,(R Z5355 u90 90),Z1760,Z1760⟩,⟨(R u56 Z2672 56),(R Z6131 u28 28),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3753,Z7054,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4139 u84 84),Z7309,(R u1 Z38 1)⟩,⟨Z1079,Z5019,Z1079,Z1079⟩,⟨Z1975,(R Z5521 u93 93),Z1975,Z1975⟩,⟨(R u57 Z3020 57),(R Z6552 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4324,Z7636,(R u71 Z320 71)⟩,⟨Z1355,(R Z5130 u84 84),Z1355,Z1355⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z5662 u127 127),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3335,(R Z6793 u68 68),Z3335,Z3335⟩⟩,⟨⟨Z605,Z4524,Z605,Z605⟩,⟨(R u16 Z1614 16),Z5261,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u108 Z2481 108),Z5886,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3595,Z6895,Z3595,Z3595⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4917 u84 84) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1825,(R Z5392 u90 90),Z1825,Z1825⟩,⟨Z2726,Z6204,Z2726,Z2726⟩,⟨Z3858,Z7102,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4187 u84 84) u127 127),Z7377,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1118,(R (R Z5057 u84 84) u90 90),Z1118,Z1118⟩,⟨(R u71 Z2016 71),(R (R Z5550 u93 93) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3102,Z6668,Z3102,Z3102⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R Z4372 u93 93),(R Z7691 u28 28),(R u16 (R u7 Z342 7) 16)⟩,⟨Z1377,(R (R Z5156 u84 84) u127 127),Z1377,Z1377⟩,⟨(R u108 Z2285 108),(R Z5707 u127 127),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3385,(R Z6816 u68 68),Z3385,Z3385⟩⟩,⟨⟨(R Z651 u93 93),(R Z4576 u117 117),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u1 Z1663 1),(R Z5306 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u114 Z2592 114),(R Z5980 u68 68),(R u114 Z2592 114),(R u114 Z2592 114)⟩,⟨Z3644,Z6957,Z3644,Z3644⟩⟩,⟨⟨Z866,(R Z4944 u90 90),Z866,Z866⟩,⟨(R u108 Z1858 108),(R Z5423 u93 93),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u126 Z2818 126),Z6272,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3880,Z7139,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4236,Z7515,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5083 u84 84) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2080 u120 120),Z5591,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3195 126),(R Z6732 u68 68),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4414 u93 93),(R Z7746 u28 28),(R u65 Z427 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5198 u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2345,(R Z5748 u117 117),Z2345,Z2345⟩,⟨Z3473,(R (R Z6843 u28 28) u68 68),Z3473,Z3473⟩⟩,⟨⟨(R Z704 u80 80),(R Z4660 u117 117),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1706,(R (R Z5330 u90 90) u93 93),Z1706,Z1706⟩,⟨(R u55 Z2630 55),Z6048,(R u55 Z2630 55),(R u55 Z2630 55)⟩,⟨Z3674,Z7003,Z3674,Z3674⟩⟩,⟨⟨Z958,(R Z4967 u93 93),Z958,Z958⟩,⟨Z1908,Z5447,Z1908,Z1908⟩,⟨(R u56 (R u55 Z2884 55) 56),Z6420,(R u56 (R u55 Z2884 55) 56),(R u56 (R u55 Z2884 55) 56)⟩,⟨(R Z4059 u90 90),Z7185,(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4072,Z7222,(R u1 Z7 1)⟩,⟨(R Z969 u87 87),(R Z4974 u93 93),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R Z1922 u117 117),Z5454,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u56 Z2897 56),Z6452,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨Z247,(R Z4256 u90 90),(R Z7526 u28 28),Z247⟩,⟨Z1193,(R Z5089 u84 84),Z1193,Z1193⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5600,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3202 126),(R Z6739 u68 68),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z440,Z4422,(R Z7754 u28 28),Z440⟩,⟨Z1461,(R Z5208 u93 93),Z1461,Z1461⟩,⟨(R u126 Z2382 126),(R Z5770 u117 117),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3503,(R Z6850 u68 68),Z3503,Z3503⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R Z4672 u127 127),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨(R u114 Z1741 114),(R Z5340 u90 90),(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨Z2648,Z6072,Z2648,Z2648⟩,⟨Z3707,Z7039,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4119 u127 127),Z7267,(R u65 Z26 65)⟩,⟨Z1038,(R Z5001 u127 127),Z1038,Z1038⟩,⟨Z1961,(R (R Z5505 u117 117) u127 127),Z1961,Z1961⟩,⟨(R u121 Z2959 121),Z6516,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z296,(R Z4296 u90 90),(R Z7591 u28 28),Z296⟩,⟨(R u57 Z1253 57),(R (R Z5113 u84 84) u93 93),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2167,Z5636,Z2167,Z2167⟩,⟨Z3318,(R Z6758 u68 68),Z3318,Z3318⟩⟩,⟨⟨(R u12 Z496 12),Z4484,Z7810,(R u12 Z496 12)⟩,⟨Z1574,Z5237,Z1574,Z1574⟩,⟨(R Z2423 u43 43),(R Z5837 u127 127),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3568,(R Z6881 u68 68),Z3568,Z3568⟩⟩,⟨⟨(R u16 (R u12 Z765 12) 16),(R Z4732 u127 127),(R u16 (R u12 Z765 12) 16),(R u16 (R u12 Z765 12) 16)⟩,⟨(R Z1790 u43 43),(R Z5365 u90 90),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u56 Z2683 56),Z6148,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3760,Z7061,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4152 u84 84),(R Z7333 u28 28),(R u1 Z43 1)⟩,⟨(R Z1098 u30 30),Z5034,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1986 7),(R Z5532 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3046 121),Z6584,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4342,(R Z7650 u28 28),(R u71 Z329 71)⟩,⟨(R Z1363 u28 28),(R (R Z5137 u84 84) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2233 107),Z5682,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3352,(R Z6800 u68 68),Z3352,Z3352⟩⟩,⟨⟨Z620,Z4536,Z620,Z620⟩,⟨Z1639,Z5270,Z1639,Z1639⟩,⟨(R Z2504 u80 80),Z5930,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3611,Z6911,Z3611,Z3611⟩⟩,⟨⟨(R u65 Z840 65),Z4926,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1837,(R (R Z5399 u90 90) u117 117),Z1837,Z1837⟩,⟨Z2738,Z6228,Z2738,Z2738⟩,⟨Z3863,Z7122,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4200 u93 93),(R Z7491 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1125,(R Z5066 u84 84),Z1125,Z1125⟩,⟨(R u56 Z2036 56),(R (R Z5565 u93 93) u127 127),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3115,(R Z6717 u68 68),Z3115,Z3115⟩⟩,⟨⟨(R u71 Z370 71),(R Z4383 u93 93),Z7712,(R u71 Z370 71)⟩,⟨Z1386,(R (R Z5171 u84 84) u127 127),Z1386,Z1386⟩,⟨Z2310,Z5725,Z2310,Z2310⟩,⟨Z3425,(R Z6823 u68 68),Z3425,Z3425⟩⟩,⟨⟨(R u16 Z663 16),Z4623,(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R u1 Z1675 1),(R Z5315 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u114 Z2605 114),(R (R Z5992 u28 28) u68 68),(R u114 Z2605 114),(R u114 Z2605 114)⟩,⟨Z3653,Z6975,Z3653,Z3653⟩⟩,⟨⟨(R u114 Z897 114),(R (R Z4951 u90 90) u127 127),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1877,(R (R Z5430 u93 93) u127 127),Z1877,Z1877⟩,⟨(R u56 (R u55 Z2830 55) 56),Z6360,(R u56 (R u55 Z2830 55) 56),(R u56 (R u55 Z2830 55) 56)⟩,⟨Z3886,Z7152,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4081,Z7242,(R u1 Z14 1)⟩,⟨Z976,Z4980,Z976,Z976⟩,⟨Z1927,Z5465,Z1927,Z1927⟩,⟨(R u57 Z2940 57),Z6464,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z267,(R Z4263 u90 90),Z7567,Z267⟩,⟨(R u56 Z1200 56),(R Z5094 u84 84),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5609,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3209 126),(R Z6743 u68 68),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u12 Z456 12),Z4450,(R Z7761 u28 28),(R u12 Z456 12)⟩,⟨(R Z1471 u30 30),Z5212,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u126 Z2390 126),(R Z5782 u127 127),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3512,(R Z6857 u68 68),Z3512,Z3512⟩⟩,⟨⟨(R u7 Z722 7),Z4702,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u114 Z1750 114),(R Z5345 u90 90),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R Z2661 u119 119),Z6084,(R Z2661 u119 119),(R Z2661 u119 119)⟩,⟨Z3713,(R Z7043 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4126 u84 84) u90 90),Z7275,(R u65 Z30 65)⟩,⟨Z1047,(R Z5008 u117 117),Z1047,Z1047⟩,⟨Z1966,(R Z5511 u93 93),Z1966,Z1966⟩,⟨(R u121 Z2963 121),(R Z6539 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4306 u90 90),Z7599,(R u7 Z308 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5119 u84 84),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u108 Z2177 108),(R (R Z5649 u117 117) u127 127),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3322,(R (R Z6769 u28 28) u68 68),Z3322,Z3322⟩⟩,⟨⟨(R u107 Z538 107),Z4496,Z7825,(R u107 Z538 107)⟩,⟨Z1585,(R Z5246 u127 127),Z1585,Z1585⟩,⟨(R u107 Z2428 107),(R (R Z5849 u117 117) u127 127),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3574,Z6888,Z3574,Z3574⟩⟩,⟨⟨(R u16 Z773 16),(R Z4908 u84 84),(R u16 Z773 16),(R u16 Z773 16)⟩,⟨(R u107 Z1808 107),(R (R Z5372 u90 90) u127 127),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u114 Z2694 114),Z6180,(R u114 Z2694 114),(R u114 Z2694 114)⟩,⟨Z3820,Z7084,Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4170 u84 84),(R Z7355 u28 28),(R u65 Z67 65)⟩,⟨Z1105,Z5040,Z1105,Z1105⟩,⟨(R u55 (R u7 Z1993 7) 55),(R (R Z5538 u93 93) u117 117),(R u55 (R u7 Z1993 7) 55),(R u55 (R u7 Z1993 7) 55)⟩,⟨(R u121 Z3059 121),Z6612,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4354 u117 117),Z7673,(R u7 Z335 7)⟩,⟨Z1369,(R (R Z5144 u84 84) u117 117),Z1369,Z1369⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z5689 u117 117),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3373,(R Z6807 u68 68),Z3373,Z3373⟩⟩,⟨⟨Z626,Z4548,Z626,Z626⟩,⟨(R Z1653 u80 80),Z5287,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u121 (R u114 Z2541 114) 121),(R Z5959 u68 68),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3617,Z6923,Z3617,Z3617⟩⟩,⟨⟨(R u65 Z849 65),(R Z4933 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u108 Z1846 108),(R (R Z5411 u90 90) u127 127),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u62 Z2780 62),Z6248,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3873,(R Z7129 u28 28),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4212,Z7501,(R u12 Z158 12)⟩,⟨(R u7 Z1132 7),(R (R Z5073 u84 84) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u56 Z2047 56),(R (R Z5571 u93 93) u127 127),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3124,(R (R Z6721 u28 28) u68 68),Z3124,Z3124⟩⟩,⟨⟨(R u1 Z392 1),(R Z4396 u93 93),(R Z7734 u28 28),(R u1 Z392 1)⟩,⟨Z1391,(R (R Z5183 u84 84) u117 117),Z1391,Z1391⟩,⟨(R Z2319 u46 46),(R Z5731 u127 127),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3446,(R Z6833 u68 68),Z3446,Z3446⟩⟩,⟨⟨Z695,Z4642,Z695,Z695⟩,⟨(R u65 Z1692 65),(R Z5322 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R u114 Z2611 114) u122 122),(R Z6008 u68 68),(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,⟨Z3663,Z6986,Z3663,Z3663⟩⟩,⟨⟨Z922,Z4956,Z922,Z922⟩,⟨Z1893,Z5436,Z1893,Z1893⟩,⟨(R u55 Z2836 55),Z6380,(R u55 Z2836 55),(R u55 Z2836 55)⟩,⟨Z3927,Z7160,Z3927,Z3927⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4094,(R Z7251 u28 28),(R u1 Z18 1)⟩,⟨Z983,Z4986,Z983,Z983⟩,⟨Z1937,Z5481,Z1937,Z1937⟩,⟨(R u57 Z2946 57),Z6484,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z271,(R Z4274 u90 90),(R Z7578 u28 28),Z271⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R Z5101 u84 84) u127 127),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u121 Z2128 121),Z5615,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3230,(R Z6750 u68 68),Z3230,Z3230⟩⟩,⟨⟨Z484,Z4461,Z7777,Z484⟩,⟨(R u126 Z1546 126),(R Z5222 u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2396,Z5818,Z2396,Z2396⟩,⟨Z3522,(R Z6863 u68 68),Z3522,Z3522⟩⟩,⟨⟨(R u71 Z745 71),(R Z4715 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1756,(R (R Z5351 u90 90) u127 127),Z1756,Z1756⟩,⟨(R Z2665 u119 119),Z6120,(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z3737,Z7048,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4131 u84 84),Z7281,(R u65 Z34 65)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),Z5014,(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z1972,(R (R Z5517 u93 93) u117 117),Z1972,Z1972⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6548 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4316 u93 93),Z7613,(R u7 Z317 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5126 u84 84) u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z5658,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3328,(R Z6773 u68 68),Z3328,Z3328⟩⟩,⟨⟨(R u16 (R u12 Z551 12) 16),Z4508,(R u16 (R u12 Z551 12) 16),(R u16 (R u12 Z551 12) 16)⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5254 u117 117),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2454,(R (R Z5871 u117 117) u127 127),Z2454,Z2454⟩,⟨Z3591,Z6892,Z3591,Z3591⟩⟩,⟨⟨(R u16 (R u12 Z777 12) 16),(R Z4913 u84 84),(R u16 (R u12 Z777 12) 16),(R u16 (R u12 Z777 12) 16)⟩,⟨Z1821,(R (R Z5378 u90 90) u117 117),Z1821,Z1821⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6195 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3833,(R Z7097 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4176 u84 84) u117 117),Z7367,(R u65 Z71 65)⟩,⟨Z1113,(R Z5052 u117 117),Z1113,Z1113⟩,⟨(R u71 Z2007 71),(R Z5544 u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6644,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z4364,(R Z7688 u28 28),(R u16 (R u7 Z339 7) 16)⟩,⟨Z1374,(R Z5152 u84 84),Z1374,Z1374⟩,⟨(R u108 Z2279 108),(R Z5701 u127 127),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3380,(R Z6812 u68 68),Z3380,Z3380⟩⟩,⟨⟨Z647,Z4564,Z647,Z647⟩,⟨(R Z1657 u80 80),(R Z5294 u117 117),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u114 Z2587 114),(R Z5964 u68 68),(R u114 Z2587 114),(R u114 Z2587 114)⟩,⟨Z3633,Z6948,Z3633,Z3633⟩⟩,⟨⟨(R u65 Z856 65),(R Z4940 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u108 Z1852 108),(R Z5418 u93 93),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u62 Z2792 62),Z6260,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3877,(R Z7134 u28 28),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4226,Z7510,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5078 u84 84) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2077 u120 120),(R (R (R Z5583 u93 93) u117 117) u127 127),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6725 u68 68),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4406 u93 93) u117 117),(R Z7742 u28 28),(R u65 Z421 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5193 u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2339,(R Z5737 u127 127),Z2339,Z2339⟩,⟨Z3458,(R (R Z6840 u28 28) u68 68),Z3458,Z3458⟩⟩,⟨⟨(R Z701 u80 80),Z4654,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u65 Z1700 65),(R (R Z5327 u90 90) u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u55 Z2620 55),Z6032,(R u55 Z2620 55),(R u55 Z2620 55)⟩,⟨Z3670,(R Z6995 u28 28),Z3670,Z3670⟩⟩,⟨⟨Z940,(R Z4962 u117 117),Z940,Z940⟩,⟨Z1898,Z5443,Z1898,Z1898⟩,⟨(R u55 Z2851 55),Z6408,(R u55 Z2851 55),(R u55 Z2851 55)⟩,⟨Z4055,Z7176,Z4055,Z4055⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4107 u117 117),Z7262,(R u65 Z22 65)⟩,⟨(R Z996 u28 28),Z4992,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1951,(R Z5490 u117 117),Z1951,Z1951⟩,⟨(R u121 Z2955 121),Z6504,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z292,(R Z4283 u90 90),Z7586,Z292⟩,⟨Z1235,(R (R Z5107 u84 84) u93 93),Z1235,Z1235⟩,⟨(R Z2161 u46 46),(R Z5628 u117 117),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3303 126),(R (R Z6754 u28 28) u68 68),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4470,Z7801,(R (R Z490 u76 76) u90 90)⟩,⟨Z1560,(R (R Z5231 u93 93) u117 117),Z1560,Z1560⟩,⟨Z2405,(R Z5828 u117 117),Z2405,Z2405⟩,⟨Z3546,(R Z6871 u68 68),Z3546,Z3546⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4719 u117 117) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1765,(R Z5356 u90 90),Z1765,Z1765⟩,⟨(R u56 Z2673 56),(R Z6132 u28 28),(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3754,Z7055,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4140 u84 84),Z7314,(R u1 Z39 1)⟩,⟨Z1082,(R Z5020 u127 127),Z1082,Z1082⟩,⟨Z1976,(R Z5525 u93 93),Z1976,Z1976⟩,⟨(R u57 Z3022 57),(R Z6560 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4328,Z7637,(R u71 Z322 71)⟩,⟨Z1358,(R Z5131 u84 84),Z1358,Z1358⟩,⟨(R u108 (R u107 Z2224 107) 108),Z5665,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3337,(R Z6794 u68 68),Z3337,Z3337⟩⟩,⟨⟨Z606,Z4526,Z606,Z606⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5264 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u108 Z2485 108),Z5898,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3596,Z6896,Z3596,Z3596⟩⟩,⟨⟨(R u1 Z817 1),(R Z4919 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1828,(R (R Z5393 u90 90) u117 117),Z1828,Z1828⟩,⟨Z2729,Z6208,Z2729,Z2729⟩,⟨Z3859,Z7104,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4188 u84 84) u127 127),Z7383,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1119,(R Z5058 u84 84),Z1119,Z1119⟩,⟨(R u71 Z2018 71),(R Z5559 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u108 Z3105 108),Z6680,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R Z4374 u93 93),(R Z7695 u28 28),(R u16 (R u7 Z343 7) 16)⟩,⟨Z1378,(R Z5165 u84 84),Z1378,Z1378⟩,⟨(R u108 (R Z2294 u76 76) 108),Z5709,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3386,(R Z6818 u68 68),Z3386,Z3386⟩⟩,⟨⟨Z652,Z4582,Z652,Z652⟩,⟨(R u1 Z1666 1),(R Z5308 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u114 Z2596 114),(R Z5984 u68 68),(R u114 Z2596 114),(R u114 Z2596 114)⟩,⟨Z3645,(R Z6961 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z875,(R Z4945 u90 90),Z875,Z875⟩,⟨(R u108 Z1861 108),(R Z5424 u93 93),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u56 (R u55 Z2826 55) 56),Z6276,(R u56 (R u55 Z2826 55) 56),(R u56 (R u55 Z2826 55) 56)⟩,⟨Z3881,Z7143,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4240 u117 117),Z7516,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u55 (R u7 Z1148 7) 55),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u55 (R u7 Z1148 7) 55),(R u55 (R u7 Z1148 7) 55)⟩,⟨(R Z2081 u120 120),Z5593,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3197 126),(R Z6734 u68 68),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4416 u93 93),(R Z7748 u28 28),(R u65 Z428 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5200 u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2346,(R (R Z5749 u117 117) u127 127),Z2346,Z2346⟩,⟨Z3488,(R (R Z6845 u28 28) u68 68),Z3488,Z3488⟩⟩,⟨⟨Z705,Z4666,Z705,Z705⟩,⟨Z1712,(R (R Z5333 u90 90) u93 93),Z1712,Z1712⟩,⟨(R u55 Z2632 55),Z6052,(R u55 Z2632 55),(R u55 Z2632 55)⟩,⟨Z3675,Z7011,Z3675,Z3675⟩⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R Z4968 u93 93),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R Z1918 u117 117),Z5449,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u56 (R u55 Z2885 55) 56),Z6424,(R u56 (R u55 Z2885 55) 56),(R u56 (R u55 Z2885 55) 56)⟩,⟨(R Z4060 u90 90),Z7204,(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36464 ok36464)
