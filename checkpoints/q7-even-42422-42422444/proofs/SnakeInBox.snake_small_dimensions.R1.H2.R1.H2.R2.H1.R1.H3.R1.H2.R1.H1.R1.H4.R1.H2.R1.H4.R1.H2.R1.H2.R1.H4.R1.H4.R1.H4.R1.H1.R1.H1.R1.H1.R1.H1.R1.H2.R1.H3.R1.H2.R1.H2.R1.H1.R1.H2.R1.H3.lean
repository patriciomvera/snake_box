import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s36349 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539325) (lf 7305658340891777351716) (lf 90117)) (node (lf 12953329821) (lf 1116978477548650524) (lf 12953329821) (lf 12953329821)) (node (lf 55530505183301) (lf 918836584605384762) (lf 55530505183301) (lf 55530505183301)) (node (lf 15906676909) (lf 5460866824533992112136) (lf 15906676909) (lf 15906676909))) (node (node (lf 9740205152082650513412) (lf 918828891312324652) (lf 1071965575314260038) (lf 9740205152082650513412)) (node (lf 90068884532267569981440010) (lf 112156226453544) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 927853687049044106) (lf 1008916274808094792) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1693419988264583256) (lf 909828288926007304) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 9731940489) (lf 918844284475113544) (lf 9731940489) (lf 9731940489)) (node (lf 3557187603) (lf 918828889097732140) (lf 3557187603) (lf 3557187603)) (node (lf 5839151127) (lf 1130512367248523272) (lf 5839151127) (lf 5839151127)) (node (lf 3293463) (lf 7305658327697637818380) (lf 3293463) (lf 3293463))) (node (node (lf 85232590831888008332066826) (lf 85767947091996) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953559213) (lf 1117015860944044084) (lf 12953559213) (lf 12953559213)) (node (lf 55531981545509) (lf 138001058627616) (lf 55531981545509) (lf 55531981545509)) (node (lf 3457353) (lf 936839992024809494) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1597573) (lf 918820090991050759) (lf 936853187104063524) (lf 1597573)) (node (lf 15235063971) (lf 1008900880973791272) (lf 15235063971) (lf 15235063971)) (node (lf 8412634141899923931268) (lf 7527172407557188288576) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040902862) (lf 7231790284410349322248) (lf 16040902862) (lf 16040902862))) (node (node (lf 42334217805837) (lf 112155286732811) (lf 909831584239665214) (lf 42334217805837)) (node (lf 59926403964941) (lf 136347495645224) (lf 59926403964941) (lf 59926403964941)) (node (lf 130305886822541) (lf 9150593979034708475980) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056381) (lf 891787498916200456) (lf 2056381) (lf 2056381))) (node (node (lf 10403111059) (lf 1117004865827602443) (lf 10403111059) (lf 10403111059)) (node (lf 11437512784544503578662) (lf 1035922479409578028) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6107521051) (lf 1130507969470382092) (lf 6107521051) (lf 6107521051)) (node (lf 3227943) (lf 8781559983183671934988) (lf 3227943) (lf 3227943))) (node (node (lf 18143888187405) (lf 918820090991247388) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691405487) (lf 864791190053584950) (lf 106115691405487) (lf 106115691405487)) (node (lf 61029808136231) (lf 1130496976098770982) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490139) (lf 936856484699471894) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630585349) (lf 9060122664) (lf 855775194571587622) (lf 4630585349)) (node (lf 88255274378863047984037892) (lf 864791188308672552) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1646665) (lf 1008911876090413120) (lf 1646665) (lf 1646665)) (node (lf 13651122103079349665842) (lf 1044917586049024008) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 139275) (lf 100064618528822) (lf 127557309087814) (lf 139275)) (node (lf 1062952877763625100) (lf 1116987273641361452) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 13893198023) (lf 136347495776342) (lf 13893198023) (lf 13893198023)) (node (lf 3219847) (lf 828743704692031500) (lf 3219847) (lf 3219847))) (node (node (lf 1220741) (lf 123154631229530) (lf 1220741) (lf 1220741)) (node (lf 135802505322663) (lf 105559156588596) (lf 135802505322663) (lf 135802505322663)) (node (lf 6107619359) (lf 137998642118676) (lf 6107619359) (lf 6107619359)) (node (lf 3375413) (lf 7305658332095684329492) (lf 3375413) (lf 3375413))) (node (node (lf 2214846491) (lf 7527109337371195686940) (lf 2214846491) (lf 2214846491)) (node (lf 106115691421857) (lf 8265060179407863906358) (lf 106115691421857) (lf 106115691421857)) (node (lf 9076870068535266394278) (lf 138004279935018) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359083) (lf 828752501724708890) (lf 3359083) (lf 3359083)))) (node (node (node (lf 13221798021) (lf 123154362794024) (lf 127555698245674) (lf 13221798021)) (node (lf 127005875298467) (lf 102261695397928) (lf 127005875298467) (lf 127005875298467)) (node (lf 128107132035209) (lf 1116998268758081600) (lf 128107132035209) (lf 128107132035209)) (node (lf 8121147495) (lf 7231862342004387381256) (lf 8121147495) (lf 8121147495))) (node (node (lf 1433739) (lf 102263910252602) (lf 1433739) (lf 1433739)) (node (lf 16040452263) (lf 864785692227010604) (lf 16040452263) (lf 16040452263)) (node (lf 1008921229187940496) (lf 137997837049864) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3195149) (lf 6125012663782550487052) (lf 3195149) (lf 3195149))) (node (node (lf 12416376969) (lf 125351439925255) (lf 12416376969) (lf 12416376969)) (node (lf 32439015923739) (lf 112157300195380) (lf 32439015923739) (lf 32439015923739)) (node (lf 140752589553824) (lf 1130493676758532122) (lf 140752589553824) (lf 140752589553824)) (node (lf 3350935) (lf 6272586621870053474326) (lf 3350935) (lf 3350935))) (node (node (lf 855771900802187414) (lf 8412616103305648078876) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 5570617411) (lf 9150611981338590085174) (lf 5570617411) (lf 5570617411)) (node (lf 13355938164705535475786) (lf 1130534361105285182) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3252619) (lf 936838893184253984) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548871) (lf 3441023) (lf 828755800930730020) (lf 548871)) (node (lf 123708011454621) (lf 9150593952646429409308) (lf 123708011454621) (lf 123708011454621)) (node (lf 13758931139) (lf 1008908577555529786) (lf 13758931139) (lf 13758931139)) (node (lf 7449960551) (lf 6272523563778688778248) (lf 7449960551) (lf 7449960551))) (node (node (lf 900799099506311300) (lf 94567328858156) (lf 13960151128) (lf 900799099506311300)) (node (lf 102816082649251) (lf 112157300195368) (lf 102816082649251) (lf 102816082649251)) (node (lf 1679437) (lf 112156226535500) (lf 1679437) (lf 1679437)) (node (lf 141303956185273) (lf 1071957875511640072) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14026940553) (lf 1026930675263766600) (lf 14026940553) (lf 14026940553)) (node (lf 12282388627) (lf 1026915279752052780) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882121) (lf 137997836812296) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244315) (lf 7010528436916257636364) (lf 3244315) (lf 3244315))) (node (node (lf 102814874558611) (lf 85769020833820) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564735) (lf 7379535399074901999670) (lf 1564735) (lf 1564735)) (node (lf 107598678076771388835266596) (lf 1130514567882424352) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260747) (lf 936842191048097814) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1597575) (lf 85771235835932) (lf 1071971071530221604) (lf 1597575)) (node (lf 12013887651) (lf 1116987273641295912) (lf 12013887651) (lf 12013887651)) (node (lf 98530627489893313900199942) (lf 8412616123096857378880) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407076245678) (lf 8781316786604770230280) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 95118293082253) (lf 9328869428) (lf 1071984267414585406) (lf 95118293082253)) (node (lf 103915460059301) (lf 1035953265466703912) (lf 103915460059301) (lf 103915460059301)) (node (lf 1062962225558880396) (lf 125351037190230) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 140754267504828) (lf 1044946173351772168) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 14161240211) (lf 123151745466379) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957927) (lf 900819985864507444) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241869853) (lf 138002669076492) (lf 6241869853) (lf 6241869853)) (node (lf 3408169) (lf 936831195797438484) (lf 3408169) (lf 3408169))) (node (node (lf 10478164982626875768844) (lf 1026906483658752028) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 105015911309487) (lf 864791191127326774) (lf 105015911309487) (lf 105015911309487)) (node (lf 128108608643271) (lf 1130512369261789222) (lf 128108608643271) (lf 128108608643271)) (node (lf 3342687) (lf 891795195497594902) (lf 3342687) (lf 3342687)))) (node (node (node (lf 2483200005) (lf 100064618266664) (lf 882796792335859750) (lf 2483200005)) (node (lf 125355869642914) (lf 100061598367784) (lf 125355869642914) (lf 125355869642914)) (node (lf 48933166948361) (lf 1116998268757917760) (lf 48933166948361) (lf 48933166948361)) (node (lf 2023603) (lf 6272586614173472079880) (lf 2023603) (lf 2023603))) (node (node (lf 253963) (lf 1008906378532012043) (lf 127556905533514) (lf 253963)) (node (lf 516143) (lf 819749695953223724) (lf 516143) (lf 516143)) (node (lf 114912858317001) (lf 1117015860944044122) (lf 114912858317001) (lf 114912858317001)) (node (lf 3318163) (lf 7453151215494289850380) (lf 3318163) (lf 3318163))) (node (node (lf 10256777031044682629126) (lf 7114276875) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9076653869361651925142) (lf 105560230330420) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 712735) (lf 1130493676490096662) (lf 712735) (lf 712735)) (node (lf 3522869) (lf 114361558532116) (lf 3522869) (lf 3522869))) (node (node (lf 2080595991) (lf 9150422815860589019164) (lf 2080595991) (lf 2080595991)) (node (lf 106115557171361) (lf 1026920777310191670) (lf 106115557171361) (lf 106115557171361)) (node (lf 9076870067985174806694) (lf 138002266783818) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3506539) (lf 6272640667264605274138) (lf 3506539) (lf 3506539)))) (node (node (node (lf 319495) (lf 126453166161960) (lf 114361961480254) (lf 319495)) (node (lf 1035927981061849222) (lf 105559156588584) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1044945627757707400) (lf 918844282260521032) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 974935) (lf 1044925282630533128) (lf 974935) (lf 974935))) (node (node (lf 1695879) (lf 1116994970222805003) (lf 1695879) (lf 1695879)) (node (lf 4362444841) (lf 8486367059599694495788) (lf 4362444841) (lf 4362444841)) (node (lf 5839151123) (lf 138004682154094) (lf 5839151123) (lf 5839151123)) (node (lf 3211535) (lf 7453178237092054122508) (lf 3211535) (lf 3211535))) (node (node (lf 12416458889) (lf 126453166194790) (lf 12416458889) (lf 12416458889)) (node (lf 1414162721943142426) (lf 125351037157428) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 7181475939) (lf 138001058578458) (lf 7181475939) (lf 7181475939)) (node (lf 3522881) (lf 7305631311597431685142) (lf 3522881) (lf 3522881))) (node (node (lf 35736342732817) (lf 8265060165114212745244) (lf 35736342732817) (lf 35736342732817)) (node (lf 13356277955) (lf 864793389076840506) (lf 13356277955) (lf 13356277955)) (node (lf 1941613) (lf 138002669551686) (lf 1941613) (lf 1941613)) (node (lf 3449251) (lf 114361558630432) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 286739) (lf 85770966990876) (lf 765702102512386084) (lf 286739)) (node (lf 1335331) (lf 94561490010152) (lf 1335331) (lf 1335331)) (node (lf 125907840344261) (lf 1035930175722438714) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449927759) (lf 936825697433911304) (lf 7449927759) (lf 7449927759))) (node (node (lf 352267) (lf 1035922481624170540) (lf 130854232637528) (lf 352267)) (node (lf 837764100167843978) (lf 125351037157416) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 100344827939107644646129676) (lf 112157300277324) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 136905708339384) (lf 855758701897170952) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1543675923) (lf 1117002667811340360) (lf 1543675923) (lf 1543675923)) (node (lf 1387172460461703204) (lf 1008900880974168108) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1549304248956297302) (lf 1130484879725854732) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 3178785) (lf 8781415867995595816972) (lf 3178785) (lf 3178785))) (node (node (lf 837755303000948874) (lf 7527046286976412385308) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 4362592311) (lf 8264979114614571089974) (lf 4362592311) (lf 4362592311)) (node (lf 130307766132933) (lf 1130534359092019232) (lf 130307766132933) (lf 130307766132933)) (node (lf 3457357) (lf 101165136805910) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1335443) (lf 85771235967004) (lf 882806693175001126) (lf 1335443)) (node (lf 29139809902627) (lf 112155286732840) (lf 29139809902627) (lf 29139809902627)) (node (lf 98531217821735768159698950) (lf 918839882871832640) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 974965) (lf 6272568599774962565128) (lf 974965) (lf 974965))) (node (node (lf 112710479093893) (lf 126452897726516) (lf 114362363347012) (lf 112710479093893)) (node (lf 130303739125901) (lf 819749693805723692) (lf 130303739125901) (lf 130303739125901)) (node (lf 647243) (lf 1026943867054456918) (lf 647243) (lf 647243)) (node (lf 210014640652350) (lf 127552476348424) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 29139004465157) (lf 126450683002891) (lf 29139004465157) (lf 29139004465157)) (node (lf 135802505339063) (lf 1008906378532012084) (lf 135802505339063) (lf 135802505339063)) (node (lf 12839366271999406604316) (lf 1130491477332590612) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 3260715) (lf 7010456383720266088468) (lf 3260715) (lf 3260715))) (node (node (lf 88521223348365) (lf 7379517370382741323804) (lf 88521223348365) (lf 88521223348365)) (node (lf 864796144299327646) (lf 900819987072614454) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 131407277777063) (lf 138004279902246) (lf 131407277777063) (lf 131407277777063)) (node (lf 3391845) (lf 127553415872534) (lf 3391845) (lf 3391845)))) (node (node (node (lf 10000343173) (lf 102263909990440) (lf 936859784308146214) (lf 10000343173)) (node (lf 1368103) (lf 100062672109608) (lf 1368103) (lf 1368103)) (node (lf 128106595147973) (lf 105560230543424) (lf 128106595147973) (lf 128106595147973)) (node (lf 1859795) (lf 693629115311538184) (lf 1859795) (lf 1859795))) (node (node (lf 647215) (lf 1116992771199516683) (lf 647215) (lf 647215)) (node (lf 7449468971) (lf 819749697295401004) (lf 7449468971) (lf 7449468971)) (node (lf 114912724066449) (lf 1117019159478976602) (lf 114912724066449) (lf 114912724066449)) (node (lf 3383707) (lf 8781316788803793485836) (lf 3383707) (lf 3383707))) (node (node (lf 12282224791) (lf 136348770959450) (lf 12282224791) (lf 12282224791)) (node (lf 12953526455) (lf 109957203165236) (lf 12953526455) (lf 12953526455)) (node (lf 6510321697) (lf 1130507970141470742) (lf 6510321697) (lf 6510321697)) (node (lf 3359035) (lf 936857584076898324) (lf 3359035) (lf 3359035))) (node (node (lf 253975) (lf 864776896402423836) (lf 253975) (lf 253975)) (node (lf 9445602264933595545760) (lf 1026920777310224438) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 136904835899593) (lf 16846225592) (lf 136904835899593) (lf 136904835899593)) (node (lf 3408241) (lf 855785094605422618) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1368199) (lf 136347495235595) (lf 114362364133444) (lf 1368199)) (node (lf 22542605918217) (lf 1116998268757737512) (lf 22542605918217) (lf 22542605918217)) (node (lf 58829979623499) (lf 1035937872303800392) (lf 58829979623499) (lf 58829979623499)) (node (lf 7986667575) (lf 747672310840082440) (lf 7986667575) (lf 7986667575))) (node (node (lf 7600842271574581133446) (lf 105562176700480) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4362412049) (lf 900814489246040108) (lf 4362412049) (lf 4362412049)) (node (lf 1720516) (lf 1130488177992351752) (lf 1720516) (lf 1720516)) (node (lf 3326223) (lf 7010483400919983849484) (lf 3326223) (lf 3326223))) (node (node (lf 101165137297544) (lf 774704900767809564) (lf 101165137297544) (lf 101165137297544)) (node (lf 9224227824150620029098) (lf 123151745499188) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7181459491) (lf 1130514567479771162) (lf 7181459491) (lf 7181459491)) (node (lf 3227973) (lf 6125057705276382412822) (lf 3227973) (lf 3227973))) (node (node (lf 10625756950164884652048) (lf 9150503880653881835548) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13624729795) (lf 864793390150582330) (lf 13624729795) (lf 13624729795)) (node (lf 7315742765) (lf 138002265997386) (lf 7315742765) (lf 7315742765)) (node (lf 3187075) (lf 936856485370560544) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1106053) (lf 819740903416971292) (lf 101166076330020) (lf 1106053)) (node (lf 3422904355) (lf 900814488306286632) (lf 3422904355) (lf 3422904355)) (node (lf 15369609413) (lf 1026922976736215098) (lf 15369609413) (lf 15369609413)) (node (lf 7449960551) (lf 6051198663690790535176) (lf 7449960551) (lf 7449960551))) (node (node (lf 1400971) (lf 100064886702132) (lf 882809986475393086) (lf 1400971)) (node (lf 3020251149) (lf 123151745499176) (lf 3020251149) (lf 3020251149)) (node (lf 112713566560397) (lf 112157300310092) (lf 112713566560397) (lf 112713566560397)) (node (lf 893021) (lf 936856483759947784) (lf 893021) (lf 893021))) (node (node (lf 10134659219) (lf 1008918476045942860) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 8412724198492798189612) (lf 1499191) (lf 1499191)) (node (lf 6241869899) (lf 1130493675819008012) (lf 6241869899) (lf 6241869899)) (node (lf 3195173) (lf 127555697999884) (lf 3195173) (lf 3195173))) (node (node (lf 18143888236557) (lf 8412490002516081475612) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638576148511) (lf 9150422830154240180278) (lf 34638576148511) (lf 34638576148511)) (node (lf 1044961022799544484) (lf 1130507971080994852) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3342681) (lf 936853186164539414) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1089541) (lf 94567060045864) (lf 101166210547750) (lf 1089541)) (node (lf 55528894308389) (lf 125351036878888) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486430125394151096454) (lf 8486421113790339317824) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 974899) (lf 7305586267904576503816) (lf 974899) (lf 974899))) (node (node (lf 7526974222789667537028) (lf 837769595577647158) (lf 936859786455629894) (lf 7526974222789667537028)) (node (lf 1062952877763674276) (lf 94564040212524) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 909391) (lf 1035953265466703958) (lf 909391) (lf 909391)) (node (lf 141303889002688) (lf 5903624713299868942348) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1220755) (lf 136348502523990) (lf 1220755) (lf 1220755)) (node (lf 105015642841255) (lf 102260621656116) (lf 105015642841255) (lf 105015642841255)) (node (lf 794711) (lf 1130507970007253012) (lf 794711) (lf 794711)) (node (lf 3211569) (lf 936836693355659284) (lf 3211569) (lf 3211569))) (node (node (lf 846764701413228684) (lf 8412535038512355262492) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1581121) (lf 900819988146356278) (lf 1581121) (lf 1581121)) (node (lf 131407143526599) (lf 1130511270018580522) (lf 131407143526599) (lf 131407143526599)) (node (lf 3359079) (lf 7010483408616565243930) (lf 3359079) (lf 3359079)))) (node (node (node (lf 11074117765) (lf 112159246352424) (lf 127554489614374) (lf 11074117765)) (node (lf 88859811084653856798556166) (lf 102260353220648) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128106595147913) (lf 9150593972437638709312) (lf 128106595147913) (lf 128106595147913)) (node (lf 991349) (lf 720650713075810312) (lf 991349) (lf 991349))) (node (node (lf 1302673) (lf 918836587893719098) (lf 1302673) (lf 1302673)) (node (lf 11745452199) (lf 7527109346167288709164) (lf 11745452199) (lf 11745452199)) (node (lf 8265082710607389065360) (lf 1035951066711900256) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3260681) (lf 7305586270103599759372) (lf 3260681) (lf 3260681))) (node (node (lf 10134659209) (lf 123152416636939) (lf 10134659209) (lf 10134659209)) (node (lf 136352328261814) (lf 109958276907060) (lf 136352328261814) (lf 136352328261814)) (node (lf 141302345375905) (lf 138002669158422) (lf 141302345375905) (lf 141302345375905)) (node (lf 3522875) (lf 127557308678164) (lf 3522875) (lf 3522875))) (node (node (lf 12819112095) (lf 7527172387765978988572) (lf 12819112095) (lf 12819112095)) (node (lf 1597507) (lf 8486511180285328752694) (lf 1597507) (lf 1597507)) (node (lf 136355080077512) (lf 1130514569895690302) (lf 136355080077512) (lf 136355080077512)) (node (lf 3359091) (lf 936856484967907354) (lf 3359091) (lf 3359091)))) (node (node (node (lf 40134926016521) (lf 837764098019508268) (lf 909835988728627270) (lf 40134926016521)) (node (lf 1400875) (lf 1008916274136809512) (lf 1400875) (lf 1400875)) (node (lf 99740291179273090748661770) (lf 1026930672914874440) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136356019617974) (lf 765686709349597192) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 139277) (lf 1035933476472012864) (lf 139277) (lf 139277)) (node (lf 11215908652483279650832) (lf 900814490588217388) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 1605780) (lf 1130496974085505032) (lf 1605780) (lf 1605780)) (node (lf 3162391) (lf 7305649320498383061004) (lf 3162391) (lf 3162391))) (node (node (lf 32437539397651) (lf 864776894657396764) (lf 32437539397651) (lf 32437539397651)) (node (lf 9224227823600260169882) (lf 136347495645236) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15504007363) (lf 1130534358689366042) (lf 15504007363) (lf 15504007363)) (node (lf 3227975) (lf 936838892513165334) (lf 3227975) (lf 3227975))) (node (node (lf 12953329823) (lf 1008892084881145884) (lf 12953329823) (lf 12953329823)) (node (lf 15235375299) (lf 900822186095870010) (lf 15235375299) (lf 15235375299)) (node (lf 7315693645) (lf 138004682899566) (lf 7315693645) (lf 7315693645)) (node (lf 3416479) (lf 127557308776480) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 155653) (lf 3359103) (lf 936839992964333604) (lf 155653)) (node (lf 15100813469) (lf 8412724189696705167388) (lf 15100813469) (lf 15100813469)) (node (lf 11953832472922519257092) (lf 8265060181606887161914) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15906480301) (lf 5534653800828964536328) (lf 15906480301) (lf 15906480301))) (node (node (lf 9740205152083120300038) (lf 94567060389932) (lf 114362766786634) (lf 9740205152083120300038)) (node (lf 96218878664867) (lf 1008918473160097832) (lf 96218878664867) (lf 96218878664867)) (node (lf 113263389532298) (lf 1026930673317609544) (lf 113263389532298) (lf 113263389532298)) (node (lf 206716307144792) (lf 114361558433800) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 10805715085) (lf 109960223178824) (lf 10805715085) (lf 10805715085)) (node (lf 3959873587) (lf 9150503889449974857772) (lf 3959873587) (lf 3959873587)) (node (lf 5839052823) (lf 1130514566271811592) (lf 5839052823) (lf 5839052823)) (node (lf 3326231) (lf 7453232280287582666764) (lf 3326231) (lf 3326231))) (node (node (lf 85232590957989897477251082) (lf 1008892084880736284) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953559197) (lf 125351439925300) (lf 12953559197) (lf 12953559197)) (node (lf 13134604257418382426180) (lf 1130507970812559392) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3162443) (lf 747680007421476886) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1138823) (lf 85770967367708) (lf 936857585150640164) (lf 1138823)) (node (lf 11476983971) (lf 1026915279751708712) (lf 11476983971) (lf 11476983971)) (node (lf 1630279) (lf 900825484362317888) (lf 1630279) (lf 1630279)) (node (lf 16040902830) (lf 7305577260705321746440) (lf 16040902830) (lf 16040902830))) (node (node (lf 80999653353768227677749252) (lf 112159514787892) (lf 114361960693822) (lf 80999653353768227677749252)) (node (lf 3020201997) (lf 1026943867054456872) (lf 3020201997) (lf 3020201997)) (node (lf 1062963875027697860) (lf 1026932872340865100) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2105581) (lf 1044943974328483848) (lf 2105581) (lf 2105581))) (node (node (lf 12013723795) (lf 9060434006) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503578646) (lf 1116987273641803820) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12765561280206010400794) (lf 1130511268005314572) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3260711) (lf 114358605250572) (lf 3260711) (lf 3260711))) (node (node (lf 51129505521685) (lf 85767678754844) (lf 51129505521685) (lf 51129505521685)) (node (lf 106115691405471) (lf 8265006136212335362102) (lf 106115691405471) (lf 106115691405471)) (node (lf 13208400242012121219142) (lf 138001058676774) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3277149) (lf 882787996242837526) (lf 3277149) (lf 3277149)))) (node (node (node (lf 1409392645) (lf 3489988619) (lf 1044939578295173158) (lf 1409392645)) (node (lf 125905692565667) (lf 900819985864507432) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166964805) (lf 1026926274868330560) (lf 48933166964805) (lf 48933166964805)) (node (lf 2056439) (lf 8781325793804024987656) (lf 2056439) (lf 2056439))) (node (node (lf 253969) (lf 100064886964278) (lf 1071971073811923014) (lf 253969)) (node (lf 1433647) (lf 6863008545114027376684) (lf 1433647) (lf 1433647)) (node (lf 16040714443) (lf 1026943867054456922) (lf 16040714443) (lf 16040714443)) (node (lf 3252619) (lf 7010429357724455305228) (lf 3252619) (lf 3252619))) (node (node (lf 10537312389) (lf 125351037190155) (lf 10537312389) (lf 10537312389)) (node (lf 135802505322647) (lf 1008911876090232884) (lf 135802505322647) (lf 135802505322647)) (node (lf 745551) (lf 1130534358286712852) (lf 745551) (lf 745551)) (node (lf 3391797) (lf 936839991890591764) (lf 3391797) (lf 3391797))) (node (node (lf 2214846487) (lf 837755298638151708) (lf 2214846487) (lf 2214846487)) (node (lf 106115691389089) (lf 8412634131997808754742) (lf 106115691389089) (lf 106115691389089)) (node (lf 8781695141208057757862) (lf 1130534359763107882) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3391851) (lf 7010501423015074758682) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1105927) (lf 125353654517800) (lf 8781541985277836836906) (lf 1105927)) (node (lf 127005875364007) (lf 900825483422728232) (lf 127005875364007) (lf 127005875364007)) (node (lf 1044949476249747652) (lf 918844280918343752) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 8121147479) (lf 7305649318299359805448) (lf 8121147479) (lf 8121147479))) (node (node (lf 1695883) (lf 1026922978950807610) (lf 1695883) (lf 1695883)) (node (lf 16040583343) (lf 864785692495446060) (lf 16040583343) (lf 16040583343)) (node (lf 1728595) (lf 137998776573974) (lf 1728595) (lf 1728595)) (node (lf 3244301) (lf 6272586616372495335436) (lf 3244301) (lf 3244301))) (node (node (lf 10805747849) (lf 125353654567012) (lf 10805747849) (lf 10805747849)) (node (lf 1414164371814629418) (lf 1117004865827602484) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 140752589553824) (lf 1130494776270176282) (lf 140752589553824) (lf 140752589553824)) (node (lf 3375425) (lf 828747003898052630) (lf 3375425) (lf 3375425))) (node (node (lf 1318945) (lf 900805694495195164) (lf 1318945) (lf 1318945)) (node (lf 6644359235) (lf 7379562422871689527354) (lf 6644359235) (lf 6644359235)) (node (lf 13355938164705535475754) (lf 138002669535300) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3375481) (lf 828753601639006240) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 155659) (lf 3473791) (lf 7010528450110397169700) (lf 155659)) (node (lf 15100813457) (lf 1026906484061798428) (lf 15100813457) (lf 15100813457)) (node (lf 125907840311491) (lf 102261695627322) (lf 125907840311491) (lf 125907840311491)) (node (lf 909419) (lf 828739306377019400) (lf 909419) (lf 909419))) (node (node (lf 1138699) (lf 1008900880973791243) (lf 15570960568) (lf 1138699)) (node (lf 6862972516324592599178) (lf 1117004865827602472) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 51132458688581) (lf 1008918473160179788) (lf 51132458688581) (lf 51132458688581)) (node (lf 140754200477928) (lf 7231979435594699227144) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 14027071633) (lf 1035937874518523976) (lf 14027071633) (lf 14027071633)) (node (lf 12550824099) (lf 1035922479141011500) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769417) (lf 138004279656456) (lf 66526963769417) (lf 66526963769417)) (node (lf 3277083) (lf 7305676342096147333132) (lf 3277083) (lf 3277083))) (node (node (lf 6862900449933387776138) (lf 774704901304713244) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738356244535) (lf 7527109351664846848054) (lf 35738356244535) (lf 35738356244535)) (node (lf 13134604257418382180388) (lf 138002669240352) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3293515) (lf 855785094336987158) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1204363) (lf 1026906486007955484) (lf 828755801064947750) (lf 1204363)) (node (lf 15235113123) (lf 100059182432296) (lf 15235113123) (lf 15235113123)) (node (lf 98531217785703672605851654) (lf 8486403099391829803072) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407076245678) (lf 5682272789415183171592) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 112710479126669) (lf 123154362794036) (lf 936857587298123844) (lf 112710479126669)) (node (lf 95119232770189) (lf 125351439925288) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062963875027648652) (lf 126450683035734) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 974959) (lf 114358336815112) (lf 974959) (lf 974959))) (node (node (lf 7748434236364146507923) (lf 123154631229526) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 918834384642424884) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510321741) (lf 1130534357749841932) (lf 6510321741) (lf 6510321741)) (node (lf 3522857) (lf 675621313871790100) (lf 3522857) (lf 3522857))) (node (node (lf 88521223397525) (lf 1116978477548339228) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015911309471) (lf 9150449851752004452406) (lf 105015911309471) (lf 105015911309471)) (node (lf 128108608643239) (lf 1130514568285077542) (lf 128108608643239) (lf 128108608643239)) (node (lf 3490145) (lf 1044943975268007958) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630683653) (lf 100059182333963) (lf 936857585284857894) (lf 4630683653)) (node (lf 1026915284114751620) (lf 1008906378532012072) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1477229061188665412) (lf 1008911876090445888) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 2056419) (lf 7010456377123196321800) (lf 2056419) (lf 2056419))) (node (node (lf 385035) (lf 1008906381418037302) (lf 15570960472) (lf 385035)) (node (lf 909359) (lf 819749696221659180) (lf 909359) (lf 909359)) (node (lf 123709085573325) (lf 125351439925338) (lf 123709085573325) (lf 123709085573325)) (node (lf 3416479) (lf 936830095748923404) (lf 3416479) (lf 3416479))) (node (node (lf 10256777044239291965446) (lf 9329000538) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9076626847213796245654) (lf 1116998268757737524) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12913153246644708950046) (lf 1130494776001740822) (lf 12913153246644708950046) (lf 12913153246644708950046)) (node (lf 3359031) (lf 127555698065428) (lf 3359031) (lf 3359031))) (node (node (lf 4228112411) (lf 7379562406379015110684) (lf 4228112411) (lf 4228112411)) (node (lf 141300197695649) (lf 100062672371766) (lf 141300197695649) (lf 141300197695649)) (node (lf 136904835916005) (lf 13960151157) (lf 136904835916005) (lf 136904835916005)) (node (lf 3539307) (lf 828753601236353050) (lf 3539307) (lf 3539307)))) (node (node (node (lf 581639) (lf 9060565032) (lf 104465953390654) (lf 581639)) (node (lf 1035927981531652230) (lf 1008911876090232872) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1044949476249747592) (lf 109957203279944) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 974903) (lf 828753600028393480) (lf 974903) (lf 974903))) (node (node (lf 1433759) (lf 1116994971498381370) (lf 1433759) (lf 1433759)) (node (lf 368681) (lf 864785693569187884) (lf 368681) (lf 368681)) (node (lf 1728707) (lf 1130480481410842632) (lf 1728707) (lf 1728707)) (node (lf 3244303) (lf 936833394283855884) (lf 3244303) (lf 3244303))) (node (node (lf 828750302433935496) (lf 1117019160485757030) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 105015911276699) (lf 126450683002932) (lf 105015911276699) (lf 105015911276699)) (node (lf 6778806339) (lf 1130507970409906202) (lf 6778806339) (lf 6778806339)) (node (lf 3547567) (lf 936836693489877014) (lf 3547567) (lf 3547567))) (node (node (lf 53328528777233) (lf 8412634117704157593628) (lf 53328528777233) (lf 53328528777233)) (node (lf 13624713411) (lf 8265006138411358617658) (lf 13624713411) (lf 13624713411)) (node (lf 893035) (lf 138004280164422) (lf 893035) (lf 893035)) (node (lf 3473785) (lf 127555698163744) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 548883) (lf 85771235426332) (lf 855785095276511268) (lf 548883)) (node (lf 2617548835) (lf 819749693805658152) (lf 2617548835) (lf 2617548835)) (node (lf 112713432342661) (lf 102261695660090) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449927727) (lf 630578720528236552) (lf 7449927727) (lf 7449927727))) (node (node (lf 614411) (lf 94567328989228) (lf 130857454469230) (lf 614411)) (node (lf 837765199679471754) (lf 126450683002920) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12249124504285601103884) (lf 1008918473160212556) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 140754200363192) (lf 1044939576281907208) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 1812111379) (lf 112159246434380) (lf 1812111379) (lf 1812111379)) (node (lf 1387172460461703188) (lf 1026915279752085548) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1549304248486510664) (lf 1130485979237498892) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3244321) (lf 891813890684928012) (lf 3244321) (lf 3244321))) (node (node (lf 837756402512576650) (lf 774704903586414620) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4362592303) (lf 8412553067204515938358) (lf 4362592303) (lf 4362592303)) (node (lf 128108474179749) (lf 1130494776941264932) (lf 128108474179749) (lf 128108474179749)) (node (lf 3490125) (lf 127555698081814) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597587) (lf 1116978477548142603) (lf 891813892429758502) (lf 1597587)) (node (lf 55528894275619) (lf 5771788328) (lf 55528894275619) (lf 55528894275619)) (node (lf 113812943986883) (lf 918839883140268096) (lf 113812943986883) (lf 113812943986883)) (node (lf 958563) (lf 828744803935240200) (lf 958563) (lf 958563))) (node (node (lf 112711552835717) (lf 136348502523956) (lf 127557309071428) (lf 112711552835717)) (node (lf 103915460010125) (lf 864785690750517292) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449731147) (lf 1035951066443415638) (lf 7449731147) (lf 7449731147)) (node (lf 17249018081) (lf 1071931485487562760) (lf 17249018081) (lf 17249018081))) (node (node (lf 1243008891726479364) (lf 126453166162006) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 101717107859607) (lf 1026920777309929524) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510305367) (lf 1130493676355878932) (lf 6510305367) (lf 6510305367)) (node (lf 3309867) (lf 936833394820726804) (lf 3309867) (lf 3309867))) (node (node (lf 103914654638221) (lf 7527091322972686172188) (lf 103914654638221) (lf 103914654638221)) (node (lf 864796144299262110) (lf 8265042165009354391606) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 135805324288199) (lf 1130534359494672422) (lf 135805324288199) (lf 135805324288199)) (node (lf 3424613) (lf 1071984264730230806) (lf 3424613) (lf 3424613)))) (node (node (node (lf 11074084997) (lf 105557411561483) (lf 114360350081062) (lf 11074084997)) (node (lf 30239321546787) (lf 1116992771199516712) (lf 30239321546787) (lf 30239321546787)) (node (lf 110514274869385) (lf 1116998268757950528) (lf 110514274869385) (lf 110514274869385)) (node (lf 1859763) (lf 1044919785072312328) (lf 1859763) (lf 1859763))) (node (node (lf 81605370723245044590002182) (lf 1116992772475125814) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 9150404810258172526636) (lf 4228243495) (lf 4228243495)) (node (lf 123709085556881) (lf 136347495776346) (lf 123709085556881) (lf 123709085556881)) (node (lf 3178761) (lf 5682272791614206427148) (lf 3178761) (lf 3178761))) (node (node (lf 100615985488019) (lf 1026943869403299936) (lf 100615985488019) (lf 100615985488019)) (node (lf 136902151184567) (lf 1008916274136809524) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510288929) (lf 1130511268676403222) (lf 6510288929) (lf 6510288929)) (node (lf 3391803) (lf 891794095985967124) (lf 3391803) (lf 3391803))) (node (node (lf 516127) (lf 8265006121918684200988) (lf 516127) (lf 516127)) (node (lf 1153027620231151776) (lf 100062672404534) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 136355080093924) (lf 138004682702958) (lf 136355080093924) (lf 136355080093924)) (node (lf 3441009) (lf 891813891624452122) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1630343) (lf 136348770959400) (lf 107764488273988) (lf 1630343)) (node (lf 2751782921) (lf 918844280247222312) (lf 2751782921) (lf 2751782921)) (node (lf 58829979639883) (lf 109958277021768) (lf 58829979639883) (lf 58829979639883)) (node (lf 16712130791) (lf 1044926382142177288) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187857) (lf 105559156588555) (lf 1187857) (lf 1187857)) (node (lf 532521) (lf 900814489514475564) (lf 532521) (lf 532521)) (node (lf 1720468) (lf 1130491476527284232) (lf 1720468) (lf 1720468)) (node (lf 3178773) (lf 936836692818788364) (lf 3178773) (lf 3178773))) (node (node (lf 101165808402568) (lf 85765396955164) (lf 101165808402568) (lf 101165808402568)) (node (lf 9224227824150620029082) (lf 125351037190196) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15504023779) (lf 138002669191194) (lf 15504023779) (lf 15504023779)) (node (lf 3342661) (lf 6272631657866327261206) (lf 3342661) (lf 3342661))) (node (node (lf 10625756967207516225552) (lf 85767947468828) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14161600707) (lf 9150449853951027707962) (lf 14161600707) (lf 14161600707)) (node (lf 893029) (lf 1130534361910591562) (lf 893029) (lf 893029)) (node (lf 3219847) (lf 936857584882204704) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138821) (lf 837755301926486044) (lf 127555698196516) (lf 1138821)) (node (lf 11208532131) (lf 918828887084204072) (lf 11208532131) (lf 11208532131)) (node (lf 13758931077) (lf 9150611983537613340730) (lf 13758931077) (lf 13758931077)) (node (lf 7449960527) (lf 6124985639985762959368) (lf 7449960527) (lf 7449960527))) (node (node (lf 1663115) (lf 102263909990452) (lf 936857586895470654) (lf 1663115)) (node (lf 7315234859) (lf 125351037190184) (lf 7315234859) (lf 7315234859)) (node (lf 130306155323589) (lf 1117004865827717196) (lf 130306155323589) (lf 130306155323589)) (node (lf 208914994790492) (lf 1044942874816839688) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 10403094675) (lf 1026932874287022156) (lf 10403094675) (lf 10403094675)) (node (lf 30239992635415) (lf 1008900881645305900) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241869851) (lf 1130494775330652172) (lf 6241869851) (lf 6241869851)) (node (lf 3309861) (lf 7453340366678639755276) (lf 3309861) (lf 3309861))) (node (node (lf 51129505521691) (lf 774704904928591900) (lf 51129505521691) (lf 51129505521691)) (node (lf 4228341815) (lf 7379562420672666271798) (lf 4228341815) (lf 4228341815)) (node (lf 1062975421309026468) (lf 1130514568150859812) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3359067) (lf 855766398478565398) (lf 3359067) (lf 3359067)))) (node (node (node (lf 872488965) (lf 94560953106443) (lf 127555698212902) (lf 872488965)) (node (lf 29140078338053) (lf 126450682724392) (lf 29140078338053) (lf 29140078338053)) (node (lf 1035937878814244998) (lf 918839884214009920) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 811091) (lf 7453160220494521352200) (lf 811091) (lf 811091))) (node (node (lf 7527046280383705464964) (lf 864791193073483830) (lf 1044946177512521798) (lf 7527046280383705464964)) (node (lf 1062944631225090188) (lf 1008900880973856812) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027448523) (lf 125351439925334) (lf 14027448523) (lf 14027448523)) (node (lf 3162371) (lf 6051198665889813790732) (lf 3162371) (lf 3162371))) (node (node (lf 10537312403) (lf 136347495612427) (lf 10537312403) (lf 10537312403)) (node (lf 105015642841239) (lf 900825483422728244) (lf 105015642841239) (lf 105015642841239)) (node (lf 794703) (lf 1130514567077117972) (lf 794703) (lf 794703)) (node (lf 3244337) (lf 6125057704176870785044) (lf 3244337) (lf 3244337))) (node (node (lf 846763051944411276) (lf 819740901202378780) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362592289) (lf 9150485880549023481910) (lf 4362592289) (lf 4362592289)) (node (lf 135805726941383) (lf 1130512369530224682) (lf 135805726941383) (lf 135805726941383)) (node (lf 3408231) (lf 936836693758312474) (lf 3408231) (lf 3408231)))) (node (node (node (lf 13221601413) (lf 112159514787880) (lf 855785095679164458) (lf 13221601413)) (node (lf 88859811120685952419553286) (lf 102260621656104) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 128107132035269) (lf 1026926275271098432) (lf 128107132035269) (lf 128107132035269)) (node (lf 958565) (lf 6272631650169745866760) (lf 958565) (lf 958565))) (node (node (lf 1433745) (lf 102260353220619) (lf 1433745) (lf 1433745)) (node (lf 12819226795) (lf 837764094731173932) (lf 12819226795) (lf 12819226795)) (node (lf 941365585509941392) (lf 1117015860944126048) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3293449) (lf 7453160222693544607756) (lf 3293449) (lf 3293449))) (node (node (lf 12416376981) (lf 1117015861950873696) (lf 12416376981) (lf 12416376981)) (node (lf 1531963) (lf 112156226453556) (lf 1531963) (lf 1531963)) (node (lf 17181712592) (lf 137998776336406) (lf 17181712592) (lf 17181712592)) (node (lf 3244351) (lf 1071971070456479764) (lf 3244351) (lf 3244351))) (node (node (lf 10671579287) (lf 900805693153017884) (lf 10671579287) (lf 10671579287)) (node (lf 4765294659) (lf 1008906379203444790) (lf 4765294659) (lf 4765294659)) (node (lf 59930564976683) (lf 138002669486142) (lf 59930564976683) (lf 59930564976683)) (node (lf 3391859) (lf 936857584479551514) (lf 3391859) (lf 3391859)))) (node (node (node (lf 9740061023700435124228) (lf 864785690750451723) (lf 114362498351174) (lf 9740061023700435124228)) (node (lf 58827831877675) (lf 109958276907048) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291233317385855918090) (lf 109958277054536) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2039929) (lf 855785093397463048) (lf 2039929) (lf 2039929))) (node (node (lf 2214731785) (lf 105560230330375) (lf 2214731785) (lf 2214731785)) (node (lf 1466419) (lf 918828888023990316) (lf 1466419) (lf 1466419)) (node (lf 5973401671) (lf 138001058430984) (lf 5973401671) (lf 5973401671)) (node (lf 3211543) (lf 738667310608580620) (lf 3211543) (lf 3211543))) (node (node (lf 50031738724379) (lf 900805692213231644) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953559227) (lf 1026943867054456884) (lf 12953559227) (lf 12953559227)) (node (lf 15504007331) (lf 1130493677161185312) (lf 15504007331) (lf 15504007331)) (node (lf 3260743) (lf 738672808166719510) (lf 3260743) (lf 3260743))) (node (node (lf 15100813471) (lf 1026906483659063324) (lf 15100813471) (lf 15100813471)) (node (lf 8338874188302428700867) (lf 8265042167208377647162) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7315693613) (lf 16846225496) (lf 7315693613) (lf 7315693613)) (node (lf 3441021) (lf 6272640672762163413028) (lf 3441021) (lf 3441021)))))) (node (node (node (node (node (lf 286725) (lf 3383707) (lf 747687704002871332) (lf 286725)) (node (lf 106113677893777) (lf 8486511165991677591580) (lf 106113677893777) (lf 106113677893777)) (node (lf 97926681079912863791333380) (lf 918836585679126586) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307430383788) (lf 6051162634893771505672) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 13490004101) (lf 94563771711499) (lf 111063023157322) (lf 13490004101)) (node (lf 102816082665643) (lf 1026932871938015272) (lf 102816082665643) (lf 102816082665643)) (node (lf 112163810721930) (lf 9150611991234194735176) (lf 112163810721930) (lf 112163810721930)) (node (lf 141303956299961) (lf 101164197281800) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 14026940557) (lf 109960491647048) (lf 14026940557) (lf 14026940557)) (node (lf 12550856883) (lf 94564040491052) (lf 12550856883) (lf 12550856883)) (node (lf 53332287348809) (lf 138002669043720) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162395) (lf 936839991353720844) (lf 3162395) (lf 3162395))) (node (node (lf 85232590957989897410068490) (lf 1026906483658653724) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12684992669) (lf 1117018059967332404) (lf 12684992669) (lf 12684992669)) (node (lf 13134604257418382426148) (lf 1130511269347491872) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3195211) (lf 1044926383081701398) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1204359) (lf 85767678558219) (lf 114360215863332) (lf 1204359)) (node (lf 12013854883) (lf 1035922479140667432) (lf 12013854883) (lf 12013854883)) (node (lf 56630151028807) (lf 900825484630753344) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407076245678) (lf 936830095480487944) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 81000833945388945089052676) (lf 9060401204) (lf 127557309022270) (lf 81000833945388945089052676)) (node (lf 7315234853) (lf 1035951066443415592) (lf 7315234853) (lf 7315234853)) (node (lf 936861435992506508) (lf 1117004865827848268) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2105533) (lf 936859782294880264) (lf 2105533) (lf 2105533))) (node (node (lf 14161207443) (lf 9328869462) (lf 14161207443) (lf 14161207443)) (node (lf 11437512780695877238806) (lf 837769590141796404) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510321755) (lf 1130512367516958732) (lf 6510321755) (lf 6510321755)) (node (lf 3309863) (lf 5682272796012252938260) (lf 3309863) (lf 3309863))) (node (node (lf 10478164982626875818004) (lf 85767947190300) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 106115691372719) (lf 8412580088802280210486) (lf 106115691372719) (lf 106115691372719)) (node (lf 13208400242012121219110) (lf 1130507971215212582) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3277151) (lf 7453376400973216923670) (lf 3277151) (lf 3277151)))) (node (node (node (lf 2483134469) (lf 9328558120) (lf 7305793449980110340134) (lf 2483134469)) (node (lf 125905692565637) (lf 918834384642424872) (lf 125905692565637) (lf 125905692565637)) (node (lf 40136939708425) (lf 1035933474257289280) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023651) (lf 6051225685288554807304) (lf 2023651) (lf 2023651))) (node (node (lf 385041) (lf 100064886997046) (lf 127556637098054) (lf 385041)) (node (lf 385067) (lf 7084369473998944649260) (lf 385067) (lf 385067)) (node (lf 16040714439) (lf 1035951066443415642) (lf 16040714439) (lf 16040714439)) (node (lf 3285391) (lf 7231790286609372577804) (lf 3285391) (lf 3285391))) (node (node (lf 1237015) (lf 125353654517850) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 1026926274868150324) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 745503) (lf 1130488178931875862) (lf 745503) (lf 745503)) (node (lf 3424565) (lf 747678907909849108) (lf 3424565) (lf 3424565))) (node (node (lf 4228128799) (lf 8264979100320919928860) (lf 4228128799) (lf 4228128799)) (node (lf 141300197744825) (lf 918834386655871030) (lf 141300197744825) (lf 141300197744825)) (node (lf 9076843046387410583718) (lf 138001461477438) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3441003) (lf 7305649328194964455450) (lf 3441003) (lf 3441003)))) (node (node (node (lf 73735) (lf 126452897726504) (lf 882809992917844030) (lf 73735)) (node (lf 819750800901554310) (lf 918839882200645672) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 936859236700815496) (lf 918844281186779208) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 8121147447) (lf 936838891573641224) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302663) (lf 102263910383674) (lf 1302663) (lf 1302663)) (node (lf 4362461225) (lf 8265006130714777223212) (lf 4362461225) (lf 4362461225)) (node (lf 6107619411) (lf 137999716098084) (lf 6107619411) (lf 6107619411)) (node (lf 3260685) (lf 828747003226963980) (lf 3260685) (lf 3260685))) (node (node (lf 12416458901) (lf 1117018059967332363) (lf 12416458901) (lf 12416458901)) (node (lf 1414164371814629402) (lf 6040502324) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1859683) (lf 765696606900404250) (lf 1859683) (lf 1859683)) (node (lf 3408193) (lf 7010456384819777716246) (lf 3408193) (lf 3408193))) (node (node (lf 35736342749213) (lf 918820091662532636) (lf 35736342749213) (lf 35736342749213)) (node (lf 5570650179) (lf 7527136375461634375738) (lf 5570650179) (lf 5570650179)) (node (lf 13355938164705535279146) (lf 1130534361507938372) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3408249) (lf 936842191719186464) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 286731) (lf 3539327) (lf 7305676355290286866468) (lf 286731)) (node (lf 15101075617) (lf 9150611967044938924060) (lf 15101075617) (lf 15101075617)) (node (lf 15369543875) (lf 1008908577555562554) (lf 15369543875) (lf 15369543875)) (node (lf 7449960527) (lf 7231754255613330292744) (lf 7449960527) (lf 7449960527))) (node (node (lf 106507) (lf 1008900883859898412) (lf 130855843856494) (lf 106507)) (node (lf 783720904639398026) (lf 6040502312) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 42336231399437) (lf 1026932871938097228) (lf 42336231399437) (lf 42336231399437)) (node (lf 1153058410315186360) (lf 7305766411889671651336) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 936836693155217544) (lf 109960223342664) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 12550824083) (lf 94565114232876) (lf 12550824083) (lf 12550824083)) (node (lf 12691900407449987498056) (lf 1130534357481406472) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3490077) (lf 7453250294686092181516) (lf 3490077) (lf 3490077))) (node (node (lf 711654513434574986) (lf 6715389547731715719196) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 35738356244511) (lf 837769592020877366) (lf 35738356244511) (lf 35738356244511)) (node (lf 128108474425541) (lf 137999447425056) (lf 128108474425541) (lf 128108474425541)) (node (lf 3375437) (lf 891813891356016662) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1335435) (lf 1026906486276390940) (lf 936842192121839654) (lf 1335435)) (node (lf 8338730055520019054755) (lf 105557411659816) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821732469624815622) (lf 900825485704495168) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909421) (lf 6051207670890045292552) (lf 909421) (lf 909421))) (node (node (lf 112711552868493) (lf 125353386082356) (lf 1044943978355015748) (lf 112711552868493)) (node (lf 130303739125925) (lf 1117018059967332392) (lf 130303739125925) (lf 130303739125925)) (node (lf 1695823) (lf 7114276950) (lf 1695823) (lf 1695823)) (node (lf 974911) (lf 127557308579848) (lf 974911) (lf 974911))) (node (node (lf 1220629) (lf 125353386082390) (lf 1220629) (lf 1220629)) (node (lf 105015777091751) (lf 100061329932340) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510321693) (lf 1130485979774369812) (lf 6510321693) (lf 6510321693)) (node (lf 3162411) (lf 6125012668180596998164) (lf 3162411) (lf 3162411))) (node (node (lf 88521223397517) (lf 6863008536317934354460) (lf 88521223397517) (lf 88521223397517)) (node (lf 7084410014100092207262) (lf 7527172402059630149686) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 135805726957799) (lf 138002669289510) (lf 135805726957799) (lf 135805726957799)) (node (lf 3514795) (lf 114359276339222) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630814725) (lf 100064886702120) (lf 891803991590617126) (lf 4630814725)) (node (lf 125355399856260) (lf 1026920777309929512) (lf 125355399856260) (lf 125355399856260)) (node (lf 1477229061188648968) (lf 1026926274868363328) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 2056403) (lf 7305604282303086018568) (lf 2056403) (lf 2056403))) (node (node (lf 385055) (lf 100064887128118) (lf 130855843250264) (lf 385055)) (node (lf 3154468903) (lf 8264961094718503436332) (lf 3154468903) (lf 3154468903)) (node (lf 123709085573321) (lf 1117018059967332442) (lf 123709085573321) (lf 123709085573321)) (node (lf 3449251) (lf 666609716570521612) (lf 3449251) (lf 3449251))) (node (node (lf 84023517546408279781031942) (lf 136347495645191) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651826838) (lf 918844280247222324) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843297) (lf 1130496975025029142) (lf 1843297) (lf 1843297)) (node (lf 3408183) (lf 7305766418486741418004) (lf 3408183) (lf 3408183))) (node (node (lf 253979) (lf 7527136358968959959068) (lf 253979) (lf 253979)) (node (lf 869299194305118368) (lf 1116992771199778870) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 128108608659657) (lf 16846028984) (lf 128108608659657) (lf 128108608659657)) (node (lf 3285391) (lf 828755800259641370) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1122439) (lf 9329000488) (lf 1071961177267748926) (lf 1122439)) (node (lf 8486322024707295297670) (lf 1026926274868150312) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1044949476249731208) (lf 1008916274136924232) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7986798679) (lf 7305658325498614562824) (lf 7986798679) (lf 7986798679))) (node (node (lf 1695903) (lf 105562176667712) (lf 1695903) (lf 1695903)) (node (lf 532525) (lf 9150449846254446313516) (lf 532525) (lf 532525)) (node (lf 1728659) (lf 1130484879457419272) (lf 1728659) (lf 1728659)) (node (lf 3260687) (lf 8781343810401557757964) (lf 3260687) (lf 3260687))) (node (node (lf 87970997764232) (lf 136347495776267) (lf 87970997764232) (lf 87970997764232)) (node (lf 105015911211163) (lf 7114244148) (lf 105015911211163) (lf 105015911211163)) (node (lf 7181492323) (lf 1130511268944838682) (lf 7181492323) (lf 7181492323)) (node (lf 3178821) (lf 720658409657204758) (lf 3178821) (lf 3178821))) (node (node (lf 53330676293661) (lf 8486421093999130017820) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161584323) (lf 8412580091001303466042) (lf 14161584323) (lf 14161584323)) (node (lf 7315742821) (lf 1130534361642156102) (lf 7315742821) (lf 7315742821)) (node (lf 3506553) (lf 936853186835628064) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 548899) (lf 774704907143184412) (lf 891813892295540772) (lf 548899)) (node (lf 2885984291) (lf 837764092583575592) (lf 2885984291) (lf 2885984291)) (node (lf 15369576645) (lf 1116994970223067194) (lf 15369576645) (lf 15369576645)) (node (lf 909391) (lf 8781280757807751200776) (lf 909391) (lf 909391))) (node (node (lf 1155211) (lf 1116987273641295883) (lf 7305793463174249873470) (lf 1155211)) (node (lf 1417261) (lf 7114244136) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 1026932871938129996) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056379) (lf 8781505937789120135176) (lf 2056379) (lf 2056379))) (node (node (lf 5570207763) (lf 112156226453515) (lf 5570207763) (lf 5570207763)) (node (lf 11363716796102272647188) (lf 94565114265644) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1549304248956297288) (lf 1130488178260787212) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3277089) (lf 909828289194442764) (lf 3277089) (lf 3277089))) (node (node (lf 1286173) (lf 774704903854850076) (lf 1286173) (lf 1286173)) (node (lf 4362592287) (lf 8486340043499488362550) (lf 4362592287) (lf 4362592287)) (node (lf 1062977070778040516) (lf 1130496975964553252) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3178841) (lf 1071957876451164182) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1597603) (lf 1116978478823964700) (lf 909828290939273254) (lf 1597603)) (node (lf 29140078370853) (lf 6040223784) (lf 29140078370853) (lf 29140078370853)) (node (lf 127007486189767) (lf 8265060184905422045248) (lf 127007486189767) (lf 127007486189767)) (node (lf 958547) (lf 7010438362724686807048) (lf 958547) (lf 958547))) (node (node (lf 112711552966797) (lf 136347495333899) (lf 1071971073677705284) (lf 112711552966797)) (node (lf 130303739076749) (lf 900814488306352172) (lf 130303739076749) (lf 130303739076749)) (node (lf 647239) (lf 123152416637014) (lf 647239) (lf 647239)) (node (lf 17249018049) (lf 5534689831825006821388) (lf 17249018049) (lf 17249018049))) (node (node (lf 10182836931262867980292) (lf 7114244107) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 135802102669479) (lf 864793387331960884) (lf 135802102669479) (lf 135802102669479)) (node (lf 794715) (lf 1130494775867523092) (lf 794715) (lf 794715)) (node (lf 3375405) (lf 6272613642368306118676) (lf 3375405) (lf 3375405))) (node (node (lf 720662262378037388) (lf 819740900128636956) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 864796144030826654) (lf 8412616117599299239990) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 135805324288167) (lf 138001058709546) (lf 135805324288167) (lf 135805324288167)) (node (lf 3457381) (lf 6125039693076896153626) (lf 3457381) (lf 3457381)))) (node (node (node (lf 13221568645) (lf 109960223064104) (lf 127557308825638) (lf 13221568645)) (node (lf 56628540153895) (lf 864793387331960872) (lf 56628540153895) (lf 56628540153895)) (node (lf 128107132035271) (lf 8412724209487914467392) (lf 128107132035271) (lf 128107132035271)) (node (lf 1728691) (lf 8781343808202534502408) (lf 1728691) (lf 1728691))) (node (node (lf 1187979) (lf 900822184887795723) (lf 1187979) (lf 1187979)) (node (lf 7449468967) (lf 7084387488397454164012) (lf 7449468967) (lf 7449468967)) (node (lf 123709085524113) (lf 8486529217773582450784) (lf 123709085524113) (lf 123709085524113)) (node (lf 3211529) (lf 6124994649384040972300) (lf 3211529) (lf 3211529))) (node (node (lf 819742003734659206) (lf 1035951068658057312) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16711622839) (lf 1026930672914726964) (lf 16711622839) (lf 16711622839)) (node (lf 53332555800609) (lf 1130512368188047382) (lf 53332555800609) (lf 53332555800609)) (node (lf 3440955) (lf 936859783100186644) (lf 3440955) (lf 3440955))) (node (node (lf 10805829787) (lf 8412580074508629049372) (lf 10805829787) (lf 10805829787)) (node (lf 1153027620231119008) (lf 1116992771199811638) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 128108541542600) (lf 1130511271360757822) (lf 128108541542600) (lf 128108541542600)) (node (lf 3457393) (lf 114361558581274) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1122313) (lf 94567328546860) (lf 127556503666756) (lf 1122313)) (node (lf 2751766537) (lf 109956934729768) (lf 2751766537) (lf 2751766537)) (node (lf 58829979607107) (lf 1117002666804428872) (lf 58829979607107) (lf 58829979607107)) (node (lf 16712130743) (lf 828755799051681800) (lf 16712130743) (lf 16712130743))) (node (node (lf 1140957193) (lf 1008911878707740736) (lf 1140957193) (lf 1140957193)) (node (lf 335889) (lf 8265042159511796252716) (lf 335889) (lf 335889)) (node (lf 14094467220) (lf 1130493675550572552) (lf 14094467220) (lf 14094467220)) (node (lf 3195157) (lf 828752500785184780) (lf 3195157) (lf 3195157))) (node (node (lf 101165808386184) (lf 819740897712603164) (lf 101165808386184) (lf 101165808386184)) (node (lf 9224227824150619963546) (lf 126450683035700) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15369789635) (lf 137999044771866) (lf 15369789635) (lf 15369789635)) (node (lf 3162439) (lf 7010501420816051503126) (lf 3162439) (lf 3162439))) (node (node (lf 10805829789) (lf 1008892084881113116) (lf 10805829789) (lf 10805829789)) (node (lf 15235342531) (lf 7527172404258653405242) (lf 15235342531) (lf 15235342531)) (node (lf 893005) (lf 13959602264) (lf 893005) (lf 893005)) (node (lf 3375485) (lf 1044943975939096608) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1204357) (lf 900805696441352220) (lf 1071957877390688292) (lf 1204357)) (node (lf 11476967587) (lf 94563771711528) (lf 11476967587) (lf 11476967587)) (node (lf 125907840311429) (lf 1035930175990972474) (lf 125907840311429) (lf 125907840311429)) (node (lf 7449927759) (lf 828743704423596040) (lf 7449927759) (lf 7449927759))) (node (node (lf 1155085) (lf 105562444922932) (lf 891817185730150462) (lf 1155085)) (node (lf 24741897609229) (lf 126450683035688) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724033677) (lf 8412724216084984234060) (lf 114912724033677) (lf 114912724033677)) (node (lf 2105595) (lf 7453376393276635529224) (lf 2105595) (lf 2105595))) (node (node (lf 12013707411) (lf 1035940073541779532) (lf 12013707411) (lf 12013707411)) (node (lf 34638307581975) (lf 1026915280154820652) (lf 34638307581975) (lf 34638307581975)) (node (lf 51133398212635) (lf 1130496974353940492) (lf 51133398212635) (lf 51133398212635)) (node (lf 3162407) (lf 7453376395475658784780) (lf 3162407) (lf 3162407))) (node (node (lf 15944730714125) (lf 819740897712701468) (lf 15944730714125) (lf 15944730714125)) (node (lf 96111964126363120197550110) (lf 7527136373262611120182) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1062977070777794724) (lf 138002669273124) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3440987) (lf 1044939577221431318) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1409359877) (lf 94567328481320) (lf 1071957877524906022) (lf 1409359877)) (node (lf 55528894341157) (lf 136347495333928) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035941177416278150) (lf 9150503900445091135552) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 811059) (lf 936831194992132104) (lf 811059) (lf 811059))) (node (node (lf 7527046286980976582794) (lf 900819990092513334) (lf 8781560015069509140550) (lf 7527046286980976582794)) (node (lf 1062952877763674252) (lf 1035922479140732972) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14027448519) (lf 126450951569494) (lf 14027448519) (lf 14027448519)) (node (lf 3187075) (lf 6124985642184786214924) (lf 3187075) (lf 3187075))) (node (node (lf 10537312389) (lf 123151745499143) (lf 10537312389) (lf 10537312389)) (node (lf 100617327796375) (lf 918839882200645684) (lf 100617327796375) (lf 100617327796375)) (node (lf 794655) (lf 114359142359060) (lf 794655) (lf 794655)) (node (lf 3260721) (lf 936838892378947604) (lf 3260721) (lf 3260721))) (node (node (lf 846764701413179532) (lf 7084387479601361141788) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 175926223028256) (lf 918834385313693750) (lf 175926223028256) (lf 175926223028256)) (node (lf 131407143297191) (lf 1130514568553513002) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424615) (lf 6125057707475405668378) (lf 3424615) (lf 3424615)))) (node (node (node (lf 11074183301) (lf 9060401192) (lf 909828291207708714) (lf 11074183301)) (node (lf 88859811120685952352403462) (lf 1008908577555300392) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912455598217) (lf 9150611986836148224064) (lf 114912455598217) (lf 114912455598217)) (node (lf 958517) (lf 828752500516749320) (lf 958517) (lf 958517))) (node (node (lf 1695889) (lf 102263910219834) (lf 1695889) (lf 1695889)) (node (lf 16040452267) (lf 837764095804915756) (lf 16040452267) (lf 16040452267)) (node (lf 1008921229322190992) (lf 1035953265735155812) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3326217) (lf 675616915825278988) (lf 3326217) (lf 3326217))) (node (node (lf 10805764233) (lf 1117015860944044043) (lf 10805764233) (lf 10805764233)) (node (lf 34638576115755) (lf 1008918473160097844) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101198496) (lf 1130534358420930582) (lf 15101198496) (lf 15101198496)) (node (lf 3277119) (lf 5903651740395191353366) (lf 3277119) (lf 3277119))) (node (node (lf 12819095707) (lf 900805693421453340) (lf 12819095707) (lf 12819095707)) (node (lf 5033730115) (lf 9150593966940080570422) (lf 5033730115) (lf 5033730115)) (node (lf 61030076604459) (lf 138001460691006) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424627) (lf 8781559990880253329434) (lf 3424627) (lf 3424627)))) (node (node (node (lf 9740205138888510980100) (lf 900814492534374444) (lf 108863999901766) (lf 9740205138888510980100)) (node (lf 90067113590792198824411146) (lf 1117002666804314152) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99740291233317385788735498) (lf 1117002666804461640) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1693419988264583256) (lf 882806691161735176) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 139273) (lf 105560230330379) (lf 139273) (lf 139273)) (node (lf 3691421747) (lf 8265060173910305767468) (lf 3691421747) (lf 3691421747)) (node (lf 5973401623) (lf 1130507969201946632) (lf 5973401623) (lf 5973401623)) (node (lf 3227927) (lf 6272640659568023879692) (lf 3227927) (lf 3227927))) (node (node (lf 50031738740763) (lf 918820090991149084) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107373) (lf 1035951066443415604) (lf 12685107373) (lf 12685107373)) (node (lf 1876069) (lf 1130494776672829472) (lf 1876069) (lf 1876069)) (node (lf 3293511) (lf 828753600967917590) (lf 3293511) (lf 3293511))) (node (node (lf 123708011454623) (lf 1035913683048022044) (lf 123708011454623) (lf 123708011454623)) (node (lf 1613893) (lf 8412616119798322495546) (lf 1613893) (lf 1613893)) (node (lf 7315497005) (lf 138004682096728) (lf 7315497005) (lf 7315497005)) (node (lf 3473789) (lf 828753601907441700) (lf 3473789) (lf 3473789)))))) (node (node (node (node (node (lf 548869) (lf 3408255) (lf 1044926384021225508) (lf 548869)) (node (lf 123705863938193) (lf 1008892085552283676) (lf 123705863938193) (lf 123705863938193)) (node (lf 13490495683) (lf 102260621885498) (lf 13490495683) (lf 13490495683)) (node (lf 1957999) (lf 6124949611188743929864) (lf 1957999) (lf 1957999))) (node (node (lf 13490069641) (lf 94564040146951) (lf 127556906319946) (lf 13490069641)) (node (lf 102815948431523) (lf 1035940071326973992) (lf 102815948431523) (lf 102815948431523)) (node (lf 113263322349706) (lf 1035937872572366920) (lf 113263322349706) (lf 113263322349706)) (node (lf 136905775456441) (lf 127555697967112) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10805715081) (lf 1008916276754251848) (lf 10805715081) (lf 10805715081)) (node (lf 12282388643) (lf 1008900880974135340) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769431) (lf 74774643146760) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195163) (lf 828755799320117260) (lf 3195163) (lf 3195163))) (node (node (lf 87421711769747) (lf 1035913683047612444) (lf 87421711769747) (lf 87421711769747)) (node (lf 864795044787617948) (lf 136347495776308) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 13134604253569890156580) (lf 1130512368859136032) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3244363) (lf 828755799991205910) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1335431) (lf 85767946993675) (lf 127557308809252) (lf 1335431)) (node (lf 15235080355) (lf 94565113888808) (lf 15235080355) (lf 15235080355)) (node (lf 56630687899719) (lf 8265042170506912530496) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040706222) (lf 666607517547266056) (lf 16040706222) (lf 16040706222))) (node (node (lf 81000834017446539126980612) (lf 6040223755) (lf 127556100227134) (lf 81000834017446539126980612)) (node (lf 11068532857727317475340) (lf 123152416636968) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1062963875027697804) (lf 123151745499222) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1941693) (lf 909801897425715208) (lf 1941693) (lf 1941693))) (node (node (lf 12013756563) (lf 123154362794070) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091763) (lf 864791188308672564) (lf 105015777091763) (lf 105015777091763)) (node (lf 6241869901) (lf 1130514566540247052) (lf 6241869901) (lf 6241869901)) (node (lf 3326247) (lf 7305586274501646270484) (lf 3326247) (lf 3326247))) (node (node (lf 10478164982626875817996) (lf 1008892084880834588) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 106115691372703) (lf 8486367065097252634678) (lf 106115691372703) (lf 106115691372703)) (node (lf 131407277777123) (lf 1130511269750145062) (lf 131407277777123) (lf 131407277777123)) (node (lf 3318163) (lf 936857584211116054) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630618117) (lf 100059182333959) (lf 936856485773213734) (lf 4630618117)) (node (lf 94569074278532) (lf 100061329932328) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933166964745) (lf 105560230510656) (lf 48933166964745) (lf 48933166964745)) (node (lf 2023635) (lf 6125012661583527231496) (lf 2023635) (lf 2023635))) (node (node (lf 647185) (lf 1008906381149601846) (lf 1071984267951456326) (lf 647185)) (node (lf 385063) (lf 7379517379178834346028) (lf 385063) (lf 385063)) (node (lf 1071971074416656582) (lf 123152416637018) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 3293443) (lf 7305577262904345001996) (lf 3293443) (lf 3293443))) (node (node (lf 10256632915856606773254) (lf 126450683035659) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653869361651925158) (lf 1035933474257109044) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 712783) (lf 1130491477466808342) (lf 712783) (lf 712783)) (node (lf 3473717) (lf 855785094202769428) (lf 3473717) (lf 3473717))) (node (node (lf 270367) (lf 837755299711893532) (lf 270367) (lf 270367)) (node (lf 141300197744801) (lf 1008906378532274230) (lf 141300197744801) (lf 141300197744801)) (node (lf 9076870068535266164902) (lf 138001998348358) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457387) (lf 936838892781600794) (lf 3457387) (lf 3457387)))) (node (node (node (lf 188423) (lf 126450682626059) (lf 891817192172601406) (lf 188423)) (node (lf 1035923583015338118) (lf 105558888153128) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8560226109437932765320) (lf 8265060189303468556360) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 974951) (lf 738665111585325064) (lf 974951) (lf 974951))) (node (node (lf 1433735) (lf 1116994971229945914) (lf 1433735) (lf 1433735)) (node (lf 532527) (lf 8412580083304722071596) (lf 532527) (lf 532527)) (node (lf 5839151171) (lf 138001460928574) (lf 5839151171) (lf 5839151171)) (node (lf 3162383) (lf 7010456379322219577356) (lf 3162383) (lf 3162383))) (node (node (lf 12416360585) (lf 1117018061242564708) (lf 12416360585) (lf 12416360585)) (node (lf 1414164371814563866) (lf 123151745466420) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6913040483) (lf 1130496975293464602) (lf 6913040483) (lf 6913040483)) (node (lf 3440961) (lf 828750302432985110) (lf 3440961) (lf 3440961))) (node (node (lf 53328528793629) (lf 918820091930968092) (lf 53328528793629) (lf 53328528793629)) (node (lf 6644392003) (lf 864793388808405050) (lf 6644392003) (lf 6644392003)) (node (lf 13355929156955920744490) (lf 1130514570432561222) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3424633) (lf 891813892027105312) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 548875) (lf 9060401163) (lf 936842191987621924) (lf 548875)) (node (lf 8265006124671624773776) (lf 1035913683316555804) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 13758963909) (lf 1026922976333479994) (lf 13758963909) (lf 13758963909)) (node (lf 909415) (lf 7305541231908302716936) (lf 909415) (lf 909415))) (node (node (lf 221195) (lf 1026915282369413164) (lf 15570763864) (lf 221195)) (node (lf 837765199746654346) (lf 123151745466408) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 12249124504285601153036) (lf 1035940071327055948) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 140754200477880) (lf 936853185225015304) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1204243) (lf 109960491778120) (lf 1204243) (lf 1204243)) (node (lf 837769598262853778) (lf 1116987273641639980) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1549291054346977352) (lf 666609718516678668) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3522845) (lf 765688908372852748) (lf 3522845) (lf 3522845))) (node (node (lf 837756402579759242) (lf 7379472334386467536924) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 4362592315) (lf 837769592289312822) (lf 4362592315) (lf 4362592315)) (node (lf 130307497681093) (lf 138004279853088) (lf 130307497681093) (lf 130307497681093)) (node (lf 3391821) (lf 114361558548502) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1597579) (lf 1035913685262712860) (lf 855785095410728998) (lf 1597579)) (node (lf 1351717) (lf 109955995041832) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768226848774) (lf 9150485886046581620800) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 24696963180) (lf 6124994647185017716744) (lf 24696963180) (lf 24696963180))) (node (node (lf 95118293049477) (lf 125353654517812) (lf 936859786321412164) (lf 95118293049477)) (node (lf 103915460059277) (lf 126450951569448) (lf 103915460059277) (lf 103915460059277)) (node (lf 5302214727) (lf 136347495645270) (lf 5302214727) (lf 5302214727)) (node (lf 909375) (lf 1071971069651173384) (lf 909375) (lf 909375))) (node (node (lf 29139004465171) (lf 126452897726550) (lf 29139004465171) (lf 29139004465171)) (node (lf 105015777091735) (lf 100061598367796) (lf 105015777091735) (lf 105015777091735)) (node (lf 6241755165) (lf 1130488178797658132) (lf 6241755165) (lf 6241755165)) (node (lf 3195179) (lf 6272586620770541846548) (lf 3195179) (lf 3195179))) (node (node (lf 86322065875085) (lf 7084369465202851627036) (lf 86322065875085) (lf 86322065875085)) (node (lf 864796144299327662) (lf 900819986804178998) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 131407277777095) (lf 137999850078246) (lf 131407277777095) (lf 131407277777095)) (node (lf 3375461) (lf 1071971070590697494) (lf 3375461) (lf 3375461)))) (node (node (node (lf 9463472261) (lf 102263641554984) (lf 1044943976341749798) (lf 9463472261)) (node (lf 125355869642884) (lf 1035927976698888232) (lf 125355869642884) (lf 125355869642884)) (node (lf 114912455614661) (lf 1035933474257322048) (lf 114912455614661) (lf 114912455614661)) (node (lf 2056371) (lf 936833394015420424) (lf 2056371) (lf 2056371))) (node (node (lf 647199) (lf 1116992772206690358) (lf 647199) (lf 647199)) (node (lf 4228243499) (lf 8412535047308448284716) (lf 4228243499) (lf 4228243499)) (node (lf 123709085556937) (lf 126450951569498) (lf 123709085556937) (lf 123709085556937)) (node (lf 3482023) (lf 1044916486805815308) (lf 3482023) (lf 3482023))) (node (node (lf 12282159251) (lf 136347495645195) (lf 12282159251) (lf 12282159251)) (node (lf 9076653868811560468630) (lf 109956934729780) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321753) (lf 138001058545686) (lf 6510321753) (lf 6510321753)) (node (lf 3424567) (lf 936856484565254164) (lf 3424567) (lf 3424567))) (node (node (lf 4228112407) (lf 864776896133988380) (lf 4228112407) (lf 4228112407)) (node (lf 1153027620231151800) (lf 1008906378532306998) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 136904835915977) (lf 16845832280) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375473) (lf 7010528444612839030810) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1237127) (lf 136348502523944) (lf 891820490707484740) (lf 1237127)) (node (lf 2751782949) (lf 105560230330408) (lf 2751782949) (lf 2751782949)) (node (lf 1663051) (lf 1026930672914841672) (lf 1663051) (lf 1663051)) (node (lf 7986798647) (lf 936839991085285384) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695919) (lf 105558888153099) (lf 1695919) (lf 1695919)) (node (lf 368657) (lf 7527172396562072010796) (lf 368657) (lf 368657)) (node (lf 14161584277) (lf 1130485978969063432) (lf 14161584277) (lf 14161584277)) (node (lf 3293455) (lf 6272613637970259607564) (lf 3293455) (lf 3293455))) (node (node (lf 101165808402580) (lf 136348770959466) (lf 101165808402580) (lf 101165808402580)) (node (lf 102816351084699) (lf 136347495612468) (lf 102816351084699) (lf 102816351084699)) (node (lf 7181459523) (lf 1130512368456482842) (lf 7181459523) (lf 7181459523)) (node (lf 3195205) (lf 1044923084546768918) (lf 3195205) (lf 3195205))) (node (node (lf 10625612834976808796176) (lf 918820093004709916) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15235326147) (lf 8486367067296275890234) (lf 15235326147) (lf 15235326147)) (node (lf 7315742797) (lf 138002669584458) (lf 7315742797) (lf 7315742797)) (node (lf 3539321) (lf 1044939577892519968) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 77978150488493595035746308) (lf 85771235524636) (lf 114361558663204) (lf 77978150488493595035746308)) (node (lf 2886000675) (lf 864785690750451752) (lf 2886000675) (lf 2886000675)) (node (lf 13490495621) (lf 1008908578226700346) (lf 13490495621) (lf 13490495621)) (node (lf 909359) (lf 5534689829625983565832) (lf 909359) (lf 909359))) (node (node (lf 1269899) (lf 1116987274916986924) (lf 936856487383826494) (lf 1269899)) (node (lf 3020251173) (lf 136347495612456) (lf 3020251173) (lf 3020251173)) (node (lf 114912724082829) (lf 1035940071327088716) (lf 114912724082829) (lf 114912724082829)) (node (lf 958557) (lf 7305793433487435923464) (lf 958557) (lf 958557))) (node (node (lf 1812127763) (lf 112159514902604) (lf 1812127763) (lf 1812127763)) (node (lf 1387172460461588500) (lf 1116987273641672748) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6241869907) (lf 1130491476795719692) (lf 6241869907) (lf 6241869907)) (node (lf 3293473) (lf 114361558466572) (lf 3293473) (lf 3293473))) (node (node (lf 18143888236565) (lf 8264916049926136627228) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638576148527) (lf 837769593363054646) (lf 34638576148527) (lf 34638576148527)) (node (lf 1062977070778040484) (lf 138001058660388) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3277145) (lf 7305766419586253045782) (lf 3277145) (lf 3277145)))) (node (node (node (lf 7158066364012550996100) (lf 94560953106439) (lf 114361558679590) (lf 7158066364012550996100)) (node (lf 55528357437477) (lf 123151745187880) (lf 55528357437477) (lf 55528357437477)) (node (lf 927851487757353094) (lf 8412634137495366893632) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 974947) (lf 7231799291609604079624) (lf 974947) (lf 974947))) (node (node (lf 6346382602072256233604) (lf 136348770959412) (lf 127556502880324) (lf 6346382602072256233604)) (node (lf 846771849111306380) (lf 918828887084269612) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7449731143) (lf 1117015860944044118) (lf 7449731143) (lf 7449731143)) (node (lf 17248821441) (lf 5682263784414951669772) (lf 17248821441) (lf 17248821441))) (node (node (lf 10537312403) (lf 9329000534) (lf 10537312403) (lf 10537312403)) (node (lf 135802102669463) (lf 900822184887795764) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510272591) (lf 1130496974890811412) (lf 6510272591) (lf 6510272591)) (node (lf 3178801) (lf 7010483405318030360596) (lf 3178801) (lf 3178801))) (node (node (lf 846764701413228692) (lf 8264961085922410414108) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 860289795624386718) (lf 8486403093894271664182) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 128108608413863) (lf 1130507971483648042) (lf 128108608413863) (lf 128108608413863)) (node (lf 3539301) (lf 6272613645666841002010) (lf 3539301) (lf 3539301)))) (node (node (node (lf 10000375941) (lf 109960491499560) (lf 1071971071664439334) (lf 10000375941)) (node (lf 88858040197222780681601030) (lf 900822184887795752) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912455614601) (lf 1008911876761583680) (lf 114912455614601) (lf 114912455614601)) (node (lf 1126035161941164210) (lf 936836692550352904) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1187975) (lf 900822189384204346) (lf 1187975) (lf 1187975)) (node (lf 7449600047) (lf 7379535393577343860780) (lf 7449600047) (lf 7449600047)) (node (lf 1008921229322191048) (lf 1026943867457142880) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3227913) (lf 6272568601973985820684) (lf 3227913) (lf 3227913))) (node (node (lf 10805764245) (lf 123154362876000) (lf 10805764245) (lf 10805764245)) (node (lf 16711688377) (lf 1035937872303685684) (lf 16711688377) (lf 16711688377)) (node (lf 1585320401323098144) (lf 1130514567211335702) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3473723) (lf 114359142121492) (lf 3473723) (lf 3473723))) (node (node (lf 10805829783) (lf 864776897476165660) (lf 10805829783) (lf 10805829783)) (node (lf 1153027620096901280) (lf 8412724203990356328502) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 136355080093896) (lf 1130512370872401982) (lf 136355080093896) (lf 136355080093896)) (node (lf 3482023) (lf 855768597501820954) (lf 3482023) (lf 3482023)))) (node (node (node (lf 40134925950981) (lf 819749699509993516) (lf 1071964475802632260) (lf 40134925950981)) (node (lf 1333088032240467976) (lf 109957203165224) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 99739700883462732043010058) (lf 1008916274136957000) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16577781943) (lf 7305676339897124077576) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214731789) (lf 1008911876090232843) (lf 2214731789) (lf 2214731789)) (node (lf 532497) (lf 8412616112101741101100) (lf 532497) (lf 532497)) (node (lf 14094467220) (lf 1130494775062216712) (lf 14094467220) (lf 14094467220)) (node (lf 3227925) (lf 7010501415318493364236) (lf 3227925) (lf 3227925))) (node (node (lf 1269787) (lf 837755296490520604) (lf 1269787) (lf 1269787)) (node (lf 9224218816401005428890) (lf 7114276916) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15369789603) (lf 138004279803930) (lf 15369789603) (lf 15369789603)) (node (lf 3211591) (lf 7305649325995941199894) (lf 3211591) (lf 3211591))) (node (node (lf 123705863954589) (lf 85769021210652) (lf 123705863954589) (lf 123705863954589)) (node (lf 14161633475) (lf 900822185827434554) (lf 14161633475) (lf 14161633475)) (node (lf 892973) (lf 16846225616) (lf 892973) (lf 892973)) (node (lf 3391869) (lf 114359947427872) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1335429) (lf 900805696709787676) (lf 7305766427282834440228) (lf 1335429)) (node (lf 12013838499) (lf 94564040146984) (lf 12013838499) (lf 12013838499)) (node (lf 15369543813) (lf 1116994970223198266) (lf 15369543813) (lf 15369543813)) (node (lf 7449927727) (lf 7010429355525432049672) (lf 7449927727) (lf 7449927727))) (node (node (lf 24740957921293) (lf 109960223064116) (lf 1044943977952362558) (lf 24740957921293)) (node (lf 59926403964965) (lf 7114276904) (lf 59926403964965) (lf 59926403964965)) (node (lf 130306155323533) (lf 1008918473831350348) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056429) (lf 936857583271591944) (lf 2056429) (lf 2056429))) (node (node (lf 14161191059) (lf 112159515033676) (lf 14161191059) (lf 14161191059)) (node (lf 65424633159703) (lf 9150611975841031946284) (lf 65424633159703) (lf 65424633159703)) (node (lf 6107586635) (lf 138001058463756) (lf 6107586635) (lf 6107586635)) (node (lf 3211559) (lf 936857583540027404) (lf 3211559) (lf 3211559))) (node (node (lf 51129237069845) (lf 864776894657495068) (lf 51129237069845) (lf 51129237069845)) (node (lf 106115691405495) (lf 864791189785149494) (lf 106115691405495) (lf 106115691405495)) (node (lf 1892455) (lf 1130534359360454692) (lf 1892455) (lf 1892455)) (node (lf 3473755) (lf 7305793441184017317910) (lf 3473755) (lf 3473755)))) (node (node (node (lf 2483101701) (lf 3489988615) (lf 936853187238281254) (lf 2483101701)) (node (lf 88253503491431971867082756) (lf 837769590141796392) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1035941177349128326) (lf 105559156768832) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 679987) (lf 675614716802023432) (lf 679987) (lf 679987))) (node (node (lf 7527046286980775231620) (lf 900819990360948790) (lf 114362497564742) (lf 7527046286980775231620)) (node (lf 8707709974640019669132) (lf 94565113954348) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040730831) (lf 1117019159478976598) (lf 16040730831) (lf 16040730831)) (node (lf 3195139) (lf 6272559594774731063308) (lf 3195139) (lf 3195139))) (node (node (lf 1286293) (lf 123151745499147) (lf 1286293) (lf 1286293)) (node (lf 105015642742935) (lf 105558888153140) (lf 105015642742935) (lf 105015642742935)) (node (lf 745559) (lf 138002669142036) (lf 745559) (lf 745559)) (node (lf 3309873) (lf 828753600833699860) (lf 3309873) (lf 3309873))) (node (node (lf 1302559) (lf 7379535384781250838556) (lf 1302559) (lf 1302559)) (node (lf 106115691421881) (lf 918834385582129206) (lf 106115691421881) (lf 106115691421881)) (node (lf 9076870068535266394310) (lf 138002669322282) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3457383) (lf 6272631660065350516762) (lf 3457383) (lf 3457383)))) (node (node (node (lf 13221666949) (lf 9328869416) (lf 114361558712362) (lf 13221666949)) (node (lf 127005338427555) (lf 1035930175722176552) (lf 127005338427555) (lf 127005338427555)) (node (lf 128106595131529) (lf 1035933474525855808) (lf 128106595131529) (lf 128106595131529)) (node (lf 991351) (lf 7010501413119470108680) (lf 991351) (lf 991351))) (node (node (lf 1302667) (lf 102260621656075) (lf 1302667) (lf 1302667)) (node (lf 12819226791) (lf 7379562415175108132908) (lf 12819226791) (lf 12819226791)) (node (lf 1008921229322158224) (lf 1117018059967381604) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3178765) (lf 6051225687487578062860) (lf 3178765) (lf 3178765))) (node (node (lf 12416458903) (lf 1035953267681312868) (lf 12416458903) (lf 12416458903)) (node (lf 34638576050203) (lf 1035940071326974004) (lf 34638576050203) (lf 34638576050203)) (node (lf 17181712544) (lf 1130491477735243802) (lf 17181712544) (lf 17181712544)) (node (lf 3309887) (lf 6051225692985136201750) (lf 3309887) (lf 3309887))) (node (node (lf 12819095703) (lf 8265042150715703230492) (lf 12819095703) (lf 12819095703)) (node (lf 5033746499) (lf 1026920777712959542) (lf 5033746499) (lf 5033746499)) (node (lf 58830516477995) (lf 138004280098878) (lf 58830516477995) (lf 58830516477995)) (node (lf 3539315) (lf 127553684307994) (lf 3539315) (lf 3539315)))) (node (node (node (lf 79791760605864921497911300) (lf 900814492802809900) (lf 127556637884486) (lf 79791760605864921497911300)) (node (lf 90068884478223274941366282) (lf 112155958018088) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 927853687049044106) (lf 8412724213885960978504) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 206716307161204) (lf 891813890416492552) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 270353) (lf 918844284206678088) (lf 270353) (lf 270353)) (node (lf 3959857203) (lf 8412634126500250615852) (lf 3959857203) (lf 3959857203)) (node (lf 48934106488855) (lf 1130511267736879112) (lf 48934106488855) (lf 48934106488855)) (node (lf 3277079) (lf 828753600296828940) (lf 3277079) (lf 3277079))) (node (node (lf 85231410240267290920763402) (lf 85767678656540) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12685107357) (lf 123152416636980) (lf 12685107357) (lf 12685107357)) (node (lf 59930162520101) (lf 1130496975696117792) (lf 59930162520101) (lf 59930162520101)) (node (lf 3342663) (lf 7305658333195195957270) (lf 3342663) (lf 3342663))) (node (node (lf 10805813393) (lf 85769021243420) (lf 10805813393) (lf 10805813393)) (node (lf 55530505150531) (lf 900822187169611834) (lf 55530505150531) (lf 55530505150531)) (node (lf 15906676941) (lf 138004683096174) (lf 15906676941) (lf 15906676941)) (node (lf 3506557) (lf 7010510435711887654948) (lf 3506557) (lf 3506557)))))))
set_option maxRecDepth 524288 in
private def p36349 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25469551b98d421a7434a91a587ae0eba09ad1a5235204d28d9c6bd0da601ea8d4c69503b20f0c1d94135a33a370c09a82971b3e0a646958059012a0b148d286951b2246548d88d0d2366065405b80d92302063c18c832f065a35e46ae8db3022e085c8d451b380ca03fc8ca82c5012246cc0ef81dd1aba35e48c191b7822e034c8dac6e70dd21bac35e86c10d861c4438386fd03e206042998148a3670b140488695076e0ecc19683b91b66085c8d651b180b202543508101048e02dc0188167036e46be0ee9168a34b04d48ce8dc301221a8434a80db01c203ac16182df1b66085c14b82991b3e34ac02c80b7032a46941d783b9078636448d68d0d048e059c0189169036d46b613980ff232a01a40f787110e261af436186e70e3a1b5c0698259010601ec2cf8425008237b46fc91051bc9469606d80e1233a370c09a82971b3e0a646958059016e0b7c6d98217058603ac18c832f234a35728d5c06904ae1c7435e86d301fa46548d4800300f5469602c8247006245a46bc81c9022e46948d481671a1946a60348273028e095c8d3c6ff0f9a1c8a8d2cd79022e072403486a11a8606dc0b48d0d007a09cc07e91a1828e01ec8c5c6f913271fc436943b18fe61bd209acdd3026a46141d886950492367c1378db323160cb41db4135932604d28c5d18507620b7c6d9826f0492367a09ac889026a03640ef81dd03b235746bc8117231637cc89891a0a347122423b51a19bda140c582519f8786374a8cec695049f0264127519b892e120a8ccd19922df043c08b916ea333019c34a83af07660c6416182df029a36cc380821704ae465e364872493271a8434e80d901be03b40ee81d91af2364429f85350a4246246f9848313262c1c0dc84970ac11f0e3fc87c2a323460c8c7515d8e4a034c36486eea2b71a548c8424f85b60a3a09ad1951b2204d46bc81c91aba1ce46e942498492007c12747398d2a0cbc1e183ae826b46546c881bf0192030c1d8915d0d2a025c0c78193035606540d6801d0062043c6a18d2b0086028c37086e30d821b0c39c86f722b6092c6cf82390269456e0df80cd01861a548ad83b307720be28cac1bf0d2a07040e18d791aba464e04b9190a2c3085c12b515b837e03848c94ce9a2c235721d8d15b19d20ec28c9c69503a207346ae8d79232304840c9518f85f2034c39b918d8fe21b9a8c5cd791b2246248c1808f0d4214844ca8181037206dc385805701761b14244878908ee0f746f2849d1bf146260ca81970332350c695918780ae02da8c1c4b50962457e6f691311be533a634a80e501ce0eda1d8c3b122b64604674838923060b7c6d9915f21ca28a28afc2731a1a457c8b68088a307456c34a83b703ba07648c18d0d230a09cc13a8db322f6367a8c2ca1f0a7e28728c1cdd31b2235e4350869d02ce37f42af8d43036e154c0cb8996a3031a548bfc0d901b60eda8bec07105be45ee10d82648763456c1d847d580e20b7c10d82668d9f1b3c3ea517981b645de1eb83b2a2bf1a7c325805300aa166a871c65f0d62438c33e515ba2be456a8bac07307d210ea8b9c021006a091a8b8c0552205456e8ad8b170a7e2c3a8b7d1691af1200e35886d190061b443fac7f50d3545b6326916b882a13c28b4c69522cf025c0c9515b8712456a8b2c17b1af1439632f90e4a2bb0e248ae8b1f22b7197c8ad5163865a374a8b0c32f1ba545768ae915f8d3a190c86e515da2ba2c7c1d8c695075e0d5c6e943af876203ac1d7515d959e0e24335915b8d62200c36887e319d219fa8acc0ed0765455e1b287510da21f8c33f5145a28a1d42113c225044e195a8aac5cf0d1502ae05584aaa28345043a851538fca45463fc8742a29f103c278514d8cea1ad41a9868ea297445c01b51498ec61d2e402874aa28f07fc3a2c13f036d1b363a283bd0d9a1d9a8a2c8050e81450e18991198d3644643a247dd8fba19023cdc8050f35450640287e2a27f1fa43a2513d85b60a2a89dc2d9051944e62ff841909451386359868a89af135c06e84e0a26f19ac1c88320a26b087c10e912aa2670dcc8958099043a0b6c146447f87e211fa898c09b09820fc4243512f8d661a4a896c71d0fe21cda1bbc69506fa0dda895c69506ed44a61c086a8a24f01cc21b51258ef6448e3e686fe8b6710e42d4c5a90b66195a890c0e301d200da88fc5f3223b196c2c5911b8d361ecc88cc7e90ff5445e10f82210cad445603984c1086d444e3398690a22301b42308088a21f03ac107510d8bb21754339868f0d3a195a885c06d08be022223fc09b098211fa2acc5590d5144262908d02a20f1a54605510181360fac8805105897a01cc22783e90871440e036810908ba0222880c495097611fa87fc4bd08ae10da87ec3850d5143ee1c186a8a1f31a6c3cd90f7900a1fd287ac2dd051d43ce111828aa1e317bc23885e4a1df196433f858521db1f943d8c7f90f6143ae32690e98c061aa2873c6550c8e076c0ee834889ab149c2388522899b133426a80f0a1cb19fc35890e38fc643864028802a1bf1acc86ec3550d1d436e094818ca1b3196428586828d0319643328680a1af13ac2768036a1ab0c0c1c58362a1a7088c16c826ca1a343442838509184d4346611850b1881316662c8baf0a162f1a62cc5070a122eca617cc4918b21414617467d8cb219f2867c4270895) (ReplayFast.packedGroup 6 0x1b1406951f18fc21bf20bcc09502f21b2c8f251ef8c1629ba8f2c2cb1a9e36046b48067022e03fc0a391e523db1bf48bbc7e10dd51b1636286ec9a670b7c8bb80090436016404a817900e204d4350869d0d2a0ecc1db80f107ae0c6419f91df0d96099c8f68d691ba20b2c256821b00e216dc6998d4f00ce045c8f780fd01a6371c37586c30dfa479a8f7cd0119f2341425d91091a0617742818cac8e7f1b2439f51ed9a9e07246b451d5800e10aa699d1ab01111b2e04780911acd0fee07e8d0480130b7c04a817900e204d4350869f0d3a1a54327864d0572002436583b3076e0ee4196833f22ee0f5c07891df1a66476c09591d51b6a353c6b482d10392023c25680950c9a192c033918f01fa373467d804f097612f405d9121093a0fea8ead1d51b2d476e04a81b1230d475614b8db4a39b1fc437c4d3385be1a541db832d23aa013c8e646cb80121a8434f82df012a05e415c813501b206fc0ef81dd03b21b2c04882d123b635246b08d7b01fe12e48db8095032a065c05b80571a6546de03391b6a3d7019c01f80fb23d301ec8c6c0d3231a1b4a8edc13505be02540bc80090d9608540ec81dd03be06fc07686a10d3e0ae40388297232a476a8f3c503029947966a780670972034a8edc0951a9e373403391d7233637228dac2df00e2465619682648d970b7c0388265065a36d2004c6a10d3e0b7c04a8179057204d400f8031006a46bc36591d501b203b40df81d9017602dc24381b70912065400481df2329002601891af04221a8434f82df02f20ae404882d1236a019c8ed8008a3c71f3438551db84ea0a5c8eb8dc902ce340a8ebc2d1012212cc2ee8b1504fe1cbc36086e901a603fc2908d5e801335846bd8d9b022e03fc00451d58d421a7c16f809502f20ae434e869507660edc196917707ae080405b51cd9b2e09d467d51b58d421a7c16f817905721a548cf83b7065a0cfc6a7519f806246bc01a80ed03be121c6a48d451aae0a5c2ee8521162946568ca8d4c8d971a8434f82df012a05e415c81350d960cb41308887233e297c6da51778d421a7434a80d9020645da8cfc60f155d297e34a827b0c32297a443ca270c322892365c031235e00d400f86a10d3e0b7c04a81790572094434a8389075e46041db83b9017602dc07681bf03be07642448195090e1b2c6a68d471a9235146ab82cb012203fc25c8521052e221c8c746cb80ce46548cf85dd0d9629428cfc2d10122366c6c4829701fe466625c918e8d971a542ee8a61153e0c0c33583210e9a1b2c3a9852106c946566bf8d671b7a03fc165808f022e002625c8521001105e634a9194826b1a8434f8695026a475404a817919d20b7c15c919584460a4a8c8c59f086145be19683ae99d305e46cf91d5239a19346d98ce904e234346ff806d009e02248b1c45f09e133a60bc8d9f1b66084c0348135052a1a8434f869519d2030c06681bf05720b6c1db83b31bfb0c641dc912c8d8b1b1437f814699d305e46cf8db30426475404a8135052a1a8434f869505720b6c1498031235e35e404791830d7603fc6c891a91ba51aee16380690d2a034c8c786eb07721b0c1d787210632095a0bcd1d5026a0a5434a82ab1b8602441628179037e077c0ee81d91aba35e46c8918300ce03fc06986eb0d861c848b18db30d76463c8b083b906320eba35dc0ff04e634346e99195236905e68ea81350556370c1628091052a1a548b78195237a35e48ed817905be0edc1d9833f077235748eb80670392343407e919082f3476c8b78195237a35e48ea81350556370c6e981791b220f0c39c8d5d0392466427e8dfc82f3475409a919f1a1a03f41558dc31b66085c03491db22de06548de8d7900b2473404a80b9058a024414a869519d20ebc1dc82f90e6e37e435e849d092e1aec3968de51be609f402083dd02f2005a8eec9930e39467e8b78195237a467c6bc51dba2de06548de8d7922c636cc1398d0d233f374c8cac16902ce36440cb8d42a2c701c416f821b22c609928b7d1db1a1a467c8b7827322c636ca8b7d1d5232a36448ef8d79233e0c648ed8d0d00ca04d41558dc3058a477435e86f90e3a45846d9833f1aba45bc8f0c1c9028d47768cf91d5026a476c68680fd00ca46546c882ab1b860b1414a86950c9e190c369873700f6477417c803d0772350c1d9816505be0d2a8efc1ad2379467e8ca8d910d2a467c1d751dd80ca055c03d803d1a85476e8ca8d9102d2374a8ebd1d500b201b404a91cd0c96190c16f821b01e2022413384350b7e46ae2e6824ca32b465407f91d705be36cc03491ab0632374c1978d5d1bfa45bc0a386f90d7a1c442a981f0a357475c16f8db300d2475409a80ff232a0aac6e182c501221a541d783b903de1c4435e86e72306034a674d1d5026a09cc1558dc3042e0b1418c91ab19d144b617c912d04ad47663f8871ca3af078c350869d0d2a0edc1d9835107ad47568e78134a3a71fcc38351cf8d421a7c34a82bd0582026416d91cea39b04d4350869f0d2a035406d91cd057a474616091cf843a0a4a8e6c1051bf1472e24b8df8a3931fc43ba51c78fe61ba2004c1810e0e1c2c36086c50dd21e24069800908ed04d609a8dd2a38b1c440f851b5822e019c8da51c381fe47028bcc6a10d3a1a548bc51c183de034c8dfd18d0e2146f634a91bb812e063a8c4d1890332)) (q (ReplayFast.packedGroup 6 0x476e08191daa30b0b8c178c4bf0c4d094e178813504a6492a6e8c65905fe455a6e3cd670bba35c2129c2f10012094c6d1826f04e6365c67d8dd11b8e45e606c810722f1371e8ca8dcc85e3094c350864f0c861a7434a82e305e20edc1d983d71b8e0d2c8c28da304e6057467d5109a21233c28c2c2f10c86193c1718695076e094c6e3834b02f2287c31384c3097e37bc2908d729b8f0b8c31185b10c4e12fc6fb42f185c6094c8ce86a10d3a1a5407681bf03ba077c0ec862b0d960f5c8d285bd075e0c649338dc7230a12d417282f11a9e35a428181172481499e571853f15c1499625f80f0a3cf0b141638da0a3cb019c6dd91e503a2479a931d22b076d490e25a84b12485498634a81df065e0eda92fc2751b254976080920aa49b0b8c3134d19823646ba129c2531a3247d2917c21b048d461e06c80df230d3456917924d1a22065c68a524d83420664697522f9a62357c0ce8d168a8b19742a2425384a6346617186951a320b8c915c0ed0c4d484625686269a330edc1a883b2910f36240e18d568a8b0bfc8a2425384a6186c2a28b148d8348ac6a281c11a8d1af60df8d7f0382070c6b381791a99186e305813484a704d41638069233a1af4129861b04e61b040b4816519de33e46768091042e04440a386ff0f9a1cc468c827f24764932360c61b04e609bc09a8251233a221c8c08cf924221b028c0c64d1b1f059c2794d7b828e045c0888d2e9a3301a4376872301a6187412e488781e648cc07f8d8f1b1646546bd461ba49604d2129c135058e094432586430d2a0c641d783b90786094c4438a271076186c2e4922f01fe44c42ee8d8884a71a5418c83af078646048ce826f04e6094c68c925d19f236546e091951b7d497616380690122182c30a91b184fe034c8e3872e8e5b1fc43964d1981f248cc07f8d17236235ea39cc7391a323472908c4b3096e48e2360c069026a0b2c04880d30dd21b0439782170c96190c13f85dd1a0648e489885a10b92484292dcdbd226236ea361c0690596034c37586c30e42183c8fc52598c162aba35dc09905b61a541478293052a084435d5257890648d4244803b01494956034916104b616846dd52538fc21c82928c1471a99493e07e80f919d5493607e922f0bba340a925c60b144d3506137827319e91ce615182991b291af634a81df065e1ce41d783b707720b6c35e816124651af60bc86cb0d7a35fc0bc8d6702c2056c67c8d371a8248a438989938fc21b5a35ec1790d7a05840ad8cf1249634bc4c992288d7b05840ad924b0d7a1b4c3888d4119e648a46984d4183de07cc0cb85531a81492e03482cb0dce1c7406984b3096e48e4139861d23f148e668191311a0148a60348273245147d609a82cb00121a54922923f23ea48e40ef8179065e1ce46b183af1afa0ee40e0816102b633dc69a8065032e470291cc00923ea48fc6a581d1247147d634a808b011e02446b18da103ba47d291fc0ff247e35f291cc0091a9648e40338135248a0b2c34a80d30dce1bac35e86c30e221bf49258d7d07860ebc18c8146a49748e40338695028e052418c83af077214e40f952498bba36aa923c19503dd491625984b7248736ac8988da8a483019c06991ed029948fe07e816919ed48e6087811724714516188914506c948f64028750a47703f407c83fb233633aa91cd1af1ac548de07683b6a46b026c89884831a4a125c6f4523381fe03f467952318cba0c448a9867ea45f467407f80fd1afe48b60b48cf8a457070c0e48d5e9a330a5c68c5229807a01ea913c743062146a634a864f0c8607648d4834b076d48966d585a11bcd488e3f986e0a4430c648b0521f9ac635c42d091311add43de320869b21ee1f6290ed0e10f5d486e0828059016d48660488069042e47e413f871f242f1fcc3975177a2ee1c8290ac20907ad484e03491f8a423182c590520f8382066406980a5241b1b9c3f886dea417025402780b6983b1a543058c1ca4131a8402780510375466e25d919aa3ab12cc25b8de68d931c7439286bd0d921b4c3be91d4a40f1b0c902c6eb01a5480e06986e70dd61af436186d30ef247568ea807ea403034c21586eb23ff1f843bc51fd80d201ac6d451fb84220a4a8fcc21704b1466e04a919aa34b1a8434e86950c9e190c1a591a4a3ef0f7c2818430a3eb45a416d915b80620a4a41bc2db052505e604b915a801300248e7919d026a05e441b8db4a3cb043c08b91af1acd20de09a800902f20b7c350869d0d2a024441b83d7075e0ecc18c833f037e07748f251d79ade44c46b851b7822e1b1241bc135001205e48e782df0d2a07641d983b706320cfc41b8d1ea33f01ec0018146a32b014c8884837a32a353a30dca27106e186c8c7519580e246540e4811700ce03e414c82d10122467c8db80f1095a034c37586c30dfa05346e684bd0a06371a8dbc10b1b99467e04d88930bba37228cacd69040246f2699c09b1a4f12ec0784179a39e467416f80710d2a0cb48d483b704ca037c07681bf03ba00d4108821b090e05e403386cb1a66349c8eb829705323462693c2cb1b12349c6b880ff033212e48db4d338d4206e468e8d951ace35fc6de82a3033214844ca417983be037c8ce919f1a99002616f80710012086c8ca82df026a1a8434e86951a6606fc0ef81dd03b20f5c1d7831902f147ce8f680d28d8b) (q (ReplayFast.packedGroup 6 0x1fc43f087110dfa051c0a58111259e14e40f852cf9a2e499c698519182ee063c0ea80ed01d603ec6c58d17233646446c4515781ea37ac94581dd037e03b407280650146455c37186e108821f843f986fd0dd2052c0698503059e0b446eb8de10b7a10f2966c5bd0c5537ae8fd81d503ba06fc07680eb01be019434a8deb24d636946be9243257e36849368293052a00d410e84871b2636ac04983bb059209d48c752bfa3f6490c0ee8da524d605dc0c781bf01da03ac0328091059e034c37587e10ef24afc6d585dd2593189c6d952c7807600f468d92671a694afe8fd9243251603b406f80652262121c6d483d907d6140c21484451b4d37ae07680eb1bd64ac625c8627230537ae913928b03ba37ac3ba87790ef61fc43f087cd0dbe1bac37f92c71b6e4ac41688de1257e377a963cdeb0ef21f84375922703aa06fc03292c91afe03ec9638dc101264afc06992cb85ae370a964cdeb0ef21f843758177031e07540df80ed01d6019404882cf01a603ec96391918bba4a926cad22722f636526f5cdeb258d09b607680eb01ca037c6ec9131090e375c01a83d90a06464413652c7a44e0c640ea81dd037e03b407580e501be019434a8265006200d40c88487032a36246ec8dbd01f6024416780d30dce1fc4388839103dd37ae9138319251605dc0c780eb01ca01946f585dd04d637042cf85b723ee36ea8bdc0eb01ca45ea6f5c319251603ac072806504d6167c8fb8deb1bda16dc6ff4deb8b7a4afc6f552c5888a10aa95fc0ed01d64ade2d8862aa3f74a2c0ea8075246609cc95b81bf257e0b4c8cf51a181d6037c34a916104ae47ec6bf519f80ca467c3d3872504ae004400291a0a33f019436d8701233d4b0e25c9182a2ef45dc12d52bfa56e07740ea81bf01be019434a92691b0603ec03d86d30dae1fc43f086f90e26051c0a5810f0a724afa960c695071e2e3a95fc191032a07c295ec6af1b854aee3e6875ca56b06fc06f80650d2a051c0f7810f25694ade9458273256d46fe06991bf03e54a2e0bc81dd1aa203ac94552b9896212d46ab91311aa94ade0ea81dd00ca0c749348d8301f601ec36986d50fe21fcc37386f90dc20b1c95852b5832a0642958c1dd03aa360c07d81bf00ca4ac469c81110292140c6eb91311bb2024c959c4b101a54ac60ee81d51b0603ec0df80ed01be019434a9267023634840c8808d032a034c25884b524ae3762957d1f10e11471e00b80d3238e1afa399c7a70e654aae9558d78a55b121c6cd52ab86be370a3b8c7e10ee14aa610e82bc8eff1d843bf520da41a034a953c6e901a549ae07d80f51afa49ac68d5281822604446b181791a9535ee34a8d7b028e025c0878190a2df1a548b7522781322f2a8dac21b2369455e03280f5014601f468cc9930dc5339608b8146983f0d7c13e4743812209f20c7d2990ea24a0403a92ab031e307c68c92a90cb20d445c387e50ff21d0c179869517e249cc5a44c1f82f2025c350864f0c861a7c0ea91df239e4ab25c3c65922ad063e95592990ea24a0403a92af170e063c68c8351183e49b46ca8ce50d2a366493d82e922ae2fc45a487e506ba1fe4913418fa5324aac957926d012e4a043a8869503aa063c8ef8d970402307c6cc873924f5307e19682731b252e1e95792ab1b2e4a6495480970d2a07540c7875125020d541008c61183e4a9c5c352afa5321d44957824702f2193c3218031043646bc1a752af812e1a8434a801d00ba01640c8819303aa06f2956c34f17960af2955c27525014aa694c875100ea4aa468c8355170d4aa63a8929900ea34641aa835125021a546308c1f254f0e3c9534bcb8d2a2f2a953c2750a8934660bc864f0c8605ac68c8348a54b189c6c847538ff21d4a951c6f90fe21bcc09952a180ca03ec0e181ef028e47c4389529d8f9a1cc294cd2991a5e4a740b28d68a53b4a64697929d254233c294ed2810ea24a646978d5f04e635a46b1835102b60cb46a28d6b253a0eec62352a182ce35a294fc073097a0fa421b529d89fa35d294dc45508794a66096864d09e546e63f387669797088c16c82928ea31d448dc839b17a614fc5e5528b82f24a2a94bc67f252b1a6c3f287f90fed4a4e20c859aa523007402781bd03212f2e1cd8bcaa51703b435792898c4e35723a8c75123731a54609853f18151d463a891b8a28b197417f8235228946e69458bd2a2af197c33f4751a5121a541818751045e455c1d78ce7228a2d228abc75122ae37148dc8d69251b07648d791df006200748e78246a2af19ac1ab915719811d46335830325024a345bb865d06ca1d443aa88050fd21d043a78311064208e412a8cc10c961a7c948928f199e14fc65e5291999614fc65d528f8b96165a5bbcb770a7e2db2946c66b0cb219fc3f287f90ea6492a8abc6590606455a660ccd30a7e3302945c53f17954a2617992808fcf1fa43f352878dde034a942cd6b02f23542941cd4f02f235a2940ca9f0a7e2a5293fc65d05fe0c4a93ec2931b6d305e34a8c130a6a305a93cc69524f149ee34a8add071e2baa93ccbf107360e3c5d45277a3f249d62cf8620a4e70bfc18852719bb212cc6f0526d812e1a54936526f83ba0eda936c291051e00c40759168a4d707548ef417983b605e2933c0970d2a499a934c0970d2a00ec01e8d211a72499e08d81af0321492e181839b06c9) (ReplayFast.packedGroup 6 0x18540698d53231d366607680eb0c4e0bb41758d9923de37826ccc2eb05da1a5452a82eb05da03b407586270dca066c91391ef2555354e13a86eb1b32354c3f0917b1aa21bf418c8ce4a35b47546f684af1be5468637380d2a313466c6ec515d87760d7c56a4d539b323714199917a9a4b0b141648db6833703b407586270335348e3658d67042e1c02671c4b1096a475a0fec4b1096a37648988dd6833707f40ef819b0eeb1dd416a82d71b491dd66d982d31bc1066e07e81fd03ae077c37281bf01d6037c0328695033636cc6bc8d911bc2460c04780d30dce1fc436987751b860a4c10e92811b3d1dd63728d79011e06fc032918301a61ba43f9872f0e0e03b406c80df06be085c13e8295231205fc0c180030a4237cc2418489241e1b5e695919b1bf1066e07e81fd03be066c3ba86d71a4609cc6714d2383be1abc9354ce3897206fc032808f03be1c042d086af0b3e03b407580e501be1a546eb8db7052600d421f477583fa077c37286af1ad5066e25c86e5037e02440cd8d63042e09cc93446118da64afa0cdc4b901fa06fc032808f01a61bac3f087210ef21ba43f987850e5e1c1c37387f10dbe07f40eb81df01da037c0cd91310906121c24483d90c220fac8cd87751a46338c692819924ad348e0478da71a3601040cc80a499c7023c03285a123f210ac03b8445241e348a3bac0651afa361c6c286f98b424b12308c1fd03be1abc6ed419b811e12e40df86950c221abc6d2926b19ce376429085dd182609fc23d847d06c21aac0cd46118d2a360c6c4835f0bba148460941fd83fa1b940df80eb01be019434a8d451a96023c30892b90df235341498035043a3524138927d1aba0b543ba80fd0e011dd607680e50b3e168421f8d548e03457412c46f983fa03b4075928903fa352c16692b90c221b946a2808f19c606fc07580650d2a1be46ab85210bba304c35586af06c235448d48d4701f6034c37487f30e0e1cbc3c2827f08f611f40cdc5fd00260f941f390f70336060237cc0ed01be01948988483090e355424483d907d616846a98041088a10ac3ba87f10eda100a308c0eb01be1a541088217052635320fec64f0c86051437c91a10c220e241a78273254a0e240a286e503c2045c18e82d301da03ac06f80650d2a46b41af81fd04b6095c2cf82110c560a4c95e41fd837e1c943d38701029a14e429f8d7503fa2f3a952c6e501da03ac35786271af146b634a91ad171d184637c82730c221be4952927d1bc14a963728d6b011e49ac0df84b924d14a6e2ee8db6a4d30b5403280fd01a61bac3f087210c1e0962308c0eb028a184437c91a904e61b946af808f037e03b407580fd254a12e435d86c31afd468630881450dca03ac93491a11ad646a46af51a18df209cc075926907721be407691a1256a4a6c6ed52bf8872110403f529ba4d6019494d82590e4a1e9c3be92c11bb212c495f52c181da037c89884871bae0f6428184b508614a6e07680eb01ca167c3158de10b42377c94d8dd6a57f023c0df80650dde03f406947db8ff21f6c32052b585aa4b428d0c6f90c22051407680eb0d2a46a41d7831923420b5495251a180ca06fc8d087250f4e1c0467252698df20514327864307120d3c93452b1871e28fa945c7e10dfa3392934c31d25820e3c8d6c6950a7e2e328d2c391171937ae1c892c08df303ac07686f9259135d634a8ba107362fa269ac53f17cd1be63088d7d01d605148d486d78d5e3692308d2691a6a18440f1814501da03ac8d2862723e9184607d80650df21c4c38a87e10f9a1b5c39086ed0e7a37ac139803b000a000401c80fb037e03b40758065058e4a2c0698259032a184431391ac8df303ec0df806503de06546ba86f90dfe1fc43e686d30e6e1bb4391827300f600e4000800500764a2e0df80ed01b203ac06f82c705f2034c12c82950c2202dc3138d2a9aeb06fc07d81f30dca019494585531ae94a2e0df81170a720522940c06504e200fc03d527d81da03ac313473b93261cea69ac695077234d418c83af24d149ae07580df0d2a084410b927ca4d3078c0a286e503c134d607d86e5037e019469a92691ac6023c67286f90dfe1fc43e686d30dda490c069926b1b2600fc13a807aa4d703ec06c80df00ca0b9403d80390076346c05b82ab23cd47ee07d91fa9a6b34d4934c0fb037e47ee13982c7233d455e0328deb84e601ea69ac6a103c61b940dc8195037e01946b1808f022e339437e87e10e1206042908dab233636b2372c1bf01da03ac06f869503ba07548fd928b1bd6455c6d28d7d257e36849368293052a00c401a8191090e06546d5809307764b1c93581ef25421c5494087cd1a6a1b9493380a31a35455e07680eb244e46449589156a323024404680931a3a36f48cd8dbea2af489c0ea81dd037e01948ab8db71afe03ec934919101a549a691380ed01d60b5c3138dc2a3234a2c0ea92271afe03ec0ee8db71bd61b9c37587f10fc21c4437e83bb2569455e8c88deb251607740df806522ae000c9348147059e47ca8abd1911bd64a2c0ee81bf01da03ac07280df00ca1a548ab8191006200cc0878487028e1bfc3e686ed0ef6034c16782d104ce37646f0859f0b7a47dc6eb519181ea46428abc1d500ea48cc1628195037e019406992cf0532455a968c6271bc14b3e6f5928b03aa06fc03286e70dd6)))) (q (q (ReplayFast.packedGroup 6 0x1fc436f80091bb635448c446f985321be236bc1cd011e379435792c3059e019406986e70fe21b7c04d86d71bf2354614c84bb0df335448bd46c381fa378c3088ce51b32369c6f0809b01de121c1f583d9058644c496181cd011e019406986eb0fc21de437c86c3259e16848eb46f99bc637840328dc71b4a1be46ea4da7813603bc24383eb07b20b0c89892c3039a023c0328da701a6379607a92029b4f1abc37587e10ef24b0c0328ded1bca111429f84289b3303f46728de31b323784168861122624b0c0e6808f00ca034c37587e11b4e1b0a8ebd1f51b45369e39082d10136475c88084bb090e0f643078da68d8737843618da8a3af0b440cd80650d2a36b46ed82170b420edc18c825c9b33378c3088ce5039a023c1af86af1b3203d436b4d999b66085c167913101364b0c03280d30dce1ba43f887f30da61cbc13e91cb05320fac6958499090933966f18ce51b32489c0048db69b33378c6728de10c22026c96181cd011e36648eb80ef05860b6c2438dc71b4a0fac2d080fd04e64b046ea51d79b32378c6728de10c2203f4165809b0d2a0a4c01a84850912121c25d828f052a190c898864b0b924b0c0e6808f00ca034c37387f10dbe45ec69480b50c16183c60e817b141d378609a8de09b33339430891311bc64b0c0e6808f00ca370c6d08db705aa475c07e92071b31475e6f18dc31b420b54308809b01de121c1f592c49b331bf40cd8695076e0c648f28d4d24c236d2672c6110136378c96181cd011e0194350869f19ca03bc1618483090e122401a802107b20fac96592271b3236e4020844501fa475c069809d0dce0af43f886df0eda029c20287390afa092a965cce501de0b0c07e8de30c2244c404d848707d64b0c0e6808f00ca034c37387f10da61abc8e5c0651b6637b46f282730082111403f4ce59bc603f467291b3a44e4af2672cde307121dd430892c3039a023c03280d30dce1fc436f86af19c945ee01d80a699cb026c04786951b860a3c1498295006a08742428d9f0912472c01f80a71a5518462908de3258607340478df30c2233946de917b1bb20b7c07e92c8a2f714846f191ee99cb18446f185211be60b6c3578dd88c23378c2908df325860734047819b00ca1a543088dbd05a21abc6ec83b7063203f406986eb0fc21bf43908ce5236518466f185211be64b0c0e6808f01fa45ec30852c99b561b0e13986c2a3670b440cd86951b561abc6ec83b7063246ca308c0650d2a02645e582931b56009c01a8211043a0b546cd80d304e200fc37387010fe2167c3089224a36701941399160a2f7038c6f185211be64b0c0e6808f00ca1a545e582931b56087416a8d9b01a609c401f91b30dcd339619f8ce522f54ad62cf86229bc7378c95a82dd05c20b0c07780e10a42073404792cb2262120c24a848707b24b1407e80650c42167c96792c91b514b3e03284b5240e369e03287790e4210ac2228da7042e09cc12c52c58a420734047806523ae496c6d08db901ea00ec25a827325894b2e16e82e1058603bc0328dbd1b5603f4964c273042e18842cf85430e01378e95a82e1058603bc07085211bde44c424383eb24ea378a962c44524af495c0694de3839a023c6d68de91bc609cc07e84b52583111413652bf84e61c0295cd2750e014a9634a80990526009c95252b585e24ad2952c6a10d3e1a5404c828f052603c410e92a4a56b4aac2908deea55b0a5c12952ab8986189a952c10505814a2e34a928981320b7414980350986121a93cc2c30c4d49ae25f926985ba189a92bc6eb132601fa907c5031ab9480e35786d6a3df1abc6f951899bb634842909188a3af34746df8521233636f28eac503180d066e07e819aa3074af46db46f18de2034a8bdc5211aad45766ae84b31aad36563558d949b8f375c89885211bb13666290925a9b2b36dc1688de099cf140c6734d518912120a673c06502911d760c786e59b8e35e223ec5dd08f91aae16792ca88eb35b4020844500f90f9e18c826486c30b3c1af8013002a061423a8280833703b40758627033509b603292028337066c91380091a4a1d7437286cb037e03b406f806504da0d846bc8d912556075c6ae81172306034c37486eb0fe61f843838779030a14846f99131090e37b41ec83eb0a0610a42228de486c30194372819b0eba00249138d250d5e09b691386cb037e360c6b58ce71bc236dc0eb81fd1aa2034c08b86e90fe61c1c397878504da1774290847d07ca060423d8015030a0f9c29786ab04fe0d8414d90f684db06fc0fe80d30dd61f843bc8dd904da44c418c8dd71aa7140c920475d8336489c07680eb01be1a8434e869f03c6189c00483d31a4a36643ae83bb05e637846db8dc51bbe354c01a821b090e0ae46ec85dd144d354e0cd86e51ad6489c36581bf01d60394032826704ca16dc18c83331bae354425b91b68ebb066c07680eb0c4e002434e86a103c60f4c6cc92271a4a1b9434f86951aa61d746bc8dc322ba0ae410d819b244e1b949558d79037e03ac072806504ca374c18c8333073a3574945875a8ebb1b940cd92270d9606fc07680eb01ca037c0328615231e09d43ae82651b2a49e401a821b0bba4ab23aec6e50336489c36581bf00ca185406986ed0f9a1d7437387f10e220c641ce860b253231440bd81ee9aa71b940cd92270d9606fc0328d6b1bc2) (q (ReplayFast.packedGroup 6 0x38c03286111b423534049831d01a647b49284ccf839e35746ab8c118bba35325e5c31d028d23866c891df1a551e1600886af1af11c96008819b01f603d46c58d2923be35ca37cd1c90da509f6008819b0d2a35ac6db809704f91846008819b0d2a35c46de827da2b6064a008c0fd002107f60af834e8023184400881fd0df204d4004924504e609f237cc1fd002212b492641fd802207f496146c387762fa20fec01103fa0b8490841fd802207f4008924304e61b0c1af86950c22296a377cdeb1ae91b0e00892c3002202f425a84b124b502f625692688023184400880bd026a00248eb827c88fb44c42e4427d8c162a7a0c1c06504e64b5205ec01105c6066c34a83b7017a0b140c182f10632023c6d6833f19ca356496681170392354a0c1c0bd058a066c008869505c60edc18c808f00ca09cc8b087250f4e1bbc0e680d2817b0044171918503361a541db831907660ee40328dbf01322f2c8ce82931b5a0a541088273058e44b2008c611011e01940e686c3244e349406986e90fe61c1c39787851822333c0c180111bb637846eb91311bb2481c2ee847d08f6004c00a8489030209fc0ca82950532348408280bc802334940e6808f0021060e6678c11039a023c03286c3244e349406986e90fe61e1437387f10dbe18440c18ddb1bc24b2c6ec809b233612ec37c8d208307333c60881cd011e019436192271a4a034c37487f30e5e1c1c30880118d2a0d7c470818503060044089819504fa0a5414c82971b3a1abc6a18d2b1b3e01746f74d9d8d2a304c3058df89b2701c422a85b70879333e36192271b6e4af4608c1cd011e019436192271a4a034c37487f30e5e1c1c1708c11199e376c25f862b0b62377a667c2e10c22023c34a835f11c206140c180110226065413e829505320a5c1788d3f1a523674672805d01ba02da608c2e1244e36fc25f862b0b623702361c1cd0c22023c03286c30eea034c37386e90dd61fc43f987e10da61c1c39787850e4230446678d931bb6375c6d28de1226209cc6ec91f908fa167c1ee91051ba9364e30892cf0eea0734047869506be304c0c2801104fa0a6491a8d93249236ca6c9c1cd011e18441af81850006455a667cc11039a023c03286c30eea034c37387f10da618440cd8ccf1bb6375c9688da51b6e01cc89892a504e6376406d8d93220a37540208de49b27034c37487f30f0a192c321859f0b821c0422a8db8999f1b0c8c48c11039a023c03286c30eea18441398d930132333c39b80e701de167c3078273011e019406986e70fe21b4c8af8ded25ba379603f84410879364e36192bc8e6f026406986e70fe21cdc34a91770e020c641088deb05220a5417c4ccf81321a546f24c11839a023c03286c30eea034c37587e10e421ba43f9872f0e0e1b9c3f886d30c22108c6c98ccf18220d7c6d28de104e616848fc4c118c86192c2e48611011e1a5460988e1030a060c60880110226065430c827d1a86472c14a829900be34ac6f7c105016d333e32186c30c96108c2e486111bde1b0c8c486110d86364c321864b084617240e6808f00ca1dd406986eb0fc21c840cd82732306468c95280db0c86192c21185c90c22333c3088d930846023c03280d30dd21fcc3c286e70fe21b4c8e591011be637fc1ef845b25c9468e21186951b8649542d0839b1821460e36181cd0eea1a5407180ef2306379614992db051d364e321864b084617246d68ccf1bf11b0e0e6808f0d864b346f282c52346364c96c8da49b27023c03280d30dd21fcc3978707259a184434a835f11c206140c18011032a09f414a8299052e4b5c6c951a3839a023c6f282c50d864b3496c8dac9bcb073436192cd1bca49a46db4de5a5c2073436192cd059249a492d8da124ea1104047806501a61ba43f98785259a1844313862101b635446dcc4db002a468a361c6c31b720b14308808f00ca1a5406986e90fe61c1c3978de51b4a0d7c4708185030600440ca827d052a0a6414b8d939a36486c6c94de58dd61f8439084bf00ca09cc93b4db98c221a546d692d31bb51b0e308808f00ca4b8425f926b24f236dc0e580d324ea1ba422084450fe636e438387852202379431386c301b64b9623b92e38912136a970c6951b5a36fc6ed82d301320b74149828f03964b6e108829525b54b7e1af831d171d4b4e13992d2a3af09cc8eb52dd811e019406986e90fe61e1438386110072001c0018005007611dc0c092db1a5612240ca8295017d4b6e047806501a61bac3f087210c2209cc8c78257063237aa96cc21725af35443105275811e3684139927523c933a63ba82cb19d14b5607780e30d2a0a4c1478211052a44b2969c35f14b54b3e96786af25a3376c25e8dd6a59f4b346fc84bd1bd94b3625f84c51bd14b2e1ef847ca58b331c29c8caca58314e4603529b8a0605228bbd17701a549861669160a40f026494d894aa4071abc6fc51f58fe61e12241c09b0905479603280d30dce1fc4369807f000a1c028c4c6af1b6537be6d28de1199f16843058cce9bcb072c308808f00260f7c0c2835f0d85378e9268de09b8f034c8f681489b4f026c2434d9985c24b326a8c0650b3e4afa672c2e10c4d1b5e18e919e8d8736f49358dee8c23378c3088ce50d861b5c6a880f5001246226a8cce51bc6184436186d71bc20b4404d92c3039a023c03280d30dce) (ReplayFast.packedGroup 6 0x184600882c51acd081601c827d03361a5416f83b7065a0ecc03880650d421a743558097237a064c08783d7040a03c4256872501a6024404986108e4b00e40cd869505be0edc18c80650dd61f8437e81470072066c34a82df076e0cb400892828d5700e413e847583361a5416f83b7065a00446b4427d81fa066c34a827d058611d404b819300620a4c8f3447580220b1c6b1427d84fa00e4008818f08ea183409a447584fa12b4926803884fb09f401c83e705b611d404880931b7911d6008818f007209f41f382db05c604d403280d30dce1fc43698d9f0bba4b221f3c695012e066c0c9810f006246f40ca8179007201941d983b723520a4c1dc83191a56024406986e70dd61fc43f087110dfa07bc0a38d4684fb00e41c480111ae2358c13e84ad0966378a13ec273002235c404980390336019434a80d30d761bac3ae8d670fc20b8c3909221076d00e6008819b00ca1a5401c8d6b250a025c0bc819301fa00c4019810f07ce376489884871bae03bc25684c3097609f41498d95012207443c280d287cf004401c92851ad61a5404b819b0326043c012803101fa063c04984751b4a489c6db8d250bba378417086ab03a201941f380d28d5712b42578d991bad0f9e03286eb0fc21bf41f3814688eb004401c928503a200e40088d6b0d2a025c0cd8193023634e407e92290da61fc437382c701260194959403980721aac9138d250e3a074c898809b0022066c34a84751ade064c0198487097637a223ac09b0336019434a84750e4a064c07e8033021e121c25684bb0f0a4644069478580ca1bac3f086fd25363562392c01100ca35143658d7901fa12dc06986eb0fc21de43928da707b20fac6b684450a0610a223ac01100ca05e43658d7901fa12dc06986e70fe21b4c3928da707d611d2392c011097635ca38ec4c319c91aae01c82c9086e026c0cd86950d56064c01984870976480a355c2c90f0a10de898801103360194261928b1b4e00cc1f591691ada35bc6b18d670082111407e827300fe1b4c3f8871d24ed00e6008818f0e4a00e4913875d02f2333c3928039244e1d7434a80970336064c08d810f006600c407e81790d56307403288e11bce355c69d8dbd007a024421b92c301a510de03880650dce1bac3f887e10da61bf403e814708820c6421b48e18e4a00e4913875d0d2a025c0cd81930236043c019803101fa05e43558c1d00ca024c9598011031e489c03880650dce1bac3f887e10da61bf447085dd1b7634dc928803d063201f4220843784ca03bc21b48e18dce1fc4369807100ca350c6f6803d00fa11046ff85b7087500e60e98725183a1dd401c80fd02f236cc3928775183a00e40bc864f0c860d3c47084b124da0a540498695012e066c0c9810f237a065407e817900ca034c37386eb0fe21f8436f86d30dfa2f2c67392c70146346c03d82ab24bd339e049806501a61bac3f087210dce1fc436f82950022063c139918f0c1237ac380825b08e20014109831d014e35241558d1291c335d44704039802235e43ae8d711ade358c04984b303a609cc07e8011031e019406986e70fe21b4c01c8d45063a18248bb403984e603f40088039023248a4697403980e602640088065250201ec6b080390082087401b83e91ad930763928011031e3074913875d02f203f466786ab19cd34a61dd81ee99cf1d7434a80970336064c0878179084646b4008818f00ca34a404980d30dd61f8437e8ce7182330446ae4d2980ca36f46ab80910a06371a60ec1d30e4a1dd43c2809702f203f434a819b0326043c21191ad00ca34b406986eb0fc21bf46d087250eea1e140bc8d2d01fa108c8d68d2924da0a5460e4d2d8c86108c32585c9012637cc6ab92250a0624c260ec2730846190c32585c900ca354c8c785a1183a0e2c8bb4d298f0a03f421191ad00ca34b495e88e10122085c91292be8e4b1c9467281d30e4a34a46e0809703361a540c98025006635346d4843f0b5e36c26a6c7251a52370404b8179033603f434a8193004a189c16e8033059209cc6a68dc3087e354436b8d569b871b5c6aa4d51842e02442588d509a9b1b5c6a64dc1859200446b88d63002249a46b38217012603f40e98ce325ad36e628f851921ed34a63928ce50e4a34a40bc81d301fa0b2431382dd1a5a36ce6d58d5704e61b5a696c3df095e024c1648695012e066c0c9810f02f2019406986e70dd21bac3f887f30fc21b4c35f86fd0e42367c6968da1a536352a696c695012e066c0c9811b021e05e40328217002e00f46968273063a45826cfc695012e066c0c9811b1a6e48a46d04d298e4a00446b88ce50022358c139862705ba359c10b84af01260b2407e806503a64ae2392c69501de038c0cd8d9f032600c425f80e90e4a099c2d88df68e4b1a5407780e30336367c0c980310526046c087817903a612fc39284ad00ca0b24694809101a61b9c3f886d30e4a36b49148d3e9b3f00446cec4bf1ae535d634a80970336064c08781790022063c0328093096617746d08d4d063a051c37f87cd0dda034c07d80f51afe477c68e48e183a61a5404b819b0326043c0bc80651b862f2c04892c30dfe1f3437688e101a5354e34a80970336064c087817903a635749078db3063a4904470c0fb01ea23823aec0110eb934ae6a692a11afd2f2e0328d5d179636ca694c4ad01de))) (q (ReplayFast.packedGroup 6 0x2f404b8695237a064c0ca810f0e491cbe04980d301fe362a392c1cf0dce1bac3f887e10e221bf40a3831d1afa48fc694471d82f2351c0e280ff0776034c37387f10e2207cc2a98d5a8e0f1bbc0bb875108e6024c1648179017a025c008869519ee48cc6778cf3063a073c1dd80d30dce1bac3f887e10e221bf43618ced0236491c0c846c38222051a174c2e91a9d121e0088cfa83fb07f437744379b6a17746e9436180a2025c3508695252107f62388d4f03fa0ba618e8da283fb07f45ce418f847243ba05ec06700d2352a01cc0bd244e00e40c782e10c4616c46bb40398072371401c848706c100e61b082e9086e05a40ae864f0c860d2401c86ee886f0d8444382e98d860d7c05e922700221a8434f8695086e1c743908a5b17d20ba456d8cfb0572086c38347218022442238ec0bd0d421a741e7922700221a8434f86950e0e086c67a82b9052e442456d470780220fec68082e100e21a54132833319de44248ea46cb83ae03c2361c0bd06c200449138cf902d236d21b0c0bd244e01c400886a10d3e0d8467e8dd91b6e1b0c6f085dd0d960424383808900a2014c027920905721ce468a899a8e0f004467e84611bbd1b2e1b08dda8d870b841788dda86c31a7435083d3017a489c1b08d891b7a0eec1af878486c302f434e86a107a60d848d9869d06be1c742af8c170bba0eec6c846bb896637e21b0c0bd05c20bc405e83fb05c21a7435083d30d86072c9138d250d96339406e87251b7e1c8402786bb0dd21bac3f987e10e0e1cbc3bc83610c460fec39080710b3e1cdc22080888e6f1cdc2158de88d87489c3614737895e37a2390c06b1bd10fee2628d98817b0fec05e8d69002205a467846bd813243d21fdc0bd1ad6358c1648d5f01fe0714671801119e235cc1fd8721031e026435e8d768e4301a425f86270c420b742cf8d2287f70044678810904de35848ca8d76817b02f41fd8dc5090f00440b48cfc87f702f46ec808f1b0607041fd92711bbe37146c180ff1b4a01a416380d30dd21fcc3978de1002233f40368ddb0212118424380891b6e006c35e4487858e004467e86a1042e177413f829505323484243920a8d7b042403686a10d3e1a5423091950112007c02782c105210fee1fd8da48c230b74315447580da014c04443fb9b06070434e86a107a6023c25885211bb649ac25f80ff00d20b1c06986eb0fc21c846db83fb058e01a4179927687f736dc0088cfd02121a8434f869517d2314413d8ae3057246546ef41fd871e184205ec475017a00441fd40bd817a11d432786430a421af40fe86ee817b1a7435083cf017a11d40b484368e3b1a5438e4475817a11d48f746e58e2207ba23ac0bd0d3a1a841e9875d086d066e04c86a10d3e1a548e8828e817b004423a819b017a0fee4708d028337066c16e922a817b1a7c350819b01320b7434a828f0526087416084750206009c16481cb011e02f407884bf098a47f4372869505ba0264149821d002233dc88483fb1a824ad439b447583361a5416e80990526087414782950592072c04784751b56366c6c4806904de0eec07f80bd231d11d60cd82dd24561a7c350809905ba1a541478293043a0b041088027052a02f416481cb011e219c08080f1097e13148fe8dad0d3a1a841e9864f0c8626b41a78474935b023c0e582c90d761bac3f08721256a096413781611b2d219e0088cf719e648cc6a080690776463a0cdc0110336340c43388e182d23722433cdbd06be1a8434e83d31b120eec3c2c6951a6a2fa20cdc78510ce1b940cd48878d421a740b483ce833700440cd910902be1af2433c5210d7a004491648378dda034a3c2c69d0d420f4c361875d8c9e190c29086bd0dde05841a747258d421a7c15e81b90e4a0d7c290869517d22b6c1dd82991a2d1c9668e8d7f03320eec29089d08d87004434a8cf919e644241af86c28e3b14845f446e58a4205a435ec6a10c9e190c34e8347079e1bba35dcd8b01fe4aca356c60b172d184634a8b97171e11c45c5448782ce06da23ac5210ddd10de00886af1a190f9e90680a684fb26b41c889bc840b1ab41ae8db88337193c321834f00221a5467b8cef19fa442496f418f8dca4a620c1c0111a0900e62908dc8802300e4008819b0d2a0b7c1db832d0766489c350869d03060f5c8ef91cf04a64a3439c4183807211d4008c03903361a5413e809b002205e40c98033090e03bc1f3401184fa026c10280c3019a00e4008819b0d2a358c0c78d6705b60ecc1db829307720c6401a8183090d063e0088d6304e609f4898846f0072063c3258643086e04d42e4921f14be28948e7919b1ae510de01c82e3255509f601c819b0d2a09f404b8193006220dc34a827d012e066c0c9801d006205e401c8437026a18448ef91cf04a6091c39c4611840a00440c786bd0bba221a21bc03902f20b8c1f3d1a902f208140e881c71a8d09f610280c3019a00e4008819b00ca1a546b1827304fa02648ce82db05260a541d983b7042237f213ec01100721d741718d9d0c4d081601c820501fa09f438e800884fb081404d819b0d2a09f40c98033090e03bc25684c319d20f9a13ec205226200e400880650c96190c6b18d6f04e60b1c21b81350b9212dc2d08d2310ce1aea102c0fd007209f40cd869505be0edc19683b3244e1a8434e82050c2246f4355c20107ad) (q (ReplayFast.packedGroup 6 0x1b223f9c1c323d50d8616783608fe3024460f47e981264b2a3f0c4b123ed1f7e34a91328fbb434461746c383861b0a3ebc1c323f51f36046917a8f8f0b3490c407f80ca01fa03dc06500f50206032808080fb019403e408380ca020a2c3c65b0b0d162632d858882ff023c0bf425780d2095a053c08d014d09fe048827e8303023c0c04185811e0612216c06b085910ae035842a814702340514479812611e2214c06b085110c60358430885f01ac217425d80d2097212cc06904b1096e034825a829b019c0a6414980ce05220a5c0670295051e033814688ef024c23b447b812611ea052c08d01490c5632e83148627197418943178cba0c5a188c65d06210a0604882808cff196433f46838cb21a0a2c5c65b0b15160e32d85828b0b196c2c247c18fd21f723dec7e90f791d3e3f4874e8f671fa43d947ad8ff21f7a3c7c7f90f1d1bde3f086f68f071fc48d0476b8fe21e0a3b4c76b0ed11d663b587588e931dac3a4472b8ed61caa387c76b0e1d1eae3d687aa8f431eb43d047938f5a1e4a386c7ad0e191efe3eb87c68f731f5c3df47918fae1e423c0c7d70f011ed63eb87b48d8f201436347a9900a1f023d3c8050f711d863b087a88f331d843cc47738ec21dca38dc7a70e3514c63e685308f4b1f343d247978f9a1e5a38ac7cd0e291afe3f986be8edf1fcc3b747198fe61c6234dc8010d351fde3ff869a8fbf1fdc34d47d98ffa1a6a3d1c7fb0d3519063ef86408d8f1f6432045318f4614c200bc6c7002d1afe35f801699cf01a49304ce3822e019c8f046e983821ba2670c4bd1b25333e32e9272983b19cc8aa4c17813244ea608c09922792f2e030910a972f01cc87f40bf812a02fa05dc0950175099603882648903026c240448581361212134c07104d1099e038826684d701c4135429381320a4a145c09905150a3604c828c851f02641474a5f813243ca148c09905210dce34a8372887301cc21c415580de055205cc095017102de04a80b6811301b404443798d2a0de21bac69506e90dc634a8370937b025c86d418d812e06320c5c0970315064604b8190887701cc21d443d80e610f24d6c011247123861f89114910f04248ca486780e2434a3c2c0111a191de60088d088ebf0044681475d802234023adc01119fd1cde0088cf88e5f004467b4725802233d238ec01119e51c2e0088cee8e0f00446764705802233aa37fc01119e11bf60088cfc8deb004468546ef85c64992376c6d50fe61bd409946eb8bfe1aa2374c08f0226065c0bf46e781fa48a2370c49f0ab11aee1e586a90bfe092a2efc6030571150e16480ff07760be21b0c09103960d7c1b0817e88e70e04874443f81b618a221bc60309450fee29f854324810f56039843e879b47c43ad436185020ba694e870a840b042c26d41fd8f4e1d7a0c9c3d50d4a0f32069c539160902f63f88704807308146e48039040a371201cc03902f208140fe81d502ee193c32183490ea202f49138695012e064c012803104ca0b8421b40bd807205dc327864302f208141a487510d3a1a841e786ef08e607f434a809703aa064c08791df012602f417482c903a6353c0a386ff0f9a1bb406980f91a3d07f601c8205090e05dc327864302f20d243a8869d0d420f3c1b08dc503fa0fec9138d2487f700e4102848706c205dc327864302f20d243a8869d0d420f3c377847303fa1aec8b480eb07f6177c6c046bb82f21aea1b0c03906c208140bc86e124ce05ba370c69f094e440c25446bb823605ba2edc08d01f20a8c02280a2840b00e4008820502d2340c67e809303aa46f40d5819523be05e40088cef249e33ac67682c900ce073c02185db01461b843f986e92565176e0088295053249b467c4205807205dc0088707244e3494102928519fa37646c180670386059c04980ff1a7204446ee84b10e49081634e86a107a600e40bc82051b12355c1dd8df10abe13f42a98c40840b1c1c9138d2500e21a7435083d3007208141b0816707f6019c0e785db01d6036404484410962177c6988d8d022213f437345df839e03fc1dd80670126025c34a85df032206548e045df80ce024c0388031021e099418c81470dfe1f3437680ff01a5176e01c869d0d420f4c9138d25040a0fec0e7806706c201c404b8695237a064c0de810f0202022422085df0bb61aec373c1490dfe1f34376877b0e5e440c22b8d851b0e0f7421446bb89fa36322efc071095a03c417086bb08ae46b22edc039237a06549138d2507f6073c033809301fe0eec8e043fb8126489c692869d0d420f4c01c81791a8e0eec2ed871d095e45741fd8d548bb7489c03588fb1aaa0fec6084205812605e4008923319de33cc03381cf0776081467681110962034c37386eb0fe21f8438886fd03e6051c0a483190a661bba102c01119f23384350869f0d2a499c67582bd053249ec5718ad50bb6177c102470780221c1c8c08cfc8e4b13f46e34707802219343838d8f1a051c1e01c81790c9e190c1a7869d0d420f4c37782c902ee1d4405e809308e61c740e7870701b203cc39b80d28e0f00e40bc864f0c860d3c34e86a107a61bbc0bb875108e61c1c0b3836100da022439284610d160d62392c179017a0b24049871d039e1cbc37587e10dfa1d740ca8725022234fa3aec1cf02f202f404b8695032235ec087831d029213f46d7473782f2) (ReplayFast.packedGroup 6 0xbac4094ef784f63cda72fc7e522a2333a457c295003600b44578297048e259a457c295012a026404b8ee31eba0a8c7df4863852a006c016824701c2099404a80991032204c40b823512ce3b7c1af82991ded217e1ab887311a6217c40c8813102e199411a9115199d217e7fd8f2d06ae21cc4318f2f052a006c0168247077e03841328167118a217c72f88a890c70a5400d802d048e14a40bd916112cd21164228235047a218a422c845046e22ba8b0c2951e6245848058898a2c30a5479882ff046a21b48a2c27b19e9228e42d82351145402e3328fff8cb24a5a3aac7550fce19fa797ceef04f63cba7fdc6b71e6b038406f83b707a53cbe07080df076e45847784eef81323cbc7778199033a3cd2777cf2f012a026475f81971ddd3ed607080df01360edc01c4f379e6e20c27b9c20903713d7e100813f0369397e04c823512ce3b7c1af8fff04e6397a76fd00b1ee60c747fd48eb812a025c09681ba90e723ac796887311a620d40bd895092cf025404c80971dbe0a647df48d38706025404b8201037122de04a8099056d21ce469896710e6451445b48d392ce234c070802d012e3d7c13288731e4a08d445b4f5f852a3d7600d802d048d259e46988970736259a792cfbd063a3d7a770c31d1c5609c47af4ed39dc20c747928f5d03423b4a4b3c381012a026443988b70a8a08bc11c82bf0c02259a796c0df005605522d3c5a70cad3b8604a80971f6a3cb40d08ee09acb1f64367862e99eb026404b83691aca33d27dbc7d90f6a160a797c0950132025c7718fb703423cba8bbc7bf0bc545861cd88cca2bf0e6c462515d8ad216128adc01b005a0932888cd690bc53ee62f585f5123d3cde0bd894a9e6317ac2fb88929de3025404b8f3122223cdc0ce8ef09e633cc47dc51158e9244528abc5f1119944f626f84a6a2770bfc8a14d19807601f468c87cca267025404b820303713bae0d081971dd544b636787d8a22b1fbc33f4f319e6206847735111832e0664761510b85b2088c133510980b602ea882c5f104f61fd491e8362845308a41158656a20702441629286a1ff086c13350f59b220e1405c50f381b2137268fc3e91a3d436e08b8dc6a1a7024c2588782a17309c4109823e9ecb07741b6818a9d2b199c3584e3b83b203c26ffc4c508790a2e10e828a9bfb17cc6d74df98ad243ba6fbc58b1be743b433f4df18ad216226f7cddf01e2025c8954ded9ab2178a6f5c6cf0fd537a63cc86dc9bcf042c0818eca9bcb148423b4de3809604ca6efc09905b603c26eec2df04c91bb622486ec9bb7044408b8eb6824f049c8b34dd99c86177471d4dc780ce371a0bfc111033a07240bf92af0291375e0308dd58b2609326e8c061006d372633b86569b8b0b1410a829704fd370e07780dd04ce007c0444dc183b604840aa4dbf838647cc0a54dbd83ba0db416d83ac98230db46084dbb8bc636e61c4827906e136de89f87669b6b0e7c18283709b6702d40de4db1841a157a6d7c5670b0936b62d287a70f5d36ae35a86a89b53046c0c54da58c161ac26d0c40f09f1367e2f987f49b3b19442ca4d9b85b60ed26ccc10509b9365e1ab868e9b271ecc3e24d91820a02ea6c7c2fd0e920c426c6c7e5170d356e2f68d5a928f18f42c149319262251a2f2c5eb0bc9362e1c783669b1317d43d14d87882a13e26c2c6b70ab5360e17e8391064536063ec87bf0bcd24c629f89308bcb182c2f24d7f84120f423c6c7a90f1935f616d83b29af71f9433e448f8bea123a6bbc5770aea00da0d3c52d034d35d6322859a9ae746e41de4d6d827e13ca6b5c37d0d5135a63df87d89ac30dec3544d5f85fe0da26aec21d0519356e04980911aa935663f387c49aaf4a5433e41a7811e02340f681a69aab15a42f34d5385b60db4937477d80d21df48ff9197240a003412c4d51812612cc3c14d4f803a091a6a6c05b0171352e02e824c9a9307340e981d11ec91f8621586f900fd053603385030fc244940a646c38086019c07b8d470d86473436f4d478342028a1cec2c907760e726a2c0f9091a011c0534d4381f2123402383e69a770b2c1648e949a730104222842b0df201f269bc04f017134d630184a89a63037406d86269a5f01548854147839e0c740a34d2d896a42e22dcc5b90b76195a1fac3f507e6195a695d1a7028d348e2cf843a9a4312f421c4d1f88a210e268dc06f03be03c2689c3b3076a0dfc6894d178a4a1e8a365c06f0d9534561da8d13860a44aa1d1c3a301e134361ed84289a1704640aa46ef83be01bc3774d09817a0602682c2ff06c5340e08491109a0300ec03d4cff833a04ca67ec4bd224d33ee2d783d499f312f426c436182060d8267bc0db01b20eca159c2b505661aa267ad23d0fe90f161e286a899e70fa48934cf1806a1082677c149239a1bca676c503029933ae3c191c499d30b8c3144c2f87d20f523e3c19502650bbe17787c6857712f41ea42b785761a9c15b4c1f8be61eb24c9c2e30765201605b80bf020a44e2376c6ed00f9200602188008dc31b84371480181461b8c37b81328fff1a6c1f7c76907790fb61f783ed0cad1ff617183b48dc3264c03d434d833a0d321b0c4df0dc2136a1a6c11306c10d161a2864906991cc639892bb07390fee0e983fa87cf02341f3470180d21c023fdc06922ed1fe63328dd08b6701cc2d946c980d6))))) (q (q (q (ReplayFast.packedGroup 6 0x9d480148f98a0a2172463c90b118e172c47c48c7918e1414497490b921623e613988f89217172c2e8890a91f301b400c8027049a09bc7328fbf1176095417988f891770bcc45d4fcd9bfa3f2645c83109f830f6c20148c7918e09544aa4fbf81d2035c2e784de9f0f231c4aa825510c13dce139885c9ec70bcc4764f618ba20932497c92f1182095442e4f5f81d2039c03980710ce6189c2e34d6b8d2a35aa7aec769101936ce1c28db29e6f109c42e490b917a09544854f3580e601b41398e7e9e630064013824c9e5f03a406b84de873b07141ce4f2d858e1c02364c6c904b13c96328865504593c1e1be83729dfb0f6c22184289def0b5412c4eef804200a401780350f0f435c27a477188ee100c3b887869dc3448421c4edf898a10e2724c5b721fd36d606e843e89331264240c3eb0901358616580f9240933d6113826492df0dfc35449698a4206124a3c3f90cad24de0928154924b06541ad817b2376393a17ac10101110bbe04985dd042e0bd4177870085eb0bac13f921705ea4a9a48fc7bf0f3d23761bd8db491a701bc036820d02d923360388267005a03c2465c7e50f62160a462c6951ac1230e330867c90f317e443c44698d6e44a215dc469057611b244bc4f909d61082448c6750baa1a2a446c63d062922062b4858290f310042c1487790ee1ed42c286370c7a19fc8a9831490ef1d1c3f583150c7219fa439c1d91bbd21b609a82e30c451d562b9875490d31f643c8849290bf44fc3d9894706252136304856d0bc118961c28603016a0af21e5c3910779022e31286b501160e041e580e101be0edc1e748358cba217a416ce6b20621114819462581160e0404a80990c4a174c30082bc905340ac81a85dd20792066304903c8c4b0f2c40c886901c6038443686250c12424a40cc3cb01c6038404d809910324184843862512d21774849481981c20f2c071862501c200b413288191052424a3e9c7b30fa520a630488cc9033095481d468d8d6a1a3240bc12d062918ae35a868e8733025404b820103690a8620a8468813f418414c8f188117022c04f82a111b9027e1e580e101be0edc106819281170f2c04f83990d6e022c40b868f1126038c07080df0ce6224431583b70c320e6c83648178796226407080df0132205c418827b076e0e6c82d48178796205c0bd881904f614fc49b48198132025c7e648178796457c40b827b1295205e07080df01320edc82d408b8732027c0458951112e17dc44c8835060605ec294914512dd1d562e685948a3b0a8c78343998542249429a892a854314fc29c8940853b00b4132409f853a231404f88ca853b0f2c4628899103205ec14e887681170f2c3aa88d301162064462817b053b026404b8fcd04f62332045cf2d07961d5404588d30cca0e6414e82a1128217dc454809b012a147472484a907fa106440b89448a3b196434d874924fe04b4106816e854319640708095013200b404b852902f60c0c7e68ee51ec60a8434d875906ca0c741328fca853b1d5479683cb11a60e641818659012a006c04b85e90a3a14a40bd869b19ea3b947b18759053a0d947e0831d245e3f2a28ec08b1282083435386a31e690e66414866507960e6432c809b0132025c418827b0cfe3f3482e87e50a3a1eb240bc23d1bed204e2678562872f4384358408b812a025c7af875501160e5c32c88290a4a0e6434d8749102620b440b823d199d204e41485250cb20e643d687e50d361d2440b866524fe19f4096850b1b0e207a1ccc5f110610e5e2a6881907062132045c08b118a027e29988c281173cb41e587550cca14b432c809b012a022c04c80970bee1eb43f2867d0a0e24dc181852d04f644147e68f871e0e41741cc8397013e12c486d47558796038404a802d012e2224132881310ee0c0c3328f2d012e05ec7b18fcb063a1d5240ac7e522a249fa409cf5f10290f2e7da8f2d06ae21cc1e58879123e21dc18180e1003600b404b8265107a234c40a8881077e0f241238875102604b40b383130e82222491e817b06ca3c9477082751c8d22063328881111a1adc76f88890a523ffa440c0e301aa026c04a854d0a5a402c2f48eef110212a4253840f09bd3bc63a487ef0cf93bbe2f788929dbf17a43544ed38cbe3ffa724c52f0a52245a4b3c6010d51204e7778ef106be204a48fc38111d7025404c82bd056e18048ad48e38b0a22e63da874690f30d5c43988b90cca21e4457c7e50cfd21e61e588790702025404c87b1116e08bc15e85e90c0223948ae88e291470bf41894851812a025c0dd43cb86ae21cc1e588511171226e04a8097027e06ea44cc383012a025c7b9485190a2199444d823505fa48c2426c65922ae226446588eb24fe1d2434d85251189211632c839b21c9204e04a80971da63bc23aac75506c90f2e796835710e6234c14a8fb510260f0c0b48845109a09ec14b83cb12cd2136070802d04ca026404b8f611f923f3c724831d10992116469820d10892136139884c87972334418866507920f2c35485e9003600b435d891f10c714bc7ff484587920f2c1e180e1005a099443188a31dee2112451c659109a232c8ab88990a5a08d442fd119199d211614a801b005a091c04a80991dbe211435485ff1146028477e8ed7063a3c22409c35710e6234c42f88af052a3cc4409817b12822314296900a9027) (ReplayFast.packedGroup 6 0x522031c4411d2e33bc18d80c3007a01cc036875d063e044403180a506c20f8c13982c70dce1b4c36a91d907623cc4811821304b2167c05384190ba9029e06b80190f8e02e2052c07300da1d7422080e901ae006473b90c10f9a136487a855880c70c7c07e807300e2018c05290c12202413c85d82c70dce1c1c36940a5863e03f401e844100e6029c1f182730dce1b4c36a91cd24461c6479890231e3e084c0148019014a0a8c24482410afa1082053c0e901ae136c0538f311f7d029e24a848901fa00f403d86d30daa47349118f310dc20b1c75080a580e6009c05280a7033a387414a8299028e3f14608900c9d4301cc0318f1d0e0f0744869431f81fa00f4039806d0eba1104038806f0032009c7bf82731f4e01ec7d586d524460d8476c831f0912029c14a82a30e0e3dda1b0c0e901ae00641b0849d21e93a7615180a2828f01cc0378f77203e04440a34e97863604b427c47cd888201cc86087cd215939de860849d215906ce0d986a899df0c6c37bc12d1e55030e18d8ea100da01cc037812d01ca00940618e0f0dee39340c681ad02d91bde036807300de38e409680c31c1e044407481c902921bec8e986f71046248c27c817b093225a474e46f780da01cc0378e39022207240a486fb0762474c0618e0f01d20654099818100963a5c24c85211d39030e036807300de38e408880c31c9a07246778cfe8187010c036807300de38e408880711cda0394012818d22ce065409986f30dee4734371814702923a34061836d01460a6473b4ea180da01cc0378e3909fa3a8267fc04319fd1c2637b87089e5701b4793c06f02d93b7632384f29cb31654714c65109ed389e3418e219bd618ba3ebc31d0fad387615180a69c1b15cc2ca4d078fd61a0a39cce1b0b4238a2383c59304951aee1098256884b183c1c88e9487931d2418b431b80da0c6c8dc91d507923aac35d806d09f61094493816523a11aee039806d1d3d0f26039806f07920f8c35d8fa709fa3dca35dc073217d10960b2855c879301c4037844720a61c1c7d6431b888203a406b806f00c6009c18d80110d760f841e48445088e1ce46838f2b1f463ec470e80fd04e61f348a285591ef6136c7b6803f091212740e384251db9341e1e4850308820c6c35d83e1088a111c7b9873981d2035c038806f1e8a3e0c82490591c3a140c39c43c986361aec1f0844101d2035c039807100de0f248268f411efe112427e8e1d208a1ce482743c986361aec1f08011088203a406b807300de018c01383c91f523c9c2248e1d01fa09cc1638f9f1f561f348a2855909b63ddc7b48495007e071c7d2807b21a61b4a39cc73909b50f26163831b04e603f40e886bb07c2467c36b83190792341a705c67f22a60c4a683c0731ea642748cb80e701ca1adc1da488381fa09cc16387831b8e1b4c001807a8d770c6c039807100de1aec83e8f9120721c1e2818f728d7701cc038806f088e3e348198f35079313f442e431b888203a406b807300e201bc036831b1cfe39ac7198e85096a13ec22182c703a239f41f084db093a382c0b98489101e018c10688ed05da0bdc1f380031b8d0c6e1f08707088203a407380d700e601bc0368019004e387470687791d4238fc25a81d10a06388426d831b0d46180c24f855f2342220c14686bb1c250c6e0368779101e341c0388e7100de38fc0398ea100c61aa41e485590d1223b472c893905ee0eec18d90e29c4301b47588e0d8e0e11040368e0d23661f3471084fb0dea0f247b14e2180e601b47514e0d9c3a110407480e701ae01cc037806d0032009c26d8e0d0eba38e427e8e210d52157c301849f1106468414686bb1c1d383606b844101d2136c70e84fb08861ce47068e218d6e3d8a706c06d0eb6039c00c80270d52157c301849f110646841468e0d0d771aec8d1473981d2039c07280270f9a451424e82c11106388435492a50e71388635b82ed11d9387635291968e0f1104039806f00da1c1c7118e1d1c2e389c28184431c421f348eb8f639ec621728ebc0e901ae137c1e4c6b70d520f242af51d580e647547a884471ead47560368e24a3a3154c72b51b980e646e483d84472111472e03691c51d5942b68568449218942de2228447216d471622390caa383140c49351bd842e1c028cac5fb047a0c5c800c8b90b153c0616692128f9b03a406b91948dc33efc07e807300e24004780803f05461b843e64fbf84e63efa8dcc06d1d0546ce039806d1d373a8c2218e9a884b0b1c10982a307ce029c21286e324a60962796c26f1e5946b60e181f2a353445445151a38532396e1518e5aa34323b41768882a32f05942af51958936136a8c8c04705320f9a8c7d2ad0e6d22ae11c88aa9e5f18e418943e380e601c482543e188823cba18fc0e901ae136a18dc5a105aa48148ff843100260f8c1f09241063e0c6c8c4c67d0d8e1f8a8c1c77b23fe448c902800b029146062b485ed0b0945ee2b985969ce709bc73951618bb2175c2b9859aa2bf159c2c1515785a61b5a8a2c5931a95171e8a883168b87171c32285c29e63164c7985119863a0b4c6df51058c0602d425550db8392436a82ec7e520b745441884815902a1a0a7fdc23d0bf6162a7e7c015000a1f82202c4050ede1b52346c67506a61a327b8c4ff1ee134e61ed8d389f7f01cc038806d1cda24be13a90009217)) (q (ReplayFast.packedGroup 6 0xe7c33a835311a60d1a941c4270a1219f43f587b90b454a0617e866f0d8d49ee45c8316a4f30c14924c67706951a06924868092df1a544b74db99b721ac293bc23d24eb0bf4188494787ee251a1e4c3c90d3521363ec87bf10992bfe2f68afea4e717c42f78ab69b1f363c34d527186f60c141cf8372a4db49b42fd85f9160149b658e85fd19452bfe2f885ef15fd49ae02c80b8a4cf07b43ff52618722475292fc5ef0bda327292dc1050171495632e8d56a0bb41745c343ef87de203268ac18d1a2949462b485ed249f446c2c2524985fa4172923c3f7025244846d35245892a12ec27884eb1b4d490e25d84dea47f19cc2e4523981ba369a91ad27f06260bf45c949e182f62782917c09b21ae13c427983eb027600da916cda7097612aa915c0ed076948a60198da6a44b14e465452218a6632ea90fc3811b55486e3e287b31101486632c865b1709484e0f68556a423142c2848cb492230064488520f80322432906d1610b393d4e3318f52a41700c4019829301de369a8f6c0eb01da47b2903c1dd0765357e0bb8d5ea40704b418951fb87120c828fcc4d101e147de35986a8a3e717cc65d4d558bda35528f7c66b07221ac28a9c1f501e14506096817703750fe61fc8da6a277197489d4f7f871e2e1c8a08d049b0349fc8a98b86923f360431986350bce247c2914d818fea36043cd8f7ea3db0a4c01a8da6a3d710443aa51e18692477e0ed81210319475e08584dea3ab1b344514f2f8f5a1e8c3f2913f1e5e19fa8d1c5cb0ae6468a8e8c53f1969472e0f681a89c1b172c70651c58f8646ee3e8862ea37315a479651b39bfa09bc2d251a38ce616fa8d0d13f062d467e3a08310a32f171c3f24cb38a7e32ca8c5c5ed18a94516010824ca20739dc0b950f58b9217042e79126a1cb039c01b50e3a1c2407a85dc4110b3542e630590e2a16f018425550ad8e92228a830c5e50c1641663df880b0d6141366b98680a0931074822c2450b353efe33583911f7d407e3078e949f9f07540784dbf80ce36fa2a2c38f0a89227e00c889e9ad317942f58d68903b006440e4d599ab217927dac65b1f693f1611182d905253efe12a880e9f6b17b42b48d809f5317cc66f4fa5a52a1a0a7a9c5071aad2e0e2f985eb1705201602b88048f8f03fc3e34d61811a358243bc5f310ed05360e8814c9e5b17cc7a94cff822633fa70ec0451c3937c685b90ac92d307344b44d798406157a6b8c03f2171351e0218d468fe30b3c3f847e9895e1fa26b7c65921c9359e1128f2c9ac717b46f8462b86ae18aa498c08f012635c48988d6f0122359c9138d63251635e4325864312613e8e34a8191006646ec0768da703ba00e217ac04f05e9297e16c8a5e9f3f1a547da4f838b421b227bfc63b0a453dee04780911abd24c62d085c912613dde09684f69ee724d429989489edb04b418b4f69843609927b1c305068d3d4e11c85849e8b13c4323868e9e83182c3174f37899e156a79ac7a90bc93cc6018801d04993cb619482689e57086c1344ef78be6160a76cc0fd0d913a8632a834a9d3b462c03e4e9780a648ba216c3db085939de68581749c830a5c2a14e3789861842364cfcf0d91384e84390930bba41826d6c5eb0bea17cc6514d378c1e182c6434cef8cee15cc2df4c179d5a471486049a9809e118417a498b84260b4c12b492f820234da125c21d0495249e32b83ed124b15ec01b48f98b5e3b7a469c223182d231e094916690bb09cc49746238c4621744c582391331217611a82371351188e4b88985047a25ca310c62101de188a407c60f0d6220243a787bd064218f42d247078ace37f43078dac8dcf0bf487b431b89ba1192031c5a11ded006600c8063063601bc038880f088e3e0c7d884451f463cc47bd8213058e09cc37387070da5203e037806d00e238fc71784431c6e390427d8f311c5a09bc42e47cd838e1e0a3e3c1a11d391d8613982c723d11c6e369807a8e0f476479b82588def03a407386268dc306b405c45598be618ba24cc2131e5900a601480e91b4d0fee0e180ff1b8d0f863a18733220505fe8928430818702340498f0280330c6c096806f00da05b418d812d02fe234c0f1854d00c6006422381110186074425a8503014a0f8440788ed0e061d84341854b0fde1da41de8391072603f41fd43e181ce03940388503127223b41aa88c107220ed47b9904082ff0c6c00c8063007a0444061812d01ca035c037806d02fe140c05286fb127205b41d883570f8e083a0bfc0630a060c6c00c8063007a111c088812d00de01b4493868302da1fb40f187ab0aae029429692a28033018c038806d003213fc1f091cb1cde05fc493850b0186249c49c835706aa231c47c417f80c60064221806d07c23a6418d84ff025a03a4072806f00da0094491816d0406208c0c689251c9e05fc708849907c7148475243e18636006403184ff025a01c403786f703c60f842a688d311da0f8c49c84f30c8e195426c83bd07120d3c1c888c089b31d9c3f38b8687c713fc088867b0a221e548e680a480330c6c096806f00da05b40368eab00c60c6c22080e901ae137c08880e501ae01b401280190a9a074425a8503014a1c0c10187611046152c0c68e51033a14847098ea7092e02e21b0c71b04810c7e24a84da828f044405240c380da0c6c09680a780de05c2052c1d10a06) (q (ReplayFast.packedGroup 6 0x152e41b87a50a9514c611e92c287cb0c149708f62862b15a42f6865b271a4e7494283e50a6214fc5838bc716ce322c11e866b05fa149c3d1831521ed14c62b4865b16e22c446538bcf047a19a417e83110e8e1d043da86c71ac611de27183fd09e10f969ce9285271a12241f29321271a4e74942856908ee2f1c5b382fd047a0c443a387b51e5a2a3a23bd38d273a4a14244853f07cb15a42f6865b032a2dc45888ca7179e08f433482fd0c164e8429893950f121f142f083110a8e1d0423b83e50d8d4e8632d93950f454e7e6dd8cc4a73b4e3498e539b9506149c54c5399816206f29cbc7b31bf94e5617e865b272a0c562718314a5af08e496b538da7224e329cac2fd0ce21f029c9c177036d4e4631586471ad94e3e29a8c4ca71b4e0c1769386a71700a491253898cd219ac5e453878a6a034a9c2c6551ad94e0e29a92aca0b341649c0c5690bc522e611c88b8a60b17ac98248b9a4ea22e48ae4fc99f9245728bbc7d90ad245da6dbcdb7062519be2b6866f0c1209542d2537f881e4bd2936c4c3128e369a8fcc4c923f12bfe57f926c8f371e6c3d7537d87ea0f52928c65b24a14d8e3319362a6f70bcc56f537985da0bac534537787fa45829bac2f3143d4dce02d81baa6e3182c8f7536f91a64db619683709b3744ac6cd8372a57b071c95e48c3a65e37ac461536b85fa450a939c5730b312d869398b61157d4da60db81bb020602ea6e4c5731b91355e34d8749062218e46ab5367a6ce17bc2f88afca6cf327c2fe8b1a9bdb37b433f441d8bfe0084058841d2459203e335880ea6cb0bf43328320a27b025404d80d501c644f29b1c56d0c124a0a011c09700464d229b0c30d06e10a26013822d051203c29afc097005a4b7a014c029269b4d4c9a65147827e451c88481baa6bb141c5a7535b827613da9acc56d0c12178a9abc6650b114d5627886a31b394d4e29c853516c94d465b88b5d09aa2dfa9a7c6591f494d365b8853f16cd2d862fe8b60a69714ac2928b5aa6930dcc1ba809906194d1e04b809906e90c36185830d006d4d160ff81bd020205b29a1c5770459450e32e9142a68304fc1bf81bb25be451c00f80baa67f14ac2928bbea45b48b4254533d89524cee08284dea673198c3328bc6a66f1fd43cd84d4a36f0d5c3494e9580ce46da713c60b1c4d36ee2b686191b763a52992c5eb0bee2c52989c5eb262500a699280290a722c141758a8ca64b14d401453078b961a4294ec5eb260d480e09f929c8c7f138c31f9202a55b14e461f4029805218ec58850f18c8e1a2a7eec39f255918ee1758a98805300a420c91d10bd619741bf863b08324c7a014d1d100523f742f5865d06fe4c7c31dc7d90fea1efc870879b264a182c23890f12632178413c83890c760dd40bb84d4a63f149c9924fdd8cba44e42ff84a9020a4c7c2f5860b1fba06bc27c4fdd9fba359298fc4bf0c420fdc26f4fdd8a32146c7ee4d6988e2149c6b487d90fea09e43df90e1263e0dc299ac7e50f8614642f253338cbe4cc633f87eb0d9e3d02997c60f0c5d48be2e285c123d7131489343f78bfe47aa014c02907ee48ba996c60b0bd638867108b8687ef0dfc2ff8419248a13c427c84ab035e0fda995c539195d480e90184f6a45f121401a8021245d4ca65e7852717814c9e88b8246a0bb0bf482e53258a7e322a98ed31d26472c44990c53f160d4c7e1c49318a63b0bb498e52ef8cea0c141bf92eea63b312c29f8c40a63714fc5e353198c16178431b86b0a62f08e45135315846a49d292ac66524a94c4e2fb8b22a5df0dc446992ee87ef194432a83f70fbe12142ff859aa23b08f488e53118d6a2312987c65f26054c36296852b13dd4c2e3078e20a6130fac24253078bea17dc58051d1a3a2331a982c5f70be62c72981cb8721de1f9431e905aa5ff2c6c66b8877847a21dc09692ff26030ff427c52ff847a17dc6fb8ffb0c723f2297ec057016d465e8cb8682a5f714ac2928c98a5f32c542998b0ca443488466552f78a5a14944ff52f5827e13e2979c5070a1631ca912c53524494bc6295852519294bbe1aa8f62a5db08f411c8a2099434bb4293852519414bb6664852b1935223689f888ca5d704fc27b52e98cee15ec32b52e7847a08e45144cb78a7e14d465b4a09a5ce33242948a08a5cf14942968a00a5cb2d742938b70a5c3234c1b84f778ca2191c7bb52dfa2560dcc16d828c934f4b7c4d3852916e14b7e292852d13494b765eb852517a1289611c8a24a5b740dc1398e82a5b34b6461a852718954b66292852b1865327664e852719854b5e11e8a1ea5ab14944c052d38a1631ba4e9c9d10a4a274a7bbc2610b91162632c8d56862b44fc3d983151eee1622968c3fd1be54b3e02f8420a59b04b445152cb8a1232c2964c23515454b1e93d8d62a58708dc51b528d8bda4a327bbc3fd1eed4afe18283a906e14af607f8498a5734ae4295852d13d54aee2978982a57332742978a02a56b17bc64643cb83da0f2a959d2b316ba14bc4d352b38a5614b44d04d8f8cba363a957c695060a19d432b52ad86a23d8a955c65d0f5937ce2f68df311014a9611e8239142d4a8688d8880a53b08040de529b84ca172294bc749252d462617e9188a53314fc65852978c720c4294ac279057d4a460f69260a51b17c45735287846a2a6a68ac18d1a2a0dd2942c30511ba) (ReplayFast.packedGroup 6 0x4ec605482c0a75f025404d84a89d6337c475853ad8a0641f2689c14f0695008e1bf80970132037c0708d1300454d2e08080baa5cb4d2c97253ab8aea10342ca50e581c243929d4c6530c8a0d228e9d1d30da94e9e1c1820903794e9633b85c4a747121401c53a18aee090c2cb539d83aa459a9a4c03703124d229cac1d91b354e36517850b146d4e2e044816c84a7094c382518f85fe463a9c2c40d1ddd4d7e9af8c0d0a4e300a9afc5250a5630029a0c5fd0be230ea808c097013244aa804c6a50379147628e90089e1f026c9a04efb9df60a5c1518f0e9df73bec14c9010a6a70e441c78ac2a31f0e3c1b247258072463c392519d871235ba129d19d04a60a6439b535183ba459a6a7c0311a9d4d061f58036a65712142ba83eb0b354c860888148a62f12c4696530385b60a4a8c7c24f231d4bbe6d38038a58f19442cd52b1996e4a16657853919911b363668310a41f3a141399038a34b0b7c13341af835a06bc0ba4d838cd6360a8aec50321b545561c783bca2a741ac3579090975719dc7fd8656823f047c5d55109871e2e2272ec03d00f9295652a92b11481358e6b18e5d04e63ff2842c235199d400609286569ff70c1c7fd43a980e2039c1d44ffb861200da72fce9304e6410a52ac3910736295242ac01910a935a6170826685df0b54177488380d2220a5f9c52b0aad2eae5f9839b175505ae0d6812102d5358e13a826f1cd5336e7438cc184e640ea630d0d7006e04ec27941f5837a06ec0fa9166987b02d42534b998caa0d1a5b7c38f23492db6101855c96b314e429a8a8c823f0e441c78b98823b047408f8656969307fc8a94abf83b20eca545c355068d1d1617f82fd1721190672f8b868c73095489b449f871e407a1d4c06f01ca0ecc1a243a385e621521d0cb2707362cd2115cb4b05e628f2103c3a1074507de55f822b00524c1443e863903ee197c5ac874516dd07de0fb8639093e00a443e837f060a4d7c35992ef07560ea490782068c732d240fb86390c822c3c29f91548c8300a443e837f060a4d7c35992ef07560ea43208207849237e410385628c730bb40fb86391516455231cd305060a4d44977823d07123f248ae86390f5e43846d241f7845600a40fb887d16da2d245b7caf90a122c325b6c22b03ee4c14014887d1692197c3a28b5996b214245b64b498cbe0a2609f92d109f107de982865b03ee127c2b4828915da2b04569839105fa19ac6d2880722a21f6c18984e319b50a2624f8c6122aa0a241768baa851315a41444a8b8a7e31220fbc0290d660dfc34a91f703ee195454584f083ef00a41bf869523ee1acc0fb4b03a0020c42115c22b157f00a4465c6b70412157a43cc56910f108ae11588cb260a04fc27c83fd0d061f943d888810b163fec98b48cba60a08ac4658b4905da2afa465c569027e13e434183fd119521f620784cf09f2156c35184ab036215723a2c23d2605190600c887c8a3309e4990422b8456330428c83050e8a08ac982865b06fe1904973813f09f20ff46b187b50fb245542938b0305da30f25b1c64709e11d161bf8029027e080c27c81bd093a1572320cb791ad22d8a28cd3050456146424f87450caa0bec27984f116de04b41fe9155258e450c29386408e8b00a4982822b0a32080c1bf813f268213e40de8dc1268a442228cc49f005245541ac92850ad2196c2ae92450996133c63087451b82421428f8519224e2f3627587c1881213c228ccf91210a41f428c85030f461f045e6474586fe1d12942c203005108ae9c280290d664cac124855f040f00a41bf869523ee181497783ab0d6619d4347820700520dfc2ad9285099608aa9a8d2ef00520dfc34a91f70c0a0ea41d5935f0d664cdc44f8df90ab54cde3598f36a65700a4359837f0d2a47dc30281f7a50a07da3cdc79b09a92dbe5b7853f16f14c8623785e6a5ff036c06c83b498c32d2c1768ac0893f2c8c1768c6083ef00a41bf86951b3607dc24f52e18bb216fa961c2030ac54a1694281ab0abd19063208b02a53315a42f0528589f22a2e24d855a893f06e4354849f0ac1190611b8a8a8a2f1ec48dd4289847a196c3358d8f24ee0bf43a485170c8108ae9af837325be44ac196822b0511455662982ed162d3d767ae86b0a1ef19cc87b50f98a7e311a87bc6b322a9204e35988129ea70e44368901e9bf3134c26580f0831f32c42848f528053063c0148df90f113d4e9bf8c7e9bf3063c9c54cdb825a13ca5c0c6591ea5063e9c2818e8a630bec8a143158a4e327a0c7c53121ee063c18a8cdb00524bfa5b8c527266d063e5b8853121ee17b42b4865f031e28845b8865f0a6208f42f68df896ff1944275922e924b15e44924b71a1ee0c5465b8cc88a6343dc5bf8531170243dc32d85ed16ce2dc4272850916a64dfc972934102ee43e49a84531a1ee2dfc5c090f715762d9c3318530a437102427b4b81a1ee0c545c050f78a6a43da8c4c12d2601341e6838584a1ef43dc9a9865f24362c542f685692311486e9a9823d0bf64c3c87b5189831e287a87bc535062a4caa7b1c3fd25e91f0617e866b0f81341e3da8d068f9f486c9c047a58f4a1a0a1f0c2c507c114c62f685310f9d2c1e33291888f9f19f43d2d0ed22b91e6e3cd8d628f134a646614315a71a00a418a878919850e5e1cb87ce8f130c549c6802925310c569c6831523a1)))) (q (q (ReplayFast.packedGroup 6 0x4d4c562839b15a92e8e5d1839b17d551ce1be9472a8fb3d542468ecaa8f7070c27f814a9a3303d468c5479898a0f52a3bcdc7230651d60098428a8e70ddc0ee8370a8e307ec2ae546f96622b3411e8bd6a8db0e3c1c88b90a2130e44884546b945a4a94536546780aa02225b8c5ef16e13b8e2ff9466834b1fdc38681a4814309ec04d80950132025c0508f0d1dc611c40bd88e4a8d3025404b9410a8cf10649d74919a8ce24642928916a8cf149c2958940a8cb025404c86a30d4a0afaa31c37b2021518630190fca4cf14b49334db785fe36daa2cc0950036026401682b728b20932a2fc60108d1517604c8097060a0ddaa2cc09501321804a2c4e099c120a6414b8e04a8b7038c0708627234551661be82bc9bb337647184e5b833207c2704ce5b1c11515e2ff8594a8ab10647149292a8a717bc29787ac917317b445c54518d3250b24e2c9c5181a14b44e149c58a5214944e249d393a614b42948c4aa89f453c20784eb24595136100813f1b65512e34a8c12a5f714ac29789c4862b4bec18a8cc6a08b180420f9044a89315dc1219292a5ef4bdc5038529198d511e3008419016a48b409f9384a88b17ac2c44f5d871e3d748aa52ed8a5a1eb2876d0ed1bf94b263d8905ba0b618f42c34b7b946e2dec11b8aba96334bb49648b189bef17cc6fb54438c7a0c42a20d1c90f2950fe2f9930ea87b1be48d4540b892e0414a054259858e0962a1dc49d1a994a862f692a09ae719946b95439820a040423554378cee0d3a1b4c2ff04f60da2a1ac2390c8137b62b686091bd91e9e3d38740915722ac86a543385be33d219cc6570b92089c19c5431850e0ddaa17ce65088e408a678c01f19e10ce616f833904c950b611c930ea85717fc20c8594a00f18042cb4e73883213c2734d0071ce639a2803c27304ea401aa12c0652849509e07e9426a8531a8434f82b90e49509e07f8e56a84b019c0358e38a053408c25b9028804f00d40168027003e0dfc9b054238436352a39dd40704ea1cea9a5c04f2695508602c8d90a6334bbc1f580388ad7017c27843ff87360c0c1b14007854603e400a80070e3e488c38c80a31c3a090429785f30ad60ffc7db459d8bfe1672932c09905ba49925ccc64717312e9e5f7839b174d3e0e10d833f1bb91b4625b8f82880b01041ee848d080a03d403f463185ba0a4a2f0c5eb0c621efc2f093190c661b42318c80b0fb218c4358541f897a10f2a0eccfd0042022251ecaad147a08f4514541b846a08dc5c24ab195622ccc11a8ace956308e411b8ab0a64f014c993429d853a03c2a03c03f280d1cf638a873ca83300bc21054178076028aa0ac1170291504e88b8d4aa8230e0c0dc540f844616c4133540d8236063239dc73b05f1502e25d84daa37f0b248df54098b56195aa03c27500f550167d186fe9a37346c0b9540389fe143a9fdd3fb1ffd5006227929ea7ff00ec03e53fd8bee17cc57b53fb8cca198c5d753f981b203b426d53f5803a4fd21b2c30306c94fde048808f1dc54fd601984208ac745c42b153f3a0660c7483353f180a6093412393ef8c0216529f6c10908c2137c17a84d7097612a29f5c6b30ac54a3e2b9928ea7d3088c16c8264898313041f883d4a7cf115c04453e58efa10ac9f1c00f002a1c02192c06700d20c929f0c2e104d52c1e32e8b06a7bf182c28b9180a7bb48741c483cea7b7435c27841f983f20e9c0c953d9871209441a353d78be6182c47a521da03e48746fe423b8476333a985c3510402064a398c5290f590d769858b8684330d7410c87310e8523d62b487b50f7e23d42c2519d8c1646741e94fa58cb214bc7d251c5a38a17829eac0611e1d366624b8d98a7a7168483f4ed9858e3b629e8c5eb0bea2a229e7c2850051349e0ea80970216349a0c5c1d50315495e0329256a79b089c13453c79ace0f549be8035066a09a2966c1d109fa4c828e0c4b51df946ce04c82d901e146a625783df08511bb608981c103010f1e01e86ec87830f1c1e086a899db074467650c78472162a7e6c2391f991d5620a86010ea93ece09691a89f2341b42d090669f0f4b3427a492385fe0d9237bc6f70a7214d4491495b80e601bc7c684fb1f21000e001814892af140c819495580e201bc32986450695254e17f86c6920f454417f863f0d8d218673585a11cfd1bde37b886091eb4e0411788ab84f20ae237bc6f711ea255c4ad8019120e4f1c4aa860f00e601bc45589530ba23ecc8e090c69157006448393c712aa199c30791b3203e0e249e68f8711561c1a9e6c07100de0d4c1a251b38ace201c40487b10f7a46ca9e3c07300e2173c2e14957a78e2554330867f0fd61b3c4ab53cb8c024f26714859a92af255c997c5eb265d4f1e00c890700e601c42e185cd12a6255c5c393c58fd61b3c9e1c5f31e8123d617988f4a78310543aa47078cce1c1a3e3c0430f8d4efe05a8d34a53317b494c53818bda4e028dbc6b5236d41263019048910317b444052938bfe4a4a70ec0f91c394ef63598d789a8f03dc6a353a18c024e8290cc65d2431437e33a90de8dcf1974373511980d24462362c0670d8936c635b8db0a307019c8c153bb83864c82391c7230db201ec0028258a1b7023c86d53b98cb61eb29dbc5270f454ed61798a50a76708bc13c82b6a4cb042c9324d739ae619fa6dbcdb722a932962f585f51949) (q (ReplayFast.packedGroup 6 0x469e7638ecf1bb63b2a88cc2931e0e0a3252ed49314b939061ad829294bb00c413242d79c820b0c01882651c82446476882d714b9455e25f8ecaa2333904161803129513a7678388d306f139061638ebc9bb7115467e4a6b860e3ddc97447279d7a084c76380630e4e494c3bf949d096e0b542d080690b5a10c4762800f00aa525475c81c7240a03cc0444a1584de523475d498ba9163af2441c04107b612dc221859f08561dfc36e80fd00f91fce07d807c8f3344047644723a2163af219ed183085101e603c8eca837f1c0c3cc850e80f301e476741a9a8fe380203cc1a91c02525475c80791d7a0b1c07f81a91c02118403c8ebd05a606fc047800b1d6e076c0ee8eb51d860cf418e91a70e450b4e25a82d31d8d1c8e76180791d7a06a470088871d7609bc4c541bf8352380403c8ebd00d206fc41b912328fe3ad40d48e01292a3ae403c8ebd067a376c0ee8ec3254e446219ec1bf254e05220d4c0791d7a01a40df8ecf03523b0c0ec81df03ba3ae475a8eb71bb603ec047833d0e463b1c169929f1d8a0b1c139804123d10b4e25c84b11da20b4c764472383523b0c0ee8eb7011e077c75a80791d7a06fc25a850311050cf6220845b08aa3b1476380411d3a0292169c3f111f106a619e8eb503ae3ae407d80791d7a06fc13983bb035207cc2a98ecc83530cf475a81d71d7203ec0ed8eb7011e01e475e82d300d206fc38887150f061c8c25a859f03523b1a19ec0791d7a09cc03c8ebd037e03f48ab429f8da6020a0d4c4b109823b220bfc0ff01fa3ae4a4a8e0082a703f4a034079835201e4700949302fd01e60a981a903ae3ae407d81df1d8601e4075807b0db61cfc14f826527d2086c75f8e411d750a7ea4981a882a706a407580e501be344401f80411d763b1410d826704ca19dc19e81531ba106a603c8eb503523b445358a150fe60a7a52ed48f1d85285675a8079037e03ac700829f01f63b34953814b22461b64041807b088e00fc7678ec71c923aea0d4d4c514d606a40f1816c853f3ae40ec8ec303525314a5741a99d72076476181d51d6e01e407680eb01ca037c68782250436088c75d8ebf06f20d7c0fd8b4914ba25dc29681a90e1e1a6c14f82b714294a9e27e8ecc94d705fca4a8d1102de0ca419a8a6b07ea52947674a6ba92a3b3475a817f06323ae403c8ec709fe51ec381877f096a154ca4b9471151d05fe03c93e901d60994112949b1d8e05fc75a8ecd09fe525475c8a470fe652f20bfcebf03be076c7618eb706f23b341af84fb14b101e60bf8eb528fe01e20bfca6b02fe01e2535d27d01d6099406c807904d63b44a5c86af1d8505fe5358ecf0b6216dc7688ec7096e0c64a4a8eb91d9611840bf8ec301fe5302535c0d901d6099c00f8a6a80f303ac700807921fe524203ccecf1c0201940df80eb0b3e16c42db85b51da23b1c25b80791d6a077c0ed81d71d863adc75c82d7011e03ec69c92a71d8a485ca51826527d2084475f82eb0fe1528e07280df1a220984a51833d02a6374475d40799d9e16c476885b71d8e12dc70080791c0203ac132821b292309d475d40799d8e140c768859f037e0c640a587030efe10bc2188079001e004c36282d705a2524476154c7a24a052aa62c0eb295352a4133442d885a3b12a61c3f309ed10be281842e8fe70c649f48ebf05a20244075826504363aec00f826b01b229ac70087f31d9e12dc2db8ec6a98306fc16b84b70a0652fe8c18dbf0122003c75f84310b3e442aa5ed27d1da152ee18c8264a97352e476385b71d9d52e600f80890882088c75f8ed105a20984018859f096e52e421794bb296e3ad2a5dd4951d72070c07f9182a97300c4a5b85031d6952de0ef8154a923524475f54b584363752a59d0d70cad05fe16f8109292a3ae40e1917101123b1400f83db04ce140c2cf817f029552c617094af8d5e3b42a56c3bb03e50bbe25982eea9570adc14b8275143152a62d88ecea0030cfc0aa81232001529e8ee8ecaa94b11642db8dc3087129ae767808908c23b2a266c1c505921e0a063c0c7099a057c76040c79a22057476580c71d860cec1a18a6b096a3b1a535c3f5172d13360ba832f1d863b2c063ceb902a201bc76680c701aa036c0848e0102ea0eec199835106aa3af41398a7114ce141c2848a6b099a298a063c15100de0c647668d1128fe38040ba8333066e0cac75e80c71d8e0fd467e91dd88aa3b3a063c0c701a212b422384af096e3b24768809b01e20b7475f821704e6095c8ee8082a94709c4a50cec106663af26e8c3ed1ba1527e0e78ec106663ad2a07c2c3058a0b1c1658ebf1d7a503c768549d89f63b32a4dd49d003e526c044549d81ba5264a4dc4591d9d526601a9126a92f3bf48b88ec4a92b05a4760549386663b02a48d3e9291f0cb47604ce39f8a0db46718eb6a37b114ca33471b812246f212dc09101263afc76484bb1bbd000612d87fb23b2000438d548d910e3b3aa45c26f04e63b3c75d8e01110e3b2a00ac5a1096e47fc929842b002a018a36bc6d71d695226760948782c252167009483888e3b32a40c15f1d7207046e08eb6a8ff058476045ad8b420f6c25b84308b4f16b42d353538b9a18048b04da988a223e2054c385015206f25f5c4f31ada36a25d3d0b1088a3aaa5cacb95174a0e6c5f64b9587220e3c5c94ad5974e0e441c78b94958b) (ReplayFast.packedGroup 6 0x380413a8ebb053f086c6eb426d824a3804762844504da073c16c8ebf053e3caca558eba853f04947008ec5088a010413681cf05c23b4425b82d91d7e024416f8ec305860a7c13a8ebb04b63b0214fc17f024a3804a4f925684db073c1708ed1096e0b64077817f024a38042cf825f053e3b2418f8ec500820f6c222826d0fc10a7e7688ebf024a38042ee826d14f611147628dd71d760adc14b8a2684db049470082751d76375c76288831d99073e038817f024a380403280791d9634cc7648093053e3b1c13684af07be09d40a68ebb1d823b4487f91b51ed20ccc165859f1d863ad40e7920523fe520c215429f9d9601c403c84bd01e200bc76785b708aa3482136c1251c02520c25780931d9605fc0928e011d9e053476882cb053e09b492b859f007e43fc75d429f824a38040e98ec3067e0a7a18fc45b063d155609294848a87089c1334125824a3b3a261c2cb240904960928eca887f11642db842d9b8610f2092c12508c20424a0e4125a81e05fc0a68ed128fe3ad4a4a8eb90972070c7638d030a06007c02a91831d8a16b41ed8ebd0862167c09294be85a73ad40e786d684b712dc76682cb02fe111c12d8ebf01220b4c75e948b0da10b4e7668447236a3cac76183331d6a13fc0e7947684b70b2c0bf825b2216262a14dc03f059605fc368807f1d7a1b4c038872d00f20b2c6e286d11d7e46cc75e425b888e1b44391414d85363b3476785af1d8e167c0a681091c0212fc12d8ebd04e616cc1698ed88537053425f843e84b7036c95b414d897e3b3c03c86cb1d9a3b3c76084c30df238041638069085a3ae40bf84bf0c0e01e468785b301061b6436d87150e7e1c6c22d8ec500820a6c2a18ec31e4e03c40a6809703823ada0a6c4bf00f203c412d814d23d1150e0e28543077617dc2aa429b82fe181c68782e305ba3b0c75f81c50a860eec14d855583e615546b2471b82fe12fc03c84df10ae21542a680f105c63b0c0e294ac8df3340c2308d2f00423b340b08ec511f23ad4763844309fe29d2261c4bf00f2130c75e8273142a3802216c4bf00f252540858e01085a09cc365cebd09870b842d888cc885b3b340bf84bf085a1b2c75f86d309863af417092b68d97525470084bf010616ce22484471d8a3b1c2d78d1e898747647808ce70b3e057c75a831d19d23b0a216d4951c02042c25f807901320b7493286cb00e6006475a8ec71d9a13fc04186f923523b2471b859f220210b21e6c3e91b510cfe39682df067e3afc2ee83cd1d8e39246e28eba867f47349f48319067e338c75a43cd85be0f7c3b591c90e5a12cc3f485dd1b8a3aec87f859f0a7e10c216bd1671d6d0b4e25a8ec708aa0b4a0c2c14502d9053600a802d003600bc04d8ec91d9e12bc76385af08aa3b8200ac1851d8e12d401883cd1d7a130c16f94bb079a3af426182df002a3ad40e881851d8e140c2d98eb705ae043c0a6924101223afc1b68fc4829b00c40a644c382fe130a0a6c14d0b3e099a261cec3030a3b1c08780151d6a1c6c0e8850305ae490426194ae8e370f3475e8319006252c413244c38066130a1e6c0151d6a07440c28ec70a060b5c087817f0e363804a4a8eb90e4e3b446e3803101223afc1e686308e4f05fc00a8eb503a20614763850305ae16e62d0948b0b710f362d98eb7030a3b1c00a8eb5021e0d6c1b68ec3063a33b41e6839c8e3705fc00a8eb503a20614763850305ae00cc13985b90b423b4438d84c381263b242618da68e37005475a82d703a206147638503021e371a2dcc77d27c610c22d9c1851d8e005475a82d7011e05fc1dbc4b522b906a600291e8829b061476380151d6a043c012802b00f203cc0788ecb097605347644185830a12f4765418580663b2c8ee9126824b0c6413440158066005476881251dbe0edc00a8ed105c23af40d481211d6e0b8c76182dd1d7e0d7c0bf85b9021e3b040b08e01290e057c0418eb90da61b641dd80bd0e2a07cc29a8184835309cc0d44125802a3b4409281231a224ba200ac0151d7a00c409181251a223b3c760833304d216d4a044015a91600cc00a84b7234d0056128817f076e03bc09281230066344400a8e011d9e3b2c44384611d7616cc39340158b7201a40908eb7011e0b5c90283b701de00cc38d8ec72912005238dc3d5224e167c22091e48b7304840e68eb6876f1c6c1db92291d910ede3fd8ec712d23b442598e410056009403c871b01e203cc2dc8ec314ba3af40908eb705ae043c01983d50b3e0eda3fdc9691da2297475e85a10ff525a638d86268ff73904015802500f21c6c07880f314ba3af40908eb705ae12bc3fd81c11bce3ae23fdd48927c90ede034808f039a1fec41b831923c625a41db4e4194ba262a38dca5d1d7a522c765817f1c823afc25680dd0b723b0c52e8ebd02423adc16b802b097a1bbc7638ed10b42073438d4e418b723b0c7208ec1065e5202720ce4109763b2a720c1211d6e023c16b84ad14ba3af4034883723c6043c0188e4092d30d6c4b44e419d9239044b445b982423adc091810f00620e24a5785b923c6455c2618ec912d20d7c9535157a95e04940918d1122ae4ba62d38ecea2af18a4a574edfa8f23b1a2dcc03302460494a5781211d6e072c04782d714ba3af40349157106e344425a8ec70b72529c76f5157804a00ac03c80f322ae03c2953d1191d7d))) (q (ReplayFast.packedGroup 6 0x3dba9f6d3ed1ff13e1603380691f0901e603c8088a7db154c86553d3a1264f4c81d53e589fe46a29f1d1251d7d01ee01e80fb00f54b0e35192c2a76302440468f0a87df0fbc80f539389f613f47cb53598c92194c2e05349816a180c91652e98fd2172295bce730ca24a4a77bc5671ded285650a83bca54f05ec8d34c1f8cb6307a950c65b254110ae353842aa3330b2c8cc529f8cca382a63bc9df0a5231da797c6591e5d4a0e1f484f0a4f745c49f65265820e11d292dc01b2831495e2e6917aa4830e3c26c5231a03209bc81c522986b205ba26cc4d90779485e2f58b76a40b182c2f58d64a3cb17ac8a151dd8be6262a8e0c15f0abd46d68da8712935f0ba416f8ea084fb26bc13e473d838a03fc17c873d03e546d68f88ebe935f0e3c1cd89ae9a0303d468051b3839607247cd407f888201fa592c391071e2c92095c12b124946c6601852d1381469e1c58364987b194c61e519385fe3b6611c8ed8a31717cc542518381f20f9a8aed18b18ad455e1178544a297065c8aa5149824652da87ac8b915412a3654c8539151943ce09c8141006d112e33e87eb0f02112a72dc1c11cb5169633385a4885f12d421750e38d2a50a2855c383276107de2be81f69b2f1ad46cb45ad86aa16b2129d1cf04a5416607a93fe9b3312ec6cc46ed89f647020fcc1970dd900be1a881f8804700bc01146c983621b22365c1ab0d95413604693f69f93076c8c94fbf8c86192c31085c5098a44c492680389e4f0414a1d4f0186fe4d22770c38105813b7e2f690589db317b47e44d578cba355a768c66325053b3e33990f482d7046c0b542ef80d20bba392c6950e49008e00d80229d9b14ac24747cf8bda1f3a765cc6b0a7231da764c8e1253e129a763c1031a993b1632c865d16f13b0e2278cf88dc3040c3704ec180ba452a72dc0f71cb53afe0e494149d7b0a64a0b4ebb83ba377a6aec2dd1ab93a863238ea0974f3aec5d3844708863a6275dd0bf2156112474f4eb98d66156a75bc1430276249275ac5ff099e10442514e499d0a221c8444e4185be09aa71dc0290c0625ba71bc60f1ac9380630783969bfb14b43d14de788da30bc2354de586aa1c7a6e3c5f50c5d0d4e130822c85b30d4c16c4dc5a1be055249bc9371a1613ca6e1c40709e136be09693929b5315cc9494d978ce6365a6c4c6031ad535fe2fb87a296af0e2c1b2819720991c7e2e791128d1b172c346430196ae2cec5948fbf145d08fe25f84de800f09bc109806905460114046871f000e488c38c86bf0bb6387411f83010a5e17d409791429a3f17b42fd8aea8b4b15b430c85a48a2f17cc305851711010e5e1cb862e85af183c16b4d11812246c2687c2df06e133b693d8dae99c749ec6fe4ce18a5a263a61ec34906960b7c2a14b038b22175252ed0e30f5d28568a48320931708e44b4c65d0fb21a6c3da87490b0923e62fd823d0f6245442c2d4430b092336a168a56836b06f40da837f118d231617f8b02910716c49f048578cc248c23fdc09d053214723f4c3f5224d1f8635b88c48fa7182c9c04799896a154c27d84292882143a1e3c113078d1df62588de48ec303b487947278372015c0db472380ba01640dd471b80ca1d8237cc0d501be083a36bc05724b51b2e08d81d503191b26081860d80ae02e22dccb6f173d16ce6bb85988b5b19d43484555870a06da261c52f1b1111ee30182b705820df494484a6885712ac25383eb1b4d0cfe4699436866f1a8c35383ce865f133c255432b995614e4662431f86f60f42174c6470caa0d2216cc6b7070635fa16bc5f30ace18bc3e98582802b01c400a42d38bd64d6214fc6010b350a6e30585eb0c5d0a0627e832283030ffc925827f05d20602136c3fd08de4efa12dc2750899073e301802883531a8c0c2c4a3095205fe08280b682fb180c61e414d8ca619141a3412585c638ea067c0ff0985031e1c183d28003033c6f381250002061475a407981b6099200ac21b1ba1000600a807902aa52840008ec7018e09b476540c7858e0494700827300023b1c00a807902aa031c06780f329121b22000c01500f205540638319019e03cc06e81251c0234446f38eb902ea0ccc197833706563af4761937d04e60b1c0e2859f0001033e765814d053e033c76381a905363b2476880cf1d8e12f403c8073053e05fc1698ddf1d7e17740e78ebd042e096c16381251c0209cc00a8f010e3e485c8fa828106b6136c244847b02fa0b5a0bfc29b1d92024c0bf80cf1d8e0a7c0d4c59f283d05fe12d81cf1d7a0b1c0928e0104e605fc03281a885a7074c761429f819e4774763429b819e3b1c8ee88e084b7073c75e82c702fe0494700827304b60b4c76180cf1d8e01cc03c84b909623b2c7688ec905c634ca12dc01500f20a7a067c01500f20a6c067825b053f031c0aa429b839e3af4765826d024a380413982c702fe520c364426d8b4209b212dcecb04b609b60a68ed084b7073c75e8eb5058e05fc25b85030b7106a60d48700839f3b2c0e782df1d860b6475f82e11da20b0c0bf81251c0209b4220829b1d763b3c760845508b63b1c7668ec51106096a14dc09100ca00fc13a8297042a01fc36986db0e5a1cfc6e2874305f20e34306878284db3b3c1368ce11d8d09b61368799039e0b6475f82e11da2177413680ef024a380418f829f1d76155414d431f824a) (q (ReplayFast.packedGroup 6 0x642e88358804b029c012801906b2204c37b40e585fa4a7a053c3a9004a01b4037816d025a1b0c217872b05e6029c42c88410a5e4daa012c01901d20ea400c81651b42361c012882f123a257c432852f23ba22c2012c3a90032059407284f30caa1b0c0f18da11b0e13e41fe8025031a1b143b287b10e56457c41588ad123614bc955472b8be617d448d46c5885e0bb41de82f307120e2c41c8f07109d0ea6037806d027e05b410186f681d30d642e78f5e81cf0e1405a86030581035e1c2860123ed029e17988108033006407280d700de01b40538173027e083a00cc42f01ce196400c807100de01b40b981e3040603a41d483451d420e24278914f10460ef420a89130ed224b429785f90d350ea607488a500da01bc0b980a703c604b42179261118103a6039895b09fa4eb2073c0e900de01b40538173025a078c49c80e9116610bc0738db7119e239c038806f068a49e41c483ef12d5039e21780e701ca0c641c883b507510066217801900e201bc36283451d420e24424881d1212078c279812d113e0ef43b291510e560c5a40ec0e90d8a21240378071068a0e2475089110cb2029c0f18019085e04fc739881d11fe0ef43b2945312192126037806d02e51cae11c88548d8b006445e842f00de01b4362838902e205cc44f812d03c64752362c019120610bc1c883a980de1b147c584ff20d503a6038806f01d23a844aa92af075103a607483a3885e00641d146c580e601c403786c48da319cc34740e981d21b0e45d884881d310bc36185cf01ce03941da80e90c5211041c8807300e201b483690671cf640bc17982e705ee1b42362d3f31f2d1b0e89786f68b5709d4738439d873a3e6a217c8ed0a7e23c219ec13f02d90ce602f9372855b19843328a4e814f01b405342a98bfe106472c422b8ba210549aa868a83fb19d486e41f1820e519c27c41998c8e45aa08ec11d09de3b020a5c5770436165a0a2c8811b264a62087c0510111034658c8b7a819f033c0ce81991e71033e00081971de503364fc853f13e9030604b8fce80f3002401c4067852e3bd2007c0530436003c04480db01ba43fc033843f19e65102033c053001e022403380dd19c9019e10d8053001e01e404480db21fe04249329415019a52d4068814500ce167c18c80cf1ed63fc422180c0819f0c6407985530aba13ec25a8c6d1252110c6df8fa080cf014c007808901a204249328ff30aa6014c00780890212430c25c8053001e022406d90ff043601e4a0a80d1028a04247d392651fe6070c17a8f1f011a019c06685ab0cee0c640798dbf0f061b1474a8711021e04447ed81f1235a3d440ca940f02ce033a0a2c053001e086c03c8089296a035411540d181a2014c00782f5043601e404480db21fe505418c810924ca05147fb8f231eae091c14a86c2828b01d40b38e4881a3014c007808901b643fc10d8079282a0344029800f011204247d640d180ea058472440cd801e03340fe80530112036c87f806d043601e4a0a85ab1d2e0ab415492270cee0bd4a3f80d5060a52ca066c053001e022406d90ff043601e4a0a8109028a0b2c86680d1019a0c6427f814b0e061dfc77e8dd52169051616582c9028a3e0c0b0906c828b014c007808902123eba007c0530436051400782c3235643fa0fec2c50596418a067d1af0e560ce2060c1d10a06531c217400f828a014c10d91ab028a10fc0fe8461135e059c0b194090882086c7958d690632423483d84b903a2140c007814b018203fc38191f11fee1dfc067400fa8ee003c19e4ee9811a024c7744e95811e3a52395d0e72819033e03384b709fe34340678ff0828b26bc0b381fd028a502410d94711e5646943954e298be60e5a2f0c60b0bc126bea0484f88e7b0df41b843b7811e0eda1cec50309fa42720fed409043607f41ce94410436014c0368f2b04ce053c12680e11aee4fc21cec1fd2812086c1ce8f2b234a1cf40b3872a8e7b07f410d94091c524fc2395d3a927e10e760fe9470866b01ac25b920083fb50ec79581fd066a0e742308f8e89eb43cc27a41fd8436014ca1d8f2b234a0e7412682470c023d840fe854d04ce03ac885808708c2502439583b90d7252040b4820f06920e1432781b305791cae10d82671e561cac1a889af09e11cae7d6872b0a723122395c5070e2f14d461f439d843650ec13380e11e565024029822b80da056411541fd843650ec13380e11e565024029806d1ece07f4115c14f1dde00da0fed43b1e56014c10d8f67049a174413382c306324694230822f04a201d47c481e302de0d4412382951f1a3e6407f81c50e7a07cc13b87170e521cac0fe91510fde0e746678b8704553e361dd8f989f1311847c781691ed53d9e10d943b1ad24694885843f08c2058c0ac81671f1a3d9c03594831f5e3e247cc84b701fe02440e291bea9070eec7c5543b80a650eaa40cfad0aa63daaa3fcfc5057951ee1018554a8e3502410d944180a609342b993f082571944095543b843646aaa14c69f244e0af2a0cc603065d505e0ec820ea82b086c677824ca81f0eec7cc84ff213528a651482ed14e15026029821b082a0932a03c0530499178e33f87e50f860a5c2f14ded8cc237b29ffc05904994aee29592ba84ff085c166827ea3a707e48e9807a8e7b0eec39e4a5f94be093c1a353f789fa3afa7b7c1c703a2) (ReplayFast.packedGroup 6 0x26e42948bd09f1b27542948c4c931b26342968acc9f130e3c85c4f839ed627fc29389ee9ed714a42978c98940f4c34503852f193d3d9e32c87a31ffe1ecc31b86630cca160c5e44f6184124e9c08d941091eb35b497a88f50c8e114c2e24f5f827e1552796c39b1b493c3e518852714693c0635186a5057104660b98119296d27ae4f58df98a5e37e2693c5ff1a4d25f67808f0f12f93c7e29289e89e1f149c4c04f018a5e14a45404efd97ae14b44dc4a85930a14bc542411982ea04640b94cf58caa192467a93589deb21046e1c4f31b8623fa779d2250f113bbe667927517253b2e92f8cd6996719449ad88ba86570cac29a8cb29d8326cc2f789ba9d771a045a14e719ce214b42978bc09d6f4aec541852d12f93a5e74b8acf0bda2b4274bc5f10bf62f7a68fcd1f251a316a738c9b30a5626da503d30d140d2a1e4c3852f150d34ce69982b88207040c15e4af99ce22bbc2f78af89ce317c42fe8c689cb30e442a987fe82f705ec1b44e498a5e14a45df49eb93f6149c4f54df98a5232526f7c5eb0bee2be26f5cb430a562cf2205c40b28ad377e88582b89bab016402e81bc8b6704ec0a185b29b2710346c94dd18d6e43ea6ddc3051b752ed64208bb49b7f03bc1ea4d9d81b635321e2c0db01de13721dfc3bf0789364e2b9841f18c1098e1318626847f34c411f4d778a5214bc64b4d73882a4bd20a7c14f1175264e0ee89929a6749ac15e434b8ca60d2a693c4191b3a39ca1a5c64506960d240a591a49a270374076820e909b17bc238884c817f02fc0864ce5880e21ba642c3832405320e0ab834499034bcc6404c7991a63f72636d2d714690cfe182839f00520cfa632c05b03790cfe93888dd23be0cfa630c84111792ff620b846d00a213e2209c485082602cc9164bfb97ea13cc278840911fd2fd6275884111fe106c27c45798af615e247ac65111ea13ca2bcc6510af22ed647f84f296ab13ac9414b3785724ffc15e456b8ad613ca583c11b03212786182839f23c249c218fc39f063d0c261848d1293b317d49db49bf874e03c246ac87716ed23364ec89bf13b92116634852f13c51fe6640852b18d1185e3058dc687ff0e2406343658a5230921b1cc790a7e31ba191cecb0a6a14fc6364321870a06e605a81b88303060463e81810a7e31d20c0c32106460d8c1ff839b170e1f943a9836522a20c0c32c85f303023b4c398819f06262d421ffc32306c625ac5834363976a2d541cd89e10ff10c8e5fe895f160d0c860ca8363119a2354632818187360c0c3328b87108a1f943f186170ea643843a583ff24960c8c0c0832091ab0e0c5da8b5507361fe46c08177025a08040db48cd97fa2cdc2f988cc90572fec2958bf486c706545d5882b170e1f943f1875321c21d2c46a8c610cca0c0c1b2836306460c8416681818392045c10b83650cca17cc6d28ed30a362d4443b818098c32e1c3f287531652318443b8d811246078c563812d02ee155246acb870fc61d2c8708bab11aa2e2459b8be30be635bc9879365203e35cc30a92bc86730ce405a892c818f1adc10480c698cb2ca4a1a8a4293c3278463c4c61977613645cd4baba2122eac5cd4bf9840606f40db82f51f9205b25d5d10907362f8a5bdc2bd222e4ffa148c22905212d268ef834e963314b47ff47af8f5e1ea49c04b078be64fea57bc2f314e92bce29289dc93bf210427949d98a5214bc63249bf8a4e27624d7c9cb0a5a309a4b5c9b10a522ec24afc9bf0a522fe24adc95b0a5e14b4633495b93be14ac4ec4561a7f215824aac5f30bd6320a49cc0db221d24b627984ed03e91b1678b9083091a41c219cc4f309f213b427584210672016c3624927a2ce5042492d275123b08bc073491b87fa18fc583433986721082489caf50a4a2bca488c385016a07d2407c385101d20ae5fe8c8518522ed44158b54921b194432a92e89213231c0db490385fa479208ec6631ffd006600c811c8f0f00643c340c180320302095c019025513d600c84f491ff006487948f580323ada478c0191d7516ce00c85b291db006449248e7803234ca467c0191ba1230600c93d4824b006409248bd80322eaa45dc0191aed22ce00c93da916300649b0429d80320a72456c0191a4d229600c8f00913f00645a4487380323c3a103c019040d21be00c8c6090d700646fc486580323fea42cc01923f10c3600c830c90af00644934855803221ca427c0191bbd212600c8dee81e300640784037803200da420c01921ad20e647085c8905f006405a8db3220a4efc69381ba90570e2c33282ff1c161fe46b9812d02ee0bb40f1855515ed208e301921e903b08e42b382fd2502467a409c38b24cd204643b8af2901f180c05a82be8f8317cc47a414588e20512395c5d70b2d1bde1768a188d8b4e740de46c38032025401b90d70f8113860188287273910be33e8deb1b8d0ea60968e0a87470bfc42b42a18bf24eda074c6b707064852053c5eb269d006600c86f680e7095440740199b620062038cedd09c101b630090fc804b0a5c86a4019885e0bcc0368019004a0d5443788650cc219fc3f586cf265e21aa036c42f05e601b2037c7b122a2510c796406d803200941aa886f00da35bc305886a80db0094217807100de0e24a1b830500da0e3c4274025804a0e8a036c2f3085d009601280a700e601b415040a7804a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15fc7b34925924a199433f87e522a21f9c8e2865910ee07dc5808b1515fe4eda492c6650cfe1f948a887530fc61d2c01248638606218c62d48d58cfe1f9c86148638606060446a8aea8a6f026404a82bc8303218c8ea83030a6e218c49286650cfe1f8c3a587e50ea62ddc17e8e0b025a4174117867b0cb236848f484f309f2138c1fe841b0fb640440c091a71ece15fc65d8c190a122d5a8d3c529033e469c60950118caa0df480891aaa3d3199433f87e522a2282c8a4d1af131124965bb8c5b0cca19fc3f29151235e29ba431c66510c619fc3f2915106062ddc451812d20ba08bc17e85370fc61d2c3a987e70cb213cc27c83fd124a107c4cf8f6b20163ee42fa91ab19324a9c602499f93de27644ff49258cca19fc3f38659124a3dac6d68f66924b27bc50582a113fd23ee297900a915710549e448638a6e0c0c33289d7187617d443145378606199433f87e522a224946bd85370606452430086650cfe1f943a987e7070a2ddc82e822f115623ec2fa867b0cb24edca25899ea2930c0c18a8dad201523ee64f8539192114de1818c470a6e35ec62b4537860623f447d81950cca141c33e87eb0fda1b3c3d58537229230ea8e1d455083251248aec2450f0d452618186650cfa1f948a88925924a2dda29bcbf31b8e071c29b82cb23850afe04c8095057d3e96117905c83ff19fc3f287c30f623aea054c1ff01513aee2b48df3229246020a2c60b02893ad6297852713a13a062958ffe9407330c2948a02986f17fc95b91d518aa10641ac9173186e13e2181c3030cca19fc3f190e126e1319e633850b0a12322a633cc630a0e319a197c5ff07ee104475a84cf065e130492e84649ceb19ec2eb4d1f9d023a242ee8e749a1317bc7d24c7f85ea0b0261bd1e9245930a64d08527134927562eb93a0933f180435c90fc92f304fc684491b827e0df4808915d11fd201640292d319612016284853918fd0c0e181891b0cf60d644ea86650cb219fc3f287e722a230dc61485eb1ffe267c27588050a123aea402c9790bfe106427c922d100a125c84449798bd625e468f82eb0a522b8a614c9d50cca19fc3f28c3723aa30a42848b3f139e439c61851d59dc63e36a248bf51ce530a6332867f0fce1f9432c85eb1852347ca2985291865347e4e693b713a130a62f5935693ab361c09686650cfe1f948a885eb13aa3ffa248c4710921267e8a884f3185204b4a2988a3133d30de8a88b3b139649d4873822f256e3082614c4f31ce604b44518b3c913b1304232447786fa4572181c91b06050e2e2b4858308ee1b1a181c3030cca0e2c09684f907fa37cc6218c291f1a1424a22438b8cca19fc3f291510cb2475445185ed133e22743d643038cca19fc3f291510cb20e2c09683031a3e1eb44eac8a3133e22762948b40871719fc3f28da109f20ff46f98b4513aa439c61b43038cca19fc3f29151025a22748ea837d06060e2a44ec6650cfe1f948a8812d028247546f9838b07fa0bf418184f1113a457442051f98bd61eb28f4d18723b6497488151e58bd63ffa8aec30b050e44aca39940c9d772cfc570931514cd315662a8db38d4a35e248dc91b1af704fc33d8d08912f080c1c281bd015e36cc44b8d6c9a13080c9148dc1036e1a942af4c55840604fc6c381b709f2370420f934527152b9668486f29237199448d90d123ca22ba48dc91b0cca19f409f8ae518aa51541178eba98ab17ac61a87e70cb24edc6254ae5827e2b94a2a822f0d022d042998b3e95cb19942f592d90b11246e332867d0fca1f0c8a887b11af6246c6138c5522ba15a4440918110f20ff41178c350a322b9248dc91b0cca17ac2c485251899246e33285ed123616242928b409af735ec8f2d2f507fa1ec44408d73271e31528f0cf6723123cba8eac8a3168946ae42086551e3e0a1c12891fb0e790c0e17e8302871719fc3f286590ad237cc23b87da849701741254025a4ea00948d5931507150096513802514c147165559315163946fe2f98aaaa35f08e493a4efd949a284c43b8a2a9a0f1a0c3f38659133a4d3c77e8d0714963a5c4ba4d078ad217b411c8d06a35b08bc0969454a35749d41379364a34b0bac570497992f2514c53241438ba6423a09dc143027622ea0bed10510e605f274bc52d269d2d0e952946b046e2aca4c6c6591d2e1eb477e898d10ee267259acb1b17e62c02181c30316692b965a1927715c9467e3048dc6a2d74acc3d65149845e0ff428c510f899e1a942ad4dfd9c9226cc9db89b4933b26746fe8b30a21317c49764f1f90820a1c79249e79e3e279a87dc43b21e70fcc27850e78cba514a4a9c65d12a53af607a8ebc9bdb17ac6f650dd8bd60d7286bc6a12851102e2ba840a9dd3023c774433b8676452286ac4eb24350076904801d1f461a8434a804f00a207d2483c65d120d0a063348280a187196c3d150b980ca47a238dc0fd0e3540060ef9000a0c717ac8e244cd81fe13325f5c8c717d51cee07e873a859f19749404219859e086280fc5f327bd22c69a388b095871ec432c88770ad222045648ac307fa198c4834bdf8be617ac5ef4519901e14649df438b87162b7248dc6830fca45443d88569123622027fdc52916b53fce323890c993b0c5444092f119393f767b589ee9fb7136c60b4fcf89de195a7d7c9bd1b353e9e26f84a49f37149429689fa9373) (ReplayFast.packedGroup 6 0x443c1758ab50a162aea4c8ce710cca264289ec235262a39c46ab510f96c24acc9a750ef8bea2d72861cffb1c363adc808d34f2016292c2858a42a00b406413a8e849ff736c40124fdd8bd617d4634850b193d2c06580850911993f6e4ee850913e537c63f387e50cb24edca298c7b0a1232b2633cc670f5927b633e87e70b1223346f88fdd13da4d8c5804df18cb214bc4ec842f13fa18244ff4aef8bea17dc6f88aee96a72d4c285935c884f16e45d5842715a92d9e17a82b696a72d9c2848b5283af05d40b881d702a93ea6a33810702dd3b8611d88a3158536764c88afc96932d2478342939dc236741494fa78d5206f410186b89f3709841a99249173205446be4f6ba2164db22ccc5d70b313d9e307832a95db4bec8d84ad98bee17d456c41f58e4607d402c80ba94532bb45144efd8bd646fa760c0e301aa02247ed80a09d673acc32b4eb59b4244f44204eb3845a21022b1c1690ac539b642e826f1cd92bb61798aec8f5f1ebc8c0479fa8e60632391c72326d11e762b4879d0f3e1ecc3df91812766179a733ce6727352bb61758aec9d6317d48c549f19d62280429389f09d6314bc2948c9a8257194c0954ea98bee17cc5114ea7825a186274dc9710a5a288274bc4c108c5264674b85890a562642733c5250a562a02724c4f31b0e19443954a039f36280a70dc5f70bea286a70cc5eb1f5138069cb87a28ac32afc2b083b292571424285892a8e0f48749ec87068cc3198c3308cb89bfb18dc614489d913a128a5d1d46d174537c62858afc9b2344ac6bb940c851b03ac1468d769af70dc41da8d7786e207748954d1f893618125bfc4f30c8e2dfa683c1d7126d2e765ce839b07222f925cecb8b071e2e72682cd1323ad336692184a887eb0fd4890937c817707d405d80d922cd32ce077922a96df336429c8cbc8b7316e41cd8b6f17cd320e359868e98cf14a461bc52d192530a632d924e978b320c0c94bc38cce38025d4c69f00724c645d4409b812a026c06a80e31f4d20a65e18828971b3e3c834831d206d05e60e081c30dfe05e43854b358a423aa2487cb8d1d612416a3e8f4e920338641378e1a91af432c85984491d5921fe59a9088903f15cc6e4869f0b291b4635a86d08b5716ac13782731ccd16ae2d590048143243c48088d710fe207c0508904978709cc68f43d182320f425d4c4ab09052e961719262972700f401d8000972339e475985dd1d4d2e3e07d81f2971b37c474d4b578c160e5a59ace83088e41ea597c0ef246d2cb604d84a4964f3b8c20c8cb29603322429489e48c331864a2a4af99b2215724f6cd7713d92b3e5678ae58a56149c29789f8959f1a6463389e71d2e14a464946199dc610642ff9385245a01643c39449016e03740828da72271168e2b6861909f6168a561cc290a5e3fea502ca050a5e149c4ca4a05932214a457d49c3940a14bc29389c2940b300429489c093733ad461985291399225e09f8896936f14a429389e8936728142948cc4933f260c2948a988ee335549c083dd09661dc24cec275217125e62fa8bc483ff463c8a5927e830314b47694025804a06049da8ba8830307fc012818118aa19ec61b823b124916d69d08243050e16d4116423b9c9226cc29389b483ff08ec0ff8025137235ec0c042a58c16418a11dc02504762e1c3f287b1054a460211dc65f004a07fc0c0867b12f208ec30185690d3219fc6f990ef0fca1fac3f183fd045e13e4278865509d6246c3d2910f12d6267c28483591339267e5968907171926768b0908e8f4b180c9eb423b83fe009432c8b870fca1f9c3d8888107fa1a6427c813f1bf907fe0128bdf1ffe198c8f08b2c830324940c08025133e07fc4928181004a1a0c3f291510d32196411d87a5131b26dc296852513691e9609f802928aa08bc3d285251662333c5c847a5965e0e366678b8e84773b8c20c87e522a21f9ca24944710c623fc0968575252608bc18b899c83ff24940c08025133e07fc49280250d061f943f187e7131a00a41c6819504762be21c6c6990a4a4b74a3787a484771d4c8a88ac316662b3c5c9923506d208ec13d81131a0a04cc1c68ae495872b0c5974af9974a2b0c59341ff924a060401281ff133f267c57c89b7936e14a45e74af98a4a14b44da899fa6fe31620ffc6991a0e1a6432f81ff25b9249632f91e490c745749e5457fa6723ffa0c0c025060600940c0857f1782141c5de457f8bde3b4a0c0c025030215fc9a786830bde3b043f68b9d17821eac909457f9ae631640534181804a0604181d33f26510a965588efc8303009476985ed0bde2f0a012c57f060619945bb867f05fa382c3f2812d22a249d4117945506060604332867f0fce00942bf865918aa3dac4cf4181830200942bf867b186d06060c0929d20150096152830303022ddc332867f0fca45443f1874b0ea60094575931514dd0a96181818116ee199433f87e522a249d411782fd1c1604b42bf8029054a515450342a5860606042bf8b770cca19fc3f382fd1c1604b43f2915124ea08bc01488630fda1eac80582a50bd22c6c4cd81ed28aa22ac57c850b1669218e32c8aeb28aa30ec9a093b718a115fe332886303020c0c5bb82fd20ba382c09689250afe282c27c8ccb07fa14a49828f668aff0bf43328e0b025a19fc3f2865910ee266c27984f9162a138c1fe85290fb6)) (q (ReplayFast.packedGroup 6 0x5320a7c33701d34b1c27840a1a53a1eb2017c077014203a4226802f027e08045f5855481d301dc1a8813f040232149a58174814301dc33d80a10c020e0415c82c1052645ec04c85730b6a4d4a050c07701d236c433d832d06a2028435386a1029e4832050c07701d236c433d832d06a20d141c4824f069615cc19880a1064e13c427588ff09f10c9e2b9824f06620c9c6c9917928cd0d2e57785570b4d0d1603b80e91b6219ec1968351066e0f3c906869d029f107c206814f0ae60a441988c61014324ac050414fa41a175c8ba859706963b040a7432d805e0d4434a830524e21cac4de8dc886130cc46c9414da3be0d12074c077029a19dc2c7838301d2180415c844d1f8a0d44017813f04020c248b3855481d3163c1c1867b09ea03a490686a30d5503a603b814d0b1e03a40148383027e08041cc81bd26960c9e2b993090e4a364c148833081d30e0c33b857301d2082444c80c7064e0e7c1d3832d049e16a49a583530d3e3acc6e488c70e4d163e03b814d0ae6163c300838105720b0414f88eb0b6b353402d840d0b323f1433b80dd1a6216ce89385c88b331a541438c608b1f36c494e934f0d06281c75b87eb0c16197c17586cf1b8e36721a9c6b70d524cac3924331860e0d4a148c67711a60a3c35e829101de24320a6c0770cf616d41c183310c020ae422683510bae3f1480393a126060532198c4f50b6a19ec03b83310052175c2c786a3241a0d2c1c18fc9228d163e2da838309ea1aaa198c3830d6e03a444c80c7064e0e7c198832d049e175c3f6858f0b3219442d984f68b1f1a7c20f858f1d6516d603b867b107e0a4e3008381057216d4149483f9b6219ec310929d09ea175c9a78a070c16424a3f6c5970c961aa23d5d32b00711cee164873a8b6b16d432285d7200d1cae1bd839f07ca0cdc322872a8527175c90693a105250d2e1a585968b6b18041bd839f060a377c5a445a984123d8449345a78cbe19647b388028aaf2b9458044f586a201da0f3c2350c8101de03b81e718aa07ac1818ed2889b18041c1869521fa5194263840d083e21bc14382b883cf079c7fd86650cb219fc3f28e6727a21eb2217c5eb0899081e2ab852b0a4a2bea0f3c66500ee19ec21782fd004a0e0c7fd85a70b521804855932b0cfe1f943f1878f0e9613d40369465098e10541038fdd0b6a141c28581e718c516d6332867f0fc643842da8c031e5a327a2dac67f0fd61b3c7ff8617062916a6332929d0b523ecc6c345a98cca196433f87e50fce454498a85570a0e142c57845a780ee10bc0128ffb0f56180499586650cfa1f8c3a590ab09ea19ec17e806d28ca131c1038601004a01b48559465098e1054a33838305723f142d544c7853e04ec9e5420780da519430090ab082a103420f84d7061a46ac3f6858d0bae195c2d485a70b6a131c10388a48fdb51949d0886e8f57199433e87e71322196494e85571d022bec2928ffe83cf17d429581e68aaf2c449db8afc89eb192c01c829f200e0e246978d4126c911362fa8c04885f19945bb867f0fd61b3c14d42ad882a10ba0f5c5eb12f101de03b8415004a13d47fd81eb1ce24a7476941eb8cca07ac03b84151ff619fc3f29151055a1eac332867f0fca454498a929d140a3ffa156c665256647945bb41eb80ee10542178ffb055a19fc3f287eb0d9e11342ab9151082a07ac3d5c29f0ca23e1a27ac3810c020a7c32885750aee13d2053c0a716ed155e522897521ce294227ac2bf09e911365188b77233e28ea225ca05269d10be2e6927284b7514c5bb41eb8cca4a7475b8ffe80ef3fec03b8c5900ee3fec32c86650cfe1f940f58fdd04b6142c4ad87ac84b7199433f87e50cb2319c4f441eb9ff617d4572900a83cf19ec217407791f6180401283810cf6483415c93e907fa3fec26b81e70d061fac3c081eb00ee112c5d6407783d61a0c3f5878111f6180401283810cf6483415c93e907fa3fec26b807703ce096c2ab844b889a09d4139900284b7096c2f58c6884b71a0c3f2915124ea1fac3c0867b0c0248341fe825a83d71a0c3f2878f11f61804012838103ce3fec2258e7103d5112e2fa80771ff6112c2abc95b24a9112e33d88fb00ee180490686830fca1fac3c0915107fa079c12d927480ef079c01288fb07023fec959807716562cc459490d90fca1e3c30081eb8cf617d421740779ff62d4c47d8601004a0e0433d920d05724fa41fe8ffb09ae07ac332867f0fda1eac3f587812566079c41f88a1169a112c2ab844d038e12d403b871b121520fe47d8ffb0cca4acc0f380250bea19ec300867f0fca1e3c1c0842f85820ae404e82f527d2124c9bb8e6883d7199433f8ffb2566079c47d802507022d743f586cf0fca1e3c300867b21de2ddc16082b9265e027417a93e916fa124c73483fd26a5079e47d842f107e0a547fd80250772260c285868310861fac3f68a45109625d442386cf0f562fcc6e381e703d646624c1ceb714e617d48084843885e3fec75b93d124a920fe7fd898314962a0c332867f0fca439c553442f9ff623ec14a802507724e3451b883f108625cc5158a310d0619943f687ab17e6079c0f59199085d26463328ef1262923ee8618ffb253a2ad44c882eb11f6142c4ad900b158d23ee4cb8acd11f62bf24c8c6830fca454489e8abb13224d3a55dc997159a2bf42979254956b) (q (ReplayFast.packedGroup 6 0x4fc05442e381de0b8c2d94653a4a22dda31bcce51165178e09f892c8b6b45443a98596816302c485b45a9a6fe225a1a9c14f004907de3d1888d1851053e0cf85a9289a067c100814f0d6e35e40cf414f833e16a40fb819f0b520e0c33d857d170e1f943d883530b6a178c44083fd029d178e5bb88f925f22c6a0a7d37f25d6053c323864d0ca21954076927d0fd24b821a9c5a9170e1f943d8819f28d20e0c1a9822f0b6a4e642f183fd029e1e1c07584f7051e09ac79245e38afa4c148af8881083e2c822dac13f033d02ae08480aa86a746045bb887706a516a613d822f033e17cc32f867f0fca1ec47b1858a8b4f00d48a24597a4fe36bc491458f849209ea2c3c3fd0b0d162684f85a1208516065fa8dc2833f067c012448b8e6609fa0cfcb87033e16041c087eb0f4a122a0cfcb870fca45442be8b770b12067c2c791af0be63b4c2968aa68b1f2f6c5ef8180833f2ddc2c485810702122c5c387e522a21adc2f98ed30a522f4c451819f0ea243a22c4c9bb16ee2e1c3f29151229116062be9305170e1fac3678f41083e2e1c3f2915116ee2b448d78a26883f2e1c3f287b110ee2ddc2b491810cbe182c20f4575933e14b496a45638ac6149429489968ac72c4429689948aab14e44f9448b891608cc117943e8917122c5958665046608bc33f85478fca1ec4263d18116ed122e119822f0bf22e1c3f287b10b160ff48a884c7277108ce119802313d6008c6d68ed287c319847ff42818e960a02196c7e50fde45443a9876903fd0a9620b84f884670a9413d80231b5a3b4c19682330a522b0ca288a8084670d6c5c387e321c21f943e187b10cbe27344f789a11042460443b82331b4a1f4c17b89e503a6151c1f0432d9da62e1c3f787690fca1d4c8a887e30cbe0cb429489b9158607fc600432d93de268419689c0854b155456182a50ac23e0a152c5f9261e122c2c082a51f05158632f8df28aaf4c0427a45558bf23b4a27ac65911aa18dc7db44c789f204b477044938c1e3b42226cae513cd112e1c2882e866315ec198422b8a4a26da0ccc1990455107e2f885e2882700842094339870a0ce202bc0570d850fd632e881c874f072474a41f182c607c21d1c1bd02364d42196c569065a37ca1a9cadd07462c821a7c2fd05fe28fa196c3fd120d09ee6d8827b065a008c7798dad170e1f943d88c85013a0e9c1a783530472460429a8c9e874f36b45c387eb0d9e3d046d68b870fca1e3c18a8f6309250d4e64c91b9150109ee6d883530be63b4c13d8eb686a7197c01192b91ffe008c6d6434f970e1fac3678f4115110d161cf80c6863f0d4418f432d80462e1c3f586cf16ee2e0c7a043099bfa3ffa14fcc7911b90a463078dc684f73b4ca1692b2840f45c4050c16709f101de17183d2804719ec03b80a10046081c3009257116e09ec148838518fe0a7c26b86b9030601b214fc13f17f10a4603b80a10046081c2b99045053e103445b860124ae09ec1488acf06120d4c769430980ee008c10388b704f615cc822829f081a180492b867709ae2b3c9a785f506121a846c988bd04c203a4a3385ab0bd62a22184c8b70cee31fc15c8fc5058235340c180dd1a62243445e4291916e219433b8bb506620984141829103360b0445e86a51f3615848e0834e85233b1c793855c84f715cc14f840d208a1a542cc8308840f008c15680a10cf6196494e82911da60d14196833716a61f749af8b871efe1f9c13d8206865b0cb41ccc13f1af21a945fc434587320cb409f820306fe13e41a58344873300a42ab4345865a0dfc1fa432d9602197c196867e8523008c94e85730d061f943f39151068a4d3c148859b0d460e646bc84f913860e9c561429180ee008c2b9929d068a4d3c34187e522a21f9c20f840d07320a4434e8dcf0ac61de2148c2910662318404a80d501c63bec26d8b6d14090d1603b80a1004615cc94e8677060a4d3c22584f9027e0d12225c695083e3f3c1a2837f00520fd61018af903790e9e096881481d30374698890c8047008c6b980e8873319649a7935f25ca081c8428e66804719ec05080e907321ae432c865f0cfe1f943f383a7253a008c3d690d105da081a1d3c601070a175c3f640238cf60e6405080e90cbe19fc3f280230cb24a743d6831525b23e249af4023804600a21ccc0e90cf60e62011c023098e107c20689d510dd0e661018d73027e35b427c841f07322be43008e48873306d480493f90ab50d2e09e8c64865b19643f38df1276e3f6a074c32d0142197c074834b082a13c4328829f1ffe0d161a28a0486970cb4074865f07324cc41a543998cbe19fc3f586cf0c2e3b4c422852f0a1227da074c5e906a6105407443538bea17ac1a5cc910a1231a2196c0a1065a105427886510cbe0a7c94e858908960d1617689b8865b197c4f683450bd60cb21a2c6830fd61b3c2fa934f0a5e230c317860b141d0cde9088c80865b3264193c53f19210c6e2f585f519210a4e0779158849f21747368e6283cf0e0c1a886aa814300bc6b980a0829f242427b413b8ca204ec27b40a1805e0ab40178077029e0e7c6d8835103ce180432f80a1115d079e8b684151156166c0a081390ca619142bb857503ce22ec89083f502b2035418d41e78ca2192c61e40a18cb202849598aed1d6e079c502414f805e105403b8351029d053646e92712216) (ReplayFast.packedGroup 6 0x8fc35a828d98ea4374639423f93b600bc638860f18d608fc34a8fa317ee18848b2423f840a31bc3008af72252308a102ca750472407c63941f195e20bac53a402f94ea0bcc6118c73169e07c45d7802f117231ba017cbaf040a31d45a78fa51b5200ba102c6b503f719cc2e5868a83e3308c2f58b4f0c1607c4637868d1c4231d20f8c23923721ebc3db82790e9223746678bf682a313ec2818fb0828b0b7c17140df828a07ec14e80df03c6054460e85cf1b421a8c35284f90b5a24b420b8ef5089a07c4160821d020507c657f8ef30cb61a6c3a4934d23ba29541a787ff0d860c420a8c1fb028a0a7406f84eb0caa1944326864703e20ce468987e902a21e6c0b48ef31a26475c102822f056e4fa4767860708f6113432d85f31ac9081668991d7269a0c8c2f98ba712d20ff446289c482a30d540a841f1853a07ec0a281f11de613e41fe9305040a162c3db87b10e921f449a69275199e1ab431742058a2e20520f8c29d049205140fd80df0caa1944326864706aa07f47cd83230d4a2fec0f8892d09ae344c3f4887e828b07ec14e80df09da1954328864d0c8e05141aa81fd0e3e1a940f8815102e209241f280292002344c2bd828c828b07ec06f84eb09da19543288205047e0df44c8817703aa063497a839701de35ec1438bfb08e203bc0a244718ca2191c21a85cf0b7d051614e8dad07fa07ec27584e303e21084678806104ca3bcc191814508e20bcc73392a1154d11c60a282f316b1051623881450a0a16ac28b8a6e828b30c461f8145167d11c661a8c5708e2312a215caa30a6a2a6a1cbc89f1d9e4f3c687423f840a07ec27586550ca200a468989391d9e234c6bd86a5183a13e48eb842b03f60a740f183fd047e3bca16ec90d0df108fe57f934d047e08e488f82f325b108fe32d8e670e4a359435787fe840b037c0fd8205064613ac32a8c1d0d4a13e420b884124fa1ff47d78d9b11621384014420583f608fc4238204847f110432a864d0c8e49b493e823f1a62129c0e7820e840b11043cd816909d647ac0fd829d0b3e138c26b8c17174e16c41fe89cd05ba081426585050c0e49f4698820f06fe00a40dd82b702ee09e41cb84d51919132e14e81fb1de60a740fd84eb088247ac26b879b0d6205a460b8ba7139a0adc13c83fd0c0e132c3e78cb48f3713b40f881d68d6305a412480d10409132e0fd844109ae13ac8f58607053a167c276927d1a62055410792f50052108402a8061182e16c415b82dd04f221743e78aa6872f1f3c5bb823915290b761028f2320a637d45034205a85e40920fdc0df053a13e4323820303f6226486f90f709d619543288eb928020b745fd820501de12fc94d42dd87fa43dc678886b0996097c767857b0c0e0b74117824906ee1e6c35887b122a249d45c1858b27122e541cb46b1900e1f44335862f0d6217cc5ca479b97be46ec3d891510b163bbc59944d599762dc4654447188e21e7426a41458f3608e40a28a6e8f371e6c87c46f994da0bac573429d81be038627586470ca206642e5922f09da1954326868b09f21a8c00a928e81bf1954326864701c6037c0cc87e928b5037e07180e101be035432686470df243dc359868f0c4e3fcc1aa829c8df3006c01686f911364bd435386a5183a3ad492d4a3f820e34ba51dce0504de381a0ffc7690e921d640ff4a37848a090c01b4379861a0de2512cea304e6413a35dc2c704de1aea003c21304de001c163825694471a8c2554a078426001c13782588d871b0ca358b45046a2b9a4f7d04104e63a424f6c65f25a127ae014828e88fb49b423e490f91ae348448747c18be63802304c6090f812136293884c93d317fc85d49e7846e294a4f2c6b70dd50f2632e83c893ab04fc6d9820303791e9e33787a7114527366788dd6938316bc6ff49bb845e26de949802286d735b43238690824f0dac09349a1a39a472428184b528ea029242ec85d134209bc73684ff1c5d268673184ff1c59217642e827504e63dc24cfc4ff1c79265e4cb8a1d05da299a4cbc2f3234915ee01a857b045a49a47674995a7d20ada4c8d3951e0d0a36146818d25bd260e33a8c8292f301940358e7e92b712fc314459d88321672495d115062d249e2778464921b0bcc1768a22921715dc45e84f092130a1c19848fb8aee04fc43140cf819e3eec0678eeb1e652356278840d11fd230e29a85548aef18042bb82430b3522f632890451081040e0818d328e67445c39948af976a210420684f0915704fc450c41909f122664de940d09e5102e20585772855102e20588ff0551223695b80229097198c5b448478cba4d32422c65d1471210e92e889c829b0e7c0a6867713c109b628b826d20c51aae11c925082a307f433a86910baa15e4352869d0d4618ac27984f90caa13b427586ab02a2210c00f826119e20d1c17183b30b32189468a484389da195442088cf00b60b0241fc6670cd22a4a417ca2515791c965168725142d20565bb82391029208663692d7046e2ae240eccd909ad20565bb823d144d1fb64a384848fbb06b415e47a58d461a9c1eb478f94ba3bda3a5c8e11d9212a2399c22905711136572844c8e5736cc8994725847a1c948c481f68e4f08f40fb444d889a08ac61b41f78cb607da392c5fb22391b0e2be8b428d7b182c5bb46ab9f5205c2330c287004d16ce74b84368153)))) (q (q (ReplayFast.packedGroup 6 0x111c27d943d00f9100e67889de87cb50044ab4343808a3cfc08881a100864a8c9dd40c381fe34a2023c4fb2071011602280471efa030c0ab855c8187030c81984bd07ca449c0619033068643ca1f2c0c3206606fe22a903a808f0d0c8189039024206fc2208449008d06fe1f28fcb207201142a684fd037e4fda1f2c6cb207213f40619033068640c4022854d02423f8c2ae83e51cd60f6436c87970a1d0f9602893e687b301043f940c3868640c481c80450a9a110c0618f7d280626843ca40c3808a0d0c8189039088604fc2a6812102ae477c7f18fcb02b239ac02080fb00fa1b5436c876f0e2a3f0472d848901850f368da8e5a868740dc1459033207245c47358447206e45c4735813f1e4e3bfc145903320b21b643cb9039008a153427d850e8517500481b4149858603c2087d1c9239a10a400981488187183477f4047821e39aa022d037024201140619031008e33e481990390497110c27d802e808f030c818824b206a0f740228121088240e409f860d1dfe011c24684030eda1dcc8e486dd20b239ac22b815920664f947be424b808a048412540c3808a0484061824b89761372061c24b08ba39ac220804502423b0c8199039206a0f7c27d879901863f8c3648efe8497135c022c04520662f346ed903a81ef4ac41a98ef2808b40e41258fe3008a40c422183db0f3101161258fe32072125481a83df008a056473584470f31030e2238342808b125481a84af093a030c77f824b00d640e42448f7d09fe40ec7f18f7d038603dc0908139027e05cc5e58ffd008a387415186e30dbe0f9c8f884cd058a3afc817828b2055092e81c824b093a125477f903502c6055c7358f7d0787111c27f8343a87a4162125d03920621b2c0ab8fcb1efa13f49f186ec8383184c81e4121a06e03cc08281091dfe39ac01d8121207a070403e8d010496483a0e0c121207a042473581c1049640e2145cf651f95092e2248447206240ec1e690328383042c7f181c70db21c5436a92230da602f40848e6b02163f8c0828eff01e6036c0e08f3f03421f1c6a381ef1d7a3ff414a83bb20560a2c10e902f06b630443748fca8383041477f81091cd6048481e86d524460704125848901ba120a125cd191c3a0a5414c83431ff9070636a9223021239ac0828eff206a0f0c81981c108aa113c66d9031091a35142028e1d052a0a642be8ffd049640aa0e0d0350786070481943c3a0721b4c8e484fb2351070681a86d90e2a1b549118121207a0424735810b1fc6041477f81c1078615345c782ed1a8a500481841c199820f340e09030878740e4090903d1bfe270401785bb0d2229e42838a7c8687357481541c185d63512090d039024240c416581091cd601940828eff007602340858fe301e611243f986d309721f32090c2cb021239ac03281051dfe00ec046810b1fc603cc6d19401206612dc81c84470fe61b4c36a86db099a1e0c911873f205e07040e18fcb1efa04847fe85db054607946b182f88243042408581750242042408580d901aa39dc19d8343119e0fb41108018873b196c6cf426d8ad209b21cbc6991e810cd60dd82791abd094e40381e30b69066e33a8a8a826b17042e284c524d1002632590490c0200242ca8411026a127417a8182826b1a8409a808901b6066c15e4135872e094c01c40098d2a511c2448601052a00247e281350486164c15593030c6234d4255877508de44c444389ad23fa1d6ca0287050f0a12dc02381cd230504d6350864f0c96190c3268601066a104463f813505810e5e24a8182826b12740c140098d42177c3508601057a164ca238489052a0e5c8cd888700721d6ca0287370ebe461400483dd0efa04d4397878b0bba122a0bcc1790e390e5e326818322c60bd20dcc38f016a06e43b291510ea649fc8a08922837345540f181b901ce05dc8ab435f997e14fc668433981f633aa19ac59b0d3e195a08fc11f06a62e52177c5eb0bea31a210bd0a3042e3a3a171d05304e63aaa170c85d0b5509969c9839c817702ec0c84217888e426a0e5ca3d0396506c9738ac083972ab4a0d8b1e80f3008414e848700f2008414e8695006600d40e582170c423efc5d285af00721d744398264842f008414e81cb0e5e1e1416a806900f21a5401a82e100721d7c1d79303078612cc39b90e30e3a48cc10b85dd22e605e414a8d1085c30084019803508de21cc4d682658eb6110c3bc41cb80420a740198035244e377413287371a4a1bf401c80eb01de0b8491d846f10e645a42418785135a060c3ad86ff091201ac25b940b03964644382407980420a741ec8033006a1bd4171922704d2220c6ee82650b6e1cdc6ca859f0f0a01e4075875d012248ec8b48335039a1bfa171c4870d421a7434a8033006a1cbc1718ba50c6249f437e873722d22eac37f83d306be057c5c4831d0e150b8e39784870c96190c34a8033006a1e1469b859f0b92108c1f889ad00720ebc9819351078652dc39b86c105dd0a7634a82f501120374084917f175108fe32c823e851b19cc983423f8d364a5c7ff42058a7e00ba0f8c5730b9619cc9178f6901de0b8489391a2805f00bc5a740d7845e09ea017c1f1051a08fc0178c710c1e2bdc611820518de0c8c06b869510da18845fb82d91bc20e6c5d7428d805e0a34638423f94ea08fc1758af0847f00bc6388af71846) (q (ReplayFast.packedGroup 6 0x4d322bfc57f17ae35cc446898d045e4d3411f86318bee17d456691d5178115fe2f9819f26fe0c0c2bf462fa3ba0812311c12d03b9184e07e80f91c2100ae018802b17f518364de84f28c0f159c8d7823911c517b62f68ed28bfb1ec411c905a89971eb440387650f461d3c1c883bd05ee132a2eeca4103da25d22edc6a30581030e0e280c28b773cac4ca45b5882a242a0eecee32385049e0ee8126871717b41c545a380b62be22ccd45d0b31166e33385a28b2b00fc4ce458b88be31fa2bdc45f16cd0ca61948f6a8abb17ac5ab454d8aee218a2a1c12104064bd44ea8db311560d2c57c450f86a2423a26dc6b30abd01e603c93a2840b081453b4489891229cc53d85ef266629f2244c4db14fa12242a18381288e00244bd89e514f2143c2a64543943217dc53e854314f23b4c2928a768a9b14b45c0802e8a8712245178a7d10ee0d8c2ff87e114ae28bc6c091ad0c81122653e848912f62e1c3f3865914f617ac3d1852914ed1226244944709b7136c1b1450f8bd629ea270c5ed1d75136e53e8b870fd61b3c9e18a7a89ab333c4a9822f0aca26da239c3831b55102e1b1840b08e62eb426d8bbb170e1f9c26a44db89c226c42fa865d0a1e136a270c5f50cba14bc7698bbb09b7172c71b8bb688e7290c1b184e105d62b1c26d86b508e60d8a270c4e11776175c5c385730fca1f9c8a889bb117e197418b812d23862b1c4b58d7e89c3290ca2382eb158d102e45f840b175a290c27089b10a1e17d47698bbb0a9a150c897454d89ae422c2a1c2f306ae2e6a287c52b18aa2eca270cbad0bea14bc2708ed3177513868db84db85e62e6a26ac65d13b22ec2239c00908e5133632e8d7f046a4682265c2fd23de363c89b84b9038e126225bc5f31d9512ae80e906d0e763a22245c40f099e3cdc51191db0ab9122637b8a6288f7303429f8c0888f3477455042dd85ba2b4a238c69506fe47dc014443186fa36ea208c6b7041246745bb401b805a006c475824687cb12c425c90bc87bf081463e43dd8be23b4a1ecc30516910f0e5c387e522a20c5c5618b611da50d0e29785fd0f450d061398e7a866b413c7d58ff5213e1f5c75142e5956228ac509823d1499072e0e5901a85bb279c5f0428b8682150a136c60b04d907e61bd917e83e750ac20c8ee3027507266f98b768383186420c85ff02822f348ea8185a45a02dc91c8184837f17ac71341a1870a02d419a880e832f09cc744416f90c23a220a4c38f1add04860908a2905ba21dc17682eb1459048651482dd0be604840a4943f05e62aca0a4d30f1421048651486c305da0bcc16e81210fca1ec40a483fd110220520a4c6c305da28a416e82f30be6284427c812d10423cbc29492f50c45048633f86631439043e4b48652818b174c15d40bd94e22d2c8ee8c5c814b39141398fbc81170d3c189407ba8c6022a023c60f24b10116022807b037e40da022c045021e40c405e8e6b089240e2022c0451e7e02f473580a508e240d4062807b0292449c019810f20620f740238fe30da61dac3be8fcb03aa06341018322818b40dc03d81210189052603d84bd206d043e145807a817b01ec23d804509f101ee0238fe300f605748198e6b017a011479f814908e240d481991a90efe1b74052c0fd1cb901ee8198f7d00f613fc81c407ba06611c481a83df095e3df4052843100f6167c310407ba06611c481a83df095e3df403d80a50862043c37d91f5103211e20a3c36d2605043e8198f7d008a051c79f40a5808a3cfc088877b2246029205ec447207101ee0228f3f1efa04442389035206612bc244807b2062123477f80bd105a122a05ec0451e7e04442389035095e011c7f1804f125e1b840ca8fcb2072072422184ff1bc6043c379407b9efa40dc244903300f63bfc0e880bd1cd640e427f845d008a3cfc2389035095e01ac090932123e2136c6b084bf207902f62389035078640e203dcf7d206e11c481a9033095e011c7f180451e7e3c9c0d68fcb039245c4735803d01fa40e422384ff00fa043c3694047a06e40e405e903108e240d40228f3f00f63f2c04984b1038e011c1ec8e6b02de477c7e4903b06fe078c4d481bc818b12f4971407b8226065c2908de30e1207e2023c12100f6031473581a1008e507481941a188ae0522062c07b018a06fc0a4c0472065031605e80452062031481994c319f9031606282c308e240d42588d390b3e256c0e0407b80f63df409082c9058a0b2c817902b207a0264377407b817a40c40228f3f277601ec73583431dfe0bd40228f3f022211c481a84b10882115c245903280f7448c36c91f10e2603140228f3f017a40c402581c7024201d403e807b105a110425e84df0a9a0b940f940bd838e011479f81a1017a3df41f293bb23e2448c38986d9029203140f791711cd60b9403d4149817a3df41f280451e7e044423890350962024c1fd40bd834245c473580bd1f96025c0ed814920710ce671d84d6829303ec0328471206a12c40e380930242154c2088149067102f673580fb008a3cfc03281a108e240d425881c7012614848e981f923c602f441b871105ca07ba0d0c0451e7e06540d08f271dfd05be02281e302dd0f66032844901f646341ec448b814a140c381877f1a1911ee09091bc88e3011481b910109f1108e96691250dd910460228f3f007a12ec25e90352066) (ReplayFast.packedGroup 6 0xc5618a934c8a1719ac2ae44b7816a207488244ab96f60ae21e8d2a905810f3e18b9216878700dc1869430843f087c01b43c1837e2dda1cdc66100510da670c8ca5288e4c4a02ac4f900aa277a1abc21b27fd0d2e11c901e843f087c10e879f22690cde13580ef278d0c6e9f482b8860719b43388a4e856b0ad40d9421790ce359c720873c83f30e6c0394193982e45d446b411986ae0da425b865d07861ad43478647229a04642838337032639cc3158e710a7238dc2fa8bbc8327141c08c83c30d6a1a3c32286490c8e1a4c8a6910d0a1614e418141198786183c25b86b50d2645341dc831b0b26064c08c825505d601cc0228389110612aa0c9ca3f069634bc0fc819282330c6c28381190d6a1a4c2e886d1096e45d42c8868f0c86191c1e08205079e0dec1e88217073611ec29c8a5887a339cc26b4119a29a04640c943378d6a1a4c8a6838304020d2c1e8431b896e141c1fe83c306361ad4368914d066e10ac77b90ad0f6d00ae01593f48a17291c5e482eb04722b241c093dc8a0f083426d44b78d6a3d12231c5f326d50cde17e825505d6011419b83810f4e3f3458e44378be607da1f0caa50a722a4a1e1c6d11b620caa1b4cdb126990d2e51f83d6866f39041e7431b8d6a1a3c0968edc8513196c42241c9845e0f0a0c7c18f1b6204760e4811d0512061418d8ed2830b4754455818485130a242f591f2823b072408e8509004a063c33d833712aa0bbc8ea8dee866f0cdc6d68fb90b6a4a7219bc87d229e103c32a81c1086d0cbe11f8b76830b2f3430c84190bfe05040c2418f831e0a260e48ed2831f063c2858507005e0a242f5833716ed0a266d0831a831f063c1a9934d0512039482e812d045e22344028da1096d0a261818c58831f07240c7812d027e0cbc5bb8f2f066e141c33182891c1608bc17d82ff111a08cc23d8cd7179a246c2fd8b1a866f07240968f2f0be632ec18d8a9523aa1334586432f83922492144c66312564d320c7c1c908c6063c144822f07c20cdc1b4930125410a260c78463269a072411f84b71b420cdc9288368831f118c9a6818f039222341a5822f051208fc9b3824504860df419783370bde1246645853f1925118e2858507005e361c283850b005e36840e483e1045e15821f0cda1031e0724119802909f251741fe84170c6e118c484855707c1063e0e4818f0922142c283802f1b4208cc1178d870ac3166c11f856124a24ad22cdcb7724a22da2248c18f03924d3423d8289046608bc11f8ccf0e921fbc33f866306350a260e48da109f2186419b83fd25420da20c7c4f907fa07241a5849105122bfc6d0833727fa4a84285818e851304742ab828916d22a4411a8b0889230d2c6b684ed09f20ff40e4865912220e14496809d08c61f6408e85570f2232ec65484911919118e0e484630a0e12da231c4630ac332ec2fc8c9088c74a8495a434b9ada13e40e4888d1ae610641178b53047e2bbc1c288510805063e0e4818f069632c2201c4ed09d628dc446434b9d9604720a6c35102990cbe30084150a6e1e1a144c23f10963ffa0e4c32f08c6149c1a5828925ea0ff420186631be60724a288a8888071584648428985120cbc97a89d5093a2db21a5c289065e0d2c43e88ab06c614246d885a918860bb4584434b865e0a242cd92f5040627546d9872b1ada04fc1a588410806223412185a28b370cbc6b984630a4e14fc646446388c60cbc32f92f507fa37cc0e49451153d118e144832f08c64bd410189d50e5635b427584ed0b36223451b85a28b37197c33f87eb0d9e1a647a08cca88c70cbc144887d11560d8c2848ca8865f0cbc0cf857d051219ec32c86b10cc6142433f87e50fc61ec42cd86c11be60e2c8c083fd05f608bc11984370a7e277221bc4f109da193432384f9099e122c21b9419226249b402b846314d6174a360cf831062278c5e68bfb1b42122c183812d12362ddc6c089c68b371424294859b1f0631ec5e68da1229e122c096865512362ddc6c08c128b3714a429786630cfe1f943e187b10a1237cc8c0804d0ee209e40cf86630cfe1f943d89181045e08cc6f983fd09f214242cd848b10222d422cdc6631be60ff427c867f0fca1ec48c0822f09e213ac32c87e307160bec2b487eb0f72180c48d93af17f60cc4360859b16e91b06a28890714b51ac619786b10ad21b0429785291912197c5e68df30cfe0ff43f287e309e213e432a8b6510ee241c582891b180d1b0619789a328a225fa197d32d05123e0c3588509065e14a40e08a0a865f31ec665894b0b6a0cba358c9f70a5232b21b4d2cb06c50c5693f847a85131ac41b486c112320a24779888d048622f46b642898d82197c14483148d830da42a79447016a180c5e686c1031e48b44f68cb486d336342a793230d6200a423d87b10ea60da428486c1064635cc97a83fd19390da66538cb50a360da49a646c18a124dfc19146b1a65a4bda31dc6590d82158c34187e50d620334294863a8d83196434187e50d624c8c9a785f123a11ac646185390a6a4e1c8848cac8d5b240413a82731e751a36052826f1c8d194e17582f315d517762ee8a4a8c630814175937a8c5719749c8862b1b2e191c5ec8e73178239c41488631225915fe667847a860715fc5ee819917ae17cc525830326fe263432943038afe2f740cc8bd7269a0c0c8ee46539316))) (q (ReplayFast.packedGroup 6 0x150c01443f7a53a08fa1ccc24312110026004945e80370d142b98b870fca45444db822f00360e6418b812d0c322e1c3f29151045e333c56c841c87330d145c387e522a215cc4db822f199e006c1cc8ee311ca236440d818f1a110e662b989b70486006c1178345170e1f948a888bd07ee00245c387e522a2333c4e1842f047d006e0498399070a15cc4db8243068a2e1c3f29151045e19dc00d88bd07ee0e1430085730846473c15e90d700724a2c41c442385ea1bd42c988fa87ef15cc33b8d93013e195a1ccc345170e1f948a88573136e08bc1cc8f6d11410e660c78093068a2e1c3f291510ae626dc1178ccf15b2355c1cc935e813f195417d881709ed024e1a28573170e1f948a883f7278217a404f8d73012608bc667841d938608fa04fd3c10d4e15cc20a87550126027c2e68677060a4dbc40f87df0b8235cc93e89bc8783185c55b4345831e0f020fac2951a9e17dc117823f170e1f948a88317025a104c1a2838303e9104e175897c8017002c2654405801616521fdc00b19d50fe6005871a87d7002c85c438d8016152a1b7c00b238d0db6005849886cf002c1fd432180161afa18ec00b0de10c6e005883685e3002c3c140178016005a156c00b0e01098e8388593202d027e15685cd05e2027c18d84bf0ae6098a18dc5730b9a0bc49d2800f082a119a178c5cd013e0fdc23f9087211616f42e683f7088215cc2be8457089e3a1c93993ef20ea508478c8cdb0809027e17885cd07ee15cc33b85c119de11fc18d844f222649cc9f7942111a6027c7098b228637173484542f18b9a063c84742db81aa519a131c677274a098c2df42a788362102151d0e504cd0a4e149803884bb17d432e852b1ac9094e795831a839f22f446a84f2837704642e941a78c0200243d541a18a6a4c6a0c4d275071905f61cd88a482bb4de49ba8ae2828f0dfc8fb41278046107459389b681970a64151900c819303ac0aa405180a2042484540518112519c02890751e96032483f908f07b6110c21187991f2605747f540c9811200845cb908a81630f44a03409985b6026442a8d1a815732ec2998cd6814f3354551825517ad024e4f48022812304b40d0408f84a63d72046d1971586029a005c0cb0016024c0488d59170d003645e8dc8801700341538853001a0a9c00582eb10f50036176800b05e620ea005c0ab0bf602c435980c9011e024c04881270f961d64065800b011a14a4006408d854e023c049809111e6250c6c58fb511be14bc6c489148017032405886b3024e1f243c987cb0eb2002c2d882a7011e02440a388f31b16023446f891506fa1baa0a3c0c9024e1f243d080cb0f52023c04985290a4618d42f587f4824f024c04885e50197252429f89348193002c413853f104902ae055800b0a6a209a055c52d0156069c3878535114e197434d85eb129102ae15380aa811b024c046852f091d02c600584e4801b17ac48f400b8016253c005853f1275002e15393bd001600a400640ab8a7223ba006c00b001a222c29c8884801b003423d853911b50036005800d0156023c04883670ea61d943ab87bf0eb2032405882ed11f9032604980910aa20ef42f288fc8163024c04885f10bce18cc34d40ab801618dc29c800d91ee0bb4445400b824e18ac0588ee9011a024c0488f0d0156002c78d8cf711e1002e04980b1011a18ac2f7862b011a024c05880ab1dd2264c78d81271f923b6c31b85031e3a002c046809301221844786400b811a024c006800b0192032c2cf85bd1e060c74695825c824f02ac31580b1011a024c0778ee91f923b6c9038f1b024e13140a38f1c824f024c04685ee816302ac31580b1024e4134046809113263c243128091011a41347e48ed708fe4ec40a3c5030c6d049e315904d011a024468e80ab028e0ebc09386250cea1fb20a3c08d0c56024478886af1e1102c60559289016235f42da862b011e02342d440b1a3da02ae31585a30156051c0e780d901da369c1f5944f096d02ae31585a3070a02ac19081bb011e02340b28ee48157168c055836d0c4902ae33081890c56168c0a39447039e02ac06d93cf101e23041268413096d02ae0c4862b0b460e1471d81cf015605f405885da81571a540a38e3b039e125425d88ad11ce02ac22580e70c4a01741b7934907f2491c4a392af0d0a440a0a3c1cf0126023404884a71e1a3ba41438285028e0bc478d85ef8d5e3c822d1c62b012602342f785a306aa3c522d1c5ef0126023431580911e1a0a1c77481471e36168c47b8391119117be34a85ee8c6f23bc1c788da8c5702d42d185fb927e14fc49445ef8bf6168e2f785a31ee517ee0478093012223dc4ac85e50f961efc3ac880b1b164dc423d88c90cea0c143f645ef8a6a24522dad1ed2416459a2d4cee70d5e3bb2153c5a90a0e0a9a2d8cfa312610a9e15384e59066023c049894f0a5216c43d084e50a4516c64b6809301221f242f243698d2a11a2153c96d116a16c41c4809301220a9c4b28d5b0f961d647bd88e9073e23443359060854f0a9c04780930122511c1b4894f1242149c48f42a7912a25b443888b50be2023404882350b6a1cd415345b58126024479a45b1818e16a2272c4e5127516a62d481190a6a253a2d4c11912b9168e049808d01223b343c685e48b3716c46b445618afa19ec09045578b42281a1d2c3a5137d) (q (ReplayFast.packedGroup 6 0x27e458888770686330c64985f7083218fc26a847b060a0dec19f939f198d0d2e58a887719950c960ee8ab905d628d20eecdb1063a04641648b870fd61b3c3f291510fce3b144fc84c319260d2c3578325062a04b40ee855919850c9618e89f902323b1407282c9170e1f9c2618c930c060e043f588dd198e09e46f693d706490d2e5c387e321c2197c6d28cc6864b331400d8cc280df08e40374323a56e08ca18ec11905922e1c3f28ec50aaa4bb418dc5390bd632b2164cdb125090aa609682a881cb039408c82c9199a2f545bc90f519a50b2608c80e505920b6658b82eb15410b2608c80e50592326c2fa89f11d8a1f64367861719a50b26311811901ca00245048bd516f2240c66940e581ca0b64164865f23aa08cc1178fff0bea2d6c82e8bbe84770914121860108d23e7c45740e585b20b240728ac3046a08ea072c1dd001204b44d380e513190c062fb85f515f50b661648db105b208d49a642ef8a722d9216cc65f136a2f3c56585f716310b4e11a89b48393361c102812d03922232164c19f16e62f441648b13250e4172164c38116e64174072822f025a08cc654853919861adc87584f2853b158c5028205891636820dcc3190049051e2628cfa811f074c25a808f0dd9045641a847a811f1dfc18e40798c16337200ec38f0ffd005e16483230a0e0c8c1a582c9011e005c25d89cb003a2f8a00bc017059201e419186b3040a07ec1b182f3232630b2047c205097601e400b83230592023c08a927521be2e6a08ac4bb227e0d9403c865d0f4617ac616408f86960b241178239251e0d8a00bc017097630aa03cc2c9040a046424f4049825a112a00bc35d0b3e005c0478300802f0814047804905fa005c3a687bb0c7219bc6164017811e012432e801700e647e403c408f811e12ec616408f840a0f7c2f584cb0cba005c8fc88070fea1ea421887bb0b4a0bcc137883517c501e61c88c2c8093005c5dc86ab063500be32d869b0e921eb4403874d0cce159c37391ef11460e446c187ff022a187c30e850106cd007634a8146802f0b2408c84cb003a0bbc00e82fd09ca0d2c164801715ae1a549888adf072210941f7880722a20c4c0d1898f06fe47dc4894017803a0bf427286670d2e0d2c16480790d2a4c441be91f7005e023c0dc88071012202c8a8874f0f7a49d4189832500921fe433787c30ada1f6c30482d309d2139c10a80168373109429c8c26811f00740dc8699288e023a0dcc34b05920df434a91f7262226bc1c88073040901e64af83190d320d2c16482050c0e01cc1b183891756511c03c921e811f0d8c3038204803b140c27282c9003a2b5c56384bb15be023c86f84b6811f0d2c16484730c1e167c16486a110da244c04782d915bd0076307859f06960b240dc851d070a1aa431087851ba600741aa829c8a3b14744b590df0591147663b852d15e506e628182c90d661ad40dc89d312be31dc2448af283730b2435a86a50a0606e416486b50d661a94415808f184e14ac610408f8c1e199c04741b9a88e0d8c1368c2d03722ffa281c4e506960b2498884bb15be35ac3598c270a4a3092272c2eb0409132e59d84bb85e608121a5c20506960d7424fc2f316750d2e353869f06960d8c1ae86a312ce18c2244c49f03fe2032047c38f011e127a1a5c34b07bf0d74318434b8c060f7c1a587f90c5d0d2e1a5820487bf15f4301862f112e23321aec11905910bbe0fc820485930f7c17782c8868b2e1c60f87e485df0f7c34c82ef26662dda177c3df05de12241b142ef87be0d142be869909760d74643823505dd12ee5c387eb0d9e0e5a177c01b06350b261648def1da50b2625d836307be19645c387e522a21eb417781dd025a0b241e744bb87be2e1c3f28c1f07be2e1c3f586cf278612245bb44998c161262253d24103c6129a244d451091112de6708af4894f0e3c2cb44a58cba3d4c00541f38bae07ca24cc7c5101236e43e943f783da25ca0c4c7e522a21f9c32c83f713b206221b0c5f70bd62b7200bc361002d10be90b8ccf085d123e4d5913b1391019e28e87fb00cd072e12481ca88cf43242908fde87470e0c1d1941088af15fc9a64443881e129220ec01b0bad102e2fa823e87ef49d46678b8a875709940e285892151033646180cc87534544667916a81830df449c8d130182083c4c883ab06e50c6e2058b28838b071462282f315250b2611792b6838b04640e2429fa70a21ba0e2c29f19720d7c0e28b870fd61b3c49982c91f1a323a164c6171979071658581c516d50a7e1af8b6b170e1f943d88a930472460465e423585fa199482e822f00460ea4a2a41c5970e1f948a887e70cf619742fb81c5062e04b46c38cab276e323c2eb82a8838b08d454940e98be60d72061c3890b2d02de0e282c90186024e38a831a803719dc00d8093052a0a7c33d80b70bfe03a45c387e522a20d142b989b7045e0c5c0968619016f006c2b98677136e08bc0498295053e0d1405b83f7005102de2fb8413047d024e00d86950ae619dc1828657012651741cc88bc8127006c2b98677136e08bc1a2829f012602dc1fb929d048d0fde33d8542848f281411f40b78126006c1a28573136e08bc1fb80290899024e049801b0d2a15cc33b83050cae26dc2ff8419053e19ec05b40e992de150c35c40b789d61a5433b922d00b2091c13080e9016e) (ReplayFast.packedGroup 6 0x8c6d48e750b3903961e58970805f00946d8814f1de50076017801d277a00bc08c80e5187e14e462540e581ca00bc9de801c81cb0bcc546400b8cba002a061c02926bd00be061802f18a20bcc54f402f8bd64ccc01740d7970e1f943a9918f1efe49040a481cd05a203fc25c8d1081a743b45c340c3805e030c06980d7143e21dc51a40d7805e030c00e8a9f170e1f943d8918104da035a069c02f0186034c5c387e50f6215f441091810696131a069c0c3003a034c5bb826d0239034e01780c30cbe007411c8f631bed030e06980c3005e00740728641045e049a072cb77005e2e1c3f586cf01ca03a450f839707b903a607282eb1571030e06980e5003a030c074802914b60bac56d40e9805e00741c184108187034c0178b870fd61b3c3f291510fce039400e83830cb24c943d180c30d6e0824074919d0bfe2a7c58a8023262a07d45e940c3803a00a406140e5805e0074a238023045e047432080e4823b00bc5c387eb0d9e2ddc30b8b5a81cb00bc300801d01ca03a61c186b7041237448ce944a81cb00bc5c387eb0d9e0074a2380e505363262072c02f170e1fac36786172589034e017865f0cfe1fac367829b1995030e1cb8c12805f2de40618ccd08f200bc00e8ca11196034a061c2d9003a030c300869501a6374494240d383ca314a061c02f193617d400e802f1542334c0618ca1195e19a4179855d07fe314a061cc1519a62a845bc8ec505b2180400e8385005e326c3fa87a3106a48f489f822f05e6314c305825d199211a410480c3034d00be00e802f199a511c16c402f805e1f442f98f4119a500be5bc806f15410076017801d15420bcc072401d81ca007486f812f01d2034c07284a50cd60e4417e801d0d660bcc17b811d084a47bc30a855f03c628541de86cd0ece0db43a781d11b050476072839101d2201c40691510ed2228c1de81a3130103a607282f314690396072811d01d2313208ec0e514d2039400e802f18a6437c5d086b303f6313c1758ae30c0207e46b58be881d303945348b41003a00bc62990df17420bf476c8c5081a70574017801d01a61acc2f58cd281a7034c2f48d6a81a700bc00e80e501a6314c5f490df174217cc62681fb14d207e462740d3805e034c60a802f01d20d7c5bc8489140103a601789510be633342b985f519364124a2488ae81a7034c2f985eb1995034e0fd82f3146a2a7452d8489130100be0178b870fca034c119822f01d22b0c5ad85f9061103a68a887b10b8e0c44096863d0b0e13e2069c0e5005e15f433d812101ca197c0178b870fca034c03787b10fc6196407482ff071629a45c3832d13fd03a6017819f170e1f9406988f9287e08bc0748bfb060e06940378a5a81d322dc44440d3805e067c4548bfb026208bc0748b750662034c143811d167103a6074802e823b03945a08b77023a3e22098c02f0a8e2e1a069c0e50ac100be0178b73030a197c017867f0fca196456191f916ed00be32f80d313f62234117802f0cfe1f943f591510f020c5c0968d8709f227cc00d801707fa142486789fc81a7034c09891d5026208cc1178243037214bc20541b9922e073a098c0e50cb20614119822f170e1f9c18084c3048e0bb461940d381ca19ec09080d3128a04c45fd8307170e1fbc0728c4d034a07fc60741a597f600c400f8bcd12360a1c1e194730c1904c61198df9192a04a6117840a805f269416980d2801700bc00540d381ca06e40cf8bd0803b04a40d2812905de034c0948555026200720f2c2f3154100760f6852d0cba0bb40f292c1003a17d41c7832d1b6e07a426c8b170c46326a0f4cb87199907960f681e50bd217ac2fa8c130a720bfc1c784890d9a08bc654928f256e325a0f2c65d03da14b400e82f314b504c60f6852d0cba17cc00e91dd14b5034e0698129953203941798c4a81a704a4069934d0262069607292ac826314b41e584a50ec6438431691ee81a7034c0728ba1025f0bcc52440d381a604a607289d105e62602069c0e501a60b249a6865d025e314c4e98ae302520e24628865d01ca17ac30588030cd230fa094c30501ca1cf40948c5104f231342f5860b22ed04be06982c9060a04bc6648b110cea04c478391df064904c6097813119864d341c48cc70be624f432e860b034a1ffc2f0880303d20794173866909620e320d2c2f30ae904c606982c9025e2c444a08cc9269a1974182869502520e2466385eb0c1604c4662800d87320032098c66705e615d4401412fa69a197406982c9060a14b40f6831d02ba0c6c1c4839507263c1c39e817704f204a44a68cd30bd6182c88881a50ade15c4098812f05ee14ec1b74129860a1cf41438f0723be1804a2e837d0d2a19d41ec834906524a3c6e48e0d0252233a18dc31b24cd0576072815c863b14b418e8b1323ba287a18ec1ed0a5a1974182831d0be60e743ff87a907123c1c39e91df04f21f4c6698675064b0d541a4431d85e62a6a164c0e526f1034e5c387e70fca039432c80d305920c744e982ed0ac50c7660f8d7f16250b26072867b170e1f9435c80d30cb20b2460f91f919950b266c4844c81a7039433d86b90d2a034c0eec37d12cd034e0ee80d31621077607281dd05da27420eec1dd170e1f9432c85f725d907761768c4a81cb039408c8ec505922e1c3f287e30fce197c8a887c321c20c740ee83251b62))))) (q (q (q (ReplayFast.packedGroup 6 0x2e1c3f287b10b060ff40a487e30cbe241a0b5c01d0a5215a44c4415d829205ac11c8143170e1f940ae81790bda29820bcc01d0a5225da0b5d43f029105763018385016a057486a922d07fa0b0411792c882bb02d41c28603025a171c11782c082af262417989d6829f456c45b4149970e4f145bb41438ac2053c5c387e321c21f943e183190772196420f81430ad2197c30587d31b4a4a640e982190d8e147c00e41438ac2053c1a888150ac215f433d82492036176402b858e8263146c00e412f9a5a12bc1f2407787061a5434f869d003a01dc07382b90402079c1e983d7165e354c24181b702ce1c8203bc69d04021a541c181950772079c1e98b2f22fa0e8c05a82ab090601dc38e81790e5e1d7c91991e700d2434c372407784021a541c1869d07a6079c1eb8167036e05dc937875100ee186a094c60106fa0c1412182871bbe4d0a006d45d060a1a5400640f78e72388a069cba708ca005a062c3ed259d019e03387171881019e0698c43167e019c6188a67132e03143598d8917ce464c6234067967e031407b8c4101a604a487b80668253034c62180170802145c62340f78a562cfc0698c4323ba299a069c18518622cfc32e8c47018a034c62086b303f60714426801c81a714ac90240c598922cfc06989cf018a30c4119852f025103160628c4318922e1c07b87e4818b3124062808d01e3107469340d3818a312407880d3023e310a069cc490cbe03c406987e50f861d4c8a887b1167e21dc57083850c0602d404884e1220e04fc7d3411f811a047600d81f281e303c461840f7967e01bc53340f1818a034c3f287b1002e03c46218879188d03c662480c5011a034c3f586cf00360a440e240d3970e3122062cc491b1a034c97a83fd018a310c3d88881188d0246667927f045e0242069c057189203146218b870fca45443d88b3f186208cc2fc822f0b09031659f8c4900ae35cc4468c31137204a205ec05703e5019e5338c430472071403380d31891019e35981c51886019c09684f309c60fd40fe8b9e80cf310c11c85f3188633b40e2405780ce4cdc02b4067881e4bd40334093875e0eac2dc85331745019e02b914f09c6066403380930e3e02f400e934d1de60cac1ce8567059e068205ec01d131a14944d38a030aea0fd44d9409380ae36848a784eb0caa1944323840f02ce024c34582bb0d4a02f46c8891b11a604d205ec40f00ae453c32380930d161a8c9d785811b42059c23684eb0576056c0b281410232007432a86510c9a04b40cc8067075e2c1c0f0885904be04d4759822f269a03347798529086d024e02b81990b9e024a056c3c926d60b9202bc0ad26fe015c00e80671b4204b405e85e90bfe180c0628a0924321fd491e80f1269a07dc39380f705ba19c458740f78f461ecc3fa81f70e4e0b7459182fd071503c666f8b85141a306c0bd8b1e817b368409680ad00ae019c078811d017a1d1499c8e0a817b019c05680f701e20074292811d1b4202f40968067046a14cc56484cd148d0476056934c81e302b495840bd881e4ebc2c08577015a019c07b40ad881e368426780bd015a15dc10240ad80ae133c0338d85075e0d6408f906880af4dfc20780ad1b420814278941908ee13b402b40ad80ce02b42f485ff256203161a9818f14064d3a056d2b100ce197c1a98659081e4ebc0c7867d0fce07045018da10b0211dc98287a28127007477980cd0656196c29485f31c6d019e20784f10caa191c6d08141179a4bd40e08093049202b426884c902fe491491681a903fa04841a889e10f4a297c0ab82e9074a019c41e829d10ea224c355888e815b103c97a81c10126092427886550ca219343238da1028202b405e8261066211f422181a925fa461c60e80db137a0484938828e817b2f3409c88ff00ae2cb2056c093081e4bd40e080ad0d4607f409085d306a2072c0c7850e815b2f3420792f5108648b2049c40f25ea07042788bcd1b42180c05e8093094622746d3816702b203bc07682e91b42103c2d98bcd09e2195448d81bb0765024e05e8093081e2f34301922d015a4ebc5fd92f51b4213c40e08141025a1324267849707aa4ac40fe85ad0d4a340c06283571bbd03161aa86210caa066c04c8f25045e03c4062857510524bda078c0450c423bf44148b6f01d309cc0b740c5821e0f2451c882916ed02f6049840f179a180c91680ad013a4ebc5fd8da109e2195448d92f5038219443268647025a098423e84a30992133c0628de524323864504848f0f461fdc05e913f0e1a472c18a40c586a20e945e24093881e180c9d78bfb179a3684278865512364bd40e086510c9a191c096801d0cb219ec5c3818f0fca1f9c8a8809304c211f425184cf062a14cc68b92170bd649fc60540939b42024c0b3814281272f3420780c4811b023404981c1005d02ee3a584bd267502de20c8017227223845d3408d831e00bc074808d0b263fec26b90ca81531a0432f8e7103d63ffa046c09301d208bc27c812d031e0232049c02f01d202ec08e80250476135c30083b9032a02a4100813f190a11d4a348f5f270a153451b8dc10b26108c0b58187090a0efc04980ef095a3da47c28ff9214a03fc05b4093a24e03c4a128ff9058603fc0e381ef262e024a05dc02507060474074802f18aa080409f80291baa1c8c6a780ba823b22ac01740e9805e) (ReplayFast.packedGroup 6 0x1ee220807a80f3110403c4077888201da093c4410851005e22280168243111c00b411f8892005a047c505002d01ae035808e823b0e6409440cb81963902078c54f1cb1035e1be8990819b196c3e040cb85be0a2a063c0fd0809030e3278cf48123024406582971e1502f641f88028167019c1c88a46816305447d584fd218902ae0c9801681533a942578e9e813f0aec0064091a01a0a6477c408d8a7e0072004c009196d01ee004850c80f30024289407780121452024c0090a2100be0048a96804b183c03c402385ea02c200dc2eb05e62ba2004c02f0046006c00e802f004a049c1178009009219ec05e8b870fca454422b87e70cb210bc68b4049804a02440114025804600940a68049170e1f948a88009005e0c8c1178457030202ac75383ce809300240664023804a0024017867b011a105402b8023045e030c02480b3031e19e45c387e522a202a403b809f00f615dc09d88bd0cad0126017808d00ae008c061822f00120124014818f0d06062405940498cbe023402b8048818700bc04680090eaa063c31d802f1ae60232059cb870fd61b3c5bb861721ba2d7a048c025073e4c2a012c67b0012009401786b9012202cc06180f10c02008c1178b870fca19641d487ad1ad62bb2061c6010cf61ae45c387e522a21f9c32c9447003a008c117896f1a2e115a059c009016617ac9c18c5681670bcc05940ab804608bc21740918156024494e40ab80122e1c3f586cf1da602440558b771bd60bb41e040ab805e00247698091004608bc32080c30899024601280f1005d003648780168013197c0558009001a012694e80491ffd0036017800d01e20092006c20d00122e1c3f29151005e00340488ed306c2050c90b409181560024059801d0d322e1c3f586cf0fca454432c87311e820242024c4131409003600480ab005e1adc18f81c9011900260178601001a0da4017800d0012008c11780ab170e1f948a8842f00922ddc7c1823e809300bc0558601001a0024011822f170e1f948a8842f0702007435b919d020609e499a8ed2801b02ac017800d004a2e1c3f380b30cb201240638157098603c460240c785e6437400d8bee809300940178b870fca4544059804905e643740a1801b168d01265c387e522a200bc0a18b76801b00bc0248023048a0094006812928ba22ba055c02f016602ac0638db1004a035c011822f170e1fac36782f321ba185c61c8b3d001a19045f240d7804a008c1178b870fd61b3c5bb864105e630ec1488c5f001a2fc2063c0b305d602cc06388cb0ca5031e0178b870fc6438432f80b305e643746d28389018e009400d8ae881570474017409193362ddc84289c68093015c078808c805f02cc0248091005e02ac1758998815700bc00e8529260a3b4a017d32d0092024405980ab023e2ddc5c387e522a200bc0c7865914161f9c2618ca3024208c4301867b0bb225844b182951bf611a462d8bfb01ae0c1c0d28c18824301244b18ccf0622306417d81a4823f01245058057046636b4651822f0a5e0cba055c04919ae0124910409181222e1c3f586cf1b62007414d80490155024633d81210166024402482f3168902460598149170e1f943a991510122047c0ae867b0292180c34a80b5070a3e9a0aec12d123a0c5a0a4c0b305e636b45c387eb0d9e01247a08c5a823f01241798bec823b19ec02b811e816702cc073c535003902ce073811d016603c602b867b01e102ce0a48b870fca1964059825b146102ce0598233045e04745c387e522a21f9c32c8317025a130c42d84f30806007470d87308293047405980e7170e1f948a88973029208cc1178311062e18f40968d87003625fc00b8493130d05260598973023a039c33d85ff00ae106400b920d003625fc284822f0bae0aa48cb411d809202cc4c28179170e1f94024865923f22aaa059c0b3170e1fac367804915563bf47a040b3816636c408e944727a20e143008023048a090c1178537170e1f948a887e70cb21e8c0a48f0e823b047470d8b870fce196400e93b714360bb4532411d81ce19ec02b811c82930c5c096829e8287333c117888c81cf00946d880b3a65a2a9a024c65900922e1c3f382a1003901be293801c809300740378b870fca1ec4024827b045e4604193406f8be601240378233045e4c3c561830880df01240378143070a063c0df80b280df050c1be8025060a2e1c3f380e700922e1c3f28b7700de2a22073c65f093102ce5c387e50ea645446028b77094e30ea024cb870fca052402483fd0bfa05ac2be8efd09e901260ae8149170e1f940a180b301ce189411782850092171a059c14302ba0df41a9945d02922e1c3f2860302f608bc2e3812d21aa13dc91684ed0166087a0bdc1430c0605741be835328ba0b042ef80b302fd05ae1a9815d02860df4a2e8149170e1f943d886030d324c3c117816b0582177c0598287108213c41be8603058202cc2ef80e70d320ff4204858322be15942cc8a0f02f314a400e416b86a62e1c3f287c30d3215a40a18149261e08bc3d8888107fa1464301815d1ad60c141be945d0cf605ac0bc84a9016605ec0bfc287116505ee18288dd257e35dc43586b882f3180c2378497252a35520b5c14306fa180c251846f1aaa09e46c883771aee26f427b415d868a05245c387e522a2057466782390ea6050c048869902d6)) (q (ReplayFast.packedGroup 6 0x117c71286891eae01e43cb86d9132e054c1598f3c80cf019c79c802109f2117c71280f5007611447a88f57000e057c03e8f290db213fc3cb807880cf008427c845f1c4a03d401d8f5700fa1b643cb80598aa601da010c0071eb23d5c01080591ea204847128a3f05ea34bc0b08f390002036479484ff09e606d4276818d1e66154c1e64059804245d40048f590042016471280070d1216dc7a1801d0ab609cc29f8535151d016669780dd19e5008600480071eb23d5c7a7824b1ea2047c712843f1e860b1c17a800101f201a4343802102d202240b08f3901b63ca40e1805907e60fc47aa890500ce3d6c2d781e680cf34fc6a884b30dbe350c70e8295264e3cf202ccf571e9e047c712808901ba092c8938f5080433d647ab8f4f023e389417a800104963d4421f8f431a7a00840298f3d1a46281a026c1990011012e08c80668067001c13881671d59002e08c8b250741001e00480072116173c0408059202e002c0268009000e422c2e885cf0066009484640338012001c84585cf0c41002e004800721161744005802308560024003800b0046422c2e78dcb0be6015c1f082d71c6e0ff497a8eb6801700240039089211617442e780331b823e3c042800b1906191c02584ff019641ea025c1190372019c0e28a910722183c714400b80120464003908b0ba242240198dc11f1e021421585f3009641ec27f806714662a3c2a7800a8097002400380331b82422c8448f8f010a012c347864701971144278408589fa291a025c00902321a943519089000e422c2e885cf00b2405c0198dcb0096377c5c68dbd1e01016600480070e3e016202ec07d1bd201e202cc009000e422484585d10b4e016427d907b08a211641ea90711d0603bc256804121fe01142a483f880b30024003803300b237040ed908b0ba23cc46e2822f02ee0714004811900ce19d4179842b14661514383830514b101668448f8f09fa18840e2860f211900ce019908a8097046436180d11d5203c2019c0090232001c38f8fd51b961744019901700961b0c48685f305da20bc0988e368097002401980070e3e012c82f910b008a016402e80818c42423202ec009000e1c7c023405984de405a025c04b001200cc80b80070ba21c7c310908d004a013611c86bc8097002413c82950066001c38f804b008a013434786a30d4a377a026c0090232001c38f8dcd0c8e192433a80cb06ee2954834404b800e00cc80b821521123f5403480850da6012c741845f08b20164838907b009a0f6c02e404b807e0202019c009000e17447ea915b0b4e3cc41248295006600dc108821d0436417c022804b1d064b6c04286d301fa020a042c72d23b21fc413f850b19cd012e00480070ba2456c79885a7006600dc10d804500d2087482f821121123f5422f845920e241ec1ed80590096017619087770dd9012e7ea82cd00963d240ac81631f1e3fa407f83b680b3045c0898f8f02b23d22019c00721123f54042806100b2017474190711e2e05447a480f5078d008e4c18008800f00240038673051a1a3c35186a500660bd401182c100120464003828d006619cc34786a30d4a008c80b8c8321120614068402380460922019c1190012001c339868f051a4224741811f024241c483d802b003a33cc470813b01da06346b6813f035e037c8044007a112079400381e11d05001e08c81e5085a01140f49017000e0c6421e843b01da32cc0198155171907a60f2843d01ba11d2003c2f51e2e372c00341e7898a18a20f2d08920f6048474182f521120484741824b20e23c5ca338119211641c46e58db50baa423413185930aae0114885857b0c16194c02341e1823e45d483841bd823200241be869521d213cc27c865509d613b4678842100aa016c06f81bd02da05d46e094b7050a44620ebc03503a70c34143873c83a345d487d416b82d6370a0e5c08d0232019c1798a32839313e40dfc165005d06ee75c80088373199c33481c4836f14fc29a89f48233046400441a9a67a135a0d3c3e31c9d069685785211fb1068e135826901d600c40aa419f9f2a13f48484073838a2f1c0398a8e832738cc73f816f031f13fc0e24017831e005c746811f2139005e12580171d21063e84c8e8b024242520c4ce7b20d6048408f906722ea41920c3ce7b04ea404a0c2c08f132d06064c28a6d154629349488a3882ff059c055417980121a2c33980aa805f136c004c00902f20234179802e82f70f4402a4179811a019a0bac6551aee26f4895416b89d6210447f82a4829b3a14839801720f9051627584f08073046434e86730d1e1a5432685cf09e213cc0b3803911c20a4c67940398c9619cc0c19101007245bc8c285c8802b180c33986a90a6e00545fd8229222e3c0200ac6030d521a244118537083619cc328865509da13bc1538015028a3acc2c58f1f050605d40eb8abf0335051630185370812195415385cf0b9613bc27686510ce6008c0a68145068e075a0a6c5cb0c06173c01184ed0caa05d40eb819b01be2afc05a814c802b14dc00a82230571057659b821b1e0102ee05d84d682af14fc0e241519e2e3f540ce8f48829b00c41859135043a35dc0c640919df63824090809082930afc3998036801300746d88008827704ec8414143966a394a09dc5211fa904a649b816c81031104040407d888201f2041c4410105) (q (ReplayFast.packedGroup 6 0x53c42b82fb06261d1c3da90c70f1100ce010803f00be0054003801102ce00640bc80d1000a01640c18065010213bc01580330302053c6b58857061e029c0fa8227207e3a3c138902080cb0044003802102ce019401f805f002a4d3400c817901a2056c02c81830baa04fc05b858d081a3f3c17d801d0456450c03c8fb9061901e605381f504ca01ca032c03f002245d201fc1410009005600a8011000e00840b3801902f2001409c800701a200840b28167030613bc019803f0aa63f8201fc02109de0044047804b000e0344002816500b2059c13a81831cae09bc1dd8e6f28663a3a00ac007002200840b3801902f2034400281831d56005485884ef006609d481240338b26504a00ac011000e00840b3801902f200141fe8138800b001c008802102ce05940f0801902f203440e5813f02b601640c1800503f602dc0778eb7018616347e782fb22860c4c2fb913f0065001600880070042059c0b2801902f2056c0028021027e001c02c816503c200542f98078806707843b380331ad6288450980e500c900ce0e881e103fe029c0198f99007e3fb203cc0210396001c0b3816503c2006409f8059002a0ff48ca865d03060314354885f0f463a6c1be81ff014e0d3c0458fed00f2428c3a082810409031601081cb0022001c0b3816503c200640bc813f00b200541fe919501a2060c35380ef0a2e055c75b85310189055e0048a2681df0044003802102ce1a8c0bc81d11606034a061c011000e00840b3801902b605940bc80ef000b001c0b380d30baa167c2d785b701863a647f890b51f42411c0e180fb05aa1854156800507d5030e00381670186055c72b8e6f1d5e070c16a8615034a509c15641a58422084c6a58e6482af047c0208ff720a643340e180fb05aa18541f540ef800e059c07780d282830044003802102ce00640bc8139800e03440b380d3030604fc27881d111c2195400e85b70fd203b44de82e3034a047c0d340ef83f60742061ce3d023e3eb2019c0a7217e085485140198022008400380f5019a001c02c81670306050409c817f1d5a432c090811f218242cc1f48cf323d613bc07180ef0186215a008c021000e059c0088021003200cc71e40198022006401081bb1d56086401f8e5680f32a3c025926712fd00fe27e8553151d00660088021007e01e400c821903c100660198e3d0432006472b403382b6001a00cceab1cde001c00c801d02ae13f42a9825500b22f1a00cce6f030601340038077029200cc35186a5003239920a2c3d5185e051210cc165000d01e60108167000d00fe003802102ce0084008800703063ab4068807700f200fa08cc119282d060608c931c802b04640c04009802a0022059c119016500e601c80088037046400d40938232024a10ac119084d083e238800881830464060420d8b5a0022104c119132d07ee0fd8008840b04642ee420182323412070c0e10011037e004811901bd066e0cd800883e307c400441ff8232295206bc11901ad07f6146800883f30dac00441f7823232ca0fac119174507ce08c85b883df04646bd41ed82322e72038c071001107ae08c827c83d304645ca41e782322b520f2c119158907869f5800883b7046467b41b982324bfa0d7d0f10011066608c8d9a830b4abc00441779d9e00220b1d23f001105868fb800882a722440044151a77a00220a4cc1d0011051e89780088263444c004411782320e1a089c693001103e6345800881eb1a2400440f18d660022068c687001103363428008819719d400440ad8ce60022053c119075d022608c820e810b04641d6408382320ed2040c5cb001101de2e7800880eb174400440698d220022033c68f0011019608c8a16803300246a585a722b6088423686a90d0a006202cc355001100fe19b892727990046008827301fa0084003803f0106059436c879700ca409402c8fe080cb00240088273000e06640108355027e05949f580571d6e03f404186d323b21b5438c811904e606040e5823d00cd00fe0048199000e008412482951a960874108822f00ae004413982c701fa020c1aa8165027e1b4c36d93eb1d6e1cb48ec873f04ae096417c859f1d6200fc0538ce3269900fe144803f1fca363c1fb403f8e86204c06689848023008401f80090332001ca118d4b043a40b41628249052a414c11085a722b6015c07e801100ca01d482a86870d12173ca098019003a0acc493904708fe3c141ea804120a21234256805d0a820f9a01fc00901fa008401f8275204e400c2e7910b201e0b1403b8035080e01a203bc0090b9e001c343801100ee15ac27893cd044e020422883190666166c08d8f7920520e9c7e340778012001c0088075124e0d5419b403f81fa008403b8079007e13ac042403f8012001c0ad85cf0d0e004427893cd08a2400c829904b1f0200fc27f805c810b002403c85cf000e004403a801d124e051c19b90570c1e055a040c227054501e60048355000d01de004801100ea001c236846b06aa046401084ef080e001c03b8337185e51e465990570d5e40fa03bc00917fa066402b867321ee307435186a51d6204e409f814903963adc05640698012004403a800704ea409c80186870b9e099c6b380d301de4df2033c03f04261aec6b88463048100867ac802109f23d5c2288f5109f6002408c8d3f004213e40338001000e) (ReplayFast.packedGroup 6 0x3e44833818f20d50096010802508c2001a012c0250042044c35186a505820404027805703f202e2012c02100ae009408986a511d600840438053043a05aa029c1130d4a1a8c0fc8d32804b014c010807508be093401286a30d4a0f44080805725ea02e2016c6c5014e07b483440258042117c5b18066804302fc010800901e2051c2ea8601005a157a010c0bf000e507c02f8085090e03c401285d500da3c9c2c98b030036358c160837d014e0082012c1470109006e062809b27d2006c05681fd00ce0d5c780401b818a026c9f4809504d23904795806527c2068c00f8f0103ae044c06180b700364244012901920d61af417a823900ea07a205bc0c32102405483386bd04ea08e473f81e900ea0bd200dc0c3016e1af40679013030e08e400d82f4819f183c0f340b7a0da02dc7ca40c3808e030a04dc0cf0196019c35286a300d2008c04d815c819f032c0348023019d031606280cb0046019c03486a30d4a0af4067d10b00ee0022062d3e90b7602b40fe80670d461a940ae40c383fe41b2060c1d903be05ca02fc05f029902fe056813100ee019c0788008817b056427c40b789fe07ca04dc075001101ae074804480c3168427d81c480a30024058803b001e13ec0e28209000e02c41e2895b00a201149e982c70b4201d4230845b1d12065c83b80fd1d6201ac5e14051a21609ac87f80cb1e02019a01dc0090162001c1e2876112b6420425c82cb00c241e46cc88e71e2603cc084810b12f239fc7f3803b038e0142030d07f0162026c1e2895b21020b2c25c846108b625e473f906f01fa14f403040b180ee04c204dc491078a256c84082cb20fe12c43b0846108b625e473f906f01fa1234789810500c2071c0e68fe71fa606b404440618082014617886d300f9002603080090162026c00380511a06007c5fd40b1a8ce024606a800d17f500260048085800e003ca0f84d700be10642ea907f02423a1a004c0ad00ce1a8c00480bb000d002605680670d4a04c40fe8487001e017c004800f000e017c35286a300c21274160808e80c3135c00340098b4e018421080090491003e6e7800f015a04c403380770d461a9400384d724f602ec0a68009011d00969078f2b2009006e03a8024801f188404281c5012202dc00790050faa454a007c085038a02dc88580910036003c15b8f01009e02c408940b78122483c9188053211e02c66819088812314e455240858c420212047c2090a720602045c04b034214d41c88072810b183c848406584d209ac01a8dbe80bf017c73f811f20dd017e12581211cf900fe05381b903ee215406b87dd018100560538014805b041c078814700ce28fc23a8d748053011c9e880bc804f3a3c84d81212145005e851909b0496425a006c00d003900561d580b103e5003600a812d001a04240024015801a00fc084810109e603640da89bd019e07840db400d802a00d4016801f004e074c01f800d041e0e6c351855e801b007c016800d004e005401a81d3007e00bc0e0805e801b005c2ea800c803300d4016801f03a6083c1cd80190c09009e00680170baa00540dc811d003e00b401888bb002a037401a80d9030a00746d38027005226f40e0805909ae04ea02fc4d7017d003600b800d0156009c26b400d9a4e005c01a800d002a00fc67880ab0032041424d805f0d4a0f441068035003e00b418680d901b600c40cc81ef13d6063202fc017006a003467880ab092a036406e803f00320074016801f002a0c3421c803102a60ce40dc8155031a3a740a1846702420cd200ac017002a037406d862903b600d421c80d9006208340aa826b075607fc10a8a24802b00fc0178015002e175420c80dd0bfe00d421c80d31b4e06a200ac015003a00c406e8035002e10e426b80d301b2459c24080590275006626981e0802b036406e8035002e10e401f8031004e00640aa816d00f204b400a40198032009c26b8031006a037406c80db010a4bbc01f815502e605b407a94490dd604fc08b4027807e00ba00cc5d5002f005c112802d0062007c47680dd01b600d40324017804e0064301805f0102092401380190c06036c048828f00be022c040802d0062007c476803f066208b42db8017021a1284069401781b6041468f808f03ca005a048c02701161a9c0168031003e23b406e8035061a0dc41118d3102ed006602f8081006a007c21080ad004e1a8c033801901a6072426b408b83b602b40138035003e1a7c016803111da03741868657224e06e406e924d1eed009e0138261003e00d401688650336009c130803501ba00b4018801f11da05dc06e924c804f037401a9127011600fc06c802709de04a2013c0d901b6034c082802707a20df40428017003a14fc0f9402781a60414045805f0102036c0dc8017004e07fc0f481e5046e023c124824f0b5604841258e60811f4fa47b48090804f06e40168031003e23b406c80351a62058c9f48379004e26f2045c02d0062007c47680ad01ba036c01a81b925de089c032c62702ed017e056802d0062007c47680dd01b600d489386270b7d00fe105801d0a7e14d4025803385e62a3a015c1ff039609941a786cd009500860ff818880330374a4c4011a04a04848114005800e00840b281e1000a0084003801102ce060c00c817901a200549a6803f07fa017c01985e901de1644277802b0302)))) (q (q (ReplayFast.packedGroup 6 0x8400783d109be127425f85c3013d004e02086a3009a45ec9d581f0801700442af80e7006500060088415080e105c01c84f309da00f4029805b0012053c01b800104f2087414182870446013c00581c503ce004c0238aa9155e0c0c76f40139cbe1144170400b805600e42798009082e13b42038415029e00dc00082870446087432680570026002a015c03909e6002420b84ed080e10540a780370002019c01e82870446016c00e801108b6113c03880928027014c01e83fd0dc23b1c158947b0366010473481ff0f1e10aa005c03909e6002420b84ed080e10540a780370002019c1438223043a015c00e848504220a5402d805307fa00440058451035e1a942ed400b8c26002c5c9807d0daa488c1d880131e4614fc02e40138c26028c0ca8191002614fc01540138d5a33fc028400b8c2602a407b800b002606540ce81911caa014402340138086028c40086e3002604448ff92531c7e38bc7218e39024e2174031400b9c2a28ec0234001880e015c01c84f30c8e002420b84ed082a053c01b8067090a0ff4034803f0d4603e42288001001500ae16b8a90801700f4053800900b6014c00e8057002206ec09780790a4a00ac10d826b0b760b0c370802d03d207fc8ee800a805b352413281a7018e03f47e190db1ee900ae2798647007a004402d80a70d461a9c004814f00a613b432a86510c9a007402b81e31d6608bc15985e3032200ac02281a713de099407e8b9300b9000627986a30d4e007400484ed029e00dc108829500b6014c01e864d00220d6c0328f1f02ea0ad40ca92c3000200b4045406980ce00e4279800900b600f432a801d00ae1054008845b089e06bc03886a5001e0f140f78092807f101c02b8039003a13cc3238009082e105402d8053007a195432683fd002201a401f86a506fa0e1407c80a71d8e114407e8b93008a428c132805c808b36b40f381e903da196c8af8527223500fe6d6814f00220584354825305720af401f810302fa0104117809d008901a62038057003a105c242805300d21b840d34069880e015c01c84f30c8e002420b84ed082a053c01b8067090a084414a805b00a600f41e886a506fa0e1407c80a70316114469d9425015201a4036807700d6184c03a406b8c2601aa03bce311c6a38ac7018dd9069a385a035c4ff00d501d65c88e511cf246cc688406d9c46383c0ce8e4c80d7029c0f990db1c9501a605381eb1d1d019e0088620800303f45c9807d0da61b5439692230762028c000813302223b5476b82cd0e85001e0bf800680cb085c0034061840e001a02fc15b000d016e0af800680b3059c003405382d2001a020c0f5000d00ee066800680730594003402d9d56267c74f4011800e059402080770102004400b8cf124b613cc01d89de802f001c0b284f88023001c02c8007008200e40168077010203d40b28009004213cc27c8d8921d2053c06f82a707fa0acc1578f2504a216dc053801703fe002c0f482390bfa1ca40088276805b001c020807701ea00e40298009005a51841004053808201dc26b802d800e05940a884f91e4e00b2028c0a504ea1a32027c1d90105010605680f900121a94351853700824e840e74041807a02b407c8009001e001c020816509f213cc5bf80df00ae3b1a020c0ad01f21a9400486a30a6e00f4020800f0296073a020c00702ca002405680f90d4a1a8c29b815f008206b4057812b016a02749a28169007a03c42e085c5026a13140928f0106ea007411784f909e603841fe8dad008b0114292804f00a2043c0f440519cbe0a24434404f83da397c2998a7e808b4c7c08a934c808302b407c86a500121a8c29b803d057a4fa42bc8134807b0164003403b80b6037a016c0df09e500a6003845f0141009600384530141008e003808f037e01c2010c0570121006e1be8198801f1a9435193e902b9001e0038009811a0822003c0210012015c010802300a2003c25e8006801f008406580690012001c22a8023001e015c01d400f8042006c0228023001e002405880cb00d200a4003845508b6009401684fb0dda012c0e2877f00d605bc36e804105ee01fa014c0210012032c034801b00523a848b1402da0de018483b402980420024065806908be02f2012c021019601a400480750162019c352869d0d46006c6748611173212aa004c0230011005e0139467002d008600d8045004200940148dc1005a013c07684ad1a1605540918f0700a607fc73d8fd11e8e0b1c07e803d039a0faa029cd6319b601d4798404f809e00b401480250042006c05f80651ac6014c66d83d500ea017c79880c90c51019631080c280bf01141a0806b03cd013e01680291b8200841be934706e60c2c0b5402d8052370401281f703720cec053809906ed00a60128021017e006c016838903ee06e40538ce906fa516402780c102e6213c0b88029023206ac0d88137027a0af415b83c30c02169a014c0f1028e362410180750d920a2415b8029045e2a1490e8a86809f0114907805307aa09cc0c9402d805a02fc310402d817e013c016814480a7336c6b180750b4d00b602780250042038c06e80ed097a10cc029805f220605c40d58137027a0f0c0fc8021017e130422891050d9200b2029c4bd0375013e012801b008a02fc029804e80bf0224881405380a61abc0cb4053808e067c059404f9f16) (q (ReplayFast.packedGroup 4 0x38d49668e1e801700bc046804b000e002c0394003811a001c026814900ae0714001801303c232c45e38c8b0cb617e4335860f00de200a001c0070292029c046800300e6116c27c80390abd000e00380f90c8e13cc278805f007211748538f9d1d263fbc03d80fb03861e5402e91cd0005003e0e88053004d001e0048007001e004e0008016801f008400386a30d4a14dc0b5801f009a00f4007801300ae010407883d1287202e426e81951ebe35b42358dc10caa120c47a8621025e00541cd828728e62124161802501fe3e149f68f6f07f500960208ff88043001c35186a50a6e05ac01a801f00ae00f406e80ed03ee074c1e88beb1ebe02e2009c00700ae00f435280410d4600840a280e301ba03b40fb84bd08662ff4004816b004a00c41e881d3002635348b380011ebd008635286a3004214dc00440218012001c21a801100ae013401e8041007605ac0128579001e007c2e080210c4e036c07580b9126e0cf2010c6a50d460f42009c00700ae1a9402086a325ea13e423686d707a1001e01e86a5008200ec35180090a6e001c00985790056003c5aa922e800f008435186a5001214dc02080ab000e0bd40bd402b8d461a9401e80090a6e010401d80130af2003c2e240218d461a9401e80090a6e0104078806109ae02ec6938bfb179a) (ReplayFast.packedGroup 3 0xa402c800b05b613e2000c00d007a000c0028009029e05ac00f8031006a0c2c0eb8287078651cca5b818d027e4bd4000816c800b00342ea8011005e003401e85d50012053c0018007037a04b46c484d7000900360018695000e0774004400b80b2015427c800d28cd000e01e80e7000607d40178013000607d4005803900e1002e01c800303ea002c00881d1042a13e40298151001207fc2ea8f270b76164c127400b800606ec0fa4003814e0234001800b0022341c0e880150022003a00ac039003a13e42799101002e00840298014804342842908fd6802f0754463401580921e548e6801502423e5c9668f4c802b))) (q (ReplayFast.packedGroup 2 0x32c279856b00060034004c0e301da07dc0be940d0002001c07c80cb01da19240048002801b0034003800101f21924065805700061d84004c01b0011003600284f1080e001c00080f9019613cc2b58057009a002c0018097023600dc3b084dd031a06e400c400b800a00e427940058002001c0d740018002) (q (ReplayFast.packedGroup 1 0x1642794003801200040018007004605e46c484d6801300140008003000e03e4278856b09e6032c203800d0012379a006c00509e2101c003800101f2) (ReplayFast.packedGroup 0 0x1c0008003015a03e2001c003001600ba001c0050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36349 : (runProg 6 (evenMask 217) (s36349,get4 s36349 0) p36349).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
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
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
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
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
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
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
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
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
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
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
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
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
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
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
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
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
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
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h24 h28 h30 h40 h47 h52 h56 h63 h64 h76 h84 h90 h106 h107 h108 h109 h110 h117 h120 h127
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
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
  have u88 := (R u24 Z1182 24)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s36349 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3879,Z7494,(R u1 Z4 1)⟩,⟨(R u76 Z796 76),(R Z5034 u109 109),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1724,(R Z5534 u109 109),Z1724,Z1724⟩,⟨(R u126 Z2816 126),Z6713,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z165 u12 12),Z4212,(R Z7753 u28 28),(R Z165 u12 12)⟩,⟨Z1049,(R (R Z5140 u84 84) u109 109),Z1049,Z1049⟩,⟨(R Z1920 u117 117),(R Z5689 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6842 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z4472,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1245 57),(R Z5264 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u47 Z2202 47),Z6004,(R u47 Z2202 47),(R u47 Z2202 47)⟩,⟨Z3428,Z6964,Z3428,Z3428⟩⟩,⟨⟨Z621,(R (R Z4913 u84 84) u109 109),Z621,Z621⟩,⟨(R u126 Z1541 126),(R Z5401 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2570,(R Z6312 u28 28),Z2570,Z2570⟩,⟨Z3656,(R Z7222 u40 40),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4077,(R Z7534 u40 40),(R u65 Z23 65)⟩,⟨(R u65 Z847 65),(R Z5066 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1761,Z5587,Z1761,Z1761⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6740,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z267,(R Z4271 u90 90),(R Z7783 u108 108),Z267⟩,⟨Z1086,(R (R Z5170 u84 84) u109 109),Z1086,Z1086⟩,⟨Z1969,Z5736,Z1969,Z1969⟩,⟨(R u126 Z3199 126),(R Z6865 u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4547,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1363 u28 28),(R Z5303 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u47 Z2310 47),Z6068,(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨Z3501,Z7026,Z3501,Z3501⟩⟩,⟨⟨Z663,(R Z4941 u90 90),Z663,Z663⟩,⟨Z1581,(R Z5435 u109 109),Z1581,Z1581⟩,⟨Z2632,Z6404,Z2632,Z2632⟩,⟨Z3739,(R Z7267 u40 40),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4126 u84 84) u90 90),(R Z7601 u108 108),(R u1 Z39 1)⟩,⟨Z887,(R Z5089 u84 84),Z887,Z887⟩,⟨Z1818,(R Z5618 u107 107),Z1818,Z1818⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6762 u52 52),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4334 u107 107),(R (R Z7825 u40 40) u52 52),(R u7 Z302 7)⟩,⟨(R Z1128 u88 88),(R Z5206 u90 90),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R u71 Z2016 71),(R (R Z5812 u107 107) u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3320,(R Z6891 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u106 (R u76 Z481 76) 106),(R Z4624 u109 109),(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨Z1385,(R (R Z5344 u90 90) u109 109),Z1385,Z1385⟩,⟨(R u47 Z2414 47),(R Z6156 u108 108),(R u47 Z2414 47),(R u47 Z2414 47)⟩,⟨Z3563,Z7100,Z3563,Z3563⟩⟩,⟨⟨(R u7 Z707 7),Z4968,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1635,Z5457,Z1635,Z1635⟩,⟨Z2661,(R Z6488 u52 52),Z2661,Z2661⟩,⟨Z3801,(R Z7310 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4162 u84 84),(R (R Z7650 u28 28) u52 52),(R u65 Z71 65)⟩,⟨Z958,(R (R Z5111 u84 84) u117 117),Z958,Z958⟩,⟨Z1863,(R Z5648 u117 117),Z1863,Z1863⟩,⟨(R u57 Z3020 57),Z6798,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4392 u109 109),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1174 71),(R Z5238 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2082 u120 120),Z5874,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3373,Z6919,Z3373,Z3373⟩⟩,⟨⟨(R u76 Z580 76),(R Z4677 u117 117),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1464,(R (R Z5369 u90 90) u117 117),Z1464,Z1464⟩,⟨(R (R Z2504 u110 110) u111 111),Z6240,(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,⟨Z3613,Z7176,Z3613,Z3613⟩⟩,⟨⟨(R Z754 u111 111),Z4996,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u1 Z1674 1),Z5497,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2740 u61 61),Z6600,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3854,(R Z7406 u40 40),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3883,(R Z7502 u28 28),(R u1 Z11 1)⟩,⟨Z800,Z5040,Z800,Z800⟩,⟨(R u106 Z1743 106),(R Z5552 u107 107),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u56 Z2826 56),Z6719,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4224 u109 109),(R (R (R Z7759 u28 28) u40 40) u108 108),(R Z190 u84 84)⟩,⟨Z1060,(R (R Z5144 u84 84) u117 117),Z1060,Z1060⟩,⟨Z1924,(R (R Z5717 u107 107) u109 109),Z1924,Z1924⟩,⟨Z3115,(R Z6847 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u71 Z367 71),Z4490,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1277 121),(R Z5279 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2250,(R Z6016 u108 108),Z2250,Z2250⟩,⟨Z3445,Z6973,Z3445,Z3445⟩⟩,⟨⟨Z631,(R (R Z4917 u84 84) u117 117),Z631,Z631⟩,⟨Z1553,Z5419,Z1553,Z1553⟩,⟨Z2585,Z6328,Z2585,Z2585⟩,⟨Z3666,(R Z7233 u40 40),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4092 u109 109),(R Z7560 u40 40),(R u65 Z27 65)⟩,⟨(R u65 Z854 65),(R Z5071 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1787,Z5592,Z1787,Z1787⟩,⟨(R (R Z2876 u120 120) u127 127),Z6747,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z287,(R (R Z4284 u90 90) u109 109),(R Z7796 u52 52),Z287⟩,⟨Z1107,(R Z5178 u84 84),Z1107,Z1107⟩,⟨(R Z1975 u110 110),(R (R Z5790 u107 107) u109 109),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R Z6872 u52 52),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4595 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1369,(R Z5315 u90 90),Z1369,Z1369⟩,⟨(R u62 Z2358 62),(R Z6084 u40 40),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3509,(R Z7048 u40 40),Z3509,Z3509⟩⟩,⟨⟨(R Z678 u30 30),(R Z4946 u90 90),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1590,(R Z5439 u117 117),Z1590,Z1590⟩,⟨Z2642,Z6424,Z2642,Z2642⟩,⟨Z3757,(R Z7274 u108 108),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4130 u84 84),(R Z7608 u108 108),(R u1 Z43 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5094 u84 84) u109 109),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1833,(R Z5623 u107 107),Z1833,Z1833⟩,⟨(R u121 Z2957 121),Z6767,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4343,(R (R Z7838 u52 52) u108 108),(R u7 Z308 7)⟩,⟨(R u24 (R u7 Z1137 7) 24),(R Z5213 u107 107),(R u24 (R u7 Z1137 7) 24),(R u24 (R u7 Z1137 7) 24)⟩,⟨Z2057,(R Z5821 u109 109),Z2057,Z2057⟩,⟨Z3326,Z6895,Z3326,Z3326⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4635 u109 109) u117 117),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1390,(R (R Z5348 u90 90) u117 117),Z1390,Z1390⟩,⟨(R u63 (R u47 Z2420 47) 63),Z6180,(R u63 (R u47 Z2420 47) 63),(R u63 (R u47 Z2420 47) 63)⟩,⟨Z3570,(R (R Z7132 u28 28) u40 40),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z716 7),Z4977,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1644,(R Z5475 u107 107),Z1644,Z1644⟩,⟨Z2665,(R Z6548 u28 28),Z2665,Z2665⟩,⟨Z3808,Z7320,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4172 u84 84),(R (R Z7736 u28 28) u40 40),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z967 u84 84),(R (R Z5119 u84 84) u109 109),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1868 u108 108),(R Z5659 u117 117),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6804 u52 52),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z329 71),Z4415,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u24 Z1193 24),Z5242,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨(R u57 Z2099 57),Z5950,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3384,Z6926,Z3384,Z3384⟩⟩,⟨⟨(R u76 Z589 76),(R Z4696 u117 117),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5384 u90 90) u107 107),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2512 57),(R Z6256 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3619,Z7195,Z3619,Z3619⟩⟩,⟨⟨Z772,Z5005,Z772,Z772⟩,⟨(R u65 Z1689 65),(R Z5513 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2772,(R Z6636 u40 40),Z2772,Z2772⟩,⟨Z3861,(R (R Z7448 u28 28) u40 40),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4050 u84 84),(R Z7508 u108 108),(R u1 Z15 1)⟩,⟨Z811,(R (R Z5057 u84 84) u90 90),Z811,Z811⟩,⟨Z1750,(R Z5561 u109 109),Z1750,Z1750⟩,⟨(R u56 Z2831 56),(R Z6726 u40 40),(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4236,(R (R Z7765 u28 28) u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1074 u117 117),(R (R Z5159 u84 84) u107 107),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1949,(R (R Z5721 u107 107) u117 117),Z1949,Z1949⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z6852 u108 108),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u1 Z389 1),Z4506,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5285 u109 109),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2265 u12 12) u42 42),Z6032,(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨Z3469,Z6981,Z3469,Z3469⟩⟩,⟨⟨(R Z650 u109 109),Z4926,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u63 Z1560 63),Z5424,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2598,Z6348,Z2598,Z2598⟩,⟨Z3675,(R (R Z7253 u28 28) u108 108),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4108 u117 117),(R Z7589 u28 28),(R u65 Z31 65)⟩,⟨Z866,(R (R Z5077 u84 84) u90 90),Z866,Z866⟩,⟨Z1791,(R Z5599 u107 107),Z1791,Z1791⟩,⟨(R u57 Z2933 57),Z6752,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z291,(R Z4294 u90 90),(R (R Z7808 u40 40) u108 108),Z291⟩,⟨Z1112,(R Z5193 u90 90),Z1112,Z1112⟩,⟨(R u47 (R u7 Z1992 7) 47),(R Z5796 u107 107),(R u47 (R u7 Z1992 7) 47),(R u47 (R u7 Z1992 7) 47)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z6879 u52 52) u108 108),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z457,(R Z4603 u107 107),Z457,Z457⟩,⟨Z1374,(R Z5320 u90 90),Z1374,Z1374⟩,⟨(R Z2370 u42 42),Z6112,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3522,Z7059,Z3522,Z3522⟩⟩,⟨⟨Z689,Z4954,Z689,Z689⟩,⟨(R Z1602 u127 127),(R Z5446 u109 109),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2646,(R Z6444 u52 52),Z2646,Z2646⟩,⟨Z3776,(R (R Z7288 u52 52) u108 108),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4136 u84 84),(R Z7618 u40 40),(R u65 Z63 65)⟩,⟨Z917,(R (R Z5098 u84 84) u117 117),Z917,Z917⟩,⟨Z1847,(R (R Z5628 u109 109) u117 117),Z1847,Z1847⟩,⟨(R u121 Z2961 121),(R Z6775 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4363,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1145 7),(R Z5218 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2069,(R Z5830 u109 109),Z2069,Z2069⟩,⟨Z3341,Z6900,Z3341,Z3341⟩⟩,⟨⟨(R u76 Z525 76),(R Z4644 u109 109),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u76 Z1426 76),(R (R Z5355 u90 90) u109 109),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u47 Z2458 47),Z6200,(R u47 Z2458 47),(R u47 Z2458 47)⟩,⟨Z3589,(R Z7153 u40 40),Z3589,Z3589⟩⟩,⟨⟨(R u47 (R u7 Z723 7) 47),(R Z4983 u109 109),(R u47 (R u7 Z723 7) 47),(R u47 (R u7 Z723 7) 47)⟩,⟨Z1655,(R Z5482 u109 109),Z1655,Z1655⟩,⟨Z2706,(R (R Z6564 u28 28) u52 52),Z2706,Z2706⟩,⟨Z3827,(R Z7353 u28 28),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4183 u84 84),(R (R Z7743 u28 28) u40 40),(R u71 (R u65 Z126 65) 71)⟩,⟨Z973,(R Z5125 u84 84),Z973,Z973⟩,⟨Z1879,(R Z5675 u107 107),Z1879,Z1879⟩,⟨(R u57 Z3034 57),(R Z6814 u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4438 u109 109),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u24 Z1199 24),(R Z5249 u107 107),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),Z5968,(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨Z3390,Z6937,Z3390,Z3390⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R Z4904 u84 84),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨Z1495,(R (R Z5390 u90 90) u109 109),Z1495,Z1495⟩,⟨(R u57 Z2525 57),Z6272,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3635,Z7202,Z3635,Z3635⟩⟩,⟨⟨(R Z780 u12 12),Z5010,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1698 65),(R Z5517 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 Z2781 62),(R Z6660 u108 108),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3866,(R Z7463 u40 40),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4064,(R (R Z7527 u28 28) u108 108),(R u65 Z19 65)⟩,⟨(R u1 Z828 1),(R Z5061 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u106 Z1755 106),(R Z5573 u117 117),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u63 Z2836 63),Z6734,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4256 u90 90),(R Z7772 u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u24 Z1079 24),(R (R Z5165 u84 84) u109 109),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z1957,(R (R Z5728 u109 109) u117 117),Z1957,Z1957⟩,⟨(R u62 Z3191 62),(R Z6858 u40 40),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z415 65),Z4528,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1341,Z5292,Z1341,Z1341⟩,⟨(R u47 Z2297 47),Z6048,(R u47 Z2297 47),(R u47 Z2297 47)⟩,⟨Z3489,(R (R Z6999 u28 28) u52 52),Z3489,Z3489⟩⟩,⟨⟨Z654,Z4931,Z654,Z654⟩,⟨Z1565,Z5429,Z1565,Z1565⟩,⟨(R Z2610 u122 122),Z6368,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3732,(R Z7260 u40 40),Z3732,Z3732⟩⟩⟩,⟨⟨⟨Z35,(R Z4122 u84 84),(R (R Z7593 u28 28) u108 108),Z35⟩,⟨Z879,(R (R Z5082 u84 84) u90 90),Z879,Z879⟩,⟨Z1814,Z5603,Z1814,Z1814⟩,⟨(R u57 Z2941 57),Z6757,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z295,Z4316,(R Z7818 u40 40),Z295⟩,⟨(R Z1124 u88 88),(R (R Z5200 u90 90) u109 109),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R u47 (R u7 Z1997 7) 47),(R Z5802 u107 107),(R u47 (R u7 Z1997 7) 47),(R u47 (R u7 Z1997 7) 47)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6886,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u106 (R u76 Z470 76) 106),(R Z4614 u107 107),(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨Z1378,(R (R Z5332 u90 90) u109 109),Z1378,Z1378⟩,⟨(R u63 (R u47 Z2407 47) 63),Z6136,(R u63 (R u47 Z2407 47) 63),(R u63 (R u47 Z2407 47) 63)⟩,⟨Z3546,(R Z7077 u40 40),Z3546,Z3546⟩⟩,⟨⟨(R Z702 u110 110),Z4960,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1606,(R Z5450 u117 117),Z1606,Z1606⟩,⟨Z2651,Z6464,Z2651,Z2651⟩,⟨Z3784,Z7298,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4146 u84 84),(R (R Z7628 u52 52) u108 108),(R u65 Z67 65)⟩,⟨Z940,(R (R Z5106 u84 84) u107 107),Z940,Z940⟩,⟨Z1854,Z5636,Z1854,Z1854⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6789 u108 108),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z320 71),Z4380,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1167 71),Z5224,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2078,(R Z5843 u117 117),Z2078,Z2078⟩,⟨Z3355,Z6910,Z3355,Z3355⟩⟩,⟨⟨(R u76 Z574 76),(R Z4659 u117 117),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5359 u90 90) u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2500,(R Z6216 u40 40),Z2500,Z2500⟩,⟨Z3596,(R (R Z7165 u40 40) u52 52),Z3596,Z3596⟩⟩,⟨⟨(R u71 Z739 71),Z4991,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1659,Z5489,Z1659,Z1659⟩,⟨(R (R Z2718 u84 84) u120 120),Z6580,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3833,(R Z7372 u40 40),Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z160,Z4200,(R Z7748 u28 28),Z160⟩,⟨Z1023,(R Z5131 u84 84),Z1023,Z1023⟩,⟨Z1894,(R Z5681 u109 109),Z1894,Z1894⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z6825 u108 108),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u24 (R u7 Z337 7) 24),Z4450,(R u24 (R u7 Z337 7) 24),(R u24 (R u7 Z337 7) 24)⟩,⟨(R u24 Z1203 24),(R Z5254 u117 117),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),Z5984,(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨Z3422,Z6952,Z3422,Z3422⟩⟩,⟨⟨Z605,(R Z4908 u84 84),Z605,Z605⟩,⟨Z1499,(R (R Z5395 u90 90) u109 109),Z1499,Z1499⟩,⟨(R u121 Z2547 121),Z6292,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3645,(R Z7210 u40 40),Z3645,Z3645⟩⟩,⟨⟨(R u76 Z790 76),(R Z5029 u109 109),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u65 Z1704 65),(R Z5524 u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2789 62),(R Z6688 u40 40),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3875,(R (R Z7481 u40 40) u52 52),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3880,(R Z7496 u40 40),(R u1 Z5 1)⟩,⟨(R u76 Z797 76),Z5036,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1734 u42 42),Z5535,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u126 Z2818 126),Z6714,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z166 u12 12),(R Z4218 u107 107),(R (R Z7754 u28 28) u40 40),(R Z166 u12 12)⟩,⟨Z1050,(R Z5141 u84 84),Z1050,Z1050⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5694 u117 117),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z6843 u28 28) u40 40),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4478 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1248 57),Z5266,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u47 Z2207 47),Z6008,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3430,Z6965,Z3430,Z3430⟩⟩,⟨⟨Z623,(R Z4914 u84 84),Z623,Z623⟩,⟨(R u126 Z1542 126),(R (R Z5404 u90 90) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2581 u52 52),Z6316,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3661,(R Z7223 u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4086 u107 107),(R Z7547 u40 40),(R u65 Z24 65)⟩,⟨(R u65 Z849 65),(R Z5067 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1765,(R Z5589 u107 107),Z1765,Z1765⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6741,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z268,(R Z4272 u90 90),(R (R Z7787 u40 40) u108 108),Z268⟩,⟨(R u24 Z1088 24),(R Z5172 u84 84),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R Z1971 u110 110),(R Z5739 u117 117),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u126 Z3201 126),(R Z6867 u52 52),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4590 u107 107) u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1364 u28 28),(R Z5308 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2320 u61 61),Z6072,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3503,(R (R Z7027 u40 40) u108 108),Z3503,Z3503⟩⟩,⟨⟨Z665,(R (R Z4943 u90 90) u107 107),Z665,Z665⟩,⟨Z1582,Z5436,Z1582,Z1582⟩,⟨(R Z2634 u52 52),(R Z6412 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3746,(R Z7268 u108 108),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4127 u84 84) u90 90),(R Z7603 u52 52),(R u1 Z40 1)⟩,⟨Z897,(R Z5090 u84 84),Z897,Z897⟩,⟨Z1820,(R Z5619 u107 107),Z1820,Z1820⟩,⟨(R u121 Z2954 121),Z6763,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4336 u107 107),(R Z7826 u40 40),(R u7 Z304 7)⟩,⟨Z1129,Z5208,Z1129,Z1129⟩,⟨(R u71 Z2019 71),(R Z5817 u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3322,Z6892,Z3322,Z3322⟩⟩,⟨⟨(R u106 Z484 106),(R Z4627 u109 109),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1386,(R Z5345 u90 90),Z1386,Z1386⟩,⟨(R u63 (R u47 Z2415 47) 63),Z6168,(R u63 (R u47 Z2415 47) 63),(R u63 (R u47 Z2415 47) 63)⟩,⟨Z3564,(R Z7102 u40 40),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z710 7),(R Z4971 u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1638,Z5458,Z1638,Z1638⟩,⟨Z2662,Z6492,Z2662,Z2662⟩,⟨Z3803,Z7311,Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z88,(R Z4168 u84 84),Z7672,Z88⟩,⟨Z961,(R Z5115 u84 84),Z961,Z961⟩,⟨(R Z1865 u108 108),(R Z5654 u107 107),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u57 Z3021 57),Z6799,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4400,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1175 71),(R Z5239 u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2083,Z5886,Z2083,Z2083⟩,⟨Z3375,Z6920,Z3375,Z3375⟩⟩,⟨⟨(R u76 Z583 76),(R Z4680 u117 117),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5371 u90 90),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2506 u108 108) u110 110),Z6244,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3614,(R Z7178 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z758,(R Z4998 u117 117),Z758,Z758⟩,⟨(R u1 Z1675 1),Z5509,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2741 u61 61),(R Z6612 u40 40),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3858,(R Z7413 u28 28),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3884,Z7503,(R u1 Z12 1)⟩,⟨(R u76 Z802 76),(R Z5043 u117 117),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1744,(R (R Z5555 u107 107) u117 117),Z1744,Z1744⟩,⟨(R u63 (R u56 Z2827 56) 63),(R Z6721 u28 28),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩⟩,⟨⟨Z194,Z4227,(R (R (R Z7761 u28 28) u40 40) u52 52),Z194⟩,⟨Z1070,(R Z5146 u84 84),Z1070,Z1070⟩,⟨Z1929,(R Z5718 u107 107),Z1929,Z1929⟩,⟨(R (R Z3118 u108 108) u122 122),Z6848,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u71 Z369 71),Z4494,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1279 121),(R Z5280 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2259,(R Z6024 u52 52),Z2259,Z2259⟩,⟨Z3446,Z6975,Z3446,Z3446⟩⟩,⟨⟨Z646,(R Z4921 u90 90),Z646,Z646⟩,⟨Z1554,Z5420,Z1554,Z1554⟩,⟨(R Z2586 u52 52),(R Z6332 u40 40),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3668,(R Z7248 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4098,(R Z7568 u28 28),(R u65 Z28 65)⟩,⟨(R u65 Z856 65),(R (R Z5073 u84 84) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1788,Z5593,Z1788,Z1788⟩,⟨(R (R Z2877 u117 117) u127 127),Z6748,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z288,(R Z4286 u90 90),(R Z7798 u40 40),Z288⟩,⟨Z1108,(R (R Z5179 u84 84) u117 117),Z1108,Z1108⟩,⟨(R Z1976 u110 110),(R (R Z5791 u107 107) u109 109),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u63 (R u47 Z3228 47) 63),(R (R Z6874 u40 40) u108 108),(R u63 (R u47 Z3228 47) 63),(R u63 (R u47 Z3228 47) 63)⟩⟩,⟨⟨Z436,(R Z4596 u107 107),Z436,Z436⟩,⟨Z1370,(R Z5316 u90 90),Z1370,Z1370⟩,⟨(R u62 Z2362 62),Z6100,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3515,(R Z7049 u108 108),Z3515,Z3515⟩⟩,⟨⟨Z679,(R Z4950 u90 90),Z679,Z679⟩,⟨Z1591,Z5441,Z1591,Z1591⟩,⟨Z2643,Z6428,Z2643,Z2643⟩,⟨Z3762,(R Z7276 u52 52),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4131 u84 84),(R Z7613 u40 40),(R u1 Z44 1)⟩,⟨(R Z913 u84 84),(R Z5095 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1839 u40 40) u52 52),(R Z5625 u109 109),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u121 Z2958 121),Z6770,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4344,(R (R (R Z7844 u40 40) u52 52) u108 108),(R u7 Z309 7)⟩,⟨(R u24 (R u7 Z1139 7) 24),(R Z5214 u109 109),(R u24 (R u7 Z1139 7) 24),(R u24 (R u7 Z1139 7) 24)⟩,⟨Z2058,(R (R Z5824 u109 109) u117 117),Z2058,Z2058⟩,⟨Z3331,(R Z6896 u40 40),Z3331,Z3331⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4636 u109 109) u117 117),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1391,(R Z5350 u90 90),Z1391,Z1391⟩,⟨(R u47 Z2423 47),Z6184,(R u47 Z2423 47),(R u47 Z2423 47)⟩,⟨Z3572,(R (R Z7135 u28 28) u52 52),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z719 7),Z4979,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1651,(R (R Z5477 u107 107) u117 117),Z1651,Z1651⟩,⟨Z2694,(R (R Z6549 u28 28) u40 40),Z2694,Z2694⟩,⟨Z3809,(R Z7322 u28 28),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4174 u84 84) u117 117),(R (R Z7737 u28 28) u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z968 u84 84),(R Z5120 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1869 u108 108),(R (R Z5672 u107 107) u109 109),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6808 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z330 71),Z4416,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u56 (R u24 Z1195 24) 56),(R Z5243 u117 117),(R u56 (R u24 Z1195 24) 56),(R u56 (R u24 Z1195 24) 56)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5956,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3385,(R Z6927 u40 40),Z3385,Z3385⟩⟩,⟨⟨(R u76 Z593 76),Z4702,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1485,(R (R Z5385 u90 90) u107 107),Z1485,Z1485⟩,⟨(R u57 Z2515 57),Z6260,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3620,(R Z7197 u40 40),Z3620,Z3620⟩⟩,⟨⟨Z773,Z5006,Z773,Z773⟩,⟨(R u65 Z1692 65),Z5514,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z6648 u52 52),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3862,(R (R Z7451 u28 28) u52 52),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4052 u84 84),(R Z7522 u28 28),(R u1 Z16 1)⟩,⟨(R u1 Z814 1),(R Z5058 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1751,(R (R Z5562 u109 109) u117 117),Z1751,Z1751⟩,⟨(R u56 Z2832 56),(R Z6727 u108 108),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4240 u117 117),(R (R Z7768 u28 28) u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1075 u117 117),(R (R Z5160 u84 84) u107 107),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z1950 u40 40),(R Z5725 u109 109),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R (R Z3123 u108 108) u122 122),(R Z6854 u52 52),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4518 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5286 u109 109),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2266 u12 12) u42 42),Z6036,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3471,(R Z6994 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R Z651 u109 109),(R Z4928 u107 107),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u63 Z1562 63),Z5425,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2602,Z6352,Z2602,Z2602⟩,⟨Z3677,(R (R Z7255 u28 28) u52 52),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4115,(R Z7590 u28 28),(R u65 Z32 65)⟩,⟨Z873,(R (R (R Z5079 u84 84) u90 90) u107 107),Z873,Z873⟩,⟨Z1792,(R Z5600 u109 109),Z1792,Z1792⟩,⟨(R u57 Z2935 57),(R Z6754 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z292,(R Z4306 u90 90),(R (R Z7810 u40 40) u52 52),Z292⟩,⟨Z1119,(R Z5195 u90 90),Z1119,Z1119⟩,⟨(R u7 Z1993 7),(R Z5797 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3302 126),(R Z6880 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R Z4604 u107 107),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨Z1375,(R Z5321 u90 90),Z1375,Z1375⟩,⟨(R u47 Z2402 47),Z6116,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3524,(R Z7063 u40 40),Z3524,Z3524⟩⟩,⟨⟨Z692,Z4955,Z692,Z692⟩,⟨(R Z1603 u127 127),Z5447,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2647,Z6448,Z2647,Z2647⟩,⟨Z3778,(R Z7292 u52 52),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4139 u84 84),(R (R Z7623 u40 40) u108 108),(R u65 Z64 65)⟩,⟨Z919,(R Z5100 u84 84),Z919,Z919⟩,⟨Z1848,(R Z5630 u109 109),Z1848,Z1848⟩,⟨(R u121 Z2962 121),(R Z6777 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4364,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),Z5220,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2071,(R (R Z5833 u109 109) u117 117),Z2071,Z2071⟩,⟨Z3351,Z6901,Z3351,Z3351⟩⟩,⟨⟨Z531,Z4650,Z531,Z531⟩,⟨Z1427,(R Z5356 u90 90),Z1427,Z1427⟩,⟨(R u47 Z2461 47),Z6204,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3591,(R Z7154 u108 108),Z3591,Z3591⟩⟩,⟨⟨(R u47 (R u7 Z725 7) 47),Z4984,(R u47 (R u7 Z725 7) 47),(R u47 (R u7 Z725 7) 47)⟩,⟨(R Z1656 u88 88),(R (R Z5484 u109 109) u117 117),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6568 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3828,(R Z7355 u28 28),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4184 u84 84),(R (R Z7744 u28 28) u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u24 Z976 24),(R Z5127 u84 84),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1885,(R (R Z5676 u107 107) u117 117),Z1885,Z1885⟩,⟨(R u121 Z3046 121),(R Z6816 u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z334,(R Z4439 u109 109),Z334,Z334⟩,⟨(R u56 (R u24 Z1200 24) 56),(R Z5250 u109 109),(R u56 (R u24 Z1200 24) 56),(R u56 (R u24 Z1200 24) 56)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),Z5972,(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨Z3412,(R Z6941 u40 40),Z3412,Z3412⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R (R Z4905 u84 84) u90 90),(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨Z1496,(R (R Z5391 u90 90) u109 109),Z1496,Z1496⟩,⟨(R u121 Z2535 121),(R Z6276 u40 40),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3641,Z7203,Z3641,Z3641⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z5021 u107 107) u109 109),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1700 65),Z5519,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6672,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3868,(R Z7469 u40 40),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4068,(R (R Z7529 u28 28) u52 52),(R u65 Z20 65)⟩,⟨(R u65 Z840 65),(R Z5062 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u106 Z1756 106),Z5575,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u63 Z2839 63),Z6735,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4260 u90 90),(R Z7777 u40 40),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u24 Z1080 24),(R (R Z5166 u84 84) u109 109),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z1962,(R Z5730 u109 109),Z1962,Z1962⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R Z6861 u52 52),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4530,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1355,(R Z5294 u117 117),Z1355,Z1355⟩,⟨(R u47 Z2299 47),Z6052,(R u47 Z2299 47),(R u47 Z2299 47)⟩,⟨Z3495,Z7003,Z3495,Z3495⟩⟩,⟨⟨Z656,(R Z4933 u117 117),Z656,Z656⟩,⟨(R u63 Z1566 63),Z5431,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2611 u122 122),Z6380,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3733,(R Z7261 u108 108),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4123 u84 84),(R (R Z7595 u28 28) u52 52),(R u1 Z36 1)⟩,⟨Z881,(R (R Z5083 u84 84) u90 90),Z881,Z881⟩,⟨(R Z1815 u107 107),(R Z5604 u117 117),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u57 Z2945 57),Z6758,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z296,Z4318,(R Z7821 u52 52),Z296⟩,⟨(R Z1125 u88 88),(R Z5201 u90 90),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u71 Z2007 71),(R (R Z5803 u107 107) u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3317,Z6887,Z3317,Z3317⟩⟩,⟨⟨(R u106 Z473 106),(R Z4615 u107 107),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1379,(R Z5340 u90 90),Z1379,Z1379⟩,⟨(R u63 (R u47 Z2409 47) 63),Z6148,(R u63 (R u47 Z2409 47) 63),(R u63 (R u47 Z2409 47) 63)⟩,⟨Z3547,Z7082,Z3547,Z3547⟩⟩,⟨⟨(R Z703 u110 110),(R Z4962 u117 117),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u24 Z1614 24),Z5452,(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨Z2656,Z6468,Z2656,Z2656⟩,⟨Z3786,(R Z7302 u40 40),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4148 u84 84),(R Z7643 u28 28),(R u65 Z68 65)⟩,⟨Z942,(R (R Z5107 u84 84) u109 109),Z942,Z942⟩,⟨Z1856,(R Z5639 u117 117),Z1856,Z1856⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6794,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4387 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1169 71),(R Z5227 u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2079 u120 120),(R Z5848 u117 117),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3357,Z6911,Z3357,Z3357⟩⟩,⟨⟨(R u76 Z575 76),Z4666,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1447,(R (R Z5365 u90 90) u109 109),Z1447,Z1447⟩,⟨(R (R (R Z2501 u108 108) u110 110) u111 111),(R Z6220 u108 108),(R (R (R Z2501 u108 108) u110 110) u111 111),(R (R (R Z2501 u108 108) u110 110) u111 111)⟩,⟨Z3609,(R Z7166 u40 40),Z3609,Z3609⟩⟩,⟨⟨(R u71 Z742 71),(R Z4993 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1663 1),(R Z5490 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2729,(R Z6584 u40 40),Z2729,Z2729⟩,⟨Z3835,(R Z7378 u40 40),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4203,(R (R Z7749 u28 28) u40 40),(R Z162 u12 12)⟩,⟨Z1032,(R (R Z5134 u84 84) u117 117),Z1032,Z1032⟩,⟨Z1895,(R (R Z5683 u109 109) u117 117),Z1895,Z1895⟩,⟨Z3071,(R Z6839 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z339 7),(R Z4453 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1235,(R Z5260 u109 109),Z1235,Z1235⟩,⟨(R u47 Z2194 47),(R Z5992 u28 28),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z3424,(R Z6955 u108 108),Z3424,Z3424⟩⟩,⟨⟨Z609,(R Z4909 u84 84),Z609,Z609⟩,⟨(R u126 Z1530 126),(R Z5397 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u121 Z2548 121),Z6296,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3647,(R Z7211 u108 108),Z3647,Z3647⟩⟩,⟨⟨(R u76 Z791 76),(R Z5030 u109 109),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1706,Z5525,Z1706,Z1706⟩,⟨(R u62 Z2790 62),(R (R Z6696 u52 52) u108 108),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3876,Z7489,Z3876,Z3876⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3881,(R Z7497 u108 108),(R u1 Z6 1)⟩,⟨Z798,Z5037,Z798,Z798⟩,⟨Z1735,(R Z5538 u117 117),Z1735,Z1735⟩,⟨(R (R Z2821 u117 117) u120 120),Z6717,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u76 Z182 76),(R Z4219 u107 107),(R (R Z7755 u28 28) u108 108),(R u76 Z182 76)⟩,⟨Z1051,(R Z5142 u84 84),Z1051,Z1051⟩,⟨(R (R Z1922 u109 109) u117 117),Z5696,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z3104,(R (R Z6844 u28 28) u108 108),Z3104,Z3104⟩⟩,⟨⟨(R u71 Z364 71),(R Z4484 u109 109),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1274 121),(R (R Z5277 u107 107) u109 109),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2247,(R Z6012 u40 40),Z2247,Z2247⟩,⟨Z3441,(R Z6966 u40 40),Z3441,Z3441⟩⟩,⟨⟨Z625,(R Z4915 u84 84),Z625,Z625⟩,⟨(R u126 Z1546 126),(R Z5406 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2582 u52 52),Z6320,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3663,(R Z7225 u52 52),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4087 u107 107),(R (R Z7557 u40 40) u108 108),(R u65 Z25 65)⟩,⟨(R u65 Z851 65),(R Z5068 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1771,(R Z5590 u109 109),Z1771,Z1771⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6743 u40 40),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z269,(R (R Z4278 u90 90) u107 107),(R (R Z7789 u40 40) u52 52),Z269⟩,⟨(R u24 Z1089 24),(R Z5173 u84 84),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R Z1972 u110 110),(R Z5748 u117 117),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u126 Z3203 126),(R Z6869 u40 40),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4592 u107 107) u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1365 u28 28),(R Z5313 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 Z2351 62),Z6076,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3505,Z7037,Z3505,Z3505⟩⟩,⟨⟨(R Z675 u30 30),(R (R Z4944 u90 90) u109 109),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1584,Z5437,Z1584,Z1584⟩,⟨(R Z2635 u52 52),Z6416,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3754,Z7272,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4128 u84 84) u90 90),Z7605,(R u1 Z41 1)⟩,⟨Z909,(R Z5091 u84 84),Z909,Z909⟩,⟨Z1822,(R Z5620 u107 107),Z1822,Z1822⟩,⟨(R u121 Z2955 121),Z6765,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4340 u109 109),(R (R Z7828 u52 52) u108 108),(R u7 Z305 7)⟩,⟨(R u24 (R u7 Z1132 7) 24),Z5209,(R u24 (R u7 Z1132 7) 24),(R u24 (R u7 Z1132 7) 24)⟩,⟨(R u71 Z2022 71),(R Z5818 u109 109),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3324,Z6893,Z3324,Z3324⟩⟩,⟨⟨Z493,(R Z4628 u109 109),Z493,Z493⟩,⟨Z1388,(R Z5346 u90 90),Z1388,Z1388⟩,⟨(R u63 (R u47 Z2417 47) 63),Z6172,(R u63 (R u47 Z2417 47) 63),(R u63 (R u47 Z2417 47) 63)⟩,⟨Z3566,(R Z7103 u108 108),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z713 7),Z4972,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1639,(R Z5460 u117 117),Z1639,Z1639⟩,⟨Z2663,(R Z6536 u28 28),Z2663,Z2663⟩,⟨Z3805,Z7313,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4170 u84 84),(R Z7733 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z964 u84 84),(R Z5116 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1866 u108 108),(R Z5655 u109 109),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u57 Z3022 57),(R Z6801 u40 40),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4408 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u24 Z1187 24),Z5240,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u57 Z2095 57),Z5898,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3376,(R Z6922 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u76 Z584 76),Z4687,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R Z5382 u90 90) u107 107) u109 109),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2507,Z6245,Z2507,Z2507⟩,⟨Z3615,Z7179,Z3615,Z3615⟩⟩,⟨⟨Z761,(R Z5003 u107 107),Z761,Z761⟩,⟨(R u1 Z1677 1),Z5510,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2743 u61 61),Z6628,(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3859,(R Z7429 u40 40),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3886,Z7505,(R u1 Z13 1)⟩,⟨(R u76 Z803 76),Z5045,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u106 Z1746 106),(R Z5559 u109 109),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u56 Z2828 56),Z6723,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4228,(R (R Z7762 u28 28) u40 40),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1072 u117 117),(R (R (R Z5157 u84 84) u107 107) u109 109),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1931,(R Z5719 u107 107),Z1931,Z1931⟩,⟨(R Z3119 u122 122),Z6849,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R Z386 u88 88),(R Z4498 u117 117),(R Z386 u88 88),(R Z386 u88 88)⟩,⟨(R u121 Z1280 121),(R (R Z5281 u107 107) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2263 u42 42),Z6028,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3456,Z6976,Z3456,Z3456⟩⟩,⟨⟨(R Z647 u109 109),Z4922,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1556,(R Z5422 u107 107),Z1556,Z1556⟩,⟨Z2589,(R Z6336 u108 108),Z2589,Z2589⟩,⟨Z3671,(R Z7250 u28 28),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4100,(R Z7573 u40 40),(R u65 Z29 65)⟩,⟨Z859,(R (R Z5075 u84 84) u90 90),Z859,Z859⟩,⟨Z1789,(R Z5594 u117 117),Z1789,Z1789⟩,⟨(R u56 (R u24 Z2882 24) 56),Z6750,(R u56 (R u24 Z2882 24) 56),(R u56 (R u24 Z2882 24) 56)⟩⟩,⟨⟨Z289,(R Z4290 u90 90),(R Z7801 u52 52),Z289⟩,⟨Z1109,(R Z5181 u84 84),Z1109,Z1109⟩,⟨Z1977,(R (R (R Z5792 u107 107) u109 109) u117 117),Z1977,Z1977⟩,⟨(R u63 (R u47 Z3230 47) 63),(R (R Z6876 u40 40) u52 52),(R u63 (R u47 Z3230 47) 63),(R u63 (R u47 Z3230 47) 63)⟩⟩,⟨⟨Z440,(R Z4598 u107 107),Z440,Z440⟩,⟨Z1372,(R (R Z5318 u90 90) u107 107),Z1372,Z1372⟩,⟨(R u62 Z2364 62),Z6104,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3517,Z7055,Z3517,Z3517⟩⟩,⟨⟨Z680,Z4952,Z680,Z680⟩,⟨Z1600,Z5443,Z1600,Z1600⟩,⟨Z2644,(R Z6432 u40 40),Z2644,Z2644⟩,⟨Z3763,(R (R Z7283 u40 40) u108 108),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4132 u84 84),(R Z7614 u108 108),(R u1 Z45 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5096 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1844 u40 40) u52 52),(R Z5626 u109 109),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R u121 Z2959 121),Z6772,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4356 u117 117),(R (R Z7845 u40 40) u108 108),(R u7 Z314 7)⟩,⟨(R u7 Z1141 7),Z5215,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2061,(R Z5826 u109 109),Z2061,Z2061⟩,⟨Z3333,(R Z6897 u108 108),Z3333,Z3333⟩⟩,⟨⟨Z519,(R Z4641 u109 109),Z519,Z519⟩,⟨Z1392,(R Z5352 u90 90),Z1392,Z1392⟩,⟨Z2454,Z6188,Z2454,Z2454⟩,⟨Z3574,Z7138,Z3574,Z3574⟩⟩,⟨⟨(R u47 (R u7 Z720 7) 47),Z4980,(R u47 (R u7 Z720 7) 47),(R u47 (R u7 Z720 7) 47)⟩,⟨(R Z1653 u88 88),(R Z5479 u107 107),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2695,(R (R Z6552 u28 28) u40 40),Z2695,Z2695⟩,⟨Z3823,(R Z7333 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4176 u84 84) u117 117),(R Z7740 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z969,(R Z5121 u84 84),Z969,Z969⟩,⟨(R Z1870 u108 108),(R Z5673 u107 107),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u57 Z3032 57),Z6811,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4434 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u56 (R u24 Z1197 24) 56),Z5245,(R u56 (R u24 Z1197 24) 56),(R u56 (R u24 Z1197 24) 56)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5960,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3386,Z6931,Z3386,Z3386⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R Z4715 u117 117),(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨Z1487,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1487,Z1487⟩,⟨(R u57 Z2518 57),Z6264,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3632,(R Z7198 u108 108),Z3632,Z3632⟩⟩,⟨⟨Z774,Z5007,Z774,Z774⟩,⟨(R u65 Z1694 65),Z5515,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2777 62),Z6652,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3863,(R Z7456 u40 40),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4056,(R Z7524 u28 28),(R u1 Z17 1)⟩,⟨(R u1 Z817 1),(R Z5059 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u106 Z1752 106),(R Z5564 u109 109),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u63 (R u56 Z2833 56) 63),Z6730,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4247,Z7769,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1076,(R (R (R Z5161 u84 84) u107 107) u117 117),Z1076,Z1076⟩,⟨Z1951,(R Z5726 u109 109),Z1951,Z1951⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6855,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4523 u109 109),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1312 u28 28),(R (R Z5288 u109 109) u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2268 u12 12) u42 42),Z6040,(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z3472,(R Z6995 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z652,(R Z4929 u109 109),Z652,Z652⟩,⟨(R u63 Z1563 63),Z5426,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R Z2607 u122 122),Z6356,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3725,(R Z7256 u28 28),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4116,(R Z7591 u28 28),(R u65 Z33 65)⟩,⟨Z875,(R (R (R Z5080 u84 84) u90 90) u109 109),Z875,Z875⟩,⟨Z1797,Z5601,Z1797,Z1797⟩,⟨(R u57 Z2936 57),Z6755,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z293,(R Z4307 u90 90),(R Z7811 u40 40),Z293⟩,⟨Z1121,(R Z5196 u90 90),Z1121,Z1121⟩,⟨(R u47 (R u7 Z1995 7) 47),(R (R Z5798 u107 107) u117 117),(R u47 (R u7 Z1995 7) 47),(R u47 (R u7 Z1995 7) 47)⟩,⟨(R u126 Z3303 126),Z6884,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z465 u42 42),(R (R Z4607 u107 107) u117 117),(R Z465 u42 42),(R Z465 u42 42)⟩,⟨Z1376,(R Z5327 u90 90),Z1376,Z1376⟩,⟨(R u63 (R u47 Z2404 47) 63),Z6120,(R u63 (R u47 Z2404 47) 63),(R u63 (R u47 Z2404 47) 63)⟩,⟨Z3527,Z7070,Z3527,Z3527⟩⟩,⟨⟨(R Z700 u110 110),(R Z4958 u109 109),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1604 u127 127),Z5448,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2648,(R Z6456 u28 28),Z2648,Z2648⟩,⟨Z3780,Z7294,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4142 u84 84),(R (R Z7625 u40 40) u52 52),(R u65 Z65 65)⟩,⟨Z926,(R Z5102 u84 84),Z926,Z926⟩,⟨Z1850,Z5632,Z1850,Z1850⟩,⟨(R u121 Z2963 121),Z6778,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4375,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1148 7),Z5222,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2074,Z5838,Z2074,Z2074⟩,⟨Z3352,Z6904,Z3352,Z3352⟩⟩,⟨⟨(R Z545 u107 107),Z4654,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u76 Z1430 76),(R Z5357 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2467,Z6208,Z2467,Z2467⟩,⟨Z3593,(R Z7158 u40 40),Z3593,Z3593⟩⟩,⟨⟨(R u71 Z733 71),Z4985,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1657 u88 88),(R Z5486 u109 109),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6572,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3829,(R (R Z7357 u28 28) u40 40),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z141,(R Z4192 u90 90),(R (R Z7746 u28 28) u52 52),Z141⟩,⟨(R u24 Z982 24),(R (R Z5129 u84 84) u107 107),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z1888,(R Z5678 u107 107),Z1888,Z1888⟩,⟨(R u121 Z3048 121),(R Z6819 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4442,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u56 (R u24 Z1201 24) 56),Z5251,(R u56 (R u24 Z1201 24) 56),(R u56 (R u24 Z1201 24) 56)⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),Z5976,(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,⟨Z3413,(R Z6949 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R Z4906 u84 84),(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨Z1497,(R (R Z5392 u90 90) u109 109),Z1497,Z1497⟩,⟨(R u121 Z2541 121),(R Z6280 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3642,Z7206,Z3642,Z3642⟩⟩,⟨⟨(R u76 Z785 76),(R Z5022 u107 107),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u65 Z1701 65),Z5521,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R (R Z6673 u40 40) u108 108),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3873,(R Z7472 u52 52),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4074,(R Z7530 u28 28),(R u65 Z21 65)⟩,⟨(R u65 Z843 65),(R (R Z5064 u84 84) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1757,(R Z5577 u117 117),Z1757,Z1757⟩,⟨(R u63 Z2842 63),(R Z6738 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z247,(R Z4264 u90 90),(R Z7778 u108 108),Z247⟩,⟨Z1082,(R (R Z5167 u84 84) u109 109),Z1082,Z1082⟩,⟨Z1963,Z5732,Z1963,Z1963⟩,⟨(R u126 Z3195 126),Z6863,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4534,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1358,(R Z5299 u117 117),Z1358,Z1358⟩,⟨Z2304,Z6056,Z2304,Z2304⟩,⟨Z3498,Z7016,Z3498,Z3498⟩⟩,⟨⟨Z657,(R Z4937 u90 90),Z657,Z657⟩,⟨Z1574,Z5432,Z1574,Z1574⟩,⟨(R Z2612 u122 122),(R Z6384 u40 40),(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3737,(R Z7263 u52 52),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4124 u84 84),(R Z7596 u28 28),(R u1 Z37 1)⟩,⟨Z882,(R (R Z5086 u84 84) u90 90),Z882,Z882⟩,⟨(R Z1816 u107 107),Z5606,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u57 Z2946 57),(R Z6759 u40 40),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z297,Z4322,Z7822,Z297⟩,⟨(R Z1126 u88 88),(R Z5203 u90 90),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u71 Z2010 71),(R (R Z5807 u107 107) u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3318,Z6888,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z477 76),(R Z4621 u109 109),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1381,(R Z5341 u90 90),Z1381,Z1381⟩,⟨(R u63 (R u47 Z2411 47) 63),(R Z6149 u40 40),(R u63 (R u47 Z2411 47) 63),(R u63 (R u47 Z2411 47) 63)⟩,⟨Z3548,(R Z7090 u40 40),Z3548,Z3548⟩⟩,⟨⟨(R Z704 u110 110),Z4966,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5455 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2658,Z6472,Z2658,Z2658⟩,⟨Z3787,Z7307,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4154 u84 84) u107 107),(R Z7646 u28 28),(R u65 Z69 65)⟩,⟨Z943,(R Z5108 u84 84),Z943,Z943⟩,⟨Z1857,Z5641,Z1857,Z1857⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6796 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4388 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1171 71),(R Z5231 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2080 u120 120),(R Z5853 u117 117),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3359,(R Z6913 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u76 Z577 76),Z4667,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1458,(R Z5366 u90 90),Z1458,Z1458⟩,⟨(R (R (R Z2502 u108 108) u110 110) u111 111),Z6232,(R (R (R Z2502 u108 108) u110 110) u111 111),(R (R (R Z2502 u108 108) u110 110) u111 111)⟩,⟨Z3610,Z7173,Z3610,Z3610⟩⟩,⟨⟨(R u71 Z745 71),(R Z4994 u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1666 1),Z5492,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2735,(R Z6588 u108 108),Z2735,Z2735⟩,⟨Z3837,Z7387,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4206,(R (R Z7750 u28 28) u108 108),(R Z163 u12 12)⟩,⟨Z1044,(R Z5136 u84 84),Z1044,Z1044⟩,⟨Z1897,(R Z5685 u109 109),Z1897,Z1897⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6840 u28 28),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u24 (R u7 Z340 7) 24),(R Z4455 u117 117),(R u24 (R u7 Z340 7) 24),(R u24 (R u7 Z340 7) 24)⟩,⟨(R u57 Z1239 57),Z5261,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u47 Z2196 47),Z5996,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨Z3425,Z6959,Z3425,Z3425⟩⟩,⟨⟨Z615,(R Z4910 u84 84),Z615,Z615⟩,⟨(R u126 Z1535 126),(R Z5398 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2560,Z6300,Z2560,Z2560⟩,⟨Z3649,(R Z7217 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z794,(R Z5031 u109 109),Z794,Z794⟩,⟨Z1712,Z5526,Z1712,Z1712⟩,⟨(R u62 Z2792 62),(R Z6700 u108 108),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3877,(R Z7491 u28 28),Z3877,Z3877⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3882,(R Z7499 u52 52),(R u1 Z7 1)⟩,⟨Z799,(R Z5038 u117 117),Z799,Z799⟩,⟨(R u106 Z1740 106),(R (R Z5551 u107 107) u109 109),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2825,Z6718,Z2825,Z2825⟩⟩,⟨⟨(R u76 Z185 76),(R Z4221 u109 109),(R (R Z7757 u28 28) u52 52),(R u76 Z185 76)⟩,⟨Z1054,(R Z5143 u84 84),Z1054,Z1054⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5698 u117 117),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z3106,(R (R Z6846 u28 28) u52 52),Z3106,Z3106⟩⟩,⟨⟨(R u71 Z365 71),Z4486,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1276 121),(R Z5278 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2248,(R Z6013 u108 108),Z2248,Z2248⟩,⟨Z3443,(R Z6972 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z626,(R Z4916 u84 84),Z626,Z626⟩,⟨(R Z1547 u90 90),(R (R Z5413 u90 90) u117 117),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2584 u52 52),Z6324,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3665,(R Z7228 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4091 u109 109),(R (R Z7559 u40 40) u52 52),(R u65 Z26 65)⟩,⟨(R u65 Z853 65),(R (R Z5069 u84 84) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1773,Z5591,Z1773,Z1773⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6744 u108 108),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z270,(R (R Z4283 u90 90) u109 109),(R (R Z7792 u52 52) u108 108),Z270⟩,⟨(R Z1101 u30 30),(R (R Z5174 u84 84) u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z1974 u110 110),(R (R Z5789 u107 107) u109 109),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u126 Z3208 126),(R Z6870 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4594 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1368,(R Z5314 u90 90),Z1368,Z1368⟩,⟨(R u62 Z2356 62),Z6080,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3506,Z7046,Z3506,Z3506⟩⟩,⟨⟨(R Z676 u30 30),(R Z4945 u90 90),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1585,Z5438,Z1585,Z1585⟩,⟨Z2640,Z6420,Z2640,Z2640⟩,⟨Z3756,(R Z7273 u40 40),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4129 u84 84),(R Z7607 u40 40),(R u1 Z42 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5093 u84 84) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1827,(R (R Z5621 u107 107) u117 117),Z1827,Z1827⟩,⟨(R u121 Z2956 121),Z6766,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4342,(R Z7832 u52 52),(R u7 Z306 7)⟩,⟨(R u24 (R u7 Z1135 7) 24),Z5210,(R u24 (R u7 Z1135 7) 24),(R u24 (R u7 Z1135 7) 24)⟩,⟨(R Z2024 u111 111),(R (R Z5819 u109 109) u117 117),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z3325,Z6894,Z3325,Z3325⟩⟩,⟨⟨(R Z514 u12 12),(R Z4631 u109 109),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1389,(R Z5347 u90 90),Z1389,Z1389⟩,⟨(R u63 (R u47 Z2418 47) 63),Z6176,(R u63 (R u47 Z2418 47) 63),(R u63 (R u47 Z2418 47) 63)⟩,⟨Z3568,(R Z7128 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u47 (R u7 Z714 7) 47),(R Z4975 u117 117),(R u47 (R u7 Z714 7) 47),(R u47 (R u7 Z714 7) 47)⟩,⟨Z1642,(R Z5474 u107 107),Z1642,Z1642⟩,⟨Z2664,(R Z6544 u28 28),Z2664,Z2664⟩,⟨Z3806,(R Z7315 u40 40),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4171 u84 84),(R Z7734 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z966 u84 84),(R (R Z5118 u84 84) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1867,Z5656,Z1867,Z1867⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6802 u108 108),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z328 71),Z4414,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u56 (R u24 Z1191 24) 56),Z5241,(R u56 (R u24 Z1191 24) 56),(R u56 (R u24 Z1191 24) 56)⟩,⟨(R u57 Z2097 57),Z5918,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3382,Z6923,Z3382,Z3382⟩⟩,⟨⟨(R u76 Z586 76),Z4688,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5383 u90 90) u107 107),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u57 Z2509 57),Z6248,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3616,(R Z7192 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z762,(R Z5004 u109 109),Z762,Z762⟩,⟨(R u1 Z1678 1),(R Z5512 u107 107),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2744 u61 61),Z6632,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3860,(R Z7446 u28 28),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3939 u107 107),(R Z7507 u40 40),(R u1 Z14 1)⟩,⟨Z808,(R Z5047 u117 117),Z808,Z808⟩,⟨(R u106 Z1749 106),(R Z5560 u109 109),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u63 (R u56 Z2830 56) 63),Z6724,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4232,(R (R (R Z7764 u28 28) u52 52) u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1073 u117 117),(R (R Z5158 u84 84) u107 107),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z1948 u40 40),(R Z5720 u107 107),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z6851 u40 40),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨Z387,(R Z4500 u117 117),Z387,Z387⟩,⟨(R Z1282 u90 90),(R Z5283 u107 107),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2264 u12 12) u42 42),Z6029,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3458,(R Z6978 u108 108),Z3458,Z3458⟩⟩,⟨⟨(R Z649 u109 109),Z4925,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u63 Z1557 63),(R Z5423 u109 109),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2592,(R Z6344 u52 52),Z2592,Z2592⟩,⟨Z3672,(R (R Z7252 u28 28) u40 40),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4102,(R Z7588 u28 28),(R u65 Z30 65)⟩,⟨Z864,(R (R Z5076 u84 84) u90 90),Z864,Z864⟩,⟨Z1790,Z5596,Z1790,Z1790⟩,⟨(R (R u56 (R (R Z2899 u40 40) u52 52) 56) u64 64),Z6751,(R (R u56 (R (R Z2899 u40 40) u52 52) 56) u64 64),(R (R u56 (R (R Z2899 u40 40) u52 52) 56) u64 64)⟩⟩,⟨⟨Z290,(R Z4292 u90 90),(R Z7803 u40 40),Z290⟩,⟨Z1110,(R (R Z5183 u84 84) u117 117),Z1110,Z1110⟩,⟨(R u7 Z1990 7),(R (R Z5794 u107 107) u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 (R u47 Z3231 47) 63),(R Z6877 u40 40),(R u63 (R u47 Z3231 47) 63),(R u63 (R u47 Z3231 47) 63)⟩⟩,⟨⟨Z446,(R Z4602 u107 107),Z446,Z446⟩,⟨Z1373,(R (R Z5319 u90 90) u109 109),Z1373,Z1373⟩,⟨(R u62 Z2368 62),Z6108,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3519,Z7056,Z3519,Z3519⟩⟩,⟨⟨Z683,Z4953,Z683,Z683⟩,⟨(R Z1601 u127 127),(R Z5445 u107 107),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2645,(R Z6436 u108 108),Z2645,Z2645⟩,⟨Z3775,(R Z7286 u40 40),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4134 u84 84),(R Z7616 u52 52),(R u65 Z62 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5097 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1845,(R Z5627 u109 109),Z1845,Z1845⟩,⟨(R u121 Z2960 121),(R Z6774 u40 40),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4362,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1143 7),Z5216,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2067,(R (R Z5828 u109 109) u117 117),Z2067,Z2067⟩,⟨Z3335,(R Z6899 u52 52),Z3335,Z3335⟩⟩,⟨⟨(R u76 Z522 76),(R Z4643 u109 109),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1393,(R (R Z5354 u90 90) u107 107),Z1393,Z1393⟩,⟨(R u47 Z2455 47),(R Z6196 u28 28),(R u47 Z2455 47),(R u47 Z2455 47)⟩,⟨Z3575,(R Z7147 u40 40),Z3575,Z3575⟩⟩,⟨⟨(R u7 Z722 7),(R Z4982 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1654 u88 88),(R Z5481 u109 109),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2700,(R (R Z6556 u28 28) u108 108),Z2700,Z2700⟩,⟨Z3826,Z7334,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4182 u84 84),(R Z7741 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u24 Z971 24),(R (R Z5123 u84 84) u117 117),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1871,(R Z5674 u107 107),Z1871,Z1871⟩,⟨(R u57 Z3033 57),(R Z6813 u40 40),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4435 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u56 (R u24 Z1198 24) 56),Z5247,(R u56 (R u24 Z1198 24) 56),(R u56 (R u24 Z1198 24) 56)⟩,⟨(R u106 Z2171 106),Z5964,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3388,Z6934,Z3388,Z3388⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R Z4716 u117 117),(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨Z1490,(R (R Z5388 u90 90) u107 107),Z1490,Z1490⟩,⟨(R u57 Z2524 57),Z6268,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3633,(R Z7200 u52 52),Z3633,Z3633⟩⟩,⟨⟨(R Z779 u12 12),(R Z5008 u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1695 65),Z5516,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 Z2780 62),(R Z6656 u40 40),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3864,(R Z7459 u52 52),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4060 u90 90),(R (R Z7526 u28 28) u40 40),(R u1 Z18 1)⟩,⟨(R u1 Z823 1),(R Z5060 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u106 Z1753 106),(R Z5568 u117 117),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u63 (R u56 Z2834 56) 63),Z6731,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4248,(R Z7771 u40 40),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u24 Z1077 24),(R (R Z5163 u84 84) u107 107),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z1954,(R Z5727 u109 109),Z1954,Z1954⟩,⟨(R u62 Z3189 62),Z6856,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4524 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5290 u109 109),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u47 Z2296 47),Z6044,(R u47 Z2296 47),(R u47 Z2296 47)⟩,⟨Z3473,(R (R Z6996 u28 28) u40 40),Z3473,Z3473⟩⟩,⟨⟨Z653,Z4930,Z653,Z653⟩,⟨Z1564,(R Z5427 u117 117),Z1564,Z1564⟩,⟨(R Z2608 u122 122),(R Z6364 u28 28),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3729,Z7258,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4121 u84 84),(R (R Z7592 u28 28) u40 40),(R u65 Z34 65)⟩,⟨Z877,(R (R Z5081 u84 84) u90 90),Z877,Z877⟩,⟨(R Z1813 u107 107),Z5602,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u57 Z2939 57),Z6756,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z294,(R Z4308 u90 90),(R (R Z7813 u52 52) u108 108),Z294⟩,⟨(R Z1123 u88 88),(R Z5197 u90 90),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u7 Z1996 7),(R Z5800 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3306 126),Z6885,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4608 u107 107) u117 117),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1377,(R Z5328 u90 90),Z1377,Z1377⟩,⟨(R u47 Z2406 47),Z6124,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨Z3545,Z7073,Z3545,Z3545⟩⟩,⟨⟨(R Z701 u110 110),Z4959,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R Z1605 u127 127),Z5449,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2649,Z6460,Z2649,Z2649⟩,⟨Z3783,Z7295,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4144 u84 84),(R Z7626 u40 40),(R u65 Z66 65)⟩,⟨Z938,(R Z5103 u84 84),Z938,Z938⟩,⟨Z1851,(R Z5634 u117 117),Z1851,Z1851⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6788 u40 40),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u71 Z319 71),Z4376,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1149 7),Z5223,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2077 u120 120),(R Z5839 u117 117),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3353,Z6905,Z3353,Z3353⟩⟩,⟨⟨(R u76 Z573 76),(R Z4658 u117 117),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u76 Z1439 76),(R Z5358 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2480 u40 40) u64 64),Z6212,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3594,(R (R Z7163 u40 40) u108 108),Z3594,Z3594⟩⟩,⟨⟨(R u71 Z736 71),(R Z4987 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1658 u88 88),Z5488,(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6576,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3830,(R Z7366 u108 108),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z157,Z4196,(R Z7747 u28 28),Z157⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5130 u84 84) u109 109),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1893,(R Z5680 u109 109),Z1893,Z1893⟩,⟨(R u121 Z3059 121),Z6822,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4443,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u56 (R u24 Z1202 24) 56),Z5252,(R u56 (R u24 Z1202 24) 56),(R u56 (R u24 Z1202 24) 56)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z5980,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3415,Z6950,Z3415,Z3415⟩⟩,⟨⟨Z599,(R Z4907 u84 84),Z599,Z599⟩,⟨Z1498,(R (R (R Z5393 u90 90) u109 109) u117 117),Z1498,Z1498⟩,⟨(R u121 Z2542 121),(R Z6288 u52 52),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3644,Z7208,Z3644,Z3644⟩⟩,⟨⟨Z788,(R (R Z5025 u107 107) u117 117),Z788,Z788⟩,⟨(R u65 Z1703 65),(R Z5523 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R (R Z6684 u40 40) u52 52),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3874,(R (R Z7479 u40 40) u108 108),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4076,Z7532,(R u65 Z22 65)⟩,⟨(R u65 Z845 65),(R (R Z5065 u84 84) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u106 Z1758 106),(R Z5582 u117 117),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u63 Z2843 63),Z6739,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z261,(R Z4266 u90 90),(R Z7780 u52 52),Z261⟩,⟨Z1083,(R (R (R Z5168 u84 84) u109 109) u117 117),Z1083,Z1083⟩,⟨Z1966,(R Z5734 u117 117),Z1966,Z1966⟩,⟨(R u126 Z3197 126),(R Z6864 u40 40),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4540 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1361,Z5301,Z1361,Z1361⟩,⟨(R u47 Z2306 47),(R Z6064 u28 28),(R u47 Z2306 47),(R u47 Z2306 47)⟩,⟨Z3500,(R Z7017 u40 40),Z3500,Z3500⟩⟩,⟨⟨Z659,(R Z4939 u90 90),Z659,Z659⟩,⟨Z1580,(R Z5434 u107 107),Z1580,Z1580⟩,⟨Z2613,Z6400,Z2613,Z2613⟩,⟨Z3738,Z7265,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4125 u84 84) u90 90),(R Z7600 u40 40),(R u1 Z38 1)⟩,⟨Z885,(R Z5088 u84 84),Z885,Z885⟩,⟨(R Z1817 u107 107),(R (R Z5617 u107 107) u109 109),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z2947 57),(R Z6760 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z298,Z4324,(R (R Z7823 u40 40) u108 108),Z298⟩,⟨Z1127,(R (R Z5204 u90 90) u117 117),Z1127,Z1127⟩,⟨(R u71 Z2013 71),(R Z5809 u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3319,Z6889,Z3319,Z3319⟩⟩,⟨⟨(R u106 (R u76 Z479 76) 106),(R Z4623 u109 109),(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨Z1384,(R (R Z5343 u90 90) u107 107),Z1384,Z1384⟩,⟨(R u63 (R u47 Z2413 47) 63),(R Z6152 u40 40),(R u63 (R u47 Z2413 47) 63),(R u63 (R u47 Z2413 47) 63)⟩,⟨Z3550,(R Z7097 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z705,Z4967,Z705,Z705⟩,⟨Z1633,(R Z5456 u109 109),Z1633,Z1633⟩,⟨Z2660,(R Z6476 u40 40),Z2660,Z2660⟩,⟨Z3789,Z7308,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4160 u84 84) u109 109),(R (R Z7647 u28 28) u40 40),(R u65 Z70 65)⟩,⟨Z956,(R Z5110 u84 84),Z956,Z956⟩,⟨Z1860,(R Z5643 u117 117),Z1860,Z1860⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6797,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4391 u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1172 71),Z5235,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2081 u120 120),(R Z5858 u117 117),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3372,Z6918,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z578 76),Z4674,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1461,(R Z5368 u90 90),Z1461,Z1461⟩,⟨(R (R (R Z2503 u108 108) u110 110) u111 111),Z6236,(R (R (R Z2503 u108 108) u110 110) u111 111),(R (R (R Z2503 u108 108) u110 110) u111 111)⟩,⟨Z3611,Z7174,Z3611,Z3611⟩⟩,⟨⟨(R u71 Z748 71),Z4995,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1672 1),(R Z5495 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2738,(R Z6596 u52 52),Z2738,Z2738⟩,⟨Z3841,(R (R Z7393 u52 52) u108 108),Z3841,Z3841⟩⟩⟩,⟨⟨⟨Z164,Z4208,(R (R Z7752 u28 28) u52 52),Z164⟩,⟨Z1046,(R (R Z5139 u84 84) u107 107),Z1046,Z1046⟩,⟨(R Z1919 u109 109),Z5687,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6841 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u24 (R u7 Z342 7) 24),Z4470,(R u24 (R u7 Z342 7) 24),(R u24 (R u7 Z342 7) 24)⟩,⟨(R u57 Z1242 57),Z5262,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2198,Z6000,Z2198,Z2198⟩,⟨Z3427,(R Z6961 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z620,(R (R Z4912 u84 84) u107 107),Z620,Z620⟩,⟨(R u126 Z1536 126),(R (R Z5399 u90 90) u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2567,Z6304,Z2567,Z2567⟩,⟨Z3651,Z7220,Z3651,Z3651⟩⟩,⟨⟨(R u76 Z795 76),(R (R Z5032 u109 109) u117 117),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1718,(R Z5528 u117 117),Z1718,Z1718⟩,⟨(R u126 Z2815 126),(R Z6712 u52 52),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3878,Z7492,Z3878,Z3878⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36349 ok36349)
