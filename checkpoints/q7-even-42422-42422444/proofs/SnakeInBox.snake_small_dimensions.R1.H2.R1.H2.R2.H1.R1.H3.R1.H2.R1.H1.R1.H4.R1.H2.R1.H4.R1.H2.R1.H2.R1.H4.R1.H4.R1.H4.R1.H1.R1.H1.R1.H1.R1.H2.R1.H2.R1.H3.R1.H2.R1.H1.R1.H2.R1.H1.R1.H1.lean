import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s39710 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 105557411561483) (lf 96767090294806) (lf 155653)) (node (lf 55528088969221) (lf 7114014760) (lf 55528088969221) (lf 55528088969221)) (node (lf 1663051) (lf 8486403099391829803072) (lf 1663051) (lf 1663051)) (node (lf 2056437) (lf 1130534359494672422) (lf 2056437) (lf 2056437))) (node (node (lf 79791760605869320014209030) (lf 1026920777309929479) (lf 828753601907441700) (lf 79791760605869320014209030)) (node (lf 8707655931444491223180) (lf 1026915279751823404) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6510223437) (lf 1026932872340865100) (lf 6510223437) (lf 6510223437)) (node (lf 3227907) (lf 1130534361507938372) (lf 3227907) (lf 3227907))) (node (node (lf 1543675923) (lf 1117018061242564708) (lf 999900283755282474) (lf 1543675923)) (node (lf 1116998273120780440) (lf 1035933474257109044) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 745557) (lf 1130534357481406472) (lf 745557) (lf 745557)) (node (lf 3391789) (lf 74772696530952) (lf 3391789) (lf 3391789))) (node (node (lf 50031738707987) (lf 8412616101106624823320) (lf 936853182003937342) (lf 50031738707987)) (node (lf 55531042054213) (lf 8265096208204882935862) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108608643271) (lf 138001058578458) (lf 128108608643271) (lf 128108608643271)) (node (lf 3359079) (lf 891809492638416908) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1138823) (lf 819749699241558060) (lf 1044949472826228758) (lf 1138823)) (node (lf 88858040197222780681601030) (lf 954875276826345512) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 113263322349706) (lf 1035933474257322048) (lf 113263322349706) (lf 113263322349706)) (node (lf 2007269) (lf 138001461411902) (lf 2007269) (lf 2007269))) (node (node (lf 1663115) (lf 123151745236999) (lf 127555698196516) (lf 1663115)) (node (lf 1466419) (lf 9150485875051465343020) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 9150611997831264501844) (lf 1728595) (lf 1728595)) (node (lf 3326217) (lf 134705745363024) (lf 3326217) (lf 3326217))) (node (node (lf 10182981044251920580612) (lf 1035911484024356888) (lf 909831590145245246) (lf 10182981044251920580612)) (node (lf 35738356211759) (lf 116554273030196) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332690018385) (lf 1130517865075179532) (lf 53332690018385) (lf 53332690018385)) (node (lf 3473723) (lf 882802293115224072) (lf 3473723) (lf 3473723))) (node (node (lf 2214846491) (lf 8486511163792654336024) (lf 999913472794493008) (lf 2214846491)) (node (lf 117111747289221) (lf 9150611981338590085174) (lf 117111747289221) (lf 117111747289221)) (node (lf 136904835916005) (lf 16845766688) (lf 136904835916005) (lf 136904835916005)) (node (lf 3391859) (lf 6124994653782087483412) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1409392645) (lf 1116987273641295879) (lf 127553684307994) (lf 1409392645)) (node (lf 58827831877675) (lf 136347495645224) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724033677) (lf 8412670170690432434248) (lf 114912724033677) (lf 114912724033677)) (node (lf 25233924214) (lf 134702926594110) (lf 25233924214) (lf 25233924214))) (node (node (lf 385041) (lf 1008911876090232843) (lf 1071984265669754916) (lf 385041)) (node (lf 34638307581975) (lf 8412724198492798189612) (lf 34638307581975) (lf 34638307581975)) (node (lf 1098995421161226388) (lf 1035951066711900256) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3277077) (lf 7231754255613330292744) (lf 3277077) (lf 3277077))) (node (node (lf 10268893331) (lf 918817891967991832) (lf 130857454403694) (lf 10268893331)) (node (lf 106115691421881) (lf 900819985864540214) (lf 106115691421881) (lf 106115691421881)) (node (lf 7181492323) (lf 1130514567077117972) (lf 7181492323) (lf 7181492323)) (node (lf 3162439) (lf 7453367386077380771848) (lf 3162439) (lf 3162439))) (node (node (lf 999903581552459926) (lf 94565113888808) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 13893181639) (lf 1008916274136809530) (lf 13893181639) (lf 13893181639)) (node (lf 15906676941) (lf 138004682096672) (lf 15906676941) (lf 15906676941)) (node (lf 3441023) (lf 891809493175287828) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1105927) (lf 126453166161972) (lf 104465953177632) (lf 1105927)) (node (lf 164929764360204) (lf 94564040212524) (lf 164929764360204) (lf 164929764360204)) (node (lf 7449731143) (lf 1117002666804592712) (lf 7449731143) (lf 7449731143)) (node (lf 2105533) (lf 1130514569895690302) (lf 2105533) (lf 2105533))) (node (node (lf 1695903) (lf 112159514902604) (lf 999900283486847014) (lf 1695903)) (node (lf 100617327796375) (lf 100062672109620) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426865737) (lf 134701986676744) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326241) (lf 675614713043927048) (lf 3326241) (lf 3326241))) (node (node (lf 48930482233365) (lf 900803493190123544) (lf 111063023157322) (lf 48930482233365)) (node (lf 5570601027) (lf 9150449851752004452406) (lf 5570601027) (lf 5570601027)) (node (lf 125909316706469) (lf 1130507970141470742) (lf 125909316706469) (lf 125909316706469)) (node (lf 3342673) (lf 7305586270103599759372) (lf 3342673) (lf 3342673))) (node (node (lf 12013838499) (lf 900819985864507432) (lf 12013838499) (lf 12013838499)) (node (lf 12101460473106039095364) (lf 123151745499194) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16040902862) (lf 1130496976098770982) (lf 16040902862) (lf 16040902862)) (node (lf 918817895927611416) (lf 1044949472692011028) (lf 918817895927611416) (lf 918817895927611416))))) (node (node (node (node (lf 155659) (lf 123154362794024) (lf 891813891356016662) (lf 155659)) (node (lf 125905692565637) (lf 105559156588584) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979639883) (lf 8265060184905422045248) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056439) (lf 1130507971483648042) (lf 2056439) (lf 2056439))) (node (node (lf 7379382255801213173892) (lf 100062672109575) (lf 855780697230000164) (lf 7379382255801213173892)) (node (lf 3154468903) (lf 7822284272944942678060) (lf 3154468903) (lf 3154468903)) (node (lf 123709085573325) (lf 1117004865827848268) (lf 123709085573325) (lf 123709085573325)) (node (lf 3293443) (lf 138001997561926) (lf 3293443) (lf 3293443))) (node (node (lf 3422773267) (lf 136347495776267) (lf 1044943976610185258) (lf 3422773267)) (node (lf 32439015923739) (lf 954873077803057204) (lf 32439015923739) (lf 32439015923739)) (node (lf 696397) (lf 1103472078054785036) (lf 696397) (lf 696397)) (node (lf 3375413) (lf 1044925282630533128) (lf 3375413) (lf 3375413))) (node (node (lf 85232590957989897410068490) (lf 918817892907712536) (lf 891820484265033796) (lf 85232590957989897410068490)) (node (lf 97926681115941660810297348) (lf 9150539923744552026166) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 135805324288199) (lf 1130514567479771162) (lf 135805324288199) (lf 135805324288199)) (node (lf 3359083) (lf 891813890684928012) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1204363) (lf 864785695515344940) (lf 828753601236353050) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 112157300195368) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388921869) (lf 1026926275271098432) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121147447) (lf 138001998282822) (lf 8121147447) (lf 8121147447))) (node (node (lf 81000834017446539126980612) (lf 9060565050) (lf 855774095059959844) (lf 81000834017446539126980612)) (node (lf 3959873587) (lf 918828889097732140) (lf 3959873587) (lf 3959873587)) (node (lf 14295916691) (lf 1026943867054456922) (lf 14295916691) (lf 14295916691)) (node (lf 3260685) (lf 138003608223832) (lf 3260685) (lf 3260685))) (node (node (lf 10268876933) (lf 6715389545532692463640) (lf 107763951403076) (lf 10268876933)) (node (lf 4228341807) (lf 1117009263874179124) (lf 4228341807) (lf 4228341807)) (node (lf 6510288929) (lf 1130485979774369812) (lf 6510288929) (lf 6510288929)) (node (lf 3350935) (lf 96766150770696) (lf 3350935) (lf 3350935))) (node (node (lf 2080595991) (lf 9150611964845915668504) (lf 2080595991) (lf 2080595991)) (node (lf 7822338331541218279556) (lf 900825483422728250) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1117020816129425608) (lf 134703328296992) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3375481) (lf 891794094777696276) (lf 3375481) (lf 3375481)))) (node (node (node (lf 4630683653) (lf 100064618266676) (lf 127554354970656) (lf 4630683653)) (node (lf 90068884532267570048622602) (lf 1035953265466703912) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1062963875027697804) (lf 1026930672914874440) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 136905775456441) (lf 138001998348358) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 385031) (lf 105560230330379) (lf 882802295128490022) (lf 385031)) (node (lf 11437512780695877238806) (lf 1026915280154820652) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14161600663) (lf 9150621013826612281444) (lf 14161600663) (lf 14161600663)) (node (lf 3277079) (lf 666607513789169672) (lf 3277079) (lf 3277079))) (node (node (lf 10671546515) (lf 1026904284635496472) (lf 936853188446388286) (lf 10671546515)) (node (lf 141300197744817) (lf 1008906378532044854) (lf 141300197744817) (lf 141300197744817)) (node (lf 15504007363) (lf 138004279754772) (lf 15504007363) (lf 15504007363)) (node (lf 3293511) (lf 8781532959386884407304) (lf 3293511) (lf 3293511))) (node (node (lf 10625612834976808763408) (lf 105557411659816) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 8486430125394151096454) (lf 1117002666804314170) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1957999) (lf 138000521789476) (lf 1957999) (lf 1957999)) (node (lf 83571943735320) (lf 855785094202769428) (lf 83571943735320) (lf 83571943735320)))) (node (node (node (lf 581639) (lf 100059450884103) (lf 15570763808) (lf 581639)) (node (lf 95119232770189) (lf 1116987273641361452) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966989007) (lf 8486457149184428113996) (lf 14966989007) (lf 14966989007)) (node (lf 1153058959936815292) (lf 1130525565012131902) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 2214731789) (lf 1008922874092453972) (lf 891803991590617126) (lf 2214731789)) (node (lf 9076653869361651925142) (lf 116553870164020) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287234073) (lf 1130507969201946632) (lf 53332287234073) (lf 53332287234073)) (node (lf 3260711) (lf 828744803935240200) (lf 3260711) (lf 3260711))) (node (node (lf 101715094462613) (lf 1008889885857628184) (lf 999913478834339920) (lf 101715094462613)) (node (lf 14161584323) (lf 8265042165009354391606) (lf 14161584323) (lf 14161584323)) (node (lf 130307497435301) (lf 1130514567211335702) (lf 130307497435301) (lf 130307497435301)) (node (lf 3227993) (lf 891789696731185164) (lf 3227993) (lf 3227993))) (node (node (lf 15235080355) (lf 1008906378532012072) (lf 15235080355) (lf 15235080355)) (node (lf 110514274869385) (lf 136347495645242) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040902862) (lf 138001058676774) (lf 16040902862) (lf 16040902862)) (node (lf 1008889888743620632) (lf 96767089836054) (lf 1008889888743620632) (lf 1008889888743620632))))) (node (node (node (node (lf 548883) (lf 126452897726504) (lf 7305766419586253045782) (lf 548883)) (node (lf 125355399856260) (lf 1116998268757737512) (lf 125355399856260) (lf 125355399856260)) (node (lf 99740291233317385855918090) (lf 954868680159297600) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2056419) (lf 1130517867088445482) (lf 2056419) (lf 2056419))) (node (node (lf 1138699) (lf 1116992772206690358) (lf 936845490522816548) (lf 1138699)) (node (lf 7449468967) (lf 864785693569187884) (lf 7449468967) (lf 7449468967)) (node (lf 123709085556881) (lf 116555346821204) (lf 123709085556881) (lf 123709085556881)) (node (lf 3482023) (lf 1130534361642156102) (lf 3482023) (lf 3482023))) (node (node (lf 14161191059) (lf 819738698689347608) (lf 107764488994884) (lf 14161191059)) (node (lf 1414162721943142426) (lf 1035937872303685684) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12913153249393756454942) (lf 134701986709516) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3522869) (lf 7305658325498614562824) (lf 3522869) (lf 3522869))) (node (node (lf 12684845197) (lf 8265096191712208519192) (lf 127556502880324) (lf 12684845197)) (node (lf 125907840311491) (lf 100062672404534) (lf 125907840311491) (lf 125907840311491)) (node (lf 127008828350631) (lf 138004279803930) (lf 127008828350631) (lf 127008828350631)) (node (lf 3285391) (lf 7305793435686459179020) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597587) (lf 94567328858156) (lf 7674611231267590848538) (lf 1597587)) (node (lf 1035927981061849222) (lf 1026937269984591912) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436448837) (lf 7822338331533634011208) (lf 5436448837) (lf 5436448837)) (node (lf 16712130791) (lf 138002669371472) (lf 16712130791) (lf 16712130791))) (node (node (lf 13758505101) (lf 136348770959418) (lf 1044942876695887908) (lf 13758505101)) (node (lf 29140480991253) (lf 8486457131592242069548) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973385285) (lf 1035953265466703962) (lf 5973385285) (lf 5973385285)) (node (lf 3211535) (lf 134705745477726) (lf 3211535) (lf 3211535))) (node (node (lf 954846693886673028) (lf 7822194189957278826520) (lf 999907980739330118) (lf 954846693886673028)) (node (lf 12886466742) (lf 1026943867054456884) (lf 12886466742) (lf 12886466742)) (node (lf 140752589668560) (lf 1130493676355878932) (lf 140752589668560) (lf 140752589668560)) (node (lf 3473729) (lf 882806691161735176) (lf 3473729) (lf 3473729))) (node (node (lf 6375596055) (lf 819749693805658152) (lf 6375596055) (lf 6375596055)) (node (lf 8412670172896167501956) (lf 1008911876090232890) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 136355080093896) (lf 138002265882656) (lf 136355080093896) (lf 136355080093896)) (node (lf 3473785) (lf 738671708655091732) (lf 3473785) (lf 3473785)))) (node (node (node (lf 11074084997) (lf 105562444922932) (lf 127554489204768) (lf 11074084997)) (node (lf 11544125578) (lf 1117019159478976552) (lf 11544125578) (lf 11544125578)) (node (lf 5436465227) (lf 8412724213885960978504) (lf 5436465227) (lf 5436465227)) (node (lf 1153058410315284664) (lf 16443179096) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1187979) (lf 954873081225707592) (lf 127555161341990) (lf 1187979)) (node (lf 105015777091751) (lf 1116987273641803820) (lf 105015777091751) (lf 105015777091751)) (node (lf 122059885166742) (lf 1130484879457419272) (lf 122059885166742) (lf 122059885166742)) (node (lf 3195163) (lf 828743704423596040) (lf 3195163) (lf 3195163))) (node (node (lf 1253401) (lf 819738698957897752) (lf 936856486981271620) (lf 1253401)) (node (lf 9445602264933595545776) (lf 1116992771199549494) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 195719848542276) (lf 1103472078725873686) (lf 195719848542276) (lf 195719848542276)) (node (lf 3195211) (lf 909801897425715208) (lf 3195211) (lf 3195211))) (node (node (lf 10625756967207516176400) (lf 6040223784) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 40136939708425) (lf 112157300195386) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449960495) (lf 1130511269615927332) (lf 7449960495) (lf 7449960495)) (node (lf 83571943833624) (lf 1044939577087213588) (lf 83571943833624) (lf 83571943833624)))) (node (node (node (lf 1630343) (lf 900819990092513334) (lf 891820483057057824) (lf 1630343)) (node (lf 97318390243469) (lf 819749696221659180) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714443) (lf 1026932871938129996) (lf 16040714443) (lf 16040714443)) (node (lf 210014640652350) (lf 1103490773510832196) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 5436088337) (lf 123154631229530) (lf 1044957170481479718) (lf 5436088337)) (node (lf 106115288719513) (lf 7114014772) (lf 106115288719513) (lf 106115288719513)) (node (lf 12691792317210304249880) (lf 1130512367248523272) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3457321) (lf 7674521149379438624776) (lf 3457321) (lf 3457321))) (node (node (lf 84122707067016) (lf 1116976278525132824) (lf 127558248497246) (lf 84122707067016)) (node (lf 15235342531) (lf 7822338321638029361206) (lf 15235342531) (lf 15235342531)) (node (lf 9003074083391570215076) (lf 134705744887830) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211615) (lf 1044925282898968588) (lf 3211615) (lf 3211615))) (node (node (lf 1351717) (lf 105557411708968) (lf 1351717) (lf 1351717)) (node (lf 128107132035269) (lf 126450951569466) (lf 128107132035269) (lf 128107132035269)) (node (lf 3014736) (lf 1130512369261789222) (lf 3014736) (lf 3014736)) (node (lf 83569997447179) (lf 82469277925398) (lf 83569997447179) (lf 83569997447179))))) (node (node (node (node (lf 1138821) (lf 136347495235595) (lf 7674737329858134196246) (lf 1138821)) (node (lf 30239321546787) (lf 1008916274136809512) (lf 30239321546787) (lf 30239321546787)) (node (lf 927853687049044106) (lf 954868681233039424) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1859763) (lf 1130534359763107882) (lf 1859763) (lf 1859763))) (node (node (lf 614411) (lf 109960223064122) (lf 855785095276511268) (lf 614411)) (node (lf 12886352044) (lf 900814489514475564) (lf 12886352044) (lf 12886352044)) (node (lf 941365585509941392) (lf 1008922871877861460) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3211529) (lf 138004280197194) (lf 3211529) (lf 3211529))) (node (node (lf 14161240211) (lf 954846689523728408) (lf 15570763952) (lf 14161240211)) (node (lf 1564735) (lf 1008918473160097844) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 1130507969470382092) (lf 1843297) (lf 1843297)) (node (lf 3522871) (lf 7453250292487068925960) (lf 3522871) (lf 3522871))) (node (node (lf 12617728140) (lf 1026904284635807768) (lf 127556637098054) (lf 12617728140)) (node (lf 125908377215173) (lf 1008906379203444790) (lf 125908377215173) (lf 125908377215173)) (node (lf 8781695141208057757862) (lf 134701314785312) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3457393) (lf 1044943974596919308) (lf 3457393) (lf 3457393)))) (node (node (node (lf 872488965) (lf 1026915279751708683) (lf 101165405241370) (lf 872488965)) (node (lf 162730472685576) (lf 123151745499176) (lf 162730472685576) (lf 162730472685576)) (node (lf 114912724082829) (lf 918844282260521032) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577781943) (lf 16443572400) (lf 16577781943) (lf 16577781943))) (node (node (lf 13758734477) (lf 954868679756480523) (lf 1044949473765752868) (lf 13758734477)) (node (lf 1387137825643986964) (lf 1026915279752085548) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12544182333624451366932) (lf 1117019159478976602) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3326223) (lf 138004683096174) (lf 3326223) (lf 3326223))) (node (node (lf 10256632912558071889926) (lf 9150359763266782461976) (lf 114361021169744) (lf 10256632912558071889926)) (node (lf 1581121) (lf 1035953265466703924) (lf 1581121) (lf 1581121)) (node (lf 17181712592) (lf 138000521658388) (lf 17181712592) (lf 17181712592)) (node (lf 3195205) (lf 127555697967112) (lf 3195205) (lf 3195205))) (node (node (lf 14966579355) (lf 954857684640038952) (lf 14966579355) (lf 14966579355)) (node (lf 98531217785703672605851654) (lf 1116998268757737530) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1630363545429098570) (lf 16845045792) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3416479) (lf 7453250299084138692628) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221601413) (lf 125351036878859) (lf 107763951239200) (lf 13221601413)) (node (lf 24741897609229) (lf 864785690750517292) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 1026930673317609544) (lf 5302214727) (lf 5302214727)) (node (lf 2056429) (lf 16846225592) (lf 2056429) (lf 2056429))) (node (node (lf 1302667) (lf 1035937874518523976) (lf 891813892429758502) (lf 1302667)) (node (lf 135802102669479) (lf 954863182198259764) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568218308758) (lf 137997836353544) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3178785) (lf 7453151213295266594824) (lf 3178785) (lf 3178785))) (node (node (lf 18143619768329) (lf 819738701105381400) (lf 108863999901766) (lf 18143619768329)) (node (lf 1153027620096901296) (lf 864791190053584950) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 195719848296484) (lf 134701986791446) (lf 195719848296484) (lf 195719848296484)) (node (lf 3178833) (lf 127552476348424) (lf 3178833) (lf 3178833))) (node (node (lf 2886000675) (lf 7113965608) (lf 2886000675) (lf 2886000675)) (node (lf 48933703852101) (lf 1026937269984591930) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449960551) (lf 134701180977188) (lf 7449960551) (lf 7449960551)) (node (lf 83566776221707) (lf 7674737328758622568468) (lf 83566776221707) (lf 83566776221707)))) (node (node (node (lf 40134926082057) (lf 954863185889493046) (lf 127556636950560) (lf 40134926082057)) (node (lf 103915460010125) (lf 9150404810258172526636) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781650092566125297862) (lf 8412724216084984234060) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17248821441) (lf 138001863344196) (lf 17248821441) (lf 17248821441))) (node (node (lf 11879456905) (lf 136347495645195) (lf 127555161374762) (lf 11879456905)) (node (lf 105565532897432) (lf 954868679756480564) (lf 105565532897432) (lf 105565532897432)) (node (lf 6107521051) (lf 137997836812296) (lf 6107521051) (lf 6107521051)) (node (lf 3244331) (lf 96766150311944) (lf 3244331) (lf 3244331))) (node (node (lf 101165338624136) (lf 864774698452910104) (lf 882809986475393086) (lf 101165338624136)) (node (lf 1613893) (lf 8486421108292781178934) (lf 1613893) (lf 1613893)) (node (lf 13208400242012121219142) (lf 1130493676758532122) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3391845) (lf 7453250294686092181516) (lf 3391845) (lf 3391845))) (node (node (lf 24741763391493) (lf 6040272936) (lf 24741763391493) (lf 24741763391493)) (node (lf 1044949476249747652) (lf 7822320312737077985344) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 811059) (lf 137999850078246) (lf 811059) (lf 811059)) (node (lf 9060122664) (lf 828753600967917590) (lf 9060122664) (lf 9060122664)))))) (node (node (node (node (node (lf 286725) (lf 109960223064104) (lf 127555161210902) (lf 286725)) (node (lf 29140078338053) (lf 136347495383080) (lf 29140078338053) (lf 29140078338053)) (node (lf 50033081294923) (lf 900825485704495168) (lf 50033081294923) (lf 50033081294923)) (node (lf 2007267) (lf 134701986955306) (lf 2007267) (lf 2007267))) (node (node (lf 110511187370117) (lf 1026920779659116598) (lf 7674611236765148987428) (lf 110511187370117)) (node (lf 8707709976289488486540) (lf 94565114003500) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6510223433) (lf 9150611993433217990732) (lf 6510223433) (lf 6510223433)) (node (lf 3252619) (lf 1130514570432561222) (lf 3252619) (lf 3252619))) (node (node (lf 1812111379) (lf 126453166194790) (lf 127555698245674) (lf 1812111379)) (node (lf 136352328261784) (lf 105560230330420) (lf 136352328261784) (lf 136352328261784)) (node (lf 745549) (lf 1130485979237498892) (lf 745549) (lf 745549)) (node (lf 3440941) (lf 127552475889672) (lf 3440941) (lf 3440941))) (node (node (lf 10404224882845061103626) (lf 8486403077401597247512) (lf 1044949475510583358) (lf 10404224882845061103626)) (node (lf 55531042086981) (lf 8412670160794827784246) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108608643239) (lf 1130507970409906202) (lf 128108608643239) (lf 128108608643239)) (node (lf 3424615) (lf 909823891147931660) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1204359) (lf 819749693805658123) (lf 765696601867157530) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 112156226453544) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1679437) (lf 105560230543424) (lf 1679437) (lf 1679437)) (node (lf 2007253) (lf 134703329181764) (lf 2007253) (lf 2007253))) (node (node (lf 1155085) (lf 125353654517818) (lf 7231979450987862016036) (lf 1155085)) (node (lf 3691421747) (lf 918828888023990316) (lf 3691421747) (lf 3691421747)) (node (lf 5704933395) (lf 1035944469642133588) (lf 5704933395) (lf 5704933395)) (node (lf 3178765) (lf 138004280246352) (lf 3178765) (lf 3178765))) (node (node (lf 10268876947) (lf 83569997578264) (lf 104465416519742) (lf 10268876947)) (node (lf 4362592311) (lf 1008922871206674484) (lf 4362592311) (lf 4362592311)) (node (lf 53332690018337) (lf 1130525561656688652) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522875) (lf 891809492369981448) (lf 3522875) (lf 3522875))) (node (node (lf 2214846487) (lf 1008889886529028120) (lf 127557308186704) (lf 2214846487)) (node (lf 125907840311429) (lf 1035927976967716918) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108608659657) (lf 16443179040) (lf 128108608659657) (lf 128108608659657)) (node (lf 3424627) (lf 792716007721582612) (lf 3424627) (lf 3424627)))) (node (node (node (lf 2483134469) (lf 1116987274648551468) (lf 96768029392928) (lf 2483134469)) (node (lf 58827831894059) (lf 1026943867054456872) (lf 58827831894059) (lf 58827831894059)) (node (lf 130306155323533) (lf 954873079279550536) (lf 130306155323533) (lf 130306155323533)) (node (lf 206716307161176) (lf 138001461477438) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 647185) (lf 1008911878976176192) (lf 828755801064947750) (lf 647185)) (node (lf 65425170161703) (lf 1008900881645305900) (lf 65425170161703) (lf 65425170161703)) (node (lf 134154714382484) (lf 9150621011627589025888) (lf 134154714382484) (lf 134154714382484)) (node (lf 3162391) (lf 630578720528236552) (lf 3162391) (lf 3162391))) (node (node (lf 100615985504407) (lf 954846689523826712) (lf 882809992917844030) (lf 100615985504407)) (node (lf 106115691421873) (lf 918834384642457654) (lf 106115691421873) (lf 106115691421873)) (node (lf 15504023779) (lf 137998642118676) (lf 15504023779) (lf 15504023779)) (node (lf 3211591) (lf 7674728314962298044424) (lf 3211591) (lf 3211591))) (node (node (lf 35736342700049) (lf 1116987273641295912) (lf 35736342700049) (lf 35736342700049)) (node (lf 15503794375) (lf 1026930672914726970) (lf 15503794375) (lf 15503794375)) (node (lf 15906676909) (lf 1130494776941264932) (lf 15906676909) (lf 15906676909)) (node (lf 3473791) (lf 936845489449074708) (lf 3473791) (lf 3473791)))) (node (node (node (lf 73735) (lf 136348502523956) (lf 108863999754272) (lf 73735)) (node (lf 97318390292645) (lf 1008900880973856812) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449862223) (lf 954875277229064268) (lf 7449862223) (lf 7449862223)) (node (lf 2007277) (lf 1130517868430622782) (lf 2007277) (lf 2007277))) (node (node (lf 927828394321723526) (lf 1008918476045942860) (lf 127555698212902) (lf 927828394321723526)) (node (lf 105015642742935) (lf 1116992771199516724) (lf 105015642742935) (lf 105015642742935)) (node (lf 48933972287513) (lf 138000521560072) (lf 48933972287513) (lf 48933972287513)) (node (lf 3162407) (lf 6051207670890045292552) (lf 3162407) (lf 3162407))) (node (node (lf 48929945329673) (lf 918817891968040984) (lf 127556906319946) (lf 48929945329673)) (node (lf 5033746499) (lf 7527172402059630149686) (lf 5033746499) (lf 5033746499)) (node (lf 130307766132933) (lf 1130511268676403222) (lf 130307766132933) (lf 130307766132933)) (node (lf 3473749) (lf 6272586616372495335436) (lf 3473749) (lf 3473749))) (node (node (lf 15235063971) (lf 918834384642424872) (lf 15235063971) (lf 15235063971)) (node (lf 12101460473106039078920) (lf 125351037190202) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1958118) (lf 134701986922534) (lf 1958118) (lf 1958118)) (node (lf 954846692946640920) (lf 127553281654804) (lf 954846692946640920) (lf 954846692946640920))))) (node (node (node (node (lf 286731) (lf 125351036780551) (lf 936849887629803542) (lf 286731)) (node (lf 94569074278532) (lf 1008911876090232872) (lf 94569074278532) (lf 94569074278532)) (node (lf 58829979607107) (lf 8486421113790339317824) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023651) (lf 1130511270018580522) (lf 2023651) (lf 2023651))) (node (node (lf 900799099506311300) (lf 100064618692662) (lf 882802294994272292) (lf 900799099506311300)) (node (lf 4228243499) (lf 864785692495446060) (lf 4228243499) (lf 4228243499)) (node (lf 123709085573321) (lf 1008922871206723668) (lf 123709085573321) (lf 123709085573321)) (node (lf 3318163) (lf 1130525565549002822) (lf 3318163) (lf 3318163))) (node (node (lf 10134659219) (lf 136348770959466) (lf 909820589123387434) (lf 10134659219)) (node (lf 1414164371814629418) (lf 109957203165236) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1567305452923551820) (lf 1130493675819008012) (lf 1567305452923551820) (lf 1567305452923551820)) (node (lf 3391797) (lf 792724803009429512) (lf 3391797) (lf 3391797))) (node (node (lf 86871821664394) (lf 8486421091800106762264) (lf 1044943978355015748) (lf 86871821664394)) (node (lf 117111478853827) (lf 1008906378532306998) (lf 117111478853827) (lf 117111478853827)) (node (lf 128108608413863) (lf 1130517866014703642) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391851) (lf 101164465717260) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1335435) (lf 864785690750451723) (lf 828755800259641370) (lf 1335435)) (node (lf 127005875298467) (lf 1117004865827602472) (lf 127005875298467) (lf 127005875298467)) (node (lf 5167996997) (lf 9150611986836148224064) (lf 5167996997) (lf 5167996997)) (node (lf 974951) (lf 134703731834954) (lf 974951) (lf 974951))) (node (node (lf 9887797121270329483274) (lf 7114014731) (lf 1044939578160955428) (lf 9887797121270329483274)) (node (lf 12282388643) (lf 954857685043019820) (lf 12282388643) (lf 12282388643)) (node (lf 1728707) (lf 1035951066443415642) (lf 1728707) (lf 1728707)) (node (lf 3293453) (lf 16443572312) (lf 3293453) (lf 3293453))) (node (node (lf 14295441557) (lf 774702702684110872) (lf 127556503601220) (lf 14295441557)) (node (lf 96111964126363120197550110) (lf 123151745499188) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510223393) (lf 1130488178797658132) (lf 6510223393) (lf 6510223393)) (node (lf 3375425) (lf 127555161096200) (lf 3375425) (lf 3375425))) (node (node (lf 4228112411) (lf 9150620972045170425880) (lf 4228112411) (lf 4228112411)) (node (lf 8412634141899923931268) (lf 918839882200645690) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136355080093924) (lf 138001863180320) (lf 136355080093924) (lf 136355080093924)) (node (lf 3408249) (lf 81369766297620) (lf 3408249) (lf 3408249)))) (node (node (node (lf 4630814725) (lf 3892740107) (lf 96768163627040) (lf 4630814725)) (node (lf 90068884532267569981440010) (lf 125351439925288) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1062962225558880396) (lf 1035937872303833160) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 141303956185273) (lf 138002266783818) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 647199) (lf 1116998269764829248) (lf 891809494383247398) (lf 647199)) (node (lf 105015777091763) (lf 9150611975841031946284) (lf 105015777091763) (lf 105015777091763)) (node (lf 16577716423) (lf 1117019159479009382) (lf 16577716423) (lf 16577716423)) (node (lf 3293463) (lf 6051198663690790535176) (lf 3293463) (lf 3293463))) (node (node (lf 12282159251) (lf 1035911484024455192) (lf 104465953390654) (lf 12282159251)) (node (lf 106115557171377) (lf 1026920777309962294) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504007331) (lf 1130534358286712852) (lf 15504007331) (lf 15504007331)) (node (lf 3342663) (lf 7674737322161552801800) (lf 3342663) (lf 3342663))) (node (node (lf 10625756950164884619280) (lf 109955995041832) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1646665) (lf 112156226453562) (lf 1646665) (lf 1646665)) (node (lf 7449960551) (lf 134702523777060) (lf 7449960551) (lf 7449960551)) (node (lf 83572212170776) (lf 891813891221798932) (lf 83572212170776) (lf 83572212170776)))) (node (node (node (lf 1122439) (lf 100059450884107) (lf 891817184522125344) (lf 1122439)) (node (lf 130303739125925) (lf 819749694074175532) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040730831) (lf 954875278302806092) (lf 16040730831) (lf 16040730831)) (node (lf 7986733119) (lf 134705745215550) (lf 7986733119) (lf 7986733119))) (node (node (lf 5435957261) (lf 1035944471588290644) (lf 1044946175365038118) (lf 5435957261)) (node (lf 9076626847213796245654) (lf 6040272948) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526963769369) (lf 1103489669972656136) (lf 66526963769369) (lf 66526963769369)) (node (lf 3309863) (lf 7010438362724686807048) (lf 3309863) (lf 3309863))) (node (node (lf 101715094462601) (lf 1026904284635545624) (lf 127557308973136) (lf 101715094462601)) (node (lf 15235326147) (lf 8412616117599299239990) (lf 15235326147) (lf 15235326147)) (node (lf 9003074085041039229124) (lf 1130517865746268182) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3277145) (lf 127552744325132) (lf 3277145) (lf 3277145))) (node (node (lf 12013887651) (lf 1026920777309929512) (lf 12013887651) (lf 12013887651)) (node (lf 128107132035271) (lf 1026943867054456890) (lf 128107132035271) (lf 128107132035271)) (node (lf 24696963152) (lf 1103486373450989606) (lf 24696963152) (lf 24696963152)) (node (lf 1026904286984699928) (lf 101165136347158) (lf 1026904286984699928) (lf 1026904286984699928))))) (node (node (node (node (lf 548899) (lf 9060565032) (lf 855766398478565398) (lf 548899)) (node (lf 1026915284114751620) (lf 918844280247222312) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291233317385788735498) (lf 8265096213702441074752) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056403) (lf 138000118513706) (lf 2056403) (lf 2056403))) (node (node (lf 106507) (lf 1116992772475125814) (lf 96768029818916) (lf 106507)) (node (lf 7449600047) (lf 9150449846254446313516) (lf 7449600047) (lf 7449600047)) (node (lf 123709085524113) (lf 1117009263874228308) (lf 123709085524113) (lf 123709085524113)) (node (lf 3547567) (lf 1130517869235929162) (lf 3547567) (lf 3547567))) (node (node (lf 10403111059) (lf 83566776352792) (lf 108864000622662) (lf 10403111059)) (node (lf 12953559213) (lf 1117002666804314164) (lf 12953559213) (lf 12953559213)) (node (lf 15101321423) (lf 138000521592844) (lf 15101321423) (lf 15101321423)) (node (lf 3359031) (lf 747672310840082440) (lf 3359031) (lf 3359031))) (node (node (lf 12684796045) (lf 8412670144302153367576) (lf 1044946177512521798) (lf 12684796045)) (node (lf 125908377182403) (lf 1116992771199811638) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407143297191) (lf 1130534358689366042) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375473) (lf 7453367388276404027404) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1597603) (lf 1008900883591462956) (lf 8191120065332397817882) (lf 1597603)) (node (lf 126456052375686) (lf 1035944469373550632) (lf 126456052375686) (lf 126456052375686)) (node (lf 44535388872717) (lf 918844281186779208) (lf 44535388872717) (lf 44535388872717)) (node (lf 2040055) (lf 16443113560) (lf 2040055) (lf 2040055))) (node (node (lf 11610988677) (lf 900825487650652224) (lf 7674737337554715590692) (lf 11610988677)) (node (lf 169328347856932) (lf 954857686116761644) (lf 169328347856932) (lf 169328347856932)) (node (lf 5973385237) (lf 125351439925338) (lf 5973385237) (lf 5973385237)) (node (lf 3244303) (lf 138004280361054) (lf 3244303) (lf 3244303))) (node (node (lf 1237015) (lf 774702704831594520) (lf 127556637818950) (lf 1237015)) (node (lf 12886466718) (lf 1035951066443415604) (lf 12886466718) (lf 12886466718)) (node (lf 15101313232) (lf 1130494775867523092) (lf 15101313232) (lf 15101313232)) (node (lf 3522881) (lf 891813890416492552) (lf 3522881) (lf 3522881))) (node (node (lf 6375858207) (lf 94561892663336) (lf 6375858207) (lf 6375858207)) (node (lf 1630279) (lf 1026926274868150330) (lf 1630279) (lf 1630279)) (node (lf 136355080077512) (lf 134704133701664) (lf 136355080077512) (lf 136355080077512)) (node (lf 3539321) (lf 792724803814735892) (lf 3539321) (lf 3539321)))) (node (node (node (lf 13221568645) (lf 109960223064116) (lf 909820588183601184) (lf 13221568645)) (node (lf 94569476931722) (lf 136347495776296) (lf 94569476931722) (lf 94569476931722)) (node (lf 5436465223) (lf 8486511190180933402696) (lf 5436465223) (lf 5436465223)) (node (lf 1121531563521933496) (lf 16845832280) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1187975) (lf 109960223211592) (lf 1071953479478394918) (lf 1187975)) (node (lf 105015777091735) (lf 864791188308672564) (lf 105015777091735) (lf 105015777091735)) (node (lf 135254830104726) (lf 1130485978969063432) (lf 135254830104726) (lf 135254830104726)) (node (lf 3244315) (lf 7010429355525432049672) (lf 3244315) (lf 3244315))) (node (node (lf 18143619768341) (lf 7379517368183718068248) (lf 107764488273988) (lf 18143619768341)) (node (lf 1153027620231151800) (lf 7379562420672666271798) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 195719848542244) (lf 1130493676490096662) (lf 195719848542244) (lf 195719848542244)) (node (lf 3244363) (lf 1044946173351772168) (lf 3244363) (lf 3244363))) (node (node (lf 1335331) (lf 123151745187880) (lf 1335331) (lf 1335331)) (node (lf 48933703852103) (lf 1117004865827602490) (lf 48933703852103) (lf 48933703852103)) (node (lf 909415) (lf 1130512369127571492) (lf 909415) (lf 909415)) (node (lf 83572212269080) (lf 7305793440084505690132) (lf 83572212269080) (lf 83572212269080)))) (node (node (node (lf 1122313) (lf 900819990360948790) (lf 127556502716448) (lf 1122313)) (node (lf 130304007577765) (lf 8264961094718503436332) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966972615) (lf 1035940071327088716) (lf 14966972615) (lf 14966972615)) (node (lf 210014640521278) (lf 1130512371275055172) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 9731940489) (lf 126450683035659) (lf 1071984265803972646) (lf 9731940489)) (node (lf 136902151184567) (lf 136347495383092) (lf 136902151184567) (lf 136902151184567)) (node (lf 6376087627) (lf 1130514566271811592) (lf 6376087627) (lf 6376087627)) (node (lf 3522857) (lf 675614716802023432) (lf 3522857) (lf 3522857))) (node (node (lf 101165338640532) (lf 7379562404179991855128) (lf 130857454469230) (lf 101165338640532)) (node (lf 14161633475) (lf 918834385582129206) (lf 14161633475) (lf 14161633475)) (node (lf 9003074085041038983332) (lf 138004279771158) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3277151) (lf 828753600296828940) (lf 3277151) (lf 3277151))) (node (node (lf 29139809902627) (lf 109955995090984) (lf 29139809902627) (lf 29139809902627)) (node (lf 114912455598217) (lf 1117019159478976570) (lf 114912455598217) (lf 114912455598217)) (node (lf 974947) (lf 1130514568285077542) (lf 974947) (lf 974947)) (node (lf 83572212711448) (lf 792723704437309462) (lf 83572212711448) (lf 83572212711448))))) (node (node (node (node (lf 1204357) (lf 136348770959400) (lf 891795195497594902) (lf 1204357)) (node (lf 30239724216359) (lf 1026930672914726952) (lf 30239724216359) (lf 30239724216359)) (node (lf 927853687049044106) (lf 9150539929242110165056) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1728691) (lf 16443179184) (lf 1728691) (lf 1728691))) (node (node (lf 1155211) (lf 112159514787898) (lf 882806693040783396) (lf 1155211)) (node (lf 11879678096) (lf 8265042159511796252716) (lf 11879678096) (lf 11879678096)) (node (lf 1008921229322190992) (lf 9150593983432754987092) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3227913) (lf 1130534361910591562) (lf 3227913) (lf 3227913))) (node (node (lf 7748434236364146507923) (lf 83568923836440) (lf 130854233178222) (lf 7748434236364146507923)) (node (lf 35738356244535) (lf 1026932871938015284) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510338137) (lf 1130511268005314572) (lf 6510338137) (lf 6510338137)) (node (lf 3359035) (lf 765686709349597192) (lf 3359035) (lf 3359035))) (node (node (lf 103364428988556) (lf 83569997987864) (lf 1071984267951456326) (lf 103364428988556)) (node (lf 117111478853765) (lf 9150593966940080570422) (lf 117111478853765) (lf 117111478853765)) (node (lf 9076843046387410583718) (lf 137999849668640) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3482023) (lf 1071984264059142156) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409359877) (lf 1026915282369413164) (lf 127555698114586) (lf 1409359877)) (node (lf 162730472669192) (lf 125351037190184) (lf 162730472669192) (lf 162730472669192)) (node (lf 130305886871749) (lf 9150503904843137646664) (lf 130305886871749) (lf 130305886871749)) (node (lf 2023607) (lf 16846225584) (lf 2023607) (lf 2023607))) (node (node (lf 7527046280383705464964) (lf 954868683447631936) (lf 127554355396644) (lf 7527046280383705464964)) (node (lf 169328347742228) (lf 1035922479141044268) (lf 169328347742228) (lf 169328347742228)) (node (lf 117112149942421) (lf 136347495776346) (lf 117112149942421) (lf 117112149942421)) (node (lf 3178773) (lf 5460866824533992112136) (lf 3178773) (lf 3178773))) (node (node (lf 10256632915856673923078) (lf 819738698689445912) (lf 127557308907600) (lf 10256632915856673923078)) (node (lf 21475369022) (lf 1117018059967332404) (lf 21475369022) (lf 21475369022)) (node (lf 6913040483) (lf 134702523645972) (lf 6913040483) (lf 6913040483)) (node (lf 3227973) (lf 855758701897170952) (lf 3227973) (lf 3227973))) (node (node (lf 12819095703) (lf 94564040146984) (lf 12819095703) (lf 12819095703)) (node (lf 12027736546106405347334) (lf 918844280247222330) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1630363545429098538) (lf 134705073340448) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3359103) (lf 8191120062033862934548) (lf 3359103) (lf 3359103)))) (node (node (node (lf 11074183301) (lf 125353654517812) (lf 108863462883360) (lf 11074183301)) (node (lf 1351104630041640972) (lf 900814488306352172) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6375989323) (lf 9150611991234194735176) (lf 6375989323) (lf 6375989323)) (node (lf 2056381) (lf 138004682702958) (lf 2056381) (lf 2056381))) (node (node (lf 1695883) (lf 109960223342664) (lf 909828290939273254) (lf 1695883)) (node (lf 135802102669463) (lf 100061598367796) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287332425) (lf 1130493675550572552) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211553) (lf 7674512142180183867400) (lf 3211553) (lf 3211553))) (node (node (lf 48930482233367) (lf 8412535036313332006936) (lf 127556637884486) (lf 48930482233367)) (node (lf 1597507) (lf 8412580088802280210486) (lf 1597507) (lf 1597507)) (node (lf 128108474425541) (lf 138000521674774) (lf 128108474425541) (lf 128108474425541)) (node (lf 3211601) (lf 1071931485487562760) (lf 3211601) (lf 3211601))) (node (node (lf 3422904355) (lf 136347495333928) (lf 3422904355) (lf 3422904355)) (node (lf 44535120437257) (lf 1035944469373550650) (lf 44535120437257) (lf 44535120437257)) (node (lf 61030076833871) (lf 1130525563267301412) (lf 61030076833871) (lf 61030076833871)) (node (lf 864774695634010123) (lf 891794095985967124) (lf 864774695634010123) (lf 864774695634010123)))) (node (node (node (lf 79790579942186610048679940) (lf 100064618561590) (lf 127557308121120) (lf 79790579942186610048679940)) (node (lf 130303739076749) (lf 900814488306401324) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 8486511192379956658252) (lf 1712209) (lf 1712209)) (node (lf 3162371) (lf 1130525565414785092) (lf 3162371) (lf 3162371))) (node (node (lf 14026940553) (lf 136348770959450) (lf 855785095679164458) (lf 14026940553)) (node (lf 136352328261814) (lf 105559156588596) (lf 136352328261814) (lf 136352328261814)) (node (lf 52232909905995) (lf 1130525561388253192) (lf 52232909905995) (lf 52232909905995)) (node (lf 3260715) (lf 101164196823048) (lf 3260715) (lf 3260715))) (node (node (lf 1269787) (lf 7527172385566955733016) (lf 7674737351848366751806) (lf 1269787)) (node (lf 42336097181763) (lf 918834386655871030) (lf 42336097181763) (lf 42336097181763)) (node (lf 13208400242012121219110) (lf 1130494776270176282) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3424613) (lf 8191120057635816423436) (lf 3424613) (lf 3424613))) (node (node (lf 55528357437477) (lf 123151745237032) (lf 55528357437477) (lf 55528357437477)) (node (lf 936859236700815496) (lf 900825484630753344) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 679987) (lf 1130525563401519142) (lf 679987) (lf 679987)) (node (lf 9328558120) (lf 7305676347593705472022) (lf 9328558120) (lf 9328558120)))))) (node (node (node (node (node (lf 548869) (lf 109960491499560) (lf 1071953478404653078) (lf 548869)) (node (lf 55528894341157) (lf 900825483422728232) (lf 55528894341157) (lf 55528894341157)) (node (lf 50032947060803) (lf 7822338327135587500096) (lf 50032947060803) (lf 50032947060803)) (node (lf 2007251) (lf 138000521838634) (lf 2007251) (lf 2007251))) (node (node (lf 110511187435657) (lf 1026920779927552054) (lf 765702102512386084) (lf 110511187435657)) (node (lf 8707709974640019669132) (lf 1116987273641410604) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 101553310987325458780586000) (lf 1035940071595622476) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3260675) (lf 1130517868967493702) (lf 3260675) (lf 3260675))) (node (node (lf 5570207763) (lf 1117019160485757030) (lf 8191210146121038413866) (lf 5570207763)) (node (lf 34638576115755) (lf 1116998268757737524) (lf 34638576115755) (lf 34638576115755)) (node (lf 794709) (lf 1130488178260787212) (lf 794709) (lf 794709)) (node (lf 3457325) (lf 792723703497785352) (lf 3457325) (lf 3457325))) (node (node (lf 10404368998033136959498) (lf 900803495471939608) (lf 127556100227134) (lf 10404368998033136959498)) (node (lf 97926090784102505085681668) (lf 8486457137089800208438) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407277777095) (lf 1130511268944838682) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457383) (lf 127555161128972) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1335431) (lf 94567060160556) (lf 909811792090497050) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 1008918473160097832) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535388921925) (lf 8412724209487914467392) (lf 44535388921925) (lf 44535388921925)) (node (lf 991351) (lf 138001864065092) (lf 991351) (lf 991351))) (node (node (lf 9887652990688889487364) (lf 126450682773515) (lf 7305766427282834440228) (lf 9887652990688889487364)) (node (lf 3959857203) (lf 8265060173910305767468) (lf 3959857203) (lf 3959857203)) (node (lf 1745107) (lf 9150621005030519259220) (lf 1745107) (lf 1745107)) (node (lf 3195149) (lf 1130534362313244752) (lf 3195149) (lf 3195149))) (node (node (lf 117108257235091) (lf 1116976278524985368) (lf 127556100948030) (lf 117108257235091)) (node (lf 4362592303) (lf 1026937269984591924) (lf 4362592303) (lf 4362592303)) (node (lf 53332689952801) (lf 134705744805900) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244351) (lf 909823890879496200) (lf 3244351) (lf 3244351))) (node (node (lf 4228128799) (lf 9150593950447406153752) (lf 1071984268622544976) (lf 4228128799)) (node (lf 125908377182341) (lf 9150620988537844842550) (lf 125908377182341) (lf 125908377182341)) (node (lf 136904835915977) (lf 16845832224) (lf 136904835915977) (lf 136904835915977)) (node (lf 3473779) (lf 7010438369321756573716) (lf 3473779) (lf 3473779)))) (node (node (node (lf 4630618117) (lf 1116987273641295883) (lf 891802890870751264) (lf 4630618117)) (node (lf 90067113590792198824411146) (lf 123152416636968) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130305886822541) (lf 9150539933640156676168) (lf 130305886822541) (lf 130305886822541)) (node (lf 25233924184) (lf 134703329247300) (lf 25233924184) (lf 25233924184))) (node (node (lf 253963) (lf 1026926277485690944) (lf 101166882275366) (lf 253963)) (node (lf 11437512784544503578662) (lf 9150593961442522431532) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14967005383) (lf 1117015860944126048) (lf 14967005383) (lf 14967005383)) (node (lf 3211543) (lf 5534689829625983565832) (lf 3211543) (lf 3211543))) (node (node (lf 10671562903) (lf 83568923934744) (lf 891817192172601406) (lf 10671562903)) (node (lf 106115691389105) (lf 954863182198292534) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369789635) (lf 1130525562193559572) (lf 15369789635) (lf 15369789635)) (node (lf 3227975) (lf 882780299661443080) (lf 3227975) (lf 3227975))) (node (node (lf 53330676293657) (lf 100059182432296) (lf 53330676293657) (lf 53330676293657)) (node (lf 15503777987) (lf 1035937872303685690) (lf 15503777987) (lf 15503777987)) (node (lf 15906480301) (lf 1130496975964553252) (lf 15906480301) (lf 15906480301)) (node (lf 3539327) (lf 96766956077076) (lf 3539327) (lf 3539327)))) (node (node (node (lf 188423) (lf 136347495333899) (lf 114361557975072) (lf 188423)) (node (lf 97318390292621) (lf 1026915279751774252) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448523) (lf 8265096220299510841420) (lf 14027448523) (lf 14027448523)) (node (lf 2007229) (lf 134702925807678) (lf 2007229) (lf 2007229))) (node (node (lf 1187857) (lf 112159515033676) (lf 1071957877524906022) (lf 1187857)) (node (lf 7010591510958326464662) (lf 105557411708980) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426865689) (lf 134702523547656) (lf 66526426865689) (lf 66526426865689)) (node (lf 3211559) (lf 6124994647185017716744) (lf 3211559) (lf 3211559))) (node (node (lf 48930482233353) (lf 954846689523875864) (lf 1071967774337515594) (lf 48930482233353)) (node (lf 13356277955) (lf 7822320307239519846454) (lf 13356277955) (lf 13356277955)) (node (lf 130307766132901) (lf 1103490770423824406) (lf 130307766132901) (lf 130307766132901)) (node (lf 3539285) (lf 765688905285763084) (lf 3539285) (lf 3539285))) (node (node (lf 11476983971) (lf 954863182198259752) (lf 11476983971) (lf 11476983971)) (node (lf 114912455614661) (lf 126450683035706) (lf 114912455614661) (lf 114912455614661)) (node (lf 1958094) (lf 138000521805862) (lf 1958094) (lf 1958094)) (node (lf 83571944144920) (lf 1071984264596013076) (lf 83571944144920) (lf 83571944144920))))) (node (node (node (node (lf 548875) (lf 125353386082344) (lf 101165136805910) (lf 548875)) (node (lf 125355869642914) (lf 1026926274868150312) (lf 125355869642914) (lf 125355869642914)) (node (lf 99739700883462732043010058) (lf 918839884214009920) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023635) (lf 1130512369530224682) (lf 2023635) (lf 2023635))) (node (node (lf 900803497552822404) (lf 100062672109579) (lf 891809494249029668) (lf 900803497552822404)) (node (lf 7449468971) (lf 8265006130714777223212) (lf 7449468971) (lf 7449468971)) (node (lf 123709085556937) (lf 1026937269984641108) (lf 123709085556937) (lf 123709085556937)) (node (lf 3350935) (lf 134705745281094) (lf 3350935) (lf 3350935))) (node (node (lf 10403094675) (lf 774702701744554008) (lf 936842186887659562) (lf 10403094675)) (node (lf 1414164371814629402) (lf 1008916274136809524) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1826911) (lf 1130494775330652172) (lf 1826911) (lf 1826911)) (node (lf 3424565) (lf 828753600028393480) (lf 3424565) (lf 3424565))) (node (node (lf 10403094669) (lf 9150503878454858579992) (lf 936856480538820676) (lf 10403094669)) (node (lf 125907571876035) (lf 1026920777310224438) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407143526599) (lf 137999044771866) (lf 131407143526599) (lf 131407143526599)) (node (lf 3441003) (lf 127555697999884) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1597579) (lf 900814492534374444) (lf 7010528444612839030810) (lf 1597579)) (node (lf 100066766635142) (lf 116554273030184) (lf 100066766635142) (lf 100066766635142)) (node (lf 42336231399437) (lf 9150620994035402981440) (lf 42336231399437) (lf 42336231399437)) (node (lf 974903) (lf 138002266718282) (lf 974903) (lf 974903))) (node (node (lf 9731940485) (lf 9329000506) (lf 7305793448880598712356) (lf 9731940485)) (node (lf 12282388627) (lf 8265096202707324796972) (lf 12282388627) (lf 12282388627)) (node (lf 1728659) (lf 123152416637018) (lf 1728659) (lf 1728659)) (node (lf 3326221) (lf 16846225496) (lf 3326221) (lf 3326221))) (node (node (lf 117108257235077) (lf 7379472332187444281368) (lf 936857585956028486) (lf 117108257235077)) (node (lf 106115691372703) (lf 7114276916) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332287299617) (lf 137998641659924) (lf 53332287299617) (lf 53332287299617)) (node (lf 3408193) (lf 1071953477465128968) (lf 3408193) (lf 3408193))) (node (node (lf 6375596059) (lf 1116976278525526040) (lf 6375596059) (lf 6375596059)) (node (lf 8412670170696942895236) (lf 954868679756480570) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108541542600) (lf 134703462531104) (lf 128108541542600) (lf 128108541542600)) (node (lf 3424633) (lf 127553281196052) (lf 3424633) (lf 3424633)))) (node (node (node (lf 9463472261) (lf 9328607284) (lf 101166210138144) (lf 9463472261)) (node (lf 94569476931722) (lf 1117018059967332392) (lf 94569476931722) (lf 94569476931722)) (node (lf 1062963875027648652) (lf 109958277054536) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1153058410315284712) (lf 134704134553680) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 647215) (lf 1116998270033264704) (lf 936845490657034278) (lf 647215)) (node (lf 101717107957927) (lf 1035922479409578028) (lf 101717107957927) (lf 101717107957927)) (node (lf 14966907031) (lf 1130480481410842632) (lf 14966907031) (lf 14966907031)) (node (lf 3326231) (lf 6124985639985762959368) (lf 3326231) (lf 3326231))) (node (node (lf 12282224791) (lf 83569997676568) (lf 127556101013566) (lf 12282224791)) (node (lf 141300197695665) (lf 1035927976698921014) (lf 141300197695665) (lf 141300197695665)) (node (lf 1035953273856082082) (lf 1130488178931875862) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3457353) (lf 891787498916200456) (lf 3457353) (lf 3457353))) (node (node (lf 10625756967207516225560) (lf 112155286732840) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 44535120453701) (lf 1008918473160097850) (lf 44535120453701) (lf 44535120453701)) (node (lf 909419) (lf 138001058660388) (lf 909419) (lf 909419)) (node (lf 774702707851493400) (lf 127555698065428) (lf 774702707851493400) (lf 774702707851493400)))) (node (node (node (lf 1237127) (lf 100064886734902) (lf 909831583300042784) (lf 1237127)) (node (lf 130303739125901) (lf 7379517379178834346028) (lf 130303739125901) (lf 130303739125901)) (node (lf 13893198023) (lf 9150539935839179931724) (lf 13893198023) (lf 13893198023)) (node (lf 7449862207) (lf 138004280098878) (lf 7449862207) (lf 7449862207))) (node (node (lf 2214731785) (lf 1035944469373550603) (lf 1044949473899970598) (lf 2214731785)) (node (lf 9076653869361651826838) (lf 123151745237044) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426767385) (lf 1130511267736879112) (lf 66526426767385) (lf 66526426767385)) (node (lf 3408169) (lf 7231799291609604079624) (lf 3408169) (lf 3408169))) (node (node (lf 101715094446217) (lf 1035911484024504344) (lf 15570763864) (lf 101715094446217)) (node (lf 13624729795) (lf 900819988146356278) (lf 13624729795) (lf 13624729795)) (node (lf 9003074085041039229092) (lf 137998776336406) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3342681) (lf 7010501415318493364236) (lf 3342681) (lf 3342681))) (node (node (lf 15235113123) (lf 100062672109608) (lf 15235113123) (lf 15235113123)) (node (lf 114912455614601) (lf 123152416636986) (lf 114912455614601) (lf 114912455614601)) (node (lf 3014766) (lf 1130507971215212582) (lf 3014766) (lf 3014766)) (node (lf 1035911486239457304) (lf 855766396733489174) (lf 1035911486239457304) (lf 1035911486239457304))))) (node (node (node (node (lf 77978150488493595035746308) (lf 136347495235591) (lf 882787996242837526) (lf 77978150488493595035746308)) (node (lf 125355869642884) (lf 954873077803057192) (lf 125355869642884) (lf 125355869642884)) (node (lf 113813212455107) (lf 8412670166292385923136) (lf 113813212455107) (lf 113813212455107)) (node (lf 2056371) (lf 1130525563669954602) (lf 2056371) (lf 2056371))) (node (node (lf 221195) (lf 105557411708939) (lf 127555161325604) (lf 221195)) (node (lf 106114751766673) (lf 7527172396562072010796) (lf 106114751766673) (lf 106114751766673)) (node (lf 1008921229322191048) (lf 8412724220483030745172) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3383707) (lf 138002265997386) (lf 3383707) (lf 3383707))) (node (node (lf 14161207443) (lf 900803493189976088) (lf 114361558761552) (lf 14161207443)) (node (lf 1581245) (lf 954875276826345524) (lf 1581245) (lf 1581245)) (node (lf 15101321375) (lf 134702523580428) (lf 15101321375) (lf 15101321375)) (node (lf 3408183) (lf 1044926382142177288) (lf 3408183) (lf 3408183))) (node (node (lf 10335977612) (lf 8486457120597125791768) (lf 936857580050448454) (lf 10335977612)) (node (lf 117111747322053) (lf 8412724203990356328502) (lf 117111747322053) (lf 117111747322053)) (node (lf 9076870068535266394310) (lf 134701180551200) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3408241) (lf 1044942875085275148) (lf 3408241) (lf 3408241)))) (node (node (node (lf 7158066364012550996100) (lf 1008900880973791243) (lf 909828290133966874) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 116555346772008) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436448781) (lf 8265060189303468556360) (lf 5436448781) (lf 5436448781)) (node (lf 16712130743) (lf 16845766744) (lf 16712130743) (lf 16712130743))) (node (node (lf 13758472325) (lf 900825487919087680) (lf 891802892078989348) (lf 13758472325)) (node (lf 169328347856916) (lf 9150539918246993887276) (lf 169328347856916) (lf 169328347856916)) (node (lf 48933972254741) (lf 1117018059967332442) (lf 48933972254741) (lf 48933972254741)) (node (lf 3260687) (lf 1130534363252768862) (lf 3260687) (lf 3260687))) (node (node (lf 84022336846697872777953286) (lf 8412490000317058220056) (lf 1071965574777389126) (lf 84022336846697872777953286)) (node (lf 105565935550622) (lf 123152416636980) (lf 105565935550622) (lf 105565935550622)) (node (lf 17181712606) (lf 1130496974890811412) (lf 17181712606) (lf 17181712606)) (node (lf 3547567) (lf 936849886690279432) (lf 3547567) (lf 3547567))) (node (node (lf 10671579287) (lf 864785690750451752) (lf 10671579287) (lf 10671579287)) (node (lf 56630151028807) (lf 1035933474257109050) (lf 56630151028807) (lf 56630151028807)) (node (lf 61030076604459) (lf 138002668584992) (lf 61030076604459) (lf 61030076604459)) (node (lf 3187075) (lf 828753600833699860) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000375941) (lf 123154631229492) (lf 999892582073188384) (lf 10000375941)) (node (lf 11476942986) (lf 819749693805723692) (lf 11476942986) (lf 11476942986)) (node (lf 6376005711) (lf 1008916274808094792) (lf 6376005711) (lf 6376005711)) (node (lf 1153058410180968632) (lf 138003608961118) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1302673) (lf 1008916277022687304) (lf 855785095410728998) (lf 1302673)) (node (lf 135802505339063) (lf 900819985864507444) (lf 135802505339063) (lf 135802505339063)) (node (lf 135254024700054) (lf 1130488177992351752) (lf 135254024700054) (lf 135254024700054)) (node (lf 3277083) (lf 7231790284410349322248) (lf 3277083) (lf 3277083))) (node (node (lf 13745439023113) (lf 7527091320773662916632) (lf 127556503666756) (lf 13745439023113)) (node (lf 1153027620231151792) (lf 7527136373262611120182) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1603336999258325028) (lf 1130494776001740822) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3260747) (lf 936823495189987336) (lf 3260747) (lf 3260747))) (node (node (lf 2617548835) (lf 125351036878888) (lf 2617548835) (lf 2617548835)) (node (lf 44535120453641) (lf 116554273030202) (lf 44535120453641) (lf 44535120453641)) (node (lf 909391) (lf 1130514568150859812) (lf 909391) (lf 909391)) (node (lf 819738704125280280) (lf 882786896731209748) (lf 819738704125280280) (lf 819738704125280280)))) (node (node (node (lf 40134925950981) (lf 918834388870463542) (lf 936857579513495584) (lf 40134925950981)) (node (lf 103915728511117) (lf 8412535047308448284716) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040714439) (lf 112157300310092) (lf 16040714439) (lf 16040714439)) (node (lf 17249018081) (lf 1130517868833275972) (lf 17249018081) (lf 17249018081))) (node (node (lf 11879456909) (lf 126453166162010) (lf 101166882308138) (lf 11879456909)) (node (lf 136901614297241) (lf 900825483422728244) (lf 136901614297241) (lf 136901614297241)) (node (lf 6376087579) (lf 1130517864806744072) (lf 6376087579) (lf 6376087579)) (node (lf 3162411) (lf 792718205939564552) (lf 3162411) (lf 3162411))) (node (node (lf 828746454143238280) (lf 7822284261949826400280) (lf 7305793463174249873470) (lf 828746454143238280)) (node (lf 15235375299) (lf 8265060179407863906358) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 1130534358420930582) (lf 1892455) (lf 1892455)) (node (lf 3318163) (lf 7305658327697637818380) (lf 3318163) (lf 3318163))) (node (node (lf 55528894275619) (lf 112155286781992) (lf 55528894275619) (lf 55528894275619)) (node (lf 128106595131529) (lf 136347495776314) (lf 128106595131529) (lf 128106595131529)) (node (lf 974899) (lf 1130517866820010022) (lf 974899) (lf 974899)) (node (lf 1116976279532273688) (lf 738672808166719510) (lf 1116976279532273688) (lf 1116976279532273688))))) (node (node (node (node (lf 1335429) (lf 94561490010123) (lf 8191246163922941165590) (lf 1335429)) (node (lf 56628540153895) (lf 109958276907048) (lf 56628540153895) (lf 56628540153895)) (node (lf 113263389532298) (lf 1008911876090445888) (lf 113263389532298) (lf 113263389532298)) (node (lf 9224480056518695862450) (lf 16845832368) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1269899) (lf 9060433978) (lf 891813892295540772) (lf 1269899)) (node (lf 105564995944592) (lf 8486403088396713525292) (lf 105564995944592) (lf 105564995944592)) (node (lf 1008921229322158224) (lf 8486529211176512684116) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3260681) (lf 1103503968455868496) (lf 3260681) (lf 3260681))) (node (node (lf 1220629) (lf 1008889885857480728) (lf 882809992380973118) (lf 1220629)) (node (lf 35738356244527) (lf 1035940071326974004) (lf 35738356244527) (lf 35738356244527)) (node (lf 6510338129) (lf 1130512367516958732) (lf 6510338129) (lf 6510338129)) (node (lf 3391803) (lf 101166882029576) (lf 3391803) (lf 3391803))) (node (node (lf 12617678988) (lf 1116976278525394968) (lf 1044949476315889738) (lf 12617678988)) (node (lf 125907571875973) (lf 8486529194683838267446) (lf 125907571875973) (lf 125907571875973)) (node (lf 9076870068535266164902) (lf 138000118136864) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3539313) (lf 675621310113693716) (lf 3539313) (lf 3539313)))) (node (node (node (lf 2483101701) (lf 94567060553772) (lf 7674737332057157451802) (lf 2483101701)) (node (lf 1400875) (lf 126450683035688) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 954873078205808712) (lf 112713566560397) (lf 112713566560397)) (node (lf 2039929) (lf 134706147754094) (lf 2039929) (lf 2039929))) (node (node (lf 139275) (lf 105559156588555) (lf 1071946878650351652) (lf 139275)) (node (lf 1499191) (lf 94565114265644) (lf 1499191) (lf 1499191)) (node (lf 134154714497220) (lf 1026943867457142880) (lf 134154714497220) (lf 134154714497220)) (node (lf 3195157) (lf 792710509358055432) (lf 3195157) (lf 3195157))) (node (node (lf 10256632915856606773254) (lf 83566776451096) (lf 122057602613336) (lf 10256632915856606773254)) (node (lf 175926223028256) (lf 1117019159478976564) (lf 175926223028256) (lf 175926223028256)) (node (lf 7181475939) (lf 1130507970007253012) (lf 7181475939) (lf 7181475939)) (node (lf 3260741) (lf 8781505937789120135176) (lf 3260741) (lf 3260741))) (node (node (lf 14966579351) (lf 1008900880973791272) (lf 14966579351) (lf 14966579351)) (node (lf 12027736546106338197510) (lf 954873077803057210) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1630363545428901930) (lf 138003608223776) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3383707) (lf 855780696156258324) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221666949) (lf 126452897726516) (lf 11811880992) (lf 13221666949)) (node (lf 164929764409380) (lf 918828887084269612) (lf 164929764409380) (lf 164929764409380)) (node (lf 7449731147) (lf 1035937872572366920) (lf 7449731147) (lf 7449731147)) (node (lf 2105589) (lf 1130511271360757822) (lf 2105589) (lf 2105589))) (node (node (lf 1302663) (lf 1117002667811340360) (lf 936849888703545382) (lf 1302663)) (node (lf 105015642841255) (lf 1008906378532012084) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526963769429) (lf 1130494775062216712) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244321) (lf 666607517547266056) (lf 3244321) (lf 3244321))) (node (node (lf 48929945346057) (lf 819738702179123224) (lf 1071965575314260038) (lf 48929945346057)) (node (lf 4765294659) (lf 8486367065097252634678) (lf 4765294659) (lf 4765294659)) (node (lf 128108474425509) (lf 134702523662358) (lf 128108474425509) (lf 128108474425509)) (node (lf 3244369) (lf 1044957168468213768) (lf 3244369) (lf 3244369))) (node (node (lf 11208532131) (lf 100059450884136) (lf 11208532131) (lf 11208532131)) (node (lf 48933166948361) (lf 116555346772026) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449960527) (lf 134705745002532) (lf 7449960527) (lf 7449960527)) (node (lf 900803497418096664) (lf 1044943975133790228) (lf 900803497418096664) (lf 900803497418096664)))) (node (node (node (lf 79791760533807327459983364) (lf 100064886997046) (lf 15569977376) (lf 79791760533807327459983364)) (node (lf 6936768500368374268044) (lf 954857684640153644) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 53331750395977) (lf 1008918473831350348) (lf 53331750395977) (lf 53331750395977)) (node (lf 3187075) (lf 134705745264708) (lf 3187075) (lf 3187075))) (node (node (lf 14027202705) (lf 1035953267681312868) (lf 909828291207708714) (lf 14027202705)) (node (lf 1116998273120780440) (lf 1008911876090232884) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 52232909840411) (lf 134705744773128) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309867) (lf 855758700152094728) (lf 3309867) (lf 3309867))) (node (node (lf 50029859659795) (lf 7822320290746845429784) (lf 891817185730150462) (lf 50029859659795)) (node (lf 46734412161093) (lf 9150503894947532996662) (lf 46734412161093) (lf 46734412161093)) (node (lf 13208400238163494748198) (lf 1130496975293464602) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3457381) (lf 101166882062348) (lf 3457381) (lf 3457381))) (node (node (lf 29139809902597) (lf 125351036928040) (lf 29139809902597) (lf 29139809902597)) (node (lf 1044945627757707400) (lf 8265042170506912530496) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1666396739890462770) (lf 134705745018918) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 100064618266664) (lf 882802294054748182) (lf 100064618266664) (lf 100064618266664)))))) (node (node (node (node (node (lf 155655) (lf 116557292929064) (lf 855785094336987158) (lf 155655)) (node (lf 125905692565667) (lf 954868679756480552) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979623499) (lf 918839883140268096) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007219) (lf 138001058709546) (lf 2007219) (lf 2007219))) (node (node (lf 684626317392527492) (lf 1035927978913873974) (lf 101166882258980) (lf 684626317392527492)) (node (lf 8707709976289488437388) (lf 7379562415175108132908) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912858317001) (lf 9150621000632472748108) (lf 114912858317001) (lf 114912858317001)) (node (lf 3285391) (lf 134703462678598) (lf 3285391) (lf 3285391))) (node (node (lf 1812127763) (lf 136348502524010) (lf 7453367404769078444074) (lf 1812127763)) (node (lf 34638576050203) (lf 918844280247222324) (lf 34638576050203) (lf 34638576050203)) (node (lf 794701) (lf 137998104789004) (lf 794701) (lf 794701)) (node (lf 3522861) (lf 738665111585325064) (lf 3522861) (lf 3522861))) (node (node (lf 10404369013426501148682) (lf 9150485864056349065240) (lf 7674737355146901635140) (lf 10404369013426501148682)) (node (lf 97926681079912863791333380) (lf 954863183674900534) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407277777063) (lf 1130512368456482842) (lf 131407277777063) (lf 131407277777063)) (node (lf 3539303) (lf 855785093665898508) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1597575) (lf 94561892663307) (lf 792723704705744922) (lf 1597575)) (node (lf 88859811120685952419553286) (lf 1026932871938015272) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5436448843) (lf 1008911876761583680) (lf 5436448843) (lf 5436448843)) (node (lf 8121147495) (lf 134703463399494) (lf 8121147495) (lf 8121147495))) (node (node (lf 9887797105876965343236) (lf 7114014727) (lf 7674701308757696561188) (lf 9887797105876965343236)) (node (lf 3557187603) (lf 8486421102795223040044) (lf 3557187603) (lf 3557187603)) (node (lf 14295916739) (lf 1117009263874359380) (lf 14295916739) (lf 14295916739)) (node (lf 3244301) (lf 134705073340504) (lf 3244301) (lf 3244301))) (node (node (lf 14295408787) (lf 774702702281457688) (lf 891820490170613828) (lf 14295408787)) (node (lf 4228341815) (lf 1035944469373550644) (lf 4228341815) (lf 4228341815)) (node (lf 6510288977) (lf 1130534357749841932) (lf 6510288977) (lf 6510288977)) (node (lf 3277119) (lf 936845488643768328) (lf 3277119) (lf 3277119))) (node (node (lf 6375612447) (lf 1026904285038542872) (lf 130857453863000) (lf 6375612447)) (node (lf 8412670172896167502018) (lf 1116992771199942710) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 136904835899593) (lf 138001460477984) (lf 136904835899593) (lf 136904835899593)) (node (lf 3252619) (lf 675621313871790100) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483200005) (lf 1116987274916986924) (lf 90165859352608) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 1117015860944044072) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1062963875027697860) (lf 1008916274136957000) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 141303956300009) (lf 134703463465030) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 385035) (lf 1035933476472012864) (lf 855780697364217894) (lf 385035)) (node (lf 11437512784544503578646) (lf 8486529189186280128556) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14967005335) (lf 1035953265735155812) (lf 14967005335) (lf 14967005335)) (node (lf 3227927) (lf 5682263782215928414216) (lf 3227927) (lf 3227927))) (node (node (lf 12282175639) (lf 1008889885857579032) (lf 909831590682116158) (lf 12282175639)) (node (lf 141300197744825) (lf 100061598400566) (lf 141300197744825) (lf 141300197744825)) (node (lf 15369789603) (lf 134705744871444) (lf 15369789603) (lf 15369789603)) (node (lf 3260743) (lf 1044942874816839688) (lf 3260743) (lf 3260743))) (node (node (lf 53330676293649) (lf 3892740136) (lf 53330676293649) (lf 53330676293649)) (node (lf 15503843527) (lf 109958276907066) (lf 15503843527) (lf 15503843527)) (node (lf 130307430383788) (lf 134701986906148) (lf 130307430383788) (lf 130307430383788)) (node (lf 83571943604235) (lf 127555161194516) (lf 83571943604235) (lf 83571943604235)))) (node (node (node (lf 319495) (lf 136348770959412) (lf 12348751904) (lf 319495)) (node (lf 130304007577771) (lf 1035922479140732972) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027448519) (lf 8412670172889455689804) (lf 14027448519) (lf 14027448519)) (node (lf 1941693) (lf 138001460691006) (lf 1941693) (lf 1941693))) (node (node (lf 1140957193) (lf 1117004867103031372) (lf 7674737338654227218470) (lf 1140957193)) (node (lf 9076653869361651925158) (lf 109955995090996) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769417) (lf 138001058430984) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227943) (lf 792716006916276232) (lf 3227943) (lf 3227943))) (node (node (lf 84122774184073) (lf 83568923983896) (lf 114361558040656) (lf 84122774184073)) (node (lf 13624713411) (lf 900819987072614454) (lf 13624713411) (lf 13624713411)) (node (lf 128108474179749) (lf 1130512368188047382) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178841) (lf 882782497342226444) (lf 3178841) (lf 3178841))) (node (node (lf 12013854883) (lf 100061598367784) (lf 12013854883) (lf 12013854883)) (node (lf 128106595147973) (lf 7114276922) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040902862) (lf 134702523793446) (lf 16040902862) (lf 16040902862)) (node (lf 1008889888475185176) (lf 738672804677025814) (lf 1008889888475185176) (lf 1008889888475185176))))) (node (node (node (node (lf 286739) (lf 125353654517800) (lf 127555698081814) (lf 286739)) (node (lf 1026915284114751620) (lf 105560230330408) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291179273090748661770) (lf 9150503900445091135552) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023603) (lf 1130514568553513002) (lf 2023603) (lf 2023603))) (node (node (lf 900803498022609030) (lf 100064887128118) (lf 909823892758544420) (lf 900803498022609030)) (node (lf 4228243495) (lf 8412580083304722071596) (lf 4228243495) (lf 4228243495)) (node (lf 114912724066449) (lf 1035944469373599828) (lf 114912724066449) (lf 114912724066449)) (node (lf 3449251) (lf 138004280164422) (lf 3449251) (lf 3449251))) (node (node (lf 12013707411) (lf 83566373699608) (lf 104465954111550) (lf 12013707411)) (node (lf 1414164371814563866) (lf 1026930672914726964) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6510338139) (lf 1130496974353940492) (lf 6510338139) (lf 6510338139)) (node (lf 3473717) (lf 7231871349203642138632) (lf 3473717) (lf 3473717))) (node (node (lf 12684845205) (lf 954846689926742040) (lf 1044949475913236548) (lf 12684845205)) (node (lf 117111747289283) (lf 1035927976699183158) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407143526567) (lf 1130525562596212762) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457387) (lf 7453340366678639755276) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1335443) (lf 94564040146955) (lf 7453250302382673575962) (lf 1335443)) (node (lf 126455045701766) (lf 1008922871206674472) (lf 126455045701766) (lf 126455045701766)) (node (lf 5167996941) (lf 1116998268758081600) (lf 5167996941) (lf 5167996941)) (node (lf 7986798647) (lf 134704134488144) (lf 7986798647) (lf 7986798647))) (node (node (lf 11611021453) (lf 136347495383051) (lf 7453367401470543560740) (lf 11611021453)) (node (lf 100067571941522) (lf 8412670155297269645356) (lf 100067571941522) (lf 100067571941522)) (node (lf 1744981) (lf 1117015860944044122) (lf 1744981) (lf 1744981)) (node (lf 3162383) (lf 138004682096728) (lf 3162383) (lf 3162383))) (node (node (lf 14295408773) (lf 7527046284777389129752) (lf 108863463030854) (lf 14295408773)) (node (lf 105565935550622) (lf 136347495645236) (lf 105565935550622) (lf 105565935550622)) (node (lf 141302345490641) (lf 1103472078591655956) (lf 141302345490641) (lf 141302345490641)) (node (lf 3440961) (lf 855785093397463048) (lf 3440961) (lf 3440961))) (node (node (lf 4228112407) (lf 94561490010152) (lf 4228112407) (lf 4228112407)) (node (lf 8412670172895966150788) (lf 105559156588602) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1117020816129425608) (lf 138001997414432) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3449251) (lf 792723704303091732) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10000343173) (lf 105557411659787) (lf 891803990382395424) (lf 10000343173)) (node (lf 94569476931722) (lf 126450951569448) (lf 94569476931722) (lf 94569476931722)) (node (lf 1695823) (lf 1117002666804461640) (lf 1695823) (lf 1695823)) (node (lf 9445854497302812360888) (lf 138002669437008) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 81605370723245044590002182) (lf 954873077803057159) (lf 96768164036646) (lf 81605370723245044590002182)) (node (lf 101717107957911) (lf 9150620983040286703660) (lf 101717107957911) (lf 101717107957911)) (node (lf 135254830104774) (lf 1103463281693196296) (lf 135254830104774) (lf 135254830104774)) (node (lf 3162395) (lf 792714907404632072) (lf 3162395) (lf 3162395))) (node (node (lf 6715326495144419672198) (lf 1116976278525083672) (lf 891820490707484740) (lf 6715326495144419672198)) (node (lf 869299194305118384) (lf 100062672142390) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1876069) (lf 137998775877654) (lf 1876069) (lf 1876069)) (node (lf 3162443) (lf 1044943974328483848) (lf 3162443) (lf 3162443))) (node (node (lf 87046201075363972919787536) (lf 116553870114856) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 48933166964805) (lf 1035940071326974010) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449960527) (lf 1130507971080994852) (lf 7449960527) (lf 7449960527)) (node (lf 774702701744422923) (lf 855765298966937620) (lf 774702701744422923) (lf 774702701744422923)))) (node (node (node (lf 1368199) (lf 864791188308672523) (lf 104459510726688) (lf 1368199)) (node (lf 103915728511141) (lf 7822239236948668891180) (lf 103915728511141) (lf 103915728511141)) (node (lf 14966972619) (lf 1008918473160212556) (lf 14966972619) (lf 14966972619)) (node (lf 210014640652382) (lf 1130534361105285182) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 5435957257) (lf 1117009263874179083) (lf 1071947978161979430) (lf 5435957257)) (node (lf 9076653868811560468630) (lf 125351036928052) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691900407449987481672) (lf 1103490769484300296) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3424553) (lf 7305586267904576503816) (lf 3424553) (lf 3424553))) (node (node (lf 828746454143238280) (lf 83569997725720) (lf 130854232637528) (lf 828746454143238280)) (node (lf 14161600707) (lf 9150485880549023481910) (lf 14161600707) (lf 14161600707)) (node (lf 9003056068993060733092) (lf 1130525562327777302) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3342685) (lf 7305649320498383061004) (lf 3342685) (lf 3342685))) (node (node (lf 8338730055520019054755) (lf 1116992771199516712) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 128106595147913) (lf 125351439925306) (lf 128106595147913) (lf 128106595147913)) (node (lf 24696963152) (lf 1130511269750145062) (lf 24696963152) (lf 24696963152)) (node (lf 83571944275992) (lf 891795194289324054) (lf 83571944275992) (lf 83571944275992))))) (node (node (node (node (lf 1106053) (lf 136348502523944) (lf 1044942875756363798) (lf 1106053)) (node (lf 1368103) (lf 109957203165224) (lf 1368103) (lf 1368103)) (node (lf 113263389532354) (lf 8486457142587358347328) (lf 113263389532354) (lf 113263389532354)) (node (lf 1859795) (lf 138004279935018) (lf 1859795) (lf 1859795))) (node (node (lf 352267) (lf 105562444922938) (lf 1071953479344177188) (lf 352267)) (node (lf 105564995944592) (lf 7822320301741961707564) (lf 105564995944592) (lf 105564995944592)) (node (lf 8265082710607389065360) (lf 8486511196778003169364) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3178761) (lf 1130525565817438282) (lf 3178761) (lf 3178761))) (node (node (lf 12013756563) (lf 918817891967893528) (lf 12349472856) (lf 12013756563)) (node (lf 1548461) (lf 112156226453556) (lf 1548461) (lf 1548461)) (node (lf 123160269275294) (lf 138001058463756) (lf 123160269275294) (lf 123160269275294)) (node (lf 3424567) (lf 792727002032717832) (lf 3424567) (lf 3424567))) (node (node (lf 12617728148) (lf 9150539907251877609496) (lf 1044949476047454278) (lf 12617728148)) (node (lf 125907840344261) (lf 8486511180285328752694) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870068535266394278) (lf 137999715434528) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3441009) (lf 7674737324360576057356) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1089541) (lf 1026915279751708679) (lf 936849887898239002) (lf 1089541)) (node (lf 162730472685604) (lf 1117009263874179112) (lf 162730472685604) (lf 162730472685604)) (node (lf 114912724082885) (lf 8486421118188385828936) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023655) (lf 138003608895582) (lf 2023655) (lf 2023655))) (node (node (lf 112711552835717) (lf 918839886428602432) (lf 909817290588504100) (lf 112711552835717)) (node (lf 1387137825643986964) (lf 1008900880974168108) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 5704818709) (lf 126450951569498) (lf 5704818709) (lf 5704818709)) (node (lf 3293455) (lf 134706148212846) (lf 3293455) (lf 3293455))) (node (node (lf 10256524826167014998022) (lf 8486276976612030644248) (lf 127556906254410) (lf 10256524826167014998022)) (node (lf 12819284126) (lf 1117015860944044084) (lf 12819284126) (lf 12819284126)) (node (lf 140752589668560) (lf 134701986775060) (lf 140752589668560) (lf 140752589668560)) (node (lf 3178821) (lf 101164197281800) (lf 3178821) (lf 3178821))) (node (node (lf 12819095707) (lf 900814488306286632) (lf 12819095707) (lf 12819095707)) (node (lf 12027628456416746422278) (lf 105560230330426) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 58830516477995) (lf 16442392608) (lf 58830516477995) (lf 58830516477995)) (node (lf 3219847) (lf 747678907909849108) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074117765) (lf 125351036878855) (lf 104465416306720) (lf 11074117765)) (node (lf 1417261) (lf 94561892728876) (lf 1417261) (lf 1417261)) (node (lf 7449747535) (lf 9150593976835685220424) (lf 7449747535) (lf 7449747535)) (node (lf 2105595) (lf 16443572408) (lf 2105595) (lf 2105595))) (node (node (lf 1695889) (lf 1026930675263766600) (lf 882806693175001126) (lf 1695889)) (node (lf 101717107859607) (lf 918834384642424884) (lf 101717107859607) (lf 101717107859607)) (node (lf 135254830006422) (lf 134699301470216) (lf 135254830006422) (lf 135254830006422)) (node (lf 3326235) (lf 7305577260705321746440) (lf 3326235) (lf 3326235))) (node (node (lf 48929945346069) (lf 7822239225953552613400) (lf 936857586492899398) (lf 48929945346069)) (node (lf 1153027620231119024) (lf 7822284278442500816950) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1603336999258325028) (lf 1130496975025029142) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3342667) (lf 1044949471886704648) (lf 3342667) (lf 3342667))) (node (node (lf 2885984291) (lf 126450682724392) (lf 2885984291) (lf 2885984291)) (node (lf 48933166964745) (lf 1008922871206674490) (lf 48933166964745) (lf 48933166964745)) (node (lf 909359) (lf 1103496268921569316) (lf 909359) (lf 909359)) (node (lf 83571943882776) (lf 1044942875622146068) (lf 83571943882776) (lf 83571943882776)))) (node (node (node (lf 40134926016521) (lf 954863185621057590) (lf 108857557303328) (lf 40134926016521)) (node (lf 130304007577741) (lf 819749697295401004) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040845519) (lf 1117004865827717196) (lf 16040845519) (lf 16040845519)) (node (lf 17249018049) (lf 134703328460868) (lf 17249018049) (lf 17249018049))) (node (node (lf 14026940557) (lf 9329000538) (lf 855780697632653354) (lf 14026940557)) (node (lf 136902151184537) (lf 918839882200645684) (lf 136902151184537) (lf 136902151184537)) (node (lf 6107586635) (lf 134699301928968) (lf 6107586635) (lf 6107586635)) (node (lf 3195179) (lf 738665108095631368) (lf 3195179) (lf 3195179))) (node (node (lf 101165338640520) (lf 864774697379168280) (lf 7674728344649111994430) (lf 101165338640520)) (node (lf 8338874188302428700867) (lf 8412634131997808754742) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029808136231) (lf 137999044313114) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375461) (lf 828755799320117260) (lf 3375461) (lf 3375461))) (node (node (lf 29140078370853) (lf 116553870164008) (lf 29140078370853) (lf 29140078370853)) (node (lf 128107132035209) (lf 7527172407557188288576) (lf 128107132035209) (lf 128107132035209)) (node (lf 811091) (lf 134701315194918) (lf 811091) (lf 811091)) (node (lf 94567328481320) (lf 792724803948953622) (lf 94567328481320) (lf 94567328481320))))) (node (node (node (node (lf 1597573) (lf 94567328546860) (lf 936831191771381782) (lf 1597573)) (node (lf 30239724199971) (lf 1117002666804314152) (lf 30239724199971) (lf 30239724199971)) (node (lf 112163810721930) (lf 1026926274868363328) (lf 112163810721930) (lf 112163810721930)) (node (lf 2040053) (lf 134702926528574) (lf 2040053) (lf 2040053))) (node (node (lf 1400971) (lf 9328869434) (lf 936849888569327652) (lf 1400971)) (node (lf 12886352016) (lf 900814490588217388) (lf 12886352016) (lf 12886352016)) (node (lf 1008921229187940496) (lf 1026937270387376212) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3293449) (lf 1130525566220091472) (lf 3293449) (lf 3293449))) (node (node (lf 46732801155093) (lf 1026904284635398168) (lf 891817191635730494) (lf 46732801155093)) (node (lf 4362592315) (lf 1117004865827602484) (lf 4362592315) (lf 4362592315)) (node (lf 6510338081) (lf 1130514566540247052) (lf 6510338081) (lf 6510338081)) (node (lf 3440955) (lf 855780695350951944) (lf 3440955) (lf 3440955))) (node (node (lf 1302559) (lf 8412724187497681911832) (lf 1071984268219891786) (lf 1302559)) (node (lf 125908377247941) (lf 1026920777712959542) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076870067985174806694) (lf 16443113504) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359091) (lf 6051207677487115059220) (lf 3359091) (lf 3359091)))) (node (node (node (lf 4630585349) (lf 94565113888779) (lf 1044943975536443418) (lf 4630585349)) (node (lf 58827026571307) (lf 7114276904) (lf 58827026571307) (lf 58827026571307)) (node (lf 130306155323589) (lf 8265096218100487585864) (lf 130306155323589) (lf 130306155323589)) (node (lf 206716307161176) (lf 138004682637422) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 253969) (lf 105562445135936) (lf 1044957170347261988) (lf 253969)) (node (lf 34638307680295) (lf 1116987273641672748) (lf 34638307680295) (lf 34638307680295)) (node (lf 134154714497172) (lf 9150612004428334268512) (lf 134154714497172) (lf 134154714497172)) (node (lf 3227925) (lf 828739306377019400) (lf 3227925) (lf 3227925))) (node (node (lf 100615582834835) (lf 900803493190074392) (lf 15570698328) (lf 100615582834835)) (node (lf 21475368992) (lf 136347495776308) (lf 21475368992) (lf 21475368992)) (node (lf 6778806307) (lf 1130512368053829652) (lf 6778806307) (lf 6778806307)) (node (lf 3342661) (lf 7305793433487435923464) (lf 3342661) (lf 3342661))) (node (node (lf 14966841503) (lf 1026915279751708712) (lf 14966841503) (lf 14966841503)) (node (lf 13490512067) (lf 109957203165242) (lf 13490512067) (lf 13490512067)) (node (lf 1630361895557480490) (lf 16443572256) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3408255) (lf 882802293920530452) (lf 3408255) (lf 3408255)))) (node (node (node (lf 13221798021) (lf 126450682724363) (lf 15570698272) (lf 13221798021)) (node (lf 164929764409356) (lf 954857684640104492) (lf 164929764409356) (lf 164929764409356)) (node (lf 6375989319) (lf 9150620998433449492552) (lf 6375989319) (lf 6375989319)) (node (lf 2105581) (lf 1130512370872401982) (lf 2105581) (lf 2105581))) (node (node (lf 1695879) (lf 1117002668079775816) (lf 101166210547750) (lf 1695879)) (node (lf 105015642841239) (lf 1026920777309929524) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287332377) (lf 1130496974085505032) (lf 53332287332377) (lf 53332287332377)) (node (lf 3277089) (lf 1044916486537379848) (lf 3277089) (lf 3277089))) (node (node (lf 18143619751945) (lf 9150404799263056248856) (lf 936859785516154954) (lf 18143619751945)) (node (lf 5033730115) (lf 864791191127326774) (lf 5033730115) (lf 5033730115)) (node (lf 130307497681093) (lf 138001058545686) (lf 130307497681093) (lf 130307497681093)) (node (lf 3260753) (lf 1071984263790706696) (lf 3260753) (lf 3260753))) (node (node (lf 11476967587) (lf 864791188308672552) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852041) (lf 1117009263874179130) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449927759) (lf 1130534359360454692) (lf 7449927759) (lf 7449927759)) (node (lf 900803497686532120) (lf 936830092259754004) (lf 900803497686532120) (lf 900803497686532120)))) (node (node (node (lf 79791760605864921497911300) (lf 1008906381418037302) (lf 792724804888477732) (lf 79791760605864921497911300)) (node (lf 8707709976289488486564) (lf 94564040261676) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436448841) (lf 9150593979034708475980) (lf 5436448841) (lf 5436448841)) (node (lf 3195139) (lf 138004280148036) (lf 3195139) (lf 3195139))) (node (node (lf 1204243) (lf 1117018060974129252) (lf 101166478983210) (lf 1204243)) (node (lf 136351858475160) (lf 1026926274868150324) (lf 136351858475160) (lf 136351858475160)) (node (lf 794715) (lf 138004279656456) (lf 794715) (lf 794715)) (node (lf 3375405) (lf 882780298318970888) (lf 3375405) (lf 3375405))) (node (node (lf 50031738740763) (lf 8265042148516679974936) (lf 1044943977952362558) (lf 50031738740763)) (node (lf 55530505183301) (lf 954863182601158710) (lf 55530505183301) (lf 55530505183301)) (node (lf 13208400242012120989734) (lf 138000521707546) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3539301) (lf 855780695619387404) (lf 3539301) (lf 3539301))) (node (node (lf 55528894308389) (lf 126450682773544) (lf 55528894308389) (lf 55528894308389)) (node (lf 1044949476249747592) (lf 8412616123096857378880) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 2023669) (lf 138004279902246) (lf 2023669) (lf 2023669)) (node (lf 3892641803) (lf 891809493309505558) (lf 3892641803) (lf 3892641803)))))))
set_option maxRecDepth 524288 in
private def p39710 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15dc1dc52fb805e095297cc067044249c40e982551c094bde22e846125eb38b49028e28a5e716d41b184fd08254bc69028e8aa5df1b1c09a52ed810e013c69a52eb80f6000409a475580a247a2100c2010eaa3872974c04f010d4aee050846501c51d5632d82d125760cda100c06f0eaa077410052e7a5c6033a96fd2df019d4b963d386c6a5c71b1c970c7a70d654b7e35a92dda3ee04d296dc0cf0d661a0c363813ca5b306a40d68d6ea5af00141dc52d58b6a35a2969c095012e35f2968c05704154b3e6bf81a91ab529963da86c28eab1d540378201845a0b4470e41f983f208040fe8a64a537019494d52c9819e49b69368696a56f01bc168822c8eab196c32c809b259a09fc94f801d00664b2406a80e1033e06fc05d8421084638140179293012e4adc6bf8e371c5a041c23184fd0b6a10443aa8184a5971e4436a52c98cb6195c199833705a20d6295bd2b7066e0b441718d5ea56f06ec6ad4dd19ba2336c1e88dd2a53f196c32c929f256e026c9648215259609fc966c1e504a94b2e10a92811cb54ace19c81c8a5030d141688330842b4b246ef92b72566184c3048e01042a08d46808e5b1d7201ac026808701160fbc343c16b09a9085610a92c91bbe38040ea8067256e026c959929f1c7e099470c809705121a1c940833706660af41a282210dce1e9c93386b301c6113c0675281a53e4adc1328e190512025c03381bf1d6a49ac06786b30d061b9c93882bd25011a1e700929f256e38fc1328e1905124b24308861503de37046ef81d501364acc07680f11a023a9402692cb037606dc6ba8d93020e1a1c940d28106611a1e0358067057a088437480870d0e05443648134a59701ac30a86130c22182419b833301c60d14232846723a6021c1758377027e47ca964d2b7253e09c471f52c786720af41985289a5121b8a962c1a902694b0e2d18210a58319f43618136a57f1ed437152bd80d6021a95bc65b256e4aee0db8198a56f4a7c95b928106654ae63db86d0a56f196c32c8283050e4ad604f81df04a94ace94f80d506660a5471f51df8846481421e84391d223a04752806908a60d741e692af1d6a11bc28b851923bd4ac63da8740a55f114c03481ad255b033c35992ab8d061d141db52a98da24a9e3db86b0a53f4a7c72d47558daa1e443aa52a58cfa4a8e36c81caa52f041c0329296a4b3196c32b9258a5430ccc0718339089e0724067926d0db1499e30a860900da01bc1759266a53f38fc1a2929d8666035414b529b820e4a6606792978d664a5634186c7026d4a4e0db924ea5231b243c886e8a51f196c0cb528d826a01ec945c6c325131ed434b52878db64a163db86bca5071ef43cf5281868a396a93fc09f04a149f60788ea4a4f710e420e51f1814247c293cc68b0dd549de90284d8a4eb0134043478b8f721e2a939c6eb019e1a2c35b4215a4e63702106c20d003a0852939c19f0342068c6c98d7524df0274937527183b20882937c113031549b63da86aea4d7117c22d92699d22481474d526781ba0cda932c337037e06ec931c61309ad498606a8336a4bf01bc92ec1dd04590236035808ca4b701bc0ee822e8f3317b4348c6910f31496607c83590665495e32c86110c0201440298570a45b18949168670a4ab007c929c0330415494602991d2a49f02740c5524d8c2618241e4847309a5492e1b2865723aa0f242398530a36718948d946958f761a543d492498c4a1902923c6130c121352922c63b05e2051c15582e88e33188c1ca84bc8d271a4c38c5243861a490638d86950f52190290dd21b0e3548fe311865083cf079c0f4861ca47b187c2d2864ca4774884916d22d0f7548e60a382ea816302c422652378f521a543dd92358c4a19ca919c7ab24631ee4385468f8f5a1a3c917c72f067548b634a87a90c8548ae08e82b4a45318d430f867705e61942913c6250c8548960f18034a4471a5439552218c5a19ca90fc1c506791c4e3de8712a43b188c252812b097d486e3de8708a4330a8c15a47a38f4617f290bc05b041d48563478717058d1c363d7870ca42700bc018854ca423184430191c4a41f070c19f520d8b820e7c223449f8cde17ac3dd87bd0f25125624a80d7093d482e31084bca413006c01883a8849f027c0ef824ea40f01ac07c808688330db420c5205814211b41b68420a407160430e46558cea1952900c6750b6547fe3198652a3fb0c4c33451fb87a63d3a8fcc74723ef1e4436451f5879216262c085890c3947ce06d80df0069078e0f081e30c3947c62378420a3df18cc32651ed88ee038a8f5c60b0c2e134a8f4c06b07ee022a8f3c61f0ca94796234849ca3c701ac07c808aa3c301ac1fa808aa3bf0edc24287410f6a1d6220cc0a108da106226bc60909a5134626b860d09a1477632b8538a3b714bc33451d999e613f467d51d78cf219a28e6c0a106ce47328eac46700e20f941b283c8a3a701ac07d91d187e6022a8e7c06b01f60fcc04451cd886e119420c51cb8b8a184c30291c9862e19a28e3c6130c0a471618a8668849b079412651c38c82154c8e0c7ab0ef31ee43bc51bf8c2618148dec5c50cd146ee08891b98232065a8dbc48b0926038a8dac6250b3e17248d9c6410ce21ea48d8c7bd0f7546be30b860d045a166a8d6c6290c8546ae25384a9006917462e785d1019d46a623f848318fd) (ReplayFast.packedGroup 6 0x363a9e1c65b0cae05a41a953bfa3a24a3a9ddc66d0a1e364c5f693b98cae4e0429b51d1a4de1c5426b91d1021a493c9dbc0e1037235bc336939f8bca35d28e8c6010c2612fc93787151a52135c9c9939b0cae2f749db8af1023e25bc17b8bf51ada137427084b502e22fb45e38d631a870fcc29c471597ce1c5490e87bb8a022f7238ac96f0e2a35dc0ad8d8c8e2b04cc309939f0e2a25bc696815b1a851c56578896f0c02184c08e811f277d135e38a87bb2482360c09993ad1a7a135c9dd896e89af22b409993ad1a7a135c0c5801b1152196c30086570c26399c25f8bdd096a39749dc8bed033a05c429c80f323a14ee630086090cae184c26e84db17ea2f1c32683e709a9135e099861309ad4eb6309939f821a493c26bc1b909ad1eee9dc8715066222a49d6928f24de1eec9cf896e8f77184c17b87bb17e94efe25f8bdca75b4db46c08d7f24470d1419847bba4921ea43de87bb246a143426b4715a77e488c38a93ad27162d7c1a28d7ea78306fc26953ad8e2a2b8438a82a5061a1c6c3de87a924924eb45d353bf9c861c54570924124461c545af82a5061a1c6c3de87090f520ad49248ba705ee25749ddc1571ccd4ee619b81b71b014ed629c8516a76705b40cb53b1813a062c32d802f00360434105827103391c569d993b10e294ece154862d058e04cc9d592210f7e4ec63dc871d270d4ebe1f58498a73f49bc1a2929324c2006c043939f270a338a9cfcd4f2772057c6695223a73e0aa491153ab8c12184c28684d2a7474b9437c539f95c24e761529223a4460c329c1c7af0f5949066c1926f1ac12766500865b0cae490418c831f064e283c4f6835506a60bcc1788a5313b218941529383273a4e7c9d0d32d05694e7e49188130cb61804309811d023e057c51a84c1032e067402c926f01ea021c669539d85e2248c4ec93a124664eaa9c1ca0124820c9c4f6865b0cae0c6418f8a0f06a627641788a3f1aee49bc6a793831a5a043492781b9276236f29c1c9230cb61804309811d023e055451a8cd909820674029939ca483280432d93a3273e35dc937936d2526353c696801b033a4e749209382a73b204c491935b02aa3362920d3a326d2294c312924127394e7e9d18657273e248c9da936914a618949ce871b0e461ef439a87a90f8a190c91a85230a1a4eba9c1d38327654e7e0a8939f2746204c32d93b7277204740af93bb05a63534669929300364ef69ad819ca77728044f682a90c5a0b1c38a87b90e3a0c329dcd3b9037649bc169814f021634aa9dccd4d26da34a29dbcd5f274b49bc6c053838f7e1ee438e9382a73f4e7c9d18a0f274a4ed69d987bf0f721c749ce53b3947e195c9d68a53246a14349d8c50f275f14d452253ad8c02182432b8650a757054c15a53a594024e7438d93a50f7a294c3849369124627640a993a9854a0ad29d2d3a513b14e8e500865b0cae360c6d3926f1ac238849cf8a0f06a64e8c17b89d914a64e949d3c2a506194e96500871b0f7a1ea49d089ed248718b492153a39026248c0ac815319d234f407c92e8a7430bcc1788a53124618940ad8642a73f28049119382a73b4e0c500539784aa38229c9c339272e4e4a9cdd397176d4e661a28d80a72f0c9c18f8b5ea4470cec911871aa72b165c2cd84750bc94e4e1918b4ea7230a94159538f9cc21174737538d813a09429c5c1b7066d49be0da926ea71300e401d8d19031a34f29c3c2a9064e0c329c2c15902aa34b29c1c30d054a27629c0c46b0bc91af635e87b70d31490e1529242a6ff35f42da8d88a4b3035492c51d9a3b233529bec481080e3a4a9bdc4770bc94de623580e2a6ef11dc28b537586c600529b9d365066d4ce622f845b26714dc62c984d8a6df06ec1698336a6db0434949536b83ba082a9b4c2f705ea0cc29b3c33705e20cca9b0c06d03764d829b2c0e10bc94d8e6d881a31ad14d86169814ea66f0a9499b532ba65635340d08d4ea6bf067c6ce81a1034635f49378d56a5bb4b742efc0670d6a1ba406785df04514d762da8db0a54f033c95386f68deb1ed437a535b81e6021a9acd2052662359c01c815900f54d5e70792051c194d562e68a4ea6a7107499884230072029a9a8c1d90aee08a2970c0cf25c249c29a7c7a70dcd4d366ab8d3519be4d2e0aa8134a69305ac04353478dba4d163d3869aa68733cc9028cf0a683019409b533f8b6a37ca99ec15903914cee22e8461267337cc9028df0a5b7019496d53378566486c18653358f7a1c6a999c0e1066d4cc60509205083a347421c8e84a65f0acc996d2330c814cae0d181a91aed4ca638582b2a64f37cc2bb8e82a64b1edc35253239af636242bb92051b0d4c8674284cd1d3d4a0e2a985fd25061dda98fc3ed25ad4c7604b806703b24c1412386e526371edc37b52e1a5c21b9a98cc06726094c5e0d080cf014e4c5635787b50d454c4e2e68bf0a5af01b432d927b0112059c0cb527b8cb60134027819a8cfb00e4345807f04461a5c009867d0e820ee2371c46524f51ae622e84611d051a363a580cf0d1a1ae2345c6e30dd619f434586970e924b5a988c6b3019d1a0e06786af0d6619f434186970e8a4b5e96b807ea61f033c1dc86b3261b1e9c3a2530b8dd61dd43a4530980ce01a46f8530783a60952982c1d904454c0e71493018aee4bfa93dc09b24f54bfe1b183bca5fb)) (q (ReplayFast.packedGroup 6 0x116c22a845f26a63982a01ce210582356a959c19f01aa196c32c82851b2e4acc14b45db8512076404b86b50dd2033c11485750bb617a49358eb4a803041c0d48097060e0b040c1936725ca1b4a9ffd393176d394e0b28e52a7fb372495a8e0484c7077c13153fb884238b239dc7a70e754fe60ef8282a7ef042c9b053f58e521d2a9f9c345053d4fc604d826504a14fbe98a80ce84d3015c13481df04154fb635880cea553033c9548182a7d703b46cd53e99c0a0c1c71053e7813e4b329f2c0f5052d098e04f826304a5269e0aa89a6a7c74d1c0e453e185a20d5295bc1dd256d4e56308860927294f7e1838182a7bb018c07380a500fa4f5e9a286a6a6cf041c09a49d9836e0cca385c09704891bc692482b1846e4f2c3d841f389ae07f44ec82b10e1649bc30a860924921ec43cd86f103e606dc9eb82ee83e7135c0fe807303e61c5493786150c124f749b382eea7bb2764158870b24921ec43cd86f127af085c11b53298f724ca29e7c65b052e035407a93bba49e04340ce53b98cb61eb602d805703390ac638584d703fa01cc92487ad0f5e1cbc0f982b10e2a0bc45788b03273b0c7c19d470b89ae07f403981f30e161c5417a8b3e8e1707f40f984d700e61c5417a82f1185e2fd418f939c856327640fb81f103fa07cc26b80730e2a0bc4937809d0cb61854304865924921c2c3d682a505621ebc5db8a830e5e0cec18c82ef259a4ee4142818d1a691c2e26b807303e649243d587b90e1649bc4a653b98cb2196c11e827f270b0a149b8c0f5053d253615a811d02e11c5693786150c1205bc9b682e883e7135c93781fd0c2a18240f981b705de253438a49a38eea1adc35580cf08aa116c22f93531b61253693781b7037203843048613129a369c6de866d0e3637024a6d26f036e06e407086090c2605649208d6f0cda35d438dd3710bd11c5626b81f3037206dc0fe87150e360bcc19c926f133625344d69385277649046b7850f0cda268c9dc8d74a77725bc9dd8101278d4eee0fe82bd1a614e164cd8da71b7a143c33689a3277237020f9c1fd0e2a1c6c179833900c6135c15e924f01fe04346c6896f133625344d682a503e634c469693bb270a04d29ddc1b1035e48d418693ab8f7e1c763dc871ca70b00ec36187b50d7614040904d3180c603b40d181c9026a1fc697286dc83e71c5438d84d71b1a25343f8896f24de353c0768d5b09ae49bc6a7809d03fa0ce44ec86150c120d149d882ef2482354c0d2832903e607dc96681c91aae34c436f52338f221bea6c6d24f021a49bc6c6471b8e2a135c93781fd0cb61854304865706b20ba49b681b72762067438d8d8da70a34a44d3c15f1a9d1c6e07a86150c12135c93781fd05d2499c17589d9252600bc11780310036180418c80730cae25bc4a682a5061a1c6c3de87a9249226b432785a50b42162c4c289a7053607fc05c83ab1ba11c5626b8d8d0e2a25e419d899b12de195c39687330f721cd438e87c5061a17d4339850d0a1e14d44d14d8d80e649bc9e14d2b81aa0a7a26bcd7f09ae34ac0fe86150c12195c3098d8d00d6013c07c808b010e05b40b382e927760cb49d58d8f09aa0f041f693b49b1b33546c693991b1a135c0fe86150c124f3c6a682e905e20bcc6bb815912de26b49e3894c857348cc15c53cf93b2196c9e78d7b046a35e40cc80f527b54f3e0fe82d71b014f2639486aca7831a5c3da86c3027536366c693bb8c12184c19981bb278136366c1829f1b1a195c07e8d8b1aee14e42968bed063e309a947cd7923a303d413882969a631e4437d8246974f4e0c397471592de0c7c4bc44d7823a4a3a0fec65b23a2065c32b865b09ae4e4c9cd831906aa0d4c8e8871513b20c9c0fe819d01ea2e9c9e493bb1a624e1466853c985ee4f225d3d3d70372493c07f89d909ae1c548e88ba703fa0c9c444926f27260694304861302a604d436187b50db2073428c86fd8a2e11cc26a41fd864e0ca45c8926f03fa1bf40dc8d6f0cda143c9e78d748dfb195c32d939327360c649d8835483fb2e44446888924de027432b865b27264e6c18c83551aa62b840f981fd03ee29dc9db924f033a02e401880ff04ca2dec20f8d571ad2091c20286898dfa00543ba8688a76f49bc9db53db84e20a6a9ecc1b927af49bc93153d583924f4e94a86dca7a31c3c9e5c79b0de14eb62c584d8974f135c38a8327174d49b63048613099d36e6067926d00f934c69e586010c264eec043805100a6495c2608b9f15c22e1c0ff811f1a612e9e8e884d70e2a4f2c9c9939b0632196c32b835306aa35dc696926f1a9e4eb466c80f9174e021c6a1c04d03392e9e69686010cae184c17b8ba7097e36e45c384b509ba13846d58b991a862db29d6d1d100e605540b8895ca3a3474493793aca79f4ee45cc53c3a7864f369e68d4f02ca334a9e6c15d02b633629e1cd6d1b72056467c51d189ae4e4c9cd91d1023a360417b93c2a7970c9c44553c38e2a4f0c9e4cae1174e4f1e15282b5278b1c4439a87b324914f0e38a832709ad4efe32d865702da0d4a8e8c71509ae4e4c9cd83190cb6195c8e88d4d27764efc66a806b009e021c07c8354a77f05746c653bb864e2572974c0d501ba4ba28e8c4d700da042c0a780e1037a363c33685e51b251c5626b939327360c645f388a90e2a47446a693bf02164f0c0a781bd2776) (q (ReplayFast.packedGroup 6 0x1c6c113c0950cb6002c0cc806302b2067c38d93670d861ed434b86c90f221ba411382350d8e1e9c3698107064206140c184fd1a8a4ff471b823d037e4fa26a2d3f123a2376c6e281bf2802373a113c15901da067c0708063044e01ec1448291000600f49fe822527e215d42f48e188e370564076800b033e1c6c11382891afe4fc46be471b801608d46a2432182b2067c03183210f221b2409d432182b203b434e871b064135169478d7e8e371ad432d800b033203b40cf80e101b2018c01f871b240a1074371843d017239cc73a825108a6382c14480ce8e3700f438d43218cb6002c0cc819700c601cc03d807d046a0c8438dcdd523a238b2190c05501c20364902841d084210f46e880b924a50c7632d800b033205640768133033e038406c80631af6025408393670d861b2436387b50f221e9c34b86b50da6060c0c2831d1be6481420e86e3087a37c46fa8def07aa00fc03e431d812a067c30a860909fa37ec0df82ef1bda4e4c18e8409019d002e07080d90372002c94683210e364fac6fd8d9b281a50146f0938d04aa095c01984211be602646f2941f27e21e4468686a9014934b60528d0c8e3706e493780e127ce35144d393b70e35269e3048613012e026493b8e0e8e374f9c0dc81b724de067c03189a71c123674076871b1a5a033a38dd3e701c2182430982930e363862696d28d27ce36740ac93ac934f4a340db926f033e018c9e092b3134e05646d38d2d051600e406786af0f6a1a8c052825704b24ee46cb52b3a7820c8494681b7033e018c9598001271204d414592e6a783039c9e052b3a566176c0db92b3281e067c03193ad019d503e1458e20a56706e40db926f033e038403186090c264acc9e093ad019e0a2c146871b1cdd4eb6190928d033e018c9d686b29a5b341c0c68d2ca78305ec0f980e101da03bc6da8d070dc64f046d852b3a7ce05ec0f9819f00c6028c073940f04ae08fc12c80cf0d5e1ed436c92b3277307749dc820aa81f039c190928d033e018c05286a7275b1e9c363813a9a8b4f9c190928d037206dc0cf80d500c639a46de8e1501da056404b828b275a033c35786b30f6a1e9c35186d90d8e503c09a83390002040471b8d45052e063412b80a51a454eb60dc80e126723a5c9028e8b08c2179475a533981c2116422e8e8b1d6a3ace2c985e886430c840dc82bd001637ec9f38e1502f607cc07080dd01b208b47598033018e108475a86a58b6a3a5a190d28d001606dc0cf80e101b2018c9d693eb1bda366c0ac9339281a50146f0938d04aa095c01984211be6026419087b70d4a02946869413a7e23792190c6b10db6033c19081c8a80b002c99c81b71bda4fac0bd81f3033e038403180970516033c35987a70e8a50146f985b50bca3802a06c039007634340c68d32a80b002c99c80e101b2018c90284211be20d6c1b383b707a237ba9d6c0e1275a4ede23185e524d54eb69f3928d036e4edc3a087450e8e1ed43d387910d461acc36493ad1c1250141468e6f018e39b29d6d3b70e8a1e9c35993e7033e018ca068d9d01da4eb470b8099018e033ca08c2931c3150369db87450f4e1acc0bd81f3033e038403180970516033c07693ad278316d4a0853b7a76e4eb615e81b924de038406e80d90c12184c1168233006610849d68e98a76f4f9c15e817b03e6037403193b70b6a08cc70b85750b164bfc70653b7857a037403182330aea4bfc9db8e910b163ae29dbc593018e3a3a975c3d107714a462ba822ea51b49bc0dc8d6f036e35840058d551ae619b40638d7493470ce414f40c781c2161c2f4400ba76e002c06385db81da3682063c00b018e05ec0f981b9033e038403189a3046a36849fe85db0f22507a4d1c0c7037249bc0cf80e101b2018c9e0828f044e269c0ac8d2d1b7a0634683809324e2268c375527181b249c411093071b39089e03192910eea1bac110800f00064a32005c0c70372067c06c8063281a4f041478227001636f40ac92910eea1bac9388221260e3852948c0630d3e1b2c9754227a81a4f0414780c7033e018c07680e71a0e06349f88d2d1b3a05540809271252204d2005d40d27820a3c063819f01c2018ca0987910d6a1ba41108227001615d406785e9284b118c9355413a81a4f04063941f01c2504a9e0c0c7036e067c03193891b4e03b40ac93c100f5503606a940d053d508e18f8b46a84336c49028daea83f1b240cf941580c6056409d540d846a505c0dc80e106725034a0a941f1bb617943368ddea83f06e41318e1504c603842f2941d8cda3862a0dc7910e4d50666ce82631b2d505e06a80ed01ce365c9ed8d06a82b031c0bd81f30372067c07080630bb61e4436f940f1b7a504e33694118bca3702a07c19f26795036063817b03e606e40db819f01c2018c6d38dcf01da05641318e090bb6502e3c886df0391031e0bd81f3037206dc0cf80e101b2018c9db82c1018e369c7348235043608740768e211b9e098c70480970bca39bc23185b5019e3984359920508421e9c72f835b0e8a0ef2a04c32711294ede93781b7276e3582063c1b700c60b049c48da701da056403d86970d321ed43db86af0d861a94a0280c705123884704938d27e2095c0528d18a80b06dc6d38159033e018ca0294079a7a040409b5405836e369c07681b91cd2067c07080d900c6063468c8093019e) (ReplayFast.packedGroup 6 0x33c35787b50d2e118c70c825503be377c9c681651d5d118e0058d93012a067c031926b019e1ac43db86d101c203641838183030e004400084fd1d36481420e84211d22108c1b393171d02349c1e886e3255e3a9203ac7250d3e06ec10c800b00ea37ec7348d8f08c638541838d1b08ba11846a9d2f11d2d346e2318e1503b2002c6c78095033e038406c8063019e1ac435987b70f4e1bdc3a2824b0b6a3a5c90284211d160d6c1b3857725d639ea231c00b1b1e02540cf80e101ba036403182550066074c0ef84211bb63a5c11a803d08ba1a6c06785750aee1abc74587b51aa501d6392869f0376346c03a926308c619b46f64463a4e2118c11a93fca4e306ec336928c88c7118c0cf8063012a4eda931c69f0376002c3368d8280eb346c00580751afd346e23187250016067c07080d900c6346c0f98d7b24c64b4c6be937f019e16d490284210d664c8c6c3835b06ce1e9c6c2874525d5498e005819f01c2037406c806304aa4fc4131803303a634146bc8093007208d4067869b0d5e15d42bb87b51b0e354e34b92c09a37118c392819f00c6025406780750d5e1ed4351869f037619b404a80d91c1209449f882571ba234622efc66d1c1101d62318725033e018c04a80cf0d661e9c37387450d621edc3a886d10d5e1ed4351869f0376038406c85df240a1074210842306b6354c1b3847b0dc6498c68d807526a5346e04a8def1a1a00fc0534075812a018c2bb9305077201d41e893171a35498e0318d9b1b5e36ac2bb92ea9aa70364070869f0376118c0cf8063012a033c35887b70da21d442ef842106b6481435987a70e8a354c6cd8db51b5e0f5497e4d538d3e036407081bb08c6067c0318095019e1ac43db86d10ea2177c20e8423240a1abc3da87590cda398c72f852507aa12122efc09508c6067c3368e6109fa16d42ef46ab8d56369a698c5b517cd1c9634f81bb0432002c07680e701de35dc6d38dbd1b8236846838db527e21b8c6ce86ab9b620c1c2da84fd17cd1a7e10c92628d3749cc11145df8826174600881848433086400586150c1206fc0de82ef1ac235346aa85d1046a356c6a982631aae0c1c9b28d750bbe08742ec8b4e8bbf08640de8d550ba2356c9b2800b1a9a06fc6b082351aa6098c6ab83070d3602541478d4f01da067c03185df1aea1844304824b17e21bdc2cf87b7240a1ac46b4845d019d177e0de821926ca17346ba45d1843206f46aa81bf1ac2353c30a860905de03842e89393063a4e7c34d800b1a9a025414780ed033e038403185df0dd61dd435b869f019e102422b846126b235a22efc28f064608822e8c219037a355434d800b1a9a02540df8d61051e353c076819f01c2018c2e882230aea17a46ad8d750aee359c9028d6908ba033c35786b10f6a1edc35186f70bbe355c18385b504951a6e06c81d303b209546ab45d180c608640de81bf1ac2002c6a68d4f01da025430a860905de067c070865b0cae1bac3ba86b70d360d549cd85d1273d1a6e0de82191a9e03b40058d4d012a35540df8d61051e067c03186eb0eea1adc06786e70f4e1be435580e10bbe355c0ec8307049617749cf45df801606f46a680951a9e03b406c825127e2095c6e88d028433086434d8d31275a067c160828f0bbe1c94083806324e14f0622e846128411c960058d768bbf002c6bb823505820a3c0cf80e100c602546d0941728320764183832b0e4a1c9c3d387910dce177c114871b1b814eb610c93ad1b4d4ee62da8e08a76f033c35987a70dce174c11153ad843203546d293f31b414e5e0df8da6a5830f241e5807e8f431ee43d085fca4e349c494bc6eb0eea1b2c09e4d3186720864698528f863e27726a2c1d9060e095c1224d3181aa0a7c6d0469b8432366a18ec3232845086e5ac8327175d086618e8d450432086c96082bd244637a2113c1591a61086e6a2831d1bca08660df815901da002c0cf80e101b2018c113928f252e1b7436f87a70f221a0434d86c70d6a4e5c03d821b043235fc71b8095020e033c00a845b06b64fea9cbc159033e018c0008136a52f0564076819f03914a3e11382bd037e0564076800b033e018c9118d811caa041c94b8dcd251e4e3294bc00b1b0202540ac80ed033e038406c806304c6381c0e4929705121b7c067879108aa116c22f86a926a6392a113c00b252a35fc6c08345044d4e360318235007a01ea6a2cd4525830c7400580e1252a07cc2f285cd1b254a560ac9294a567173c5c85295820e34c26a2c31d1a8a37b494a8d0d001635ec0ac819f00c649dc18394131bc14a560058d7b012a0c740ac80ed033e036403181c924ee1b7c18387911bc21aa412882571ba149de083809524a53516005815901da067c03182c11b06041c9ea431d86720c746a29276a51f4b0434b528d81b2074c0ec93969a8b002c15e83310582360c083815901da067c0318d4527a6072a6a2c65b0016066415e83310582360c0838159033e018c09b86c30f6a1a5c6a28e670796146407080d50a5a398c1ee8497088239726a2c65b0016066415e83310582360c09981c10a1a0564076806300fa00f46a29402a4ef0ce418e82bd06620564005819f00c635ec6f68095020e0c6c929c1831ceb4a543694dd180720292113c00b01aa089c14f8d7e8e3715d42f443219c32098c6ef431d8672002c32d8199063a)))) (q (q (ReplayFast.packedGroup 6 0x1b8c2f293ea8d57348c3718e9e8d13349c3718ea4880b38546878e1109fa1b8c7074075818e03b403a8da1080a4a046d24405818e03b40738d0701de36d43718db100ea4f9c6ce93651b8216d46d38689060e0d7c5f38dab080a11045e84689818e03b40738d0701de36d43718db100ea4f9c6ce93651b8216d46d080c100164b4c6d386ab060e36f40de8d4f020e1a246cb81dd04e24b42344c063007a075c344824a818f01d400580e11c16031c6c392051d664faa68dc3070311031e68d8e0b001601d49f392d3033e038403180c7037e06f496a93651cea481493b94190da21edc35880cf27824e3c1838be7255e17746e05419830a061c08383071ac149de07080751c1606fc96a800b27ce4b4c0cf806325e649dc06752eb8816104a063c07527ce4bac9b280e11c164b5494f828d018e505e9408e06a5d74d9403a80c71c164bac68d800b27ce4b4c0cf8063019e505c94081bb253e002c03a93e725a6067c03180cf0d621edc3a88d1b2842508c90294190022041c2098d68a8333694005807527ce4b4c0cf8063019e1acc3d386c72831508e7058e48a84301d4a0fd3e71c0d505e35887b70ea21b44969819f030e0614008940d060e397c737920508263982a06ce092673507470a46a58cda1a92938d271258f35bc27e8d689a37382c03a819f01c24b1c0df81bd25aa346c9ef8e75240a3acc9c7830727824abc99c53c19aea11746b452af80c64aba73ac1bd037e382c005807527ce4b4c0cf80631b5e359c9e0810702b239d29efd3e71c1a3acc97952d5a5aa0a2c1468e5f1d6639ba96ad3e71c12383475993ac9a374b1c0de81bf1c16002c03a93e725a6067c0708063019e1ac43db86d10dee4f049028eb324ee346c0c1800f020e092c96a8d749a374b1c93b86b30f4e1b1c0df850d033e06041838d1b1b4d49de35987a70d8e1abc3da86d9037e01d49f38e0924ee36729e0cd671c1a397c08393dea6734f046e046818f4e1a02979d35708ba3862978d3ad28414b1e705800b00ea4f9c969819f00c6397497592f103824bcc94f828d019e1abc35987b50f4e1b6436393391ade4b1c6de533980ea4f9c7058e5d00164bc40e092f3253e0a3497592d3033e13f4a0692051b624ce46b4540d9c16002c03a93e725a6067c6d78d672673056494d52f3818e01d400581c12502382c0708eb31c914bc603a8e0b25d64f9c72e800b25a6067c03181bb25220c1c14580cf0d621edc36886f726ca060c007824b25e23a2c75a92050d494bc670584fd0cda49a2975c0e10bca5094745933924d54a4672f8e69240a13f47304e5da6ae13f470a4e0b801601d49f392d3033e018c9b292f11c16364c6be9417051a033a705d40d26ca01d49f392eb1c162f9c94881bf1c1239bc72e85b51cc14a46979939a9c174bac979940d033e018c70581bf272e4abc6b04e0ba5e64bc49b2800b00ea4f9c969819f00c6070494f9291019e0a3470581071aad4bae979940d25e24d94005807527ce4b4c0cf8063283e4bac067942327354bae979940d018e002c03a93e725a6067c35887b70da2061408392eb1ac1507e979940d25e24d94005807527ce4b4c0cf80630302507c0678e0b284706fca10ce09051a39ba705c07527ce002c0cf80e101b2018c0e0929f051a36746ab8e1509fa504470786c908421e441ad83670e8e0edc1e88e0aa83f50340cf86b30f4e1b1c948850d037e4e5c68dd4111a354a4635987a70d8e1abc3da86d925e6031c03a800b033e018c0e092811b4a4a44963c15903924b1c9b35291a5e64bc403a80e101ba03646b784fd1ad2108494883671ac54bcea0692f126ca002c03a93e725a6067c03181330376346c7048e6f051a033c35887b70ea239749798e609cbb002c03a93e725a64bc40cf8063281a4d947378e09051a033c07080dd01b2108494883671cb95066a088d5ea81b01d49b2800b27ce4b4c978819f00c64eb4067940d282f4bc49b280750016038406e80d927d6108494883671b095036005807527ce4b4c978819f00c64d949d680cf0d661e9c36386af0f6a1b64a06800b00ea4f9c96992f1033e018c9b293ad019e1ac43db86f70da2031c06a83070306003c12282570535504e0aa8136a823018c0ac8136a81b38646ce9277276d501606a829aa7f708cc14b82bd06720caa9f5c07527ce002c9eac1f327a74dfc6c944138b6a104a93bc00b00ea4f9c6be819f00c606f46ab815926ce49dc18d81c8a76f19b470a53ad851650429cfc50d27370ecc304861309b14a4635987a70e8a0d6c019806307a24a441dc53598cb6066297ec2bd04594bc69b2807527ce002c0cf806308c2117c6c98e19253e3ad473781bd060e37049578d74a5df108470752eba502357a960d3450eb9031e03a92c11c4208040638e3aa4c716d4931440b85160c1c00880130312102c12552c19c76002c6bf807527ce3814183819f00c6031c71f8da10cda38dc0de8d5b255f056493b468380c61a0a939c68d077549c60838182a4d7481474b526389f22f9a740c7a725dd377e0ac93668d731ae474884591d35346e73481bd1ac11c9635780ce80eb03842f280748d3f38ec2c28e2888c70c1c5f040758d3e06ec03a821984320a441498dec843338041478e6e80eb1c9434f81bb0432002c0cf80d900c601d47008d931b8239bc75a926b012a) (q (ReplayFast.packedGroup 6 0x1acc3d387450d621edc18384f928ba516c1db545d87ae3a52a2dc6d1012a00440c1545981ae0a6aa2ad327262517a60319453076e0ef41eb85750bd23abaa29c46908ee3a92a1cc06328a54bce0d58021012a4bcc050846f084200cca1c8255080205ec32d935708a63844a23c6e3033150e623780a1084200cc12a846f014210841ad840100c64d5ca2a87450f4e1acc067941927594bce010800b26f6511ca1c84610d7211749798071013e513c7165439a88e0a4c0d58021012a018c06786b30f4e1d14363943927ce383ca2b8e139c1a13346ab8107026e05747095457a7ce0d8ca2ac063076e0f5c709545387aa0edaa1cd447052602540d58063019e1acc3d386c7004250f4685943928a213e474184cd1cf635a2a28c0631be213346aa8107026e05746fc540380c6500c71a8d5b02ba04eaa1cc293035634b6716809500c6033c35987a70e8a0d8c69683b707ae37e2696c36300c6033c35987a70e8a50e2685c09f012a018c06780210016098c9f8825104aa095c01281d31a1634b4a27c65708e6145c071944d81fa14e2696c6af0f6a1a8c04a8dd31a3a00f40524d0b812a018c06786af0f6a1a8c685803d1a5a37460318577046a1a6a685c6af0f6a1a8c04a8dd11a1550f614980950356018c06786b30f4e1d147078de126023834266943ca603018c980544780424dec18c86150c12386474d809f259a3804a2386b9081213341778d752726041c160944b844e3702a23ce19013e4b347008319043206ac04a8063019e1acc3d38745288e3a442668e7b1ae9511e1b1944728930f5c757544780c60edaa22c6b30f4e1b9c35787b50d2e386404f92cd1c020c6410c800b00c60c8411a81d5271a09541108151004a00bc15e82c1029e35d2a21c28f1bc950f673d8d56818f4e040634e7b820e101616092da8043008427a943d080a1aac73486b7a5c238da355c6ab012a06ac18386b68d57039c07786aa8d6f38dc9028e7b1d6a3a2c230828d00c6033c35987a70e8a1adc03786b10f6e1bdc005942b1d3e510c33d8575045e074c2ec824aa8870a3400985cd04951ade75a8e8b08c2018c6fd85770775101601084f51d6a50f49028e8b08c2025470a84050d6e39a40d59442880b1014a1e5443a88638da73dd2051d160f441ea8e7b239a3a7aa21d2051d160284005807528560f5474f54419bf63ad430886091d16167ca1fc57717e150f627a84f91d2d4b8600592e106651ade04a800b00c6027c9668dfb04aa0cdc14881d303be0af46ed823504421bac3ba86b7019e50ee0d08dbca87315dc1de54218b965082a1bd42b1b6950d672f8333068a3922a19c00b284f37b4a138332a8630af419b542b814250aaa17c367285b03d4226542b88ca03f473ace75084150a619b82e309b1509e1a28de89cdf4a7c73744058142002c07280e701de101412a802501c6119471893f11a414fae01c80a8a6eb03b46d8536f88ce49b2968c0d7053d4aa672583451c590086a0c9381004217920bec45100c60d8c0be467b80c605f61ea83b88043008474b8e9f01b611d4745836307aa4b44734817d1c2a19ec9b792d88cf7002c19b83d500423a5c1b1845100c619ec95452e1868a395233dc2bd1d2e1144077809500c61d143a387a70f221acc36480cf051237ec1718dbd1bbe4b1a0bec00b066e0af474f80ef012a018c96682551bf6074c0ef8ddb046a00f403f86970f6a19ec00a817d25c14b4601084751d160f541b180db08a203bc04a8063035601d470a828b019e1acc3d3874525530ee493bc5750bc501d603192cd04aa37ec0ef828f00ea376a010c5e5004213f4304861308ea11c49f584d880434e040104e0b813e095401292d080435064705828b26ea13f40d68021012a018c9638e93020e03bc22a92a89c1713f40d6809524ee382c0508471004e10829bad38126e94b4632d8659013e094412a80e303be4b429bac06d0042382c145941909fa06b404a80631d2603bc22a80cf0d661e9c3a293750bd215d4a138e830b0a3a62a13c4552843018c1ea83baa6eb025427e8e9301de06b40318455019e1acc3d387450d621edc36884751d060f540c192ef80220eda705c4fd035a025493b92af1c164d5a93bce931c1e115404f92cd04aa031c0e981df24ed00860bf8181284200846b7800b26ea39a419b8333057a0ce41138dbc9ceb009c0714021a832008427e94210302002c9638e61066e0ccc15e8339044e36c2010c4fd060e39d40128021004e037c12a92eea84306040bf942126ea39a49b7d36f1ca94b8674f809508a2509c70a828925c1509e0bd865b1c6e508e9f88198a6eb02541838e15013e4b3495782551bf63a5c0e981df051e376c11a803d26ea4e0474f537580c603bc228869b019e15d435885e90f6e11d433f93751d1550860368e7509fa4faca0cc4710bc94fae730936f1c9539d627e817f012a0c1c73a8e5d013e4b3412a81d303be4abc741927708ce1792968c0f7050d4abe04f8255006611c4210527780c63a0c7498df31baa11d40778455051e08d42f485750d3539d6183817f1c174e0422f84fd012a002c32c80c7014211c420e842100660d9c22680e304aa03d470240c780c636c47078e9301da027c966825507aa37cc0ef828f1baa01d60678235007a1acc9a2807e8017038400580c701ce03bc03a8d051b16) (ReplayFast.packedGroup 6 0x9441db8d0d04ae1d2c21493c927d5100e03186b10d661edc3d386d10e8a0edc0c0c1ab00420254008836303120c1c063402180160084201818101ca03b407380ef1b4e36846838333013636d41a284690eb1060601084170302399c9bd82008303105c010800b0302145c0bd865b23ba03f4a2a9466882f105c010817b289a4bcc6858e29099a4cac97b946aa8db1b640e7546b812a018c06786b30f4e1b1c6d08d5b020e5042979d2f30042002c0c0817b0cb6509c07e8333068a499ca2dc0e328ab026c0cc52f3a89a172420b84031cbe4bcc902938ea89b060420194398bca39ba733c021080606040058517082e14640398e5f1cce369c26693cd034235840839411254b4a9436152f384324bcaa13d1dd0a2d4bce20b80210806025403186f99cbe13346b08e67020e06a40ae9298882f060420184170df2105c0c08403012a018c9798e6f08c21a2468587450f4e1acc06781a11b414bce0c085e48df3179437c44178766008400581810a2e100c04a80630c12184c20b92530bca39bc35c9313051a50d4067942725e63982a1ac17b03424cac6d3943385c60cdaa13c36300de002c03186570d661e9c3a283bd0aea08bc015944d28cd4c4e9f386090c263824979c33705c61352955c0f528cd105e0c08403012a002c03185e51cde118420b92ab0d121d143d386b3019e068497994371b614bce20181810bca39bc23080950016105c95580630d121d143d386b3019e05fc0d0817b0cb61004a2d92f328591a2623083b300c61a241ad836326024c9ca2e83baa603028421052ab851a0a4410c83331bc237d41a2809f01fa1d6693380e28d13118403183b7077a0f5c2bb8df8882f100c0c085e51cde1184010800b0a2e146404a806307aa4aac20b86890aee1d6414680cf0342366a344c0630302008400585170a32100c1d985e51cde0f54955841708c21824308859f012a1a24989475987664c9c2bb80a1084237840198254882f11841d986af0d661ed43d387590e8a12141db83bb08460d6c20b9326a5570f5420183b30302179473784610c1218442cf809500c60d8c1db87450f4e1acc696868982fe033c14894328303008423981811c52002c201802108e650d40c0c02108d20604718800b0806008423481811cc60ccc1a28e4e8303100c010847703021a2437cc2011c411a2601084770302100c7378689051a11bc239844f012a018c30886090b3e38b437c80cf02fe34b62e993128df31acc3d3874504930f5403193008303100c010846f1a5a060473092811c9506060c08d2d0806008423b8e6f0d120a341ea844f01ae037c04a806306c616d4124822f03a6092c95586f8849315d40be874305361edc12b86f704910606696802108de100c0058181284e398419b8333057a0b8c19c94319b62089c6b45427889e0254201802108ee39bc344828d00c605fca0bc0cf0d661e9c3a283d526030d8c1db4d2d88060084344846f001634b49808e6106660d147255301804211dc30484730c22167c2018e6f001616d45f88577284d34b6201802108ee39bc344828d08de113c04a800b00c605fc06786b30f4e1d14373943303b215dc0be822928623982344c02108ee100c3448d2d27ce08047044d2d804211dc34484031cde11bc239844f0c2218242cf8d2d02fe4c4c2bb8de49a5b34b4685c2911bc91a26201868927ce505c70446898806008423b8e6f08de11cc234844f012a018c30886090b3e1a24a2a93311a164fc46f0829126024d7c3464d0b9a16068468353318cb2028c214844917a217645e746898806113c04a800b02fe4cc43448d0b27e2382419983451c0d342e201802108ee39bc2278d0f1a163432998c403004211dc737846f089e383c6f98d0b8522342a344c03906c610a405386a70f4e1d14a1c44038042002c30a86090632100c07280ed01ce03bc6d0942d060e341c04d86891152519c9988db11b5e366c26685e505de353c6e09469858239e62da8b4e915311a42398e848d13100c07680e701de341c04d8da1285a0c1c072800b00e6184430483b31cf2519c2f2945b0d12167c371841d1bea10f42bb88a907f62f12a33c06f01c539e6010846f1cf1516e1d986110c1217942cf8db11b82366c2da943ea85b36749f88d06a3bf34849f88e109a4f38649f88d269cf3100c077802108d213e47494403880639e48ef802108de1794237840102f6196c934845726624bce0518198a3bf39e4010840325e60a2c23091df08de17928efc0a1004211bc005841d012a05ec32d91df03314d4e1ed8484a4a702842108367004e107432c942b285a038a73cc40301420084237842106ce48140058517083a108c1ad92f3051602540d58063019e1abc3da87590d661e9c3a28e790d4614649a98e8907be121273cc063076e22a61eb83d11cf1100e97983070356008404a806328b6519c2018e83099a35a474a810702ba494a0c1c6c70f4e1b4c0c1440380424bcca2d800b089e145c183845d08a2100c2048bd1115222b42f28ea50922038aa33c3b308b2114c35c93811d2551969a381cea8b74bcc14581ab0042025403180cf0d661e9c363945b09f23a0c2668d69020e04dc0ae8e94a8c3018ca308107026e057475754638d3e1782a30ce91099a35d273dc1ab012a39eaa2fc47308ee3a42a2dd2f3051602540d58063019e))) (q (ReplayFast.packedGroup 6 0x32b412183291c11031e93b86b30f4e1d1435887b70da205f433d81811cc101d600586150c1201d41998337068a0bac063844f0d86179494f942508c21174990942b0d72133474b46c3889e11ec22994271aa5031e03a800b06660d149338021018e1b0c47a8df501fa50ac2f280e31be64a7c04f88f70b6a378247ac0750042031c36185e5253e002c199834524ce23d47248e4f240a03f472580e3013e23dc2da8e0691eb1b0c063807500160ccc1a292670042184430483b30bca4a7c2cf85771c9e23d407e80e28d87031c03a800b08f6509c18c94390e9611ec32b85370d864b823a5c00b06660d146d246c38042149473940c780ea002c1998345018e06846d240c7818e01d494f800b06660d146f4800b00ea0ccc1a28339012a018c14880cf0d5e1ed46d286d91ca60722063c00b00ea0ccc1a2846b1c9e01d423b86c308ea002c1998345018e3922361c1ad2875031e03a800b06660d146f4807508e2002c1998345012a031c14492771c960d8c0be800b06660d1401080950e861edc3a8840d0852381c9f88d16818f002c19b82bd00c6033c35987a70e8a1b9c93b867b002608a203ac075018e398c07e802100161b0c2f28e6f0e96397c03892051ccf39840718dd5813e4ee447b474b9cde4bbc6f646c380ea031c7318ded00421844304846708d6397c2cf8d0d1cdd031e03a80210016185430481ab018e113c3a585170bca14646ea8dfb240a133417793c1063a1b0c99d82c125651b0e03994611d5e1b0c9e68dc10f6a51b26fdc17b0cb61ae4a238e849bab002c1d984610d7250ac752474b8d4a509475a846108ba49ac73346a5889e1792063c1ab00ea025403180c70d4a179410c80cf0d661e9c3a286c70e961a24a2880c700ea1a940d5809500c6002c01085e50432033c35987a70e8a1b1c3a586890d5e1ed436c85170a3201cc30a86091cf6375426682ef1a9e4f0c18e81ce9bab36bc7448dd382ca072a3a5c06328c251243a546a580421844304846908e611dca2988a924e637d2063c0c70bca37ec0d5809500c601d406385e50432033c0108dd3240a375498383070d4a2f9a983c071001619b474f8e1501fa341a6eac1ab012a018c06786b10f6e1b4401093c89ba7008430886090b3e399ca268d0d8aee3752063c075018e08646868e6708ce3a7c3368ea49a1b184430483b30b3e37ec0d5809500c6033c35987a70dce036c01086f90aee2f9418383270cda385498382288df34dbc75240c7835601d404a806308e211ac23a8e931bea3a141b1828f019e1acc3d3874524ee0ef203acd0d018e37b403a8021012a018c6e985e5043239bc37c92ef8c2218241d992738aee167c6eac5cd196d374e010809508e611dc2378e5f1cde39842bb836302fa3aa43a18d458f6e1d42063c0c71a1b113c229845708a2179493440c780ea11ec0058657018e4ed2683c09f01c51a0e050841c8493018c1ea874a818f06ac03a809500c611cc23b846f0432033c35987a70e8a031c6f882491be5031e04a81ab00c6033c35887b70ea21bdc35787b50d4611bc23980db0042031c1ea945f1d063434208840d0b6a00146a240c7812a06ac03180cf0d621edc3a886f70da21abc3da869708ee11cc2378021018e3a0c6868d070819031e04a81ab00c6033c35987a70e8a1ac43db86d10042031c18385d1a5de0622063c0950356018c06786b30f4e1d14a22943d0aee098c341817d046a375203ac021012a018c06380751aa6374c7348e5f035a481473085e5043239bc06786b10f6e1b443a885d11d51354e22a84511aa5374e03a80c70bca086473380950356018c06786b10f6e1b440d58021012a49cc97992050d621edc3a88021012a51143368dd280eb031c010809500c6036c22780751cd2397c0d6920508ea398410c8e6f019e1abc35887b50f6e1a8c3a88ea9000a5154704946b8b6a109c2085455a7e2094468c8257085202a2754c413081a382421493f11a31374e74b8e15081a4fc42148d2280eb031c03180211ba6113c04a81ab0432033ca268e6700ea0f7c3368ea89bf737ec3368e0080eb49cc03a544d8d621edc36881ab004202549e4d44525e70c1c0c34075a40a1ac43db8751004201d4a22830707822efa03ac1ab089e036c01080950cda01d474b84131c2949ce35887b70da206ac2e8c021012a1742739c5cd1959399e745866d1d21374e0d5844f01b6025423884751d0637c414780cf0d5e1ac43da87b70d461b4437b87511a1a1034002840b1a8b38349f882511a3a095c0544d0d851e035c06d8095084610942148e731a3a4fc402c8e0d1a8a02ea683c1ab012a018c002840b00fe383411a82631ba5031e04a806308a60f5406385e50432343473481ad1a0d343606385e504320f54229809500c606ac683c0cf0d661e9c3a2874a8eb337849f88d0c88c711ec32b853700423ad46e094450a4a118a3a5c3b3076e0eec1ad836326024c9c74d40c787aa114c04a8063018e39a46f681ad0e9639bc10c857724e51d2e2298021012a018c2388e6106c61d2c93b817c8e971d0c3a287b70f4e1d44359840d019e10a414484179a324fc470440c788a6025403181ab018e086406786b30f4e1d1435887b70da206ac1ea84530042025403185d1076d031e23881ab01b60f54229809500c6100c067828b051e031c6f0836327e2) (q (ReplayFast.packedGroup 6 0x4f9c19440c780ea100c063809500c6086412480cf03563882124c6b30f4e1d14124468b9c42177e71f85d18cda38da201c0c70bc9062604a806300ea503c06786b30f4e1d1435887b70da208f401093e90ba1031e03a802103124f9c063820106534fa468b8e3e818f06240058477018e1b0ca1992d8818f11dc0c483b300161824309942908e201d404a80630652503c06380ce865306249f3832883130f541d980750042184430481890b3e342c2ef81ab035a39bc7108de51c6e100c2bb846f196e16d4716440380c637949fe84030aee08d434545df80ea062468580950016018c06785df0d661e9c3738d1b066e085415e93511bc9346e03a81891a16177c11e802107661824308859f1bca4fa471f857717c9342e10c8d0b0429177e03a8189012a37949fe8e3f03aa37420c4c07508ee06240d68e36831301d42ef818911eb0a246f241898016062419984712552025403194168bbf11c41ea807500c6379471693fd06c600f411a807f0bbb1a5c3da8741076d100e0058337057a036c6f293fd046a4be20c4c47100ea38841ea8075012a018ca218188865301d470241898806033a03ac021001601d403793e70312113c19485df27be179447a8e6f08ba118c07e80e30bba23da47ad4250042002c69883071bf6227ca2745df8652113c1d9845908c650ac2f286b888c7494c7494329889e114c22b845124d23acc9298e82831301d40058463031201d49f3806f012a05ec00580630cb60ca42ef8333066e0ce415e82e31a36179494f8d53051a033c35987a70d8e23d407e945a9aa7367494a8d569a37025403186ab0d6e0a3406786b30f4e1b1c47a84671c0d23d60318db51bbe35aa2efc329031201d49f3806f0042025400580630bd2179496a80cf0d661e9c36388a91c2623d42ef48a99cc639bc07e942b1ccd177e2ef8e188bd322a42f486b70df219b469846f99cc6119c72f46b78bd23a942338e908d5738442338e0c8bd311ac23a8e84865301d404a800b076617a418c8337057a0ca42f2929f0df2041c989828d25b50ca62f4807500160cdc171818927ce008404a806306524a7c9cf86b708d211bc7088e93051a1aaa37cc5e900ea002c19b82e303124f9c010809500c635ac6ab942b051a35a4355c0cf1d5e351435843298766182430983288bd3062403a93e70042025400580630df2179497880cf0d621acc3db87a70ea21d146d28d531a361aac9298e5328ba0d8c75785e89aa70254031807527ce062437c85e525e2033c03780210016354c47ac307113e19b407180fd1d491be60c4807527ce025403186f911ea4bc40678e491cc611a47344e498d621edc3a8818911ea01d49f38021012a39cc355846908de514c7578e9291eb11dc2358e9e8df3062403a93e700420254005806311ea4bc406786b10f6e1d4437c8da59c12398c737942b1d5e398237cc50d031219b437c48f5812a11ac73188f51c21062603a800b0312118e0d594348313118c03a800b066e0b8c15e9281063206249f38da52871375629288f088c7062403a806f0042025400580631d524b5406786b30f4e1b1c23185e51c2639bc7348e5f240a513c6ea8e609c274f9c0378021001634c4a3092531c260c1c5f3889f0b6a513c7414e1380c6384a698ce8b1c2a3ad490283071a623a5a231c09500c6062403a8ea925aa033c35887b70ea24f9c0108e4908c6393a754c18900ea4f9c01080950016018c1ea85e525e2033c35887b70ea2346c7048e6f1d5e494c7304d1b8d661e9c3a286b10f6e1b4403a8021012a002c0319253076e394c0088d1a8d57008404a8eb51c2a1aac7578e9688c7143433684629c9306242f24727885223820c4c07527ce002c0c48319066e4a04a1a82bd05c61c9c7248da5253d381e6b38ddf1b5d369604a80631c0e0a3406786b30f4e1b1c6af936702b23692724c4751c913a263f881ce8e4f062403a800b066e0b8c15e8319286a025403183d50e4e4a7c9cf86b708de3a2414680cf0d661e9c3a286c71d513abe1b184129d530edc0088363027a35a2744c0752502507a393c613031201d4005833705c618241d9832988ee13620c4c189065206ac36184731cbd0ca60c4807527ce0ca49788021012a018c06786b10f6e1d443938e4f9c12397c737920528d63982393c07527ce0ca4978809500c6033c0c48021289a19b439383071a2f17345f347279c2a11cc7064189865201d4010809500c60f540c481ab03521b0c7378d6108de39841b18ea90ea61e9c3a28d16831301d49f3832925e2008404a8063019e393c35887b70ea206247348e6f08de39841b18ea8831301d49f3832925e2025403180cf0d6a1e4439386b30f4e1d1435887b70dee1b4472780d700de0084739830703120044007867b048a15d412b93fa9ce74f9c70a846f1ca71acc3d3874527ce515c7074e4f87aa0ca403a809500c6033c35987a70e8a393c9cf8d179a2e390a727c09500c6033c35887b70da200849798d538cda511268bc06f05ae08cc2ba83ba865301d49f38021012a018c23b84750d860ca472f8e0d11eb0c1c14580cf0d621edc36881868d8706ac0d68e68830311ec32b85250a6e0602194c47108ee01d49f3809500c60ca406380cf1b4e0a2c6ce432988f601d49f38021012a018c32b8537018e033c0c085251cd20a2c70a418197c2) (ReplayFast.packedGroup 6 0x3bc18485d1063a1d4c9f393ad0bba49bc0c5802f01fe04341178be5080248149ab8d671a7e025c0aa80cf196f08b435982bd1d012f969f3802108f607cc23c858b1c2e3ae42da8e988ea7008418485d1063a092410c87528ba3037c06d802103e6002ca2f944f08de17442da8e828ea703bc22780db0016018c2ee926f031600bc07f810d04aa1044200920526ae37c46b38d3f012e0b040aa92de8823113c01081f300c6104404b80cf0d661e9c36387530b6a37cc6b4889d1a811d4e0318d751a9622747004411889e036c0318073082237846ab80990582033c971934c8bbb03bc22780db004207cc0318d871b2648149bf8d8904c64fc412880991af2341412b80cf007a10a498a80a88613037c06d8249004207cc00585dd24de062c017810d04aa4eb4184822f0aea1d4c2378be507aa03bc22780db00c601d42088d691a82025c01d81551b711d4e12487530bb90c2606d800b031600bc12a810d01fe49bc01081f30ea611bc1848be5835e35d46b4868d8b6a355a184d3ad01de113c01081f300c61a3433e8097019e1acc3d386c70612018c2bb8d751a962276160934a8d1b03bc22780db00c601d474d8df3082235a46a081d9012e1a323a9d26f27351a36160815525b919f670c85771bc11776077844f004207cc0318d93052617749f392d326fe11bc18e80cf0d661e9c3a294208bbb00846c9829307aa03bc22781f31af615dc33e937f08de177233ec02100c6098c9f88d791a0a08d433e45dd8042364c3368d8e84930084005865b27021d2c1248d831cc602740c58023021a1a3401092411b060274005818b021a34f40aa938900c6113c23884751cc2397c1b185dc849309242f246f98cb2027404d80a11a0a11243938d8884934e0401086090c2611dc23a86f9049210162028d8a8df3008423b831d08ea113c06f80db27021d2c00580630ba2361c04b828b24de062c0678d6701fe04343598d3f0f4e055436381350df20b046f84249804211dc23a84710c12184c1248d89080b49bc26c4249880a4f9c0108477063a113c06f80db27021d2c0058063049249bc0c5802f01fe0434117857502fa01d43a3828b0f22355c69a86c92825092620293e7004211dc18e844f27021d2c6be828b049110160108477063a11c422780db27021d2c00587531be610446c4828f012e10123a9c02108ee0c7422780db00161d4c0c5802f04aa227414588a9851e378244ec36301320f549c0874b00c64ab23a9c02108ee0c7422793810e9635ec14782488ea302740c58023021a1a3634680e28e9703b40778db48df3008400580631b0e49bc0c58d67005e03fc0868d3f02aa4bf409a4405a4de062c6b480ff08091a3607a819c8bbb0f542ee807c8d174ac434b46898042002c6c18e090807027420145d18042002c6c384031c191046010800b1b12383c201d2fb03150c760d781b31ade49bc6c74249a4ee01d603180990d1a05f2010c07501da3684010807501da1d2a010c07501da3684201800b004201d407380ef04920c74a1585d11cde39842da8a3f012a008403a80c3080609242e88e6f01de002c208806f11521be4073831d2856398475787530f4e1d141b1806300ee0eda2e8c403060e002c010807501ce03bc124831d01ca104444f946708ce11a493644118806002c010807501ce03bc124831d0822346473786e31cc216d42098a3f08060924737800b004201d407380ef063a34643718e610b6a01dc62683eb1cd9104e6f68e6f0c2218242cf8e5f0aee32da208c403004201d4076830717ce1044902935d082200842018307082627e2231c79d0e6a1ccc19f44138016008403a80e701de092418e8077177e0fac75c44118042100c18382490c2218242cf8be5049200845f385d900ea03b46e0440380ea03b46d0807501ce03b4a16431d9c62398c75291df060e19b45f38e9f0b6a3a4c237846284934e0403a80ef01ce0394010800b1c62398c69091df060e026c44e80e3018f11dc23a926c80eb031c03a82490651086e18e821a86534bdc71f4309a67e38020c4c4230931031e06380750042002c7188189065238fc1008de5080638a497a84671c1638142da8be7147e0c2411a8e3b1c3a0fac626807913364da45968cbb278a0aca201c2011bca38fc32d86110c1219641d985770b3e32dc5f28a3d046a4ff411e85b5048238b455d86e305050ca60c48319018e01d471885c908d650e20c4c075004202540318e210356092471f8293019e1ac435987b70f4e1b4437b87510d8e062471492f506524f9c9758e048653388471f81ab080637920c4c0751c4206ac04a8063049238fc14980cf0d661e9c3a280c706524f9c0c443299c7e38c434584690d1109260638075270238c20c4ce0503120f5c71a40c780ea031c229845125e9085618382c1168d031e063807504920ca410082151c52342c04a817b00c6379420880cf035a4b3c2668e368823002c03186b10d661edc3d387510dce1044702809f04aa0cdc9fe81d3057a08d41104411a40a38b401080950b6a104c208835f08fe389471d83e718990ca603a8249018e008404a80631c4238a471f832903560a4c04f92cd019e379435987a70d8e100e2e884cd2805092606380751c5211d4a3140c780ea008430886090766100c0638201042a167c6868de4818f01d42018021018e))))) (q (q (q (ReplayFast.packedGroup 6 0x136211fc23f018e10142ed45e99cd2369c32b85371cc6149465644a39d6a195c2514405880a03e403682bf8cb649ec15f4421860e10842da866d2881108630486110b3e03e432b8eb509fa108420e84a38a6e128c75245dba7a6135a2e8c3cb25ad11e623c83b308ce174432b85370bb639a42eec4f91a61176e27e85e90946369c73785250b6a32b2251c3070cda2f842928dc088f3035c30886090b3e11e420e84a30ba3398474b85cf8cda3a6a251c4a31cd23ad418385b52881128e27e8421082616d473744218cda3ae220ec3f70b5a495c0454405801618443048cdd19d233cc68083070b6a2f9c8ec84cd0b3e50fc67840c7818e1792184ce9301e236c2161ce6301e2369a121c00b19b203c467a423f9c1e08fc70c845d1bc2019c0058cdf01f201b410092d30cb6367412180cf01d2343c02682bf832e09260b380868487386422e8de100ce1acc3d38745281a133470683630cfa0ef211fd3811c22002c66f80f91afa383c03686571b3a031c9bd80e30a6e385427e8dd48403080414582891bd908064548e08804313f472a400b80160924100824306660cdc19c82bd05c6008415f932b047e11bc2e842bf883a0086124824300160cdc16883330cb6195c1ac82bf0492090c005833705c60af4199833927ce1744010823f08ee4a7a15fc2490486002c19b82e327ce0b0a121c2490016090c05082bf031600c4210846f06660cdc19c82bd047d090e00582bf013a062c0178255057e49bc124824300424a7a0f9c7910d810086100802103e64d7c2da9362848709240058333066e0ce415e937b047f0274005818b01fe49bc100823f044e06c46de423f9a9e069c6b74201849208fc1218309080a50641004405849208fc121830900160cdc17182bd06660ce49f380a10d56062c25185d101fe11c42ee828d253d090e00580ed01de50dc2ed423f849200840f9800b0d4a4f9c199833706720af4171823f0e964dd42e7809d031603fc9c085dd0b6a4a7a11fc2490d4a002c19b82e305a20ccc9f3865b0cae1abc1ac82c3013a002c0c580ff04924db419b82bd06660ce401081f300e6196c32b85d11b1a1c542ee819d051a090c11f929f12ce24ac9c08477017214dc4b1937d12d10b0e20285e50c12184c23b82c28d5f0924352800b066e0b44199865b0cae1aac1ac84a3813a002c0c580ff005e092419b82e3057a0ccc19c93e700de018c2e88d8d0bba035c22780972542033c2518d4e8d570924352800b066e0b440108d808d4b092430a86090612173c93785db0d3727649c5834505d5173e07680211aed0c26124800b0c2a18241848333066e0ce415e85cf013a49bc0c582eb005e03fc1a2825511ea17722e7c24900160ccc01093991afd0c261848249004207cc34d85cf253d1a6e3528309857e0274005818b01fe00bc937824900c60ccc19b825506720af46c685dd012e033c35786b30f6a1e9c36c86c7039204d46a742bf857e0924010800b0c2a18241998337068a4e94175424984920c2471044a380c632da184c2490612107690280a10016182430982bf24de062c018842108de1362184c309083a4f9c12480210d1207ca20ec249057e49bc2518249083a4bd4184821904920afc1948099013a002c0c5810d01fe176c9378063019e1acc3d386c700c6356c69c889d1bc91a363468d748d1338b470285b51c7d128e0d781a51a9d0c2618485e1083a092434f441d876610749379246883b092415f4411a81e3812184c24908ee0afc93786090c260b0e23a84d8857f00846bf4249804207cc005806304920afc6c192411cde02740c593890062043469e81550586025c14685b51cc248142108e5f089e1194237874b1cc639a41ea81b11b710b0e34482bf8492002c32c8309057e4f9c2e88411080a11ec050841d084250bca3342bf8612008400582bf0586028490284211b0e00c40c542c3857e092410c83090016174401081f30016018c6c38d931af6362420280710132117404f826327e2513c6bc8d05063a075411a80e70b961a6a15fc24904320c24010800b00c61aac20080a1083a1084211803300620d6c1b3924f1b0a364c6bd9323007e0f4423083bd0e821d0c3a487b50f6e1dd439b867f0dd60e1c1c28255004207cc29e806325a635f40ec930526a2005411a82c3057e128c94146ab8766092410c86090c261aac93784d48d570ecc35c802100c6364c6bd8d89080a15dc1b18263077a35e43a481d5046a1dd437582228ba3196c3a8440580424f52184c24900420c242e8831d080a4f9c9d680df04924f9c208926f01b6002c0c5802f01fe113c11682bd0d5650ac3a58d6b1c22025c96d46ab81ae00840f9829f0672177435585b528611aaea258d748bbb355c1138d9c882300840f9800b1b16364ca15937e880b008418485d1063a036c12481f30016086420286b70bba49bc0c5802f01fe043412a86ab0b6a1044902942b1d091046208874b08ce3a0a2eecd8b08ce361a2e8c0db004207cc005846928a611bc6c58e93031616d401782551c21101630483b30612008400586130ba250ac20245d180420c74124821901b607cc00585d124de062c01780ff021a095420880ed26724d746e045d1889e036c01081f31b2635ec6c4937f0132098c9f882551af234140e980e71ba10c2622780df01b60924010800b00c6) (ReplayFast.packedGroup 6 0x60e0058cdf060e195c20e80c788ee4ed2010c0c701b2067c0108d831b1235ec04c8067051e4d942ed8d9304c64fc4128825508ba35e46828257003a010c0e0818301d235da0e0c00b19aa10b42148d8523a6362a010c0c701b2002c010823f19d20704704832104a9070611f86af271e39bc10c80c71bda4a34730800b19d200840cf80d501ba16d418e81c1272e104c1f686a500ce002c67480951a3203a406786b10f6e1bdc045824700a209646e74413818e08fc0108ded1cc21abc73785b50c124e3c10c928d00ce002c6748095033e038406a80dd01b2184432c82c3019e1ac43db86f7048e095c9ac804d01761be4223859706ca0fa41e4431d81aa06f42f4423f8042031c06c800b0c2a1824357823f19e637cc18e82ef1ad20b042098e0f04aa1c5474c44139d360c1c2e68b4e863b1abc11f8e9b063a031a11fc65b2846031c30a8609047e0bbc35782190042035406e84130d82108226bc5b527fd108620980d501ba18443049359009a1be42cb84d7060e34b475c423f8d5e008406380d5037a08fc98f867c847f031c0de86af00420ecc06a80d90cb6195c33e814d0842095411f8353053d108621085dd094713f433684a28d5f4d9406344d79c2236746f08d5708a203c473d44218cae14dc7088d9d1cba38542928b8b064e2f8220ec6570a6e002c8ec8cfb19ea336420bc52517c105fe5a78b47080e2d0a010c0c70042002c674865b1c86065c0b692e88043182406380e10bca18442cf86150d5e05fc06380e10bca182406a80dd0cb6185401082ef0842508c30486110b3e104c20b841d09ae37fa210c6090c22167c0058d01083a3ae2010c609018e03842f280dd01b2196c30a8657037a19f4210940d04aa08fc17383530042086a0bfc609018e03842f286110b3e18540bf86af9be63a6c993831d05de35a416085cd17450c760de866d1d2d05fe06380e10bca086430486110b3e067c30a817f05de4d6405193f1063a105c26b87590d570c1c93144d785821abc1838d56882f135c1838e788827002c66f83070d550c7635c80951c0235d47528dc10582041c10ac0f125b505fe06380e10bca086435c9309012a037406c865b0c2a182432b81bd0cfa1084a06826304aa08fc1738353043613f46ed8e9f1b7a4fc4691842901d6010c98b40c7801605fc04f8255042a335406387151b21031e0bf809f04aa0094005821519aa03e407180c71b2635ec6c48d8327e2185430886090cb2167c6c38577063a0bbc6a682c10826112433684691b1d0c7610a800b19aa05fc04f8255047e360210ac17f013e0954005821519d20c74190c7151cd90c760bf823d042a105c1318dcf008637b403380c7271e39bc7308095013e09540e98e5f06c615dc18e8d61020e005433f87b70e864bfa18ec609001633a40bf809f04aa00bc01293f10cb6185435b4215812a031c0bf809f04aa0094128825727e2098c0d5831d0dd60c8410a471581f2009400e86f987de022a10ac00b042a33ca375c0fd08ce038a190c17f013e0954012831d003a03e407183c1011508560058d0108ba33740338214847f03e411f431d83560254063821902fe027c12a802527e2185430486b9063a0bbc3758681064237cc6b48e931a3e03ac73d43218cb24fc4224809f04c6094412b8255012a1824308859f0d724c240e9823d06421be438a87591bea370c21480eb00864c5c6cd4715858235ac681832726611be69f8823d08261c543ac86f91be9104e2098b8e8e2b15dc7428d1d0df310a42ec8b7a88272e8c2038b78864302546ba8ea51a4e0c84748810708251bae04a81ab0c12184c26c831d8c12031c35c930902fe027c12a802f004a094412b93f104c6196c30a926d0d020c7435bc0f9047e0b9c0a7816703351a0607e846901c519f60058d0108f319b467d441386c6010c21480eb0152005434086a6863b002c10a8cf2847f009400e9348842b002c66e8cf519b633341478043085203ac0c1d3ef015105fe3088609030608542ed81ab03521b0c7308ded1c1239bc6b084cd0b6a167c72f84130aee05fc5f84215842a360c9bd831c842b4dec3614183a5a6002c32b823f042a176c33e86b700e2060c6748e611cde03e42da84790bd2145c36085388bd3002c67483b300e24a442f486c187da49ec045447980e211cc23c41838c2a18241778201060e060c6f98d691d36019c0ec810705822d3c2ec92970451060e18386150c120bbc0c184f917ce1a342da82c11c01060e1838869169e1a34083818302791ade11f92468d5f0b046b38d750d1a50fa355c00b19ba334ca348d008cfb08542ed86150c1208fc17782010016337c7048e0f1bc2355c70c806b01f20b0422e84d7276e39ec33e83ed1b3a03a468786a5809a022a33ec473284d135e30886091c1a167c33e84f9171d085630a8609047e0bbc00586592702085426b8d831b1233546bd8d4d1b1601ac07c82c1080a11d4071809b0d4a1be210ad381047e195c355840500e20ecc23a93b52702185430482ef0cb2085407c80e3013611243578e612522398c3938d188d5f0c1c436889f115a226c9638407058237ca10ac6150c120bbc0058cdd19a633a48ec82148d574e0430a860905de002c32c8cdf1c12383c6f08d5700d603e4160840508ea038c04d888f10fa1a96224840710e91016304861326f6)) (q (ReplayFast.packedGroup 6 0xc720e0c0c701f2102c0b681c106120c7632d8d42861301ac93786090c26022c0e9c3ed09a90706063840b02da03e4035926f02f607f430086090cae184c0e98421009a070417d864d0df213520e0c40b02a205b493782f7009a0c2474c868d035e385c2da8d4b06a204040e0430981f201ac04586010c22182432c86f907ea167c2b885aa83a7031c205816d01f24f6c21041c186420264346831d019e1acc3d386c7026a0b046f085b51c0105fe9c0802124de185430482ef018e03e4035817b03fa027432d865903824fc412a8449003a021c0ce93bf02da086c72584071abe0c240bf41c1804249bc30a860905de031c07c806b0cb6195c32c820103a607041a98297050a0634026817326b50c261608de882ff05fc5aa41c1818e03e414f80c7081605b40a8938124de0c8419c81c11be64d8c6d883091ad23a4c6a08e95058204042968e890269070606380f927020704035926f02f607f404e86590b6e128c026808b09ae02ec22383e90809135e07c806b009a022c20582f702da4e040bd81fd24de178c9ca83f50b4602e426b85d1080e173c1608df5084a37ba2e7cb9313ce2b6c2e78b8c8ba3195c29c86010c2612fc2e882c11bea34cc6fc8def096a31942968d9a8ba32b5c4f18b7d16ee173e31281ff2385135e32b85390c02184c25f8d6b1a9e34a46b68d630a5a12d42128c648947031c205816d0843196c0ce441d8372134a205c0f900d6196c0439275009e06720e9c1d300410c8603280671aa9074e9b293b0838301ac9378e0f1bc236749af8d571c22026403382c108a203c406786b30f4e1b1c37381c1026a05440a992ec8383019c07f800f249e08a4070871a818f05ec0fe926f013a002c66e8cf319b2334c14781a50582031c68085b519be0954017924f037211e2063c09900ce002c9c08cf50486114406786b30f4e1b9c93b822903a6076412a8cde804300849f380c70bb6178c2c38d908307002c67f81818b0e178a063c181018e38820c0c0c71c5a031c010806f030e070407d927b03060084063818703020704190927b0815105e0ee821088170c1c07d806f0c22182404583f70b2a34b471f432983ba083a190d3e71c090c76228845d1d49070601080c70cb6061c9f3818124f60c7403786150c120c840458087038213341e1823327660ba2190c65701aa035c9da41c1a7ce195c32d83551c0a01bc3048613010e13540b581470382396a18ece05094638da0c0d38100420c74063818703564f9c20892d30bca035c23b93591c0a0c84026823f0d621acc3db87a70da21bdc3a2840b0bc64f9c18e832100de15d42c381810796022a0c0c32907723a3a063c1810042002c0638ce8830306040058cf3018e00821a8d27d1b810606010818106a2031e07c93e700de196c30486570cb2184c14f829b06a6031c142804d24ea022c178816b0466104e1e184d486a34f9c0058d010d56337a0c0d37b03010ca622c84511d09092e0058cfe830300849f392d30016182430986c3049633a47308e091cd203e427e81811cde16d42f484ce830339a422d8da727ce4e0418e8e630586397c0c0852500d2094606786b50f221dcc288424b8042092c74b83290b9d092e01083510cfa03e414f80f90d864f9c969865b0cae19641a980c704960944142829a84a303e403786110c12013493a808b05e20fdc1f685950465092e12884131b7a03c4228824a84a33a7c2518e108497195c29b93ad04a2104c75a8e15060e16d40eb88a7254e092a209c4a328390d460108329863a49b2190c6570a6e01a47068e8b1d0a36bc183852511410c7623a8eb284a337146ed8d97060e13f420b40c780de014490382f124b9008606380211afd091602991ce818f031c0108e20838701ac028808a82ff0c7c0bf41c1860e135a0cfc4730b3d031e0108e2d033e195c32d802106aa185430480c7037a0bbc27c821a818f008406385de833f00847168021018e195ca2181ab012a002c6718de51b420ca471f806b0cda38dc0e1804d01e6070428b85390306182430984d50016338c026806b033e38720e0c0670016338c035846908e638c471481c106c615dc35987a70e8a022c1e583b88387019c0d580951a2603a406786b30f4e1d1473d8d5b099a4c0a063c0211c5a008406393650cb2196c04f825104aa077c14380250016070c23b80e301e6338a0e1c6570cb60d54005865719c6368471b80f309fa038c23585371c62149460e831f17c1031e9b280c683070fb404540c7804238b40108de50042031c03381832886195c32d835508d6145c9ac8e05060e03dc0058ce31b4238d4035804d048a0c8418e835103863874a00819f1ab50d462358bb7080e2eac220848d1c4a17845d483cf0d3d0c8630a860908b210247148bb7099a0bbc9c9431d8016338c03381ab012a033c73d86b10d66356c3db87a7099a1b4437b87451c52102c2e883b6848b013403586150c12086c177814726b5060e32b865b00420d540c39359009a01ac30a86091c6e13f40c1821b05de067e0b5935a830f002c67140c7818e00846f241838cb61854304865705ce0d4410d40c78042060ca21865726b2031c03381ab012a381418381d9047e1ac43db86d10dee091412b819f24e2061a11fce310383114406780f11b41067e02680f30136182432c861301764b5c22383e9099d) (q (ReplayFast.packedGroup 6 0x119c24b427984f609e43344347868e19a23d7c03307551e9e34e867d03951e9600283b68f47195421183868f3703c43cd479f896a04823cdc52d0f231b1c951478f82da4af23c4c1f300291e16012820a8427078c109478388ea0d941e4478185a60cc23bec35d07711dee22180ba8eeb06ec3b9c10b029d1dbe0d4810726810a0602080a484fb0a04333827c8edb0d941f383ac8ed70e5c2e092110ad51da62b383ac8ec3136c0e54759820e068435386a925ca19f409a81c9057a0ce419747578ace08323aac0f7088202ea3a9c36507591d46353874fa5ca4d023a6c36b06d218723a5c05704f6111405d474580f64a2c3274741809e4af239fc1590c9d1bee31d82ee85db18ec17342e585ca183c176413d820e04f2195c6fb28360caa39cc0e9262d1cd603891f480eb116403a473381de4d4a394c50d134d1c9e1478e7a8e4b024c9ee472380e2493238dc07124951c5e30f91fe818f068c06346f980e21be2375c0710dd51c460d194108cf7114c33d470781264faa382c28926391c0602d820a8def0f7c8fd407f80c601fa03dc06300f501f6031807c8103018c040422180ce0882054c0930151091e04b8246830b02540c243b980d20ee2052c0930149103e04c840e876f01a41db43bd80d20ef21ddc0690775089603382248453019c114422380ce088a09ec065027904e603281388277019409d413580ca04d2206c0990819029e04980a68157024c05546f38c3e47ba0c1c06d03051bbe3d787a28dcf1ebc3c146df8f5e1c5a36ac7af0ddd1b463d7877a8d9f1ee438046c98f4e1da235fc7a70d7d1b1e3da87248d871ed43a746c18e6a1cca35cc7350e451ade39a87108d6b1cd438346b38e6a1bca358c79b0f1d1abe3cd87848d571e6c3a646a58f361df2329c7bd0ca51a7e3de87888d371ef43c0450b8e52142a346c7290ed91a2639487608d0b1ca439f467f8f221daa33ec7910dbd19463db86508cab1edc39c45fd8f4a17f2329c79f0bf9142e3b7850a802b1a1400a46518cfe005215fc0ed00c60afa327c10700ca4b12326c0f3009a4af2300c631247917a6319923e8bc3187c32a40bb813602ea2b6c6210ad908b6037822c8837028420d441f8142107a118c06f046108be037822e846701bc119424d813e0932129c09f04a5177e30f864c897f188c25f43c980e20f220a7c06d029d02260358088811f01ac047456b8c4215aa2b9c6210ae515be310856e8ae318842b844c38c46130a25ec6230979130631184c0811701ac04545dd8c3e193a2edc61f0ca5174630f8650819f10040674255813e09522e7c00b268516de0b493f689af01448f144a381f61d5223cc00b1a0110860058cf8883b002c67a4411801633ca205c00b19e110260058cec880b002c66f43578016336a1a8c00b19a50d3e0058cd48643002c67442c38b8219a215fd3e300f50926220849884871c3c11fc79b0e09086e33c83132379086691986d4826f0d5c330834e819f008430a8609019e49bc34d40cf8042499409b80cf01f20084304861505d6499c15f42158e521d5a0c5c051240d060e0278248826f05fc067c021068a34ac19940878f6a1b3a010c021010e05fc06793d9249d033e937810d02e60862043c0871c42021c7168087019e00840c3818327b20084043865b27ce10440c3821902a2086c0d78065061201bc04e818b033a03fc079808b0796090c10a81370d921e4435a8747047e474c1f68dab1b5e0d7c1db424380de113c0714215810e061c10d81af00de0084184865b033a03cc045809d031603fc01780650132021c9f3841124de05ec30486131a72085434481fd057a031c36484d50f220fb435a823e842b01bc071822d08d60af410a8e308437021c1218020819f021c71080871c5a008493786150c120bbc32b865b010e0d5410d944302f607f419080990812061c0c1821902a2090c0d782c301aa03941a880ce85870084043926f0c2a182417786570cb60d540c3818304320544184806b0c02022c16183f70c9a0bea161d26f0642510c12181af047e0b0c0808d3886a349bc190809d031603fc161423f813208fa161c1af0d661e9c363813505823792121d26f1ab50866184806b0cb64ef20c1c10d02da4ba492740c78202054c09a4087818e00840c18e611c8605ec0058ce9061201bc07c808727ce38240e081fd045a16d40178e6f26ca493a0c1c0c727ce01bc010926f0cb6185430486570cb2060c1a982e9279e49749c24183818e01bc010926f0c12184c0c1822d005e080620e924e8307031c0c180f9061201bc04381c185e20a7a0c1c0c700de00840058cf3030634040e08479013a06e434041c180164f9c66f845d051649bc669806519b2069404c806f0486033c35887b70cfe002c9378cd300ca026404e866d19f606e4a27818b276233c407f810d19b60d8c66881d7008e00520bfc00b19cd031e01080c71cc2002c674830901f201ac32d808702fe4fc40ce816d1c8505fe0058ce9061201ac07c80870132369c0bd9241034649bc19086150c120bbc0fe82011c1216d473793811cc60b0c22880cf0d661e9c3638e4302a2068c0058ce902da501a063c02124de185430482ef018e0c2407c806b0cb6021c0bf93f1033a4efc14f417f804249bc30a860905de05fc10c865b0cae07041a980c7063b03e414f4309809e) (ReplayFast.packedGroup 6 0x1fb2917c0d3053d485603790c4a42308d484352078b8615ca8ffc2351ead47f6038806f23f7150c2cd509d80e201ac7998235213947d600b8025042147be06f80d3093947a634e874707aa0edc002807ca3c7185c30d81ee822f045c0878196a3c30d741e783b6a3bf12f409851d98772033411151d3809a03cc04451cfa3e60f2287fc475079143ee06b85e6a07310f47bfc367083504f60d4813c86eb12ac1ba861c9d730a241144eb581e6022a759c3a500b615c2757c5311b7246da754c3171d4b4eec0cc4e9f80da01ac0b84e9b80de08bc01580e28ecb1eac3bc85508ec7129431d861c8bef19e48fe4557809e023225cc6350b5a177a1d8c381076212e42fb85fb0aae38fc15a43b18ec61d9435286b707613a662fc82b69d2f0e0474ac53d0aa13a4e31d84d285733a4c35285530be617e415c86409d271c3c3d882b70bea1902748c5e3253d3a3e3ca85f09d1706640cb8055017539862a18e609d1318ec2674d638e1a1b446b182b49d0b17346b3c53d1ace16e2741c5cb0a8216e2740c3170b8a02e41414e7b871a0e7401a4e799e1a435c1e890d89ce7430c86d85b521c939b636887969cd319dc3794e678a86398e1e1859a8bbb19dc2ee4e618b4615aa72fc47f0bd539768d886709cab1adc3d986429ca71884727c5c30cd1392e04d809f050609f42e188ba9c93154c71fc6a50e1d104e31b84129c770a8c9974e378e1a4e4271ac327236538c612c8f7e9c5b1eac9189390901f38b40fb8205101d38b63fd81fb10b538a69c186409c4b14f42a94e21813600a400c809d0262066a70ec3151a99386600c8e178056082a709c03900f5384614f827c9c1b1ac439048cd8506034414f48c38a86187245dc0190056084244bc8970c8122de90a87c0916b0b1c44bc6930f65224e26b835890e700e403e93d70e0d21b6436802901b2053c099809b013a233444988b5112e21ca45ac0d901360274197887f862a0662439c87310fb0c541a948798cce066243ac3171a9921ce706921d10e621d445d84dd09c2230c45a8539091a22fc28188b690eb18a4154831b058e1b7c9174873a43a21e426e84e110fe21cc29c848d10fa140c43a4e0d813e027481c90ff060e452a449c02901b2053c466886d1a9a198418b8315065e224a466c09b013a05a40ca4893813e382444988cd108e0c6c87d82411215353604d809d033121b601480d9029e026c04e8e0b02d221b44588e09112f19840cc486d813602740cc8e0b109a21b431482a3023a04cc18a82b5112e1c243898d4c9c17026c04e81949c1318cc2e84e0781a20a6a702c6330cee1742700c1e5045d37fe02c80ba9bf728c4510837f142932de0a384a5097a134c26a8473196d37e60f581ed0c3932de1b28cb69beb057409d4df381ea099405d4df18c5619c26f7d15307b6459a6f6c4670931379602880889bc315646efd1c10c81376e1df80349b7301b46dc4dd58a7a155a6e8c5ed1b9f1a443d84dc386c611641eb8d0b9a160eda6e0c6751b7b18cc17c85d09b7301c4268468b88a60f5434583ba9b6b00e421480a69b63016c098479f80921e7a6d7c3dd1b5712d427846bd87ba12d403e86bd0241369e08b924e9b4b019494c4da180be00d26cec5490c7218726cdc0d7045e007404548a588da22926cbc1a325ce04ea6c8c5f30cdd363e07a80ba8e5f1c343974d8d864e48ea6c5c0b9033936066c083589b0b174c2f64d838ba6120c24f4d818d0214e26bfc53b0aa535e62bd869b0eed35de0af8f3a9aeb19dc3344d6f8b9a19c26b6c6750de535ae2d386f29ad312f430b856a9a4f123429c48ed81ee126a452c36d0791217e476811d10be229438493351a4d22969d488a49acf1544368878c87630adc2fc8556874f0e9c00f83b091e703dc05d48ed9a8623b428088f29ac717e42a84d61863e0c3a6afc093012e097a174c63b05d1356e1cc84c29aab19e42984d538a1a19ba6a7c2a31a9b0c8c1634d43894a12fa6a0c39f0ae11c7e38f870d275116f62e685bc9a7f18ec0a384d29a7b151c01a42c38c420b0a69cc3790aa134d609784c09a67151c2a280349a4f025404b8d269a632e9c19e4d2d825612fa694c3990979349e452885f1a470a941884d1f8132025c68f4d21a7061e3268fc53d0b7d347600d820a9a371a0c98083670899346602d82109a2f4c943a1468b8d1601fa689c04100ca03a405280c714ca1a8a687c6210421343601f83d10772342e345807c9a0b340c89783dd224d340e1e883d7225134062e2844a99ff035c2f248ad814a22b40e54cfb81f233e602991e099eb06d4679c169029d33c60d782c1026933b625f83ae99d303ac02284330151339e07e829a99c702e40cc4cdf807a01fa1b8c54d0c390dbe1b8836f0c3933761a28ccc99b71d341d44cd988ce0f2266ac4a509791dee13b877a99a70c5c14b4cd183aa4e34110d2890441229e4538224999b03f414f4cb787ce0f225f8c06d0376038a5f2c5670b652eae1a5866897274f5c0534b7d837a053a5aac0f90f1f013c3c74b4f81fa12625a1c3490cd11a060df868095af06fc8f649e3894a1c624d3c52d090925a61ae83b691eb072c05388ada64a1b6a454c4770bcd229e98583ba91431afc353489d854a0c2a447c433014d21a607d91e88f7b29943b747b985661ede918872d06751ed629681ca84f7)))) (q (q (ReplayFast.packedGroup 6 0x4c941e580df01a63e240c480a68f0b005c3c2507781a62eac14b4f898cca199c038806b08163e2483b8f80a3171464677834b02be03b40e54cef80e201ac1a58f3319de3d32777c09703b2194276cc0e9014d33be77784af00e201ac25a8f3f07963b64038806b19de102c79e8f229ddf01ac038806d1dde055c08e914f82e2350c3f1513d80820482369c6bf0da544e600b802504f2082a898c04101d22282897c617098143a606f80d30886126285acdcf0bd541de5d58ccc8f4f05643d34fdb8a8615aa7e9c7b10c893cf69178bab869a2eaa798c345245d3c962e985789dab0f5c1e78f3086970d2c2868db89a07037433c8334904b19e429a473980e2209439c83d710530f548b34739a2b21c9e1ef91568a5f0f5c1ea91a28697495c393852f06961ce429c83cb07a20f5c414852f0016034c6818cd30cd20c5c18a829c9a0720a406f80d322a6333479e84988e731c9c1a58d030e4e0d2c1eb913f0e4e0d2c1eb806d20021ce4393834b07ae4ab40378025219e417494d80ed02b2068c76a90928f4f1e9c03d4ef5840a3a1e15d8e779c7e1562414cfdf1ced0d2e92b87270a5e14e4038834b10524662738c289263120a6393806d00e20d2c80d92570e7241dc0ac80ed1d0e01bc87491590a5e002c95680251ce220a49c690b50e02346468285c31e4a19a2414c06d00e2406c83b81a302b203b44144e7180da01c41a5901b0e721c9c83b81a302b203b403790e9255a009494d90b5271a20a634e867d039e0ce4666912e86971ce439383cb00e201b403583dd06964a5c8a78177249620a406f80d309310d2e39383dd24ae14bc1e580711ce20d2c8c54cd381be034c7ed434b80e23a3400580df01a644cc24c843f0cd20d2c6694cd1846a334265bc63b196d39c639383dd24ae14bc00583cb01be034c03884991dea39c46828ccd1e7b0d2c8de829a9deb034c1e580df0932108c92b87390e4e14bc0128fdf253610fc220800b0cd20c54038806f00da48bc8658fff20b63e04846815d01da00e45c9938c8a5f01c433c8ef51e7a14bc66691309e7b01c4917912d07be44ba77ac67907aa0f5c77a852f245e44e277ad13d23411c9e92b807100d61c9c77a85390cf248bc7914ef59dea14e40358679245e3ca277ac06b07a614e433c922f1e4d33ae91b9248904b01c40358f331e6e0f4c79a4727a4ae36e4038806f00da01ac29787271e663c3479b8177249a38243fa8625249213843d487e323624a6433785770fd91c9e1e580df01a6126492b8db90e4e2094038806b19ee33bc1e78cea904b14bc78b80d300d6209477a86690b8a0a6c7944ef580d63c9479448258a5e3c5c038806b104a3bd48ed8f231e4b0d2c6664ef580d601c406985c505363c8a412c0d300d60f3c41286690b8a0a6c790482580d6034c18b8315053a3c82393d2571b7210fc1e58fdf0e4e2094069829f00d63caa412c06b1e2e476c1a58f2a8e4f0f2c7ef843f088210dc92b87391b7201c4037806d00d6209478b91db06820d2c0c78f1f1e463c2c77c8ee71e4a3af477a845901d21c9a78bc06b1fa6061a41ed32d2431209639c83cb1fbe10fc92b8db9086e4b148ed8ccd004a4a6c220882490530e7c94c8fa10b51209606f806b004a0c5c12985e5104a3af478282591e2d209606e833300d6209441e8829063e173479e52c581ba0ccc0104fdf804e005c311862107593f6e21f84989fab008c00b8fd49fb3034c14d4fd58c4604c27e9c0df00de01ac01393011e23033c2084edb9caa4ea276cc027002e0eb42e083a89daf41941ea90629dab1e9c9c64ed18f5648c490c4ecd858245ea763c07100de43a478890e69d77465c1ef91988e731ce4038806b1dae3aec7ec83df1fb51f966a187e30a021f9275dc06b00e21ce476b83cb1fb60f747e98027002e350c75d473987961ce41e883d707aa350c7ef8027002e3f5475dc3a908824a040ca473980d63b4496283d3079e3b6c76f8ed51d9a01ac1e58061004e005c6a191cd0ed20ea47648ed91d96108c22092810132116475d87391d8d4b160358edc9d9b01ac0378ecd01a60a3c76993f31d9d4ace3a3930d23ee4c440049340a55b146492b52a98a8615b239cc0430e714a9e30b860b09a94a8e2d985b10a8615c2950c53b0aa14a6e2b38d18a53318dc931459da4620aea2ccc59d0c16166294bd16d07ae456a8a8d15707a245428f7c3cb23dd1da601380170ed148569089214a3eb159c8fa4fa980e201b47f781551f514a56312866e84eb09d414b529185820a3c6cb528d8b8a02e4226528383524a6a940c0dd0046493a475c2050ab1228605388a10241201e4758806a4fb0f541ed914ea4f71a5c95883b69a2f345c05345dd8c6a0bcc2ee4e4f9c9e084293bc4830fcd1ee615187b89a1b0d74686527580e201bc8654f1180e201bc03583d307be3c42939c07100da1352938c2351e5149b66bf926b9c7e0aca934c31905dd499e7fa8f0702b2411a932c1631f5d3e8631992629dcb01bc036806b24ca3b940b18fa0a4cb01bc035815d02ae3b32931c07100da497625284d491d723ac10e8876a27b333489e52338f9248cc3ea52579b72037c06e8516a49b4934036806b24a73cdc0ad8ee8a49b01ac77d524b8046005c09852478ba619ba920c339245d48fe191922124770cec36087c49b170c5c6c55233843a) (q (ReplayFast.packedGroup 6 0x13475a4ec785ee3812761c095012e348a42fc5770b3e217a760c5a10bbd3afe0ff85529d7717342f54eb98f1635e63ca85ec9acb07ec6bf4d05805e006c108423183ba08c2681c36f19b133ce30c859a99e303341dd4cef8be2373c3224cd3a51601f262ec05126d520ce0df85169013076475c47e7a2c645cc2da91028fcb174c2e68c5c8def18e42a185948a5f14bc7ab86f71eb114be2978eba8fc30e0c1c08a128f8f39b42f647a78232493a3c2c04d07ee3ad23b4c61d0e9a1d962a580348ec3161487f473f83520564952873e8ea311bc28b474582264d8239cc10b059e33ca205c6370b290ef62e986710f821b7c37382c50bf215ea1dac53b1afe174c6bc437b8c16180c30886170697079c117432f87b210cc02280eb08a60d748f08743261a19543ae838509be1212160c35d08a633a4353930d076d089e02983f501110626313853b0eca1902030c06d00c2062416083d7079601ac1a883d5203e0f4480a822720010b06036806b06a20f2c77983d3079e3bc477682271dcd092602088f4843f04746a1416f8d1e1912030c34b00c2055408e806d00d605c43f24061a4ae01840b7834b02ae087c12482bf8cea14e2124c06b023a01b40b887f4843f0184035834b02ae047403684e1229d05be1a580610312055c1e78101023a0f2c036806b02e2087c77f81a326821b1436692e5264a4fd436e816f0491087e10f9281023a0652124c3cf0796037c037806b1e1e09243f685770bce3d22124c0df01a601ac2ba83bd093200141b184231db23d0421c8ec082df030c1da87ed25321d843f14061869604040c4811d00da01ac1248f0102e2068c0308453076a11647aa87ed26823d4494c86c5239a1f8c9928f4506fa01243f08ed908723b0a030c24900d60d2c08e806d02e23c040378f1302de062403082bd05823cec15f806b0696047403681711eaa120c3f38d030a710afe0358cdd1e5101863e381a300d601bc78981010796034c03080c70d8a0afc96f80f101d23d547618f29043e3d141ae80491dde3c6c132829a857f01bc0358f13051e3ca47988f3a849301ac1a581531e0105be1a5806b02de09240aa81571e6d09260c4806d00d63ba41eb900c82df1ce4035816f0312092476a8f3684930924211834b00d605bc1e5821f1d7e01040368ee902023bec0d187511db109261a5811d0796009c00b8190843f037c069824882df05bc073818907a20f5c1e580df01a6087c24c8f8b0882454a10fc07102de03b476b416f83120f54038806f02de087c8a890dd22d64e348fa909e843f05bc0c483d100d605fc1e580df01a601bc10f8e4521ae4e3484d91110536333413985f70939087e1a5803b02de01ec035817f0796087c11391f52429089e6698fdf01be034c666849d0bee0a6a10fc071252d05be113869714ca1a641a5803b03120f5c08e806f00da01ac030816f0f8e0afc833900d21be473406381a30202458422c8363043d0afe1a5806d0d2e29940c483d520ca402c13ac1a304df04049a0421f843e19420d8c1b12681087e10f86c6844f06241e883d722a506466a183a8831333bc1a580710312418c82d81911fb209dc0388dad00d6102c79e419180e201b47f7810100de413c08e8fa900760f2c0308027002e3da404980e703221a9c05280a704ae108c3c29045271a075434c8651250a0dec0909071095e0ea20c8c0711ed2039c0368fef020201bc827811d1f5200ec1e593450d7e4b949c6812119e24114257906b20f21da466e907107b641d20c4ccef00e201b40c48191044e068c80c83df2035089e038912d19de0d2c0af80ed00760f2c1ed848303961b749a286bf00f63414038806d224e44cc7ff8769020212bc0904191832233bc076834b007601c4035840b023a034c037806d04de120c1138e4721b240246b2927d03461e9c0ce909d0e96475c8e8422784de120c67783df07b60d2c0af80ed007604741e580d300e2009c00b82750202068c113834503961b7414b86bf1b16048425783a92311089e1e5834b19de09bc1ed81891d8e0f7c13a81012482089a13ac07100da406a113c15f01da00ec03881a3044e072415f82c10dba08d48ba917f0d7e429409084af0ed109be0c48cef069601c4037806d22ae439c80c8101245e0ce41a28ecd044d06460c486610a7206246b28191069604740ca81910cca19843338cef00e201ac205834b227209bc24188091a0a2eac13a426f82be03b401d80dd00e201bc03690e7203240f485981a3046a0afc3a28339057a0b04197917a832333bc038819110663e5c2418f8100de01c47ba86650cce01ac20580d31756202414b823504de3dba6b2c18919de0d2c0af811d00e201b4035915702de49da419c34b032220cc677815f00763594241807101a60c5c18a8297225935960d180ed01a622b43d38257062a0a5c3c28d04906701c4036900920323d84241866700e201b4012831704a620cc7fd82591f11062606e807100da06240d181a5201240446b28341066535960c481a300da01c40d3901d1aca0d2c035840b023a0f2c8f791db21d206720c4c3cb01be034c0c4849c9f131994038806b08161e1483b908c84eb034c13a4d0580e249d411a908c831333bc1a5918b031204741e580df01a6126406980711b16110414d8d0483130d2c08e819d19de0d2c076803b0db6) (ReplayFast.packedGroup 6 0x17c10946ef854618b437753b98b9a16ea9dbc6cf0e594ed630c840a9fa71a947e951c18c7e470471253b38a0232a272ece5d0f25454e19185cd22a5462e08f918aa7632adc2808aaca75b1f1c71253a5944a140c51c40b5816a067273ac0a11ce9413e151904ea4ef07fc93b539f82f6065a6c8cd910b75375666a8dd51a8547d628291f49ddb3bb49cdc53d0b754e669cc8e248ba30bd42e853998d6a1dfa9cbc50509fe3232487c1fb121d4e56102926ba4d63892231c4630be14e4e2f8938fa6d60cea90fd21f0e5e0ad29c6c5410c5e172c9c4c21d0af54e161ca92c4a0b700bc0984487890e416a9c1c37919a949b60ff82a324d91bf637e84d2a6ff065c0cc937d80aa04c29bac56b00be082a9b7c4e918894dae3488730a6cf138c5865363838a24ca9afc5d325e10dde25583bf06ed4d762378682a6b712ac30e535988ca1a0a9abc40106f2111a9a9d2850e852cae595850509fe2c829a8c05903354d3673d856aa03b173480e534b8b9a17b29a4c5d322354d0e1ce856ea67f197c1ac533b8b9a18b433753398b9a1a5634a9294a66311bc20d53298a864ca2731c6371cc54cbe1e183fea65b197c2b9532b8a8615ba994c3c3081546b60e2833e96572cac59146fb828e1bea632c01d00660ea2631d1ad18ca141c27f8c62918718844614c319862141c61f531fa63e2692993c4dd09c213944bf53238a0214145c55321a40a133a989c62d0ce10e8e2e0801f016a0e8c84e4caf995e4c4a98fc4df09c6315a1dec62d07794c765cd84db16dd4c66151862905892cae2808b2a995f14142808caea6274c4c64d5317970213845b453158a0a140460e49a5934a261c26d89968fbb01843ee531389fe324a945c48109062c1a58bcb1725154c2e2a085cb0b754c2624085ea962f141c27f8b1699a30a3c6685307890617c2982c50709fe2dca84ed09d08952a965528ab6a607048494381caa5ff173494a52fd93c6127285ad0b5244d25ee90e897aa5f716842ed522b825606722fdc4a10bf648aa97cd23b0ce14bde0fb82b29fbf17047ef52f5a03a0c8c91d4c659916140c63252f38b9a4bc66e89248a45748ac2604b759716140c5ba4aa58a062a92977c5cd0b724bb62f98670a5d707dc89952e78b9217b2970d2e125c7141427f8c90a5c3475c64c52dd840a4b4e31292d2a5b30e7c25e52d786ce107a7c0c4a51f014b561cf8cd48573047415c52d3a492470c3d585f926513dd67ba8644a59b4b3428392cf89fe31d2966ccad0a0631f2963c3190d1d4b1609584c2a55f141c27f8c70a55b08140ff89bca54b4a9428184ff18fd4a96657850718ed4a8e31c854b0c394a6e65a84ff197d4a5e10281ff13854a2e58c92818a062caa93ac6170c1a49d2604d2811812140c60e528189fe141c603527d98f2140c6545277840a26ea93ac22b0b3d493625e83791bbd492e8e0863ea48f01741d5478d8f1a3a0a920c11d243137561bc811d1ba948de0fb8a429bab455c6ea4e499c920aea916c05f00b61302647cc8f0a0631a290acb7f09fe2e028facaab09fe2ab28f7c1f704b91a3e34786408f730c8c3dc4ddf9bbe3a524dac20503fe26d28f4c5010a1231c28ebc5010a0a32b28e8c5d90c5619ba8d6c5010a12141463751a183ee28c28c5c4e30761460600e822ca2fb18d417982e68d371a6c3d451798a76189c8e14d3d8ae615b41d18d3ca2c307fc4dc51579c7e0aea8a9d23b2039230e31d88c2a2a318dc1e184cea29f189c3205139840a44ce15182b2a25b0184438512788f614c287fc1ff1afd43a68c0917d079a45e2873c32316fd42ce2a183738c6e187208cc373023247cc980509f886e119425e84a72601190e7ba8642a13b4c04232844c9303260462884ed133d260627384eb13010e861d08d34a1370c4c6ba48dd80c22372459c061116541de9518572a01303848044d2382f6348a83ac031003e04c2838c4ff182541ae15182b6a0c70e5c946505b891e038a827c11f0569411630f86750cd140f60a384d0a03f0c0c6e5501d8c5a0c8c338501b823a05ec0cd50198c6e133a80ac6370b3d404690d889c83db07b40ef856ca013095401993009ff71a547c54fef89ba138462a4fdf872e3982714c13309a11e363128e290f193f6e2d08fda9fb31e2c7d4c7950bd53e5e24185ea9f1718ac9234f898a7a3afa7c0c633099d328e2e98ca29eeb16743d54f6f895a18727b4c5d924593d86397833e9bdf37bc79b4f49803e084279ec5ff0cd13cc614a82869aeb187c6ba4f259a46486c9c84f13a46e190a787c48d0a613bc62e6922c9ddf1adc15a4ed19da246b2776c6b10f8619c2774c3a31db308242b84df18ba637c26cbc0651b2d214e03088529daf18948e14d219a4216f2468c06111a13a9e9d586709b773a9c290852d1b753a9e6db85251d4d36363168d8c915b03a4456473f81da1cfa124c0e904913b563158f249c6303bc8f44dd39c6242226c9c0ed1ba51a2e077868a80eb03bc03a47638c461d8a447c0eb111d1ca609987288e4b00e4392475183721d426c4c0411db1361e0dd94329afb03e414d4d7b8646488267ac1bf0669217e0898cf48ef703dc3bd40c780ca031a37cc0f90df11c1e07387068f4f025404c8d89240a361c04b8d7d27ce35ec9578d930c22182442f458383721e9a1bdc58306f53b3633a8e089d6b))) (q (ReplayFast.packedGroup 6 0x3c1c0b2815920013c1e7838ee69dc73b8c0b28ff49e0f056c7944ee39e0e056c77154f5846608bc16c81e6a9e7078c68c54f18d3a19fc27854ef86c611641dc54ed807201f2a5fc0d501c21262186c2a906192356a5f88d51d9d3d8e04b80951ec550ae0198031285553ae92885388d0b1a1435654e980a2084410585c30ad51ed607887b4a9cf150c2d0856c83cb079411654e582164ba40a754e3809e04c2a70c0fd07da022a21ac43504c148ee91d8df0a9bf4b442f3437b86f6496c2b849a787a6269aa6ec3672661536e0328067059153660a38176a573050426a47718c36183c26945118a22061495c8770a9af17347d48e249cdb11fc1bf85eb1cda1542a6ad1ab09791c2e1968136865712b426a430585e204da0edc30503b60cac3854fd99fb216e2990d1f12641534e02f944e91db10e447654d18cea177aa67c57722b522de31688b7244100561af804b00291fde04f809b04fa1fdaa66c45f23c1532e22991e0a99311641b183b6a98f040c0d08184a98b148c0d38d928d7b00ec35e54c386ba0f3ca60c4b5070952fe0af81591f4552f6a5e872c9feb05647fa54bd8e3a4e9aa5dc1890fd552e607681c9268e01f26e7cdcf0c8152de037806d296b186430582ea8bf748c415285fb0ca552ce06f85e68f871e643e154b18b8644bc2b854af8c72167aa56c2ef0c3613521dac62b076938c62298e3084eb054c13a4d0181723402774c5c51dd135062e08d40a95719d429a428181d20a02a41c5c32905174631a86750ba152a690280208e9f055c3a7529180ce4a4296fc06525bd4ace03292b2a4cb08d493248a180822282760c6311d81529e25a8388a94b0f6c01f807c9a17056471883d523ee1c4400880011a154a0e04a92829ec33d849d454a3852a038aa50c5011721527e0278088a93b01741d44d319a6219027f7cfef1886139c64c549b84aa0a12798c0af1e615266029808ca92f0c7c97c444b81360284225549582961354a2e84d2a927052c1755491a86e5102a47c1471a7e186c174548d81e602eaa45c545072615aaa39d473180e142460848d582be054c77347e98fd2139c27587de8fd31fa427688d4a91318ec26a5487862a067298ec1bf066530c661885050a1230d298bd317263912a6254924ea90b107c01054838a8e081c2b641ed83da0952a40c19d033204346d8547f855a493aa3ed2690d1d4d6e31d935aa473082c0ee9238a8f709046b0547984820972a3bc50d0a6951d68508f8d04b2440aa39c5010a063012a38c42f0b71515e0fb945697972f2c5f0850317992f2e27f850717950e8625283a09edf18dc7b7546f863e515a87bc6610339374e6e990f6a8db493c0cc544f8142513aa35c0d1052d51a617386fb0605223e022888ea6eb18640f09374822706d4089814e9a3b00bc68e54679e2e06640ce809d28be04349b6805d0042513e1b380349f573eac5e084e117ad3eae26e944e9f4f107c2a283670ae13b767798fab1dba05647d34ff1945e087464b4ef39e023bcc0af8ff09e03054c0aa8f00a887510c53454638b6a091aa30c72309a9517e019802f249e4a4c0709455a602008298bd31709ce5152a2ec4730791353e3168d4ea8b70c7c19e545786761cbc9c8545596ca2da426e8b6ea8430904a1054258c7250dc30e4b61a84a2d82a29c31f16814a3e01d807c93e307dc79249df93e24a3c4ef545183ee08daa27c4e7177951360fb9390a897306c18f8bdea89306fc268544781aa0ccaa22c2cf09a9510e5798241167d510631d8f6ea87f2a6c26e8a96a86f0aaca1b541f80de507a3aac0590ea950f65508ac509b62ad2a1dd21d060550e609f8170a86f0ab401a536f88d2125a4f8c323064e27c298fc061100530fe98f897d09d630fa98fc4e509ba25fa5b0cbb9064e2d824d2d31f134a4dbc64d4673863e19cc9d5830ea86b18ec25682ad0c3950ce8d58035024e12fa91cc63b247150c605c8448a85f051c172542d863e3a9c187531da63a2e22908d0c524223c72a15c2af0e9950a602e8130a84f2eb41938b56a84b0c8c18f8b50821f043c088861ca8470bd41735421a7220c7c8084e2d9c5a4922a0fc06d01ba0ccc172541d815e0662a0dc0e3015e3aa2a0bc59d0f29504e00b802700d601c41d783faa823173424f540f863233aa9ead3d51885503674a94078ef21e549a554038be2392623d85389a37081472444158892346c20a91f0a49b1894252924ca803173419191b2a7ff1efc9fec7791d2912c62588ddea7f714044bb45978c6e165a73bce7705654fde21f8cd4a7e713545be84cea7df30e42818c4ca7d74e0c74a4395872a123438c84a70a72197c22391f10a6516fe11e85bea17b2674281898c8b7f10042df50b786060baa842d085216e16d485e53e98a7a16e273ac4711ce94f8e280850918e94f7e348934aa7bb0c8c19d52278b9a37449134491870612429edc501165d458610291608763047c1d84fa98ef23ea29ecc6790a714f562808c4ca24f0c8c91f93930a1a449a9e9c5cd279f07ec9d653cd91e614e29e4c7c10ce548f631886752479324e33a8d2698ef31dc280850318d931de649850918ed12461c08c3a8913124424480e2a78b141c64153c1871e12f2596c4ff16594efe31b861d0ecb15243b24f138c4a3c4a7e9cfd30aa54ef62828a2ca77717c4295833e8427) (q (ReplayFast.packedGroup 6 0x4ab472854bd8c42105aa2dc01f0791514e6ec81d31a5d3b6604b8ed8a7af068c09d536f80be0eba439c0e710e5345630f83031a29407e30f901ea68f0164310862306ce54a2973cdb11a77187c1818d3aa55b074c69d527383a63aaa925c61f0606339291bcda5256600441db5235a142438c11a8f3894e72b745398205172947261919452941b27244da8a0ca27b03e4897c0530115374e07c808e86e712941b948f187ca15aa472c31f1ba5238e2e088e29137226c12088e491c70e7c22548e191e2238c27f88e091e3140c28388f0a13f0e6466a4ff18cc23532777c09b013e197c33082849db30a2c96f48fb8a0623ea758c5c5239123de31085c30bed227e44f824111ed374e04d809f1ba533ce3078cf29a7b170469e4e8d8b8215aa742c39f225e350271dce951bbe1dfc2fa8eee9baf492c74a4db3889a11241bc84011d09146e28d8527093d36a60958d8a9aa3170c1d28ed899af0e7c946909f1a01326e18f94bd28b52f7e67e8bdf1d411c1e9eb870697132e245944c9787aa0f6ca918e8c97bf0f547464b8987062c7a5c0c3ef09a92b060778e2e91d3040409c422583aa08d411248a188a60eea44bc6291c751a4e4e98b3103f6298a343d2ad246e2b020e9c4b303a515f62fc82b28a5301f49a381d083a7335c08e81d302e214a42be81470c4627943108b8303fe187c5c492490f561de47128b868afb188c0a38ad88a5315f42ff861f0c4618142948b29099e18a428686410f5246c491a832715d114a666b811d03a605c42be8529054604cc30285ff099e143415e8bdf116d14a61518cd7023a074c0b881790d0e15f434981330c5219043d887a90d221c4c16482170c0617fc294878725ce167a3c3c6210c3e16aa294c5291b7d1a4e03681330c42180c2ff86650cba187c311860511d2326c64a8b23028a051c26782fb17020a8c314889705920b1c10b8ff1063240541aa84770d2515f63438cd7023a074c0b8806d026605e431086650cba187c31183b3114205140a382fb10da354464d8c9516462e0431482a30afa0f1c44b82c706320d54349d4a325ba2ab22becc971fe214ec2be82c90d261e1a6a8c6210c3e36cc6a88d091b7d35466d986210c3e148c7588d0987d616ca450ccd7023a074c26681708d0f335c08e81d302e2197429a85190c42187c26686870b66074c66b81511b7e33f4746803b01da0f5c3b6d4f100f91a1e66b811d03a605c40a3886d24e5074e66b815103a612d43b686871cae39f40b592511ae23a8413a81a325ca1b743da468799ae074c25a85ff0c0a1be41f783f50d0e39123b6c6210bfe188c3028da31b7e36a40b580530eda13520e9ccd70c4217fc30f860503a6368c6df816b09aa0fbc2d941d3aa5a074ca978cd70a5a22840b58e571c9a0fdc37c48a1aa5e14b466b81510bfe181426a84d31a123ad437c8d251d4235c407480fb26de040421188a09a130fbc1f68ea08df3188430f85b283a7335c0a8953103a637746e5816b1aa2040413a86c50d9a4a1434686f91d6a44f468446f987960fdc278852d1bad074e66b81510bfe1814a9b83cb0df2395c0b58d7104ea1b3434684f10a5a074c75046f9aa6e1884028821103be083425186f92a6554de31080510422077c10686650cc63ad426b8282aa67335c0a883cb07ea54cc0b58e451c9a391c296845309e24784a9ad2b10ecd54ce2ff860509a954c631085ff0c0a368c6df8d9502d60834028821103be135437cc6650cc60fbc37c8eb5050554b632e85190a7254b4a988dbf09463652a98c0fb19ae0544a9881c31d6a022c6e58d09006e05ac07493031aa154b632e85390a32335c310861f008e54b4a988eb50b66054472b8d2502d603a49818d70aa63335c0a883cb07ee13c472b876702d6299413a8d70aa5b188430f8dbf07ee16ca66bccd72a5954be3108623192a28bc0ff8b2299af058c0b0811d0c3e335c1818da299af521c3268cd6aa5b54b430f86230966265aa96c6232a5a12cc4a1552d8c4654b4259950d123154b631086230966264aa95c65d1d5e038aa91ce7d00be548a74ec2911c7936ee9928d889b6736ec74e8db28e6f4ac439b4e9d8a4614b474e5529887a0eba68bc0eb299210a468b54a581de5292a93c65d2a4b145429a4d318c5234c2a91c6210c461d4a5efc61f0c462e241938bde9d5f144c7575273a4e6197429a85390a2a46daa90cc9709d62652a8fc94f040a26a24d0c4dd09ca2682939c5ff0c0a49ca4d5c9ab023e2cf2a8ec4930a71530e02494c2aa3718e41775519854a090418845978b2e4054a8bc3c30b6554560ff8e2ca71318bc9c45513a7a251429ccd39928f1544631191c8aa1f07ec71242dd8c3a167c0f382dc8f5f00743d742dd85ba08b2a86c1ff25a5542e2e1856caa1311fc2f85491a92200d2a83c50d1f0154167959503a1a208d484a513588a6115c89a5501894a53fe31d814709a952362879294a60704040d1930294af0134a4649b39502295c0ff89b2a9fb51541b380209a7f129469f54fb9a86017425e54f9864e0aa418554f78c5219025dac5c10ae52d765da832716b9467e0ee82e3045943ae87591930aee467a929ca4d13b608144e14b3b83ee07ec59d4dcf9b9e17c252aca5515be07dc53a4a5583fe07ec52a49019202211c1028866a01b00f403e4ff5a4a605940ac900c9e0f) (ReplayFast.packedGroup 6 0x350ca80812506ca12f213ecdf904f9568e2d192a8ab43144c29a559f8a2a548a762c15b1d89523e199948e974f2e9c924559da8ba4a9aacdc10f1e994d36a41934c91e30fac4784251812a13f422d82509c27039c70952db88ba4b6aa97c0fb2a5d566630c834aab2f07fc93555958c320ab49a65593863e48eaac8c11f1f9d563e0a092a6ab1b15c41f3856cab170a3c14590c2a44347549534c6f864e4882096c48308fe31ba092c125025a00d27a5c1a11e9555ae315956a801b03c400653d782b64f5aa0ac1a328290dce31183729e630c54798558981fa11aaaa9c2f52aa555062299540a30303e48c0553b81fa0a5a955c09b255553b607394eca9cb059ca7248ed88ca23b2a33c2f10e153c3e33a8f0e9ec7024c7b152a3894a53ea160c3cd05811d3e080874ea44b0c4ca4d51898cb6519a780c1571e01461e15592a284f70f9413d4f4d80b648927a5c0e90395111e29c865f088d3d0e232953a968706dc683434386862d0a1e8cf4b07a20f5c1e983cf1e853d2e7a6918707ba0f647a55187a30e0f7c79f4f4d9e9a4622ac3c6750a61561609781270ec9560e2e0848d072e111a962c5270bd1469e32591a6966b0e7c9624b2d8a9e16aa570cae1165a2cd2ac0c22f24b6151c2b6557b8ba63972abbc23f04c155561488228967f0c54aaa4b038b921a521cdc39b09812bc611581ee95c355dc286958108f62c0c57085f10f2646c4910832715e12c0eabd8b3f2b0211ec9148b030be21e74360939d15e15606abd82bf167d55fe2e9849eaafb174c3e18f8a9b0319e418a8d8110f937466e88640a73f04749cf557baaee1434675957916060c7c5785579a4921ec434885f108f64f62abbc5350cea2cfc31286410f621a442f8957588f614ca8cac3c30c6e12942674f4d9e9a46522eec5a10bb955ce24c8530aae306241bc914f0f5617ec3d4556f8b9a174c665446b88d61272ab6c63709a955ae2a085d90af53c4e0d381a51e253ea62e68fa91d29397672e85eaaad3135408593f295332a542818a98aacf0a6488b5157a2ae35faaa8c1ff22ae3afa1a5c34b05d529f62b185ac8e7314ecaa84527894a350c25e805d075600c41b5836706ca133c26a81bd02d24d840a7873900421d8a28dc5050a3629f454b85a70b4a2abc4dc8ab10a76149c3ca87791d7e297a293c5270be1146eab384dd14be559c3128a7d09ba2a5c28d8ab10b4626e4a868aae8a37174c28d51f58a3247d2934c6ed0e5a08dc19d821724d1559e2828ab4a8830c9c5425239828e4954a209437247129f626d851909ce0f2ca1e84e912623b1c54484830be21e74360939d14f91a1602283850d0a029aab2c2050ef248c42be8552aac74ea471f8e94aac30bd4704555faa1a27caaaed1b311b9342e2298d0aaab7068c0e5555982c21ed2a90c1610f3d39de1528e769bb719e433a82fc976b0e5c5da4a279d263a240a58dda943711bca9047e18fc2286c5135557960e37ee1c18b08943737ec3f0837d14351f863f08dfaa73717349cd555585e20d4aa9ac4f10ece1b2495886dd076e032c06181ca88bf117c29183b72a6a13c2943c1610f6a4a1c3cf46bd82061af28ffc19900aa065a879c241261543c628985331c1b119c26845bb8b763834185455583fe155415d504ba0863be411a904aa183014404650bf8ba61f1c6b250b99a6615ba74cc77924623a642a95051a1e6430411a8f5e9ebb3d7482490bf0a4a42e27aed1ff1eba08d4828852521e13d7678185251eb947fe8ff90ec85630ac432055538c6a176aaa8c3830aa14d0e2a185a32685553618b81968aab38fc2aa544180b601440ba4da1859a08ac95b94fd288236829c7d38f0bd954861b39300a6d74dac2f651e58a1231ca4d0c9a12a413e16aa68f8490fb19e443e4f4d87a20f6c7a64ff58b8a126277dc0fd23c934a67fa8efa848f170c2b842198c1a34a20c2d4f9270e091c10c8184aa9f0de42008d00a8630904a7c52cb8c4619a236bc5c52861103621e92d6842b0c541aa400588aa03ac21484fd030a1b5c96582150d52103400280a6aa9b43e412c9094a67b068c99e52b388ca4aca10dc49904361272959c3f12a754a260f2925f05090896112803d251148de02992bc801b114c0d1815b07a64acc0069236a567056c1e981a325651df622983cd0ef93fae1b28feaaa9703f46668bab0b8a0a6a9bcc0fd26f1000e0018228aa9305ac95e5275855649d4951554788ae0a4c988554581da059403e55438aea0eeaa31c28d28c54ace95983b6aa830f344b4468d8d9a1a2434684850a1213c2a9fc3f701c2035414d8ccd093a086ca5f553d9bf20952a9dc437093151260dd9448aa731b349fa83ba838303e40e0553786be103a8f0c4530eba4c348f05289a51201fa0c8c0530321366e1f7858b1b360f22a99c06b01f2038aa98c09705164c426d0c74d1b41268e4d181ceaa5f0fdc047552d88c20eea8c0d181011554a61f4912ea64f1c7c9d3506784e21d527f5c3e70ec130fe18b80af0339269619d872f25ed0f461e88f4507aa46321e8c3cd07a23d524c8c9a5187e4c9c27684e713212f6627284eb19292ece60a831f17b12d765ae8b5b064e2eca5aec323063e2d2a5a6cb5d06460c7c5a64efba0ce3bec0ae8fea9f3b05740b181651f394cf6076933c85d350dc1745523829a3a4aa78c183255b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48c42be8ebe905b1f8c43b863900e201bc03692a72369204e0ba887705ea205c3f191b30b9a204a3f1c87700de01b418c951b0af7186c3f1457990ee0184459807100de200c429857903fe235c2bd86390a86167c2e4882d063e2262416d38f116515ee0ba887705ea2374030880310a615e42d8806103fe235c0fb882d0b8607c4459806f00da542c95486190c1623641778627258d15e60ba887710a60bd446e80611006368475188d9229e189c3d587b124621abc15985f90542236c2bc8ead0af5236e2ec88da9d5b018446c806f0aee557418c86fa9d47018431c91fd2a1a235a6d0c8b302ea21dc42982f511ba0184401807100da16c431c8d9b056648c4934861b2ad9366e037806d054217d4a3e4d738b963742689c2a32b4d232e18b80b90b8a0a1a43dc3170b86411243bc07100da13442868877247e22ca43bc06d00d605c409588770a0221ea3f1c07100da52220bacb03119633b40ba8d170fea1f8c66a9299213e0de4a5d87ec82eb33b446588b31a2604740ba4d69834e072a0bac06f00da05d43fa8db90a1a33ac18c832305ca1f5268bc06d00d605da689c8cb19da01b40358d1302ee1fd2689cdb90a1a01c403692a7095e01ac0bb807100de008c00b81311f963ed452f87ed0aee1a52676c06d00d634a262ec06d00e218ec92e4b0380da01ac0bb8d290fb9232ea0f8b03119622cc03092f50b9a236a581d12d11971c5c2d280df0bce034c14f88cb2692221a465c8b301ba0cd4069829f0646443a463c211242122ce92b88b300e201b46dc92a70a1a2c0c46586750c0255f44634b0394be3fec4634a5f80e201bc581901491d301749a8417580d601b40ba48a18b4e0e642ef865f1ad11d662d3932d0b4e177c305856e8e6f56742f546f78c46043c25d8f4c8d27137452f4687833a199c22645958d0e1a4a2c8c14702e515260b6819c85b305b416c42e9a4e6351a16cc665033904fe92781948223350c1d683a90b824aa2006c06b00a20774a5e800d011608b486080d101ae496c31c85491b3616440888365286e00d409f8da105b24964174454983ba0144006822d01160344a5e806b0a920e222c7c433008a0f341ae877d0e6e0e1a2a4c00d03ba08b40a390c081ff03fc09d44718b860a0a20bd1f927ad00360ee800d045d0e2631d84d5254e184c30d82d88653025c04980991ef108c61ae823085b34d6ca48400d83ba0144961800c846301a4230930e83834a9ca744139896a117a092c125098104d625a804907110456024835d294d003600681dd02230144108854329d103360208d16801b0fd402881dd0422003406681112006014406892bd028e497a088c38d0222497c0ee822f0b1e04d40668051297a01ac73d8139233e04540109424827339ec117858f1ae650d2088c1dd022104d60ee9419022308b40ee8111045d003692f800d24b6044492f805103ba062c108838d063a0bc40b9813f23e61792066c1dd019a08b207fc4612a71033600683e924a20f2c02881dd057a03347f091a3232e055c47482110d9a0e5c9fa94c9233a11c437b822e819b077411783cb0aea03fc06686cd27ea2282066c2bd019a00347d6907d0202055c09c40ff819a0fa483c40cd801a0fa41e581a301fe497c15e80cd1c0215d409a80c70d9a4b949fa86dd038255648cc41c18aea228209acfe31fba114ca9c93d6819b497c099800d019a062c0e08172819b31741e583e901fe497c92d86390aea0af407881a30266003402884170ad204d495e815102e64adc7e38101018e1b349fa80cd114244248bf919308a23b6209ac25701e6021414186610626177c1818f8d1a263f32088c639001a0fa402886f72b76165419485c50c2e152467640ffa4a20f2c1f49197001a3f8413a86cd27ea53248ce8051019b0774108839725ad003692895bf0462539400680290062044407f80cd1d46044415681dd00a246bc92d40ff80a252f40ee806b02b645b47568d190e02496c16c85c32b35033600680ff2b7e53940d18231057a0fa41e5813525ca1b7406687b52331033607f81a3057a04d436693f503ba114caa1822e801b01ac0ee94d329ca08c415e95bf07d249441e580512b824af40a895bd013a496c2ba800d232e467422c8f98801b0334048809d00a24af40a8878f29ca08c415e95bf07d203c4006915a819b496c2ba80d90136027c04e8051257a0544a728231057a56fc1f49251079603347cc91970eb2095c62e4f9987761d1c8fb93d70c9e41023acc0c122123e648c9903f051610a48bf8759015500360d18453001a4b7c0839040ab8301440ee806b2b81539602881dd00d653940c1810b2b830344ade54e5a0062d5480751af91860842118c3e903ba01ac11894e5235e104aadfd5bf02da41a2adfc18b20bd56f673d8210ab7756ec20bc051082d56ee37b83e91cc1566e95485432b3556e602b821088e311c47bf4d9b9b36162c019822ea3db027c8f655b781aa038424e559d884a16e28f5d59d23d556d627084dd153556ce59d8a02ab6345cca6790e2ab5f03f424e49e993d227bc26e89e4a7a34f4411d55ad8cf20d6416a8214ab5706e4237924f00624c02ad4c1ff1ced4d9e96c86171a812c8ead595a926ce2c8aad5c93f128e136c4a155a989d2137c5844d3f894a34faad3c629274134fe25e95011a7e0d94a2e55a5894a) (ReplayFast.packedGroup 6 0x172c75c930a90bb188c25f84bd025e214ea1583aa909308144db48438a06311a41ecdf900e120865868507160d01c618b8070841f2f0c62d8bff041e2daa40bc0f901111bde2d98eaa802f005c37b4813802e47b21c4c0170711049600b81249023005cad2480d802e3d32403c0172699200e00b95948ffb005c91c47f9802e56123fac01716851fbe00b8d808fdb005c85c4765802e1d923f5c017277d1f8e00b8a268fbb005c95d47d7802e4de23eac0172a551f4600b94248f9b005c6994769802e535239fc01729451c0600b944e8ddf005ca194489802e1222340c017286d192600b941a890f005c24345e5802e34f22bdc0170ed115e600b8e7a8a6f005c6834491802e2b5a20dc0170d01038e00b80e2877b005c8db4035802e00d215cc017235509aea5f8536841f0c6c0e8c6290d1d0736aaf8ae681bf140450b40718b8a02e4142406f880e359a036cbbd0a022efa035c0f7093101862d8856c804f31142488c5a804b4dac19f402385a2079200bd257004e01bc33b807100da3b346b6863305e636e426a80610a1a128400b880311b21fe43fe88111ad620347c5853b0dde1f0200bc06f00c23e8406f820f03a2073400b802700de3b1c0118fa10262495c76682f3004a19dc036806b247a35ac403885d11fa047c0ff8ecb1f3e05747d8420f9b721434abe41d1839a005c013806f1d8e008c7d0813100da01ac1078ee51de5073603792571b7214340138ec70fba48f4abe87ec804b009c0378677004905d6151811d274101be0ba806f10ee1f8a0bac06f102d037633c831506b101be03788dd02ea03740a8806f05fe2c0a0bac06f01ba317403088d109ca22644298625023e3b6a06ec0dd00de018406fc17511a10376037802701ba345c06f82f10c5244b206fc0271a2e350c178811d00c2214c41e887081bb01bc3ee40d3843a0ef2012c017004a0744105406fa4ae009c33c851901a601bc036806b002e009413581cd01be0bc406e829b04160ae43e687d103ee08547f98f0520960c6439f93370fad0ae60e6802701be0bc406e8025002e082c069829b004e008c18a95ad24c604c4037806b0572412a06ec1cd004e037c17886791e2e01c4037806d00d6074406e85f70c0e17fc30186211faa0bbc18c8345209654142d582b9236a1fd215cc06d00d6235206ec0dd057209dc75442b98b86009c33c81cd01be074418982f101ba01bc03580232a0a16ac94c82b7a49e4dfa0e8c02706263c5c00b80251a1e393a06fc1cd004e19e478b806f00d6005c01281d1056e0c4c33485c301be231a15bc0d300de01ac00b80250536082c90841d180de01b430385ff05d5037ea5b80df00e201bc03582730bca48d4a5785aa839b09ac036806b039a345c69487d4839b09ac44881cd1106224417f88491d3e07fc15c41cd804e0c5433c8f1701a6005c01286210cd2170c2e0829b104202ec4458253290e20b438088870b463e1205fc1d1017e0732135c26b0a1a2094013426b84d61eac3df94f72676241a135c027057a09ac17f8e9f062a047433c8f172462106c43182a3056e4bac0ff88431ca623fa20dc027052f19e429c862908f6373a135cd1704d633b46dc850d1ff621dc3f6426b9a2e33b43fa420f80de3b947db41758a02234a0aacf072095009e92b922f00d60554013806d1e0e3be20aac26b004e15e40ba8f17004a0a5c20d8155041e3f1468c887b0605106e0369000852f009c0ae816500da3fa2135c02701a601b403582971e0e3be47f4815d20b9083e013857b00de083c0ae9093046a433a107c06f00da3fcc11a8ff6804f15ec2bc80df01a601bc0358027002e00944a687eb0c920a7c409950503e2083c13585c50fde106c9d691370b6a43e2409c57b0af21f7440985a501a60a7c4a687eb00de01aca5987ef0b9a4eb486982351e5919262bc87dd129a204c459831914be204c2bc894d0fd605d43ee857b01a601c4037806d00d6005c01287cd052e083c0fd950520fe19242d294ad246522ce4098579129a1fac0ba87dd0af622cc069806f00da01ac00b80251a721f3414b820f03f6541483f90890c9216943f692331afe0b2c3bc92689a73204c2bc894d0fba297e30f8f1700e201b418b8db91f4218cc26a92570cea476c8df9412929b495c2bc87dd102624162d38d6c91b7172c2f647c988a60eda2ccc5c32a2115ee2cc80610f9220442bd881711b31694401487780e201b46dc92a70a1a297a409c579060605d22ccc81300e201bc2cc80df0bc9204e40887c9a63e21dc406853b01a60a7c2bc87c9116601c4036806b10263c1c231872d08f61de469c83fa91af109c6b348778af6018443b88030b4e205a43bc57b102e4c7c038806b07fa0e5c1ff80d301be35b424d4813916601b40358f07067d15ee0ba863d060615e643b863b10ee22cc037806d0af248c4396857a8af3204c46b857902ea21dc17a8905116601bc03682a105de0c6491d48d782ea21dc17a881310c601b4035894c902715e443b88b300da01ac409885d1b3649243d59231129920b63138d72902722cc8a787b30d8221dc037806d0af715ec19d47e3902201c403684d10a1a3fea2bdc3190af60bba2bcc57910ee18e43f185a323f91f8e0ba88770fc60bd4459881311fe18943474813902605d443b87e305ea22cc416886303fe0cec396857d8ef2)) (q (ReplayFast.packedGroup 6 0x2b924f6c6410f5614f46ef87a106f244221f1d22707c627b45af895d172229dc7ba8ae09723489c1f18ae12082489c1f191d719ae2dec2818b90a3af489c1f189ed2a1a2e7a1f1d22707c625e60e8897887c70f8c314863f0f661b049ee43e38c5218fc3d59231244e283c1f18a9125d62b821f1d227141e18a431f87b10d561eac91891d715c2413c90c9133183204740f894b11d0a0de41cc8c0d07c6300a8ebca0f0c5218fc3d5923118522b848e4c1ff22653dd632287b30d821ec49e5833f03ee08ec0af8f74a38b150c1b94a0b9416141450351c180f23cda410c47f10410b1616287aa87c701e423f83e2a373474c8dbc557033935067428d41236b04bc09387cca35f087458051aba51a1c0436b49b5936a28340fd8a5894e71414539519f98d6141c64c51998bc645ba572c2a915c9464e2e59308a2ff3054544913915f1453e6358503192129be56c8b8325ba29ba6ebd1c10a7a375c89bc1f1225b0de42df5109894212f26bfc5431afd30de3078c36a1f30c4ca0e4c978796325a145c0f10515342e0768d0a8bcb3b942f250b98b464ca2733c5a31ccd3b962a28ee4a0fb196c32c949aa0f318cc9624511835a144235ec1630d79089611a8224800b06b400249a7895234b2145c453134d005604c801483b70a2c0ed4aad955a50f22dfc0710b7e3402556d43f2b6a139c55640b7803e02dc02e909ca0bb4b3474a92af24f9412e30e874d0976527250dc3c50b3d1366010920514361362823cb830a0a2e527e5c031078a3f2a820d4a1170d2d767798b5d23ae09045de4b5d96ba09045ebcbd509fe2f5a81fd323242932569cb8c9496bb4b8c64c4a2796ba289a80ad487021a21fa803c6590c3a043c8dc50018fde487417f4ffb825655327f4c3271add28965128a2f0a0e288258ecb1d0a122c9a6c7c2711b1d349e33c8d269fcf2b7426e8ad89a7308b47334c67a00e05747974b9d8c52189c5ce4bd9a3d2319c2818c8c94bf297c69c8c78972f2e5c26e8b84933f2f644cf4fe1a43a3f7631b83c3094a55a46a14b99973214145c34fd5828a104a7e5c4ab27e53ede18a944906a9399e31b8e669f63140c2838caa9f5b18f40364fa1823a12fa7cfc5c525953b4610f8ed09f33150c76c4f798a1a55d27a6c17b014621fa79dc44123123ab25bfc5390eaa521a5b8cb7f0a062dc24c9c4ed09c2264a78bc3930ddd3be6a3f82ee9def0c5c7294ef3a3ea4ec2772c3911d1935ae6b591fa9dc700d43e6935a8fdb049c09787ec9db712b46dc4e7b872639ea76cc39f1d193b2e2828a189d5b19e48e24ea386a614d420d85389d3f12b40a584d4900f170c403434786820d1a73dc543074a30f2727c4a52b3d0b96576831f15f9050e178832d02860b92091c123287138d61f4800d23f536e631d94949b431a043b14d818c3236026c6c6191b19366e86094990ae536063058d809b1b4dd42b64d81ab020baa6bfc54523d535ce909810e9ad700341fe499f933e13744c94d6787161bba6b1c01b017534f618a922a9a73142464a4d33a3fe02ec43f422fa48a08ba68bc17302ee04a40454d078a0233b62848a22944b14142848a2498bb49dc4e84c4d81aa035c28b4c4b9e22061a622d4fb006931069ce8c08987b188c15c87d0986f186c17084d8986719345f0c31705092f0630b87f9097d2ef6280850517c12dbe95183ab19a92d961de85389687052c1c4472f8e5e4e72581c2f10fdd2b5e093803494bf141c2828c66944f35bc61449b7865a038a4a6c4ab0fd5241e90e892c91bf31542838c3890bb0bfc8b644f58b9a4c22186d2490f621a449a58c5885fb054c98142c5a46207669208d4283a30c8c0e841cd85fe1fba0c2c31719c501b6036818518b62dbc0e68b13189e2f24193862d09fe315c6a18cd5023a20941bc8d630a1a4f220e6c06d243a06141988bc916de0c9c17e914d1c8616a403684a50c6e06145898c5b11be188c6a192a319aa0474093885d0af60de477a82af03c220f4550418583b207341868907064e0aa431492491c6a33ac3d587a90bae1c748d8871329f24e1c16382c5035a0612186c31516d62c3c1939243273e4f1a0e6c1cd1785083e5e085071775076646c820f24921eac3d4871d23621c4c4a689b70c520aa4186830b058e0b1414481a9030b041c0ec8ceb061a18a46b784f516164b740c249b7a4921eac38e8ad525ba4f1c9d38a6d023a05ecaa6494d91b22d040e88ba891ff19e410a48b383e222ca036c06d189e140462248fd8cf20d62036c8fd00da31045b28b09064e492492192d325ba4f1c71a8ceb0f5606b427a81f50206175c2e6871d03091c16382931880db23f447f82a90c4a01b428084b327422c2a47fc8ff11fa241e56a951513c123fe47e8b6b161e0c9c9e39243041e04740bd8315032d23f65e18bbd16822b9c31682a325ba4e8453d8509023a362c5dd48dd96ca13944a9406d91ba01b419386290c7e1eac38e830d11fa30f427a8d8c91fb18a431f87a9236214046b78c4c8fdf38743f7882491bb2d942808b6691b347245a991c9064e2ea246ad0131e76056483748d39bf2094a468c6232389231e29d86272ae122ce1bc8de09133111466a48919dc62244823815d1fcd22467718ef691170a949ca48499092272a443d24f10fd220e61b8503189521de27f8c3290e304746c548638482) (q (ReplayFast.packedGroup 6 0x92c8254eeb93ca26e44fb943114693a6e2d8856e89130e941c9876311b2156c06c946b013e034406d8e9b257a1222243c4870899122604d848883df07bc30e4e11813e026c0688e109d233a442ab44899f0a54143fb402d805600b42a642b9891214e20f7c1ef0571363e12e93b70675096e9db825a86e3078c1b84b8780ae363a5bdceeb274927fe5c3850916f51a6ea7b869b271927d64fd8a0113fe464c4fa4eeb89fe141c5114e91aa3a4af2742c00d1d0a02226a7c0d10111009e6a780269d0b511c173450b814e142c3564c8f991e14048f2482d88f620b25d8cbb10a0a2eb272ece5d02ca056c7754e5d9dfa05747f64e3b87e214e25cbcb970a69375e8748dd722ee0f4c8ba4dd7879e0f648bd4da1a2da41a40ad900e9983328c28285cd1981328e2e68ca29a9f353c6d08ca0968b509c18f8323168934c66988ca69b430df41c08c829a9f0dfc1c08c6c9a73211c12088b096b746a45ad4c6798ce452a698c383191133062e98cc09a3f05948344cfb8c5655ea66bd56f1d2132561c583bf07f931ee66a836516dd1a0e32c802129fa1a0a639c5b30495315ea2c95ae988755bc8b94c27a8161aa2612c5e318492dc6a2e83c916e2134a612c7e522e5304e31b87650b3d303622095b728d92e8e29c8535173303f45cbc46909312e4690293f300624c82203c40714a52dd631b92032ad125367b7894d00692d7e5af8b7507ba0f647ab4b759e8e0f7c8c74b7181c21dca5b3d0731e8e056480b4b6382e6474a5afd19123460f6c7ac4b5b9876120462b4b5383de204c2cf48298e4e20a2572cae51e192d2686f815d1ff12d1e8b5915508663e32414d15910523cda572d0d907aa4372548d0cf24e2424a546c05d07591a0e22686828b6b3c6c7ad85b51ea129ce2e68e5c8e4f1c9c79a83d31e651c9e1eb872694df0e7c24a4a278b824b2a507cf3922d60f548ad44079456101c52049e9aade46624bccd6d125f12946a1863319aa0f9cab448d98f9a3682446cfb118e613fc63d48899266140c497482d8ef21e2c74a935727d107d66ce87650fa1055ea9e8070820b04140fa815711b2189428c8889111a2d7c0a892490f621ecc34886c10bda17c419f85d70baa20b246cc10503ea055c90e8b9883eb07d492487b10f521a448d885cd11b24bfa45ac48d20c520b607889e90d1d07d60fa88b5020a055c31e8979243a4c5c7ef882d172d25e608288b503ea25e481f49e9834a1e424bcc1050c8a1eac918815702563a140f8897909fe2b749c88b4892f32b6c9c88b4683eb04140ab81f512f248748238fe714de29cc969497983ea04140ab921d208e29bc29e8a731fa507d645a810502ae18f40fa921d208e3f9ca8689e883eb487432287ab0f161de4823853d1fa644dc74a41d1a60a2dd2082c1d1020a2b8415186290c821eac91881f515224bdc507495da7c6453a46ed19f0a1223724aac09f119b026c46641f583a207d246ec50518f907d6082862903ea04140ab921d1832142460644b19832141461341f583ea362a082d40102090b1604f809b0509062675a8f0c820b23740ab921d020a18a432087ab246206242828afd058a2a320c4c6290c821eac9188a89058a2be2082c8dd12aa041496a93150c522be415188712741041646e8157243a255431481510c821eac3c5810512ba12c46eb410595f20a8c31486410f521c4ca6d87ab24622be460a8c13274244cc082818892eb14f46ef91371c4925762828c2492af168c69c4955916a237631486410f5246c43d886910b9a4cec46ccf790bd522d60ab921d18c51e2664a93972765176675a8cfb050d13ce2d8948287c72ba42828aec86c3173472f42c7864e3bc2162d2eb14150626314863f0f561e2c9188dd70a0a45fa0abc3e302ae0b144ae84ed09ca2db45c38cd51fba427c1bc8ba303122e7a162c15712f20f8c27584e509da055c1628c19188632641918c9119d61434299848d0a0631aa162c1570c52129425f81f582ea2b820abc15703ea0b144ab850112b10b160ab81f5058a4b544aa850312b10b160ab81f512b612946a184bd058a24ea0fac3e309ca13b40ab81f5058e23741b084f3170a3f7c5b844f3a4921ea48d887ab0f16176474191d1236613cc873436182ae2e0c56c950d13c90b1e1f1815709da0b1c84f92d506372d8c2818b66858f0f8c0ab84ed19aa0de41638b6b13c62ddc2818b8c858f18946ef42c5823a0de471d41f596a62d5c66a862506f20e646ef8b5a82af18a4513815703ea4fec4ba415783ea22d41f182c70c5219043d487130f5648c4272815683eb0c6c0fa862907c60b1432087ab0f6248c4348836125aa350c08e92191282542449f43619ab60e5408e9219128a140c4a0431b83ea18a432087ab0ef248c42528d43097a04741bc9219063507d63148a2711b1041602386410f561e2c29e8d1f1bbe07d43d0810506c21e243cf42c58c5219043d58779058a251c27384a5127e12f41cc837906373a544a442c58c520b14320415782ae2ba2163c6290c821ea438982a906360b1c0ad8d3082af48640ab8d4e944f19043d491b1203927b61cc8d5b097a04bc30b8769040e091a45ac62907c6139457288d915f22eb49d08641064e055c45a48d987c613b431489ed0c8218a43d491b1213e23646b749ed95ca18a432089ed0f5246c45134ae58546) (ReplayFast.packedGroup 6 0x140c44d4489953213b444442d5830218f416383032acd07460e8909f09120b521a5c14b06950746385863d02ea12240e886210abe33543f48d430c760e941c981271119157e0c084891796157c18f8c088e1748740e8c48903a219143d88cc10f3107460e892f08913221c84f863d02ea221c90e81810912384480e8393074a12946a18db911b9122631e8175110e48740c0863b19aa393c6a192a307264b5c093870b11ba00ac06880db239e0ccc044829d093249740108489059e0b843939211100923761c9863b0c42223634087cd1df91c2e31e870a910f4d7c64747ed8ba63742385c5b1060645b2327d2cf18f90496252812483a3328c27087e4830305d40c0831503a2150c7d885a32686568c31c950b24fe1fb470e838d0c421a04803857887530c54178835883a3060484f81d083db185c8da84c083a3193c0e883450fde0b520e8c3a90c9e0c642e18f3103a20c54310828704fe07b4326823d1c02322c38589a10ba646ca385c64515221eac3d8871d0d2227d444e8ef115c1193e1d485c305aa188451c8eac875305d41d4832d03020b542ccce1d077a4f621d4c3a9120e0b522a3d26f1df10ea647f82d5a5e623720e8c1750302151c2e182f10c4218ec0a381d107520b522a3c17503020bc418a86210c76051c0e883a9010a0b5414d933e83db170c18981ed04fd0ea630b86112b3108be178822f285d0b562b883f50ad907b6123854704a906060c081750c7a0b5418a83a90e16170c14a9077225e16641d2839303da026c13286ef005e193a385c18105aa18f41d481750c4249fc443870b0fd2335431d8d43074a0e4c09386810dde1f343f68efc910f4bcc7f743a9a7b22e644124369894a0e4c6dc8351874a0e4c46c42d582ea0d4418a82d50b8609fc143809f016640741c986ef0d02151c1b491d307510da6a33812b134e553216ac18102ea18f438582d50fd233546a183a50726049c46c9499030d0b561b482d48e170bc40958d3d14ae05e2208c70b09790d460c081750c7a10442e18313050e0d4479880b301161662208c18102ea18f41a88fef13222ab47d582f1048249fc87a435191fe20940f7c3190a1a33aa0c0c31503de05d431e81810822170c14a9077225e0e941c98fa703da026c13286810c9e052c44383512389221e31085b104962eac4bd464f979e00d4a8587ed0b6107b62e19077052a44bc14288870b6207b2208c18103de104407a8dff017604bc2614411a80a0c5443f819d024e493a206cd6312b90d46010834502fd060631e81ef02ea0af44ff85c3052a41dc8978c65241222342e18257062a188433c8ead154a0d5c8c48255081a101401084111e22075c94981811b0e4dfc1a7847906a20544a3193a30c9d27fe44681ef120f339c9ec48e1862a34ca446d22711b9221e2e18313050a027c2a182470c7218846a883930d024f9c7d38f11120d07be0ba89ff0a860c540f785c304fe0a1c1238e4b01663ad416e83930d020ea60c3876285bb319412a41ef862a18f40f782dd267e41da16ec17513fe0b741b483a911c21c2a1d4c3150256382c0ce8a57075107be0ba89ff05ba0da431e82f111c21c2c83b86590cbe49fc18a86390a8618841aa82cb065a0b440f7470ba9320ea62a181871cf649fc3f64369862a18e42a1862101ba387447f82cb065a0b4493f895d14ae223432c81ef83de230c25491fe85bb0c5431e82dd20ee197c1ac863d02ea27fc16e907706d2197c51282f1062a0d541688a9114ae46da1b4c659062a037447f88fd05960cb446191bb056d0b764ff81750a8618845e683150c721c2c09b83590cae221c6ff805919fe0ea41b4836505b9221e9048886979b18840ba89ff24120c542a182f1293250a4210819d0c7237fc02c8cff0752336c1b282cd0b3d2bc6949937e911b19e431081870cd11fb61558af08abf4b347b4888c85ab0c5433c80dd1c3a23fc16582d505a249fc2d88aa50abe3a6c30b87ed0981157e32c8621074a157c0f74aa58c4215b4308866894733e9c01049ff8c7a16c489f497b9b0215b24aed015110d23f617888fc920f0d0c5d582e68b3326440e8c2f129b105d62cc81050c7a05d480081d08b3305d497989fe82eb05d42cc8b7a8d3728bc2808a388c7f354478b4599820a1fbc31e82ff058f487414bd2f312b905d67e98fed020a0a5c16381750b863cc47d38f970b323bbc80e83990c7e13ac273850712f518fe31486410f5246c431f8bcd1fd231f231fc6410f621a4428192cd06c2311a0bac6290c7e05d46ad463f8c5219043d5923125d62a9427584e7120d0b1e14b8fd30c5218fc3d886911caa170c81f85070d360b1c966503f9fa63fb408282971caa170c7d386291e623e5c2cc8eef203a0e6481f501d848e46d4a584e559caa4074552503fa07e2f341638c7ca07f33bc6e8847f18ab173462a501d8a0e13fc5514c8b8cf23ab441293d929d611a424c83f1049513d664584f519213e5e3088021048e542c67c817f2446061a5e7c5c30a8e1f3405992248d372f445e6869b0b9a3e5c5e795a317753fb66318297852e0412561cab30a0a2b0a7f3c3991f613f4e9798ae09f63168c9954f7981f20a1a7bad5770e1d39563148e5525d53dbe2e182869c2714742f547078e0e384a7a8c1b901c53cde31d861d09aa0b4c0104f1ba5e6306277ec5b10aae)))) (q (q (ReplayFast.packedGroup 6 0x177ca9783ef0a7230c46dc831703390eb66b392290c6a187c0a8864d01a2035c07c80fb0d06361c34385df0cbe198433a90f71bae155c0278c71075a0fe425d81e3050e2a3c0e28a0d214e14b48544a8f8b2a42aa343c1511ace034406b864d01f6361c06a92290c96360434385a7151e33546eb4db99b7207142ca4dd7833a066408694e29b7308345068c30951f0c5c5b2820d186216540e28a0d905a283457f81f7151d30c685390a51eda428c19790a88d0f03ec0a88d811bae14e407d864d0aae1a1c2618c309b0f18d46c385df07de516c0464d878c9a198487b81990aae04341f48cd529c5359e0a8864d1ace2d546c382f8989b31342684d878cee08526b3c1511ace044c0ca4d8187ea52626bbd18502c23f426b5cd6b1aee3f3a6b5c16102ca3b4a6b3cd6702a6056c7e74d679f4a058480947998f3239826b1d12302c2415a6adc5a12a15296e55791a11649212652d88489a7b026c05084488e6b131439a49ef83f627ba69cc4a5097a0de496a8d43197e291c08e8b3703fe3a1a699c4cb098a078a673c10f1b611cce22884250e65336e76e8f9d19b63c040b08ee099b73e747628ec891ab397446a4cc1aa5e0afa012c5d3004932f604780fb0a71327e03180691e65167ea8f893888ef1bac2cf419f88ee067a64ccd391215322e050809f0fce242a63ed2bd001a49641734c798b56092a63acccd1d0131c61cc81ed0ad5319618b80b91d490d2e31086170c2215141a54c5da90600d410485e4869718ec340834b006931261d29076988f143424f49f58c7627d2235c46b2345309e1cf901c98234d743f14bcf9d5e038a38dccd5094a3a2438d836894c3298469f4bcd8ab607b25d5caff038a25225ccd45f26fd2dfe2878c489587178cab79140955b16ac84a4aa5853216cc84a4a91a70a4a92541c5d101b6036428b948e94b707fc0fd8a5a8d371a6c27f93bc910f318c59592e10b8a02e40ff88871b6529de7d4954f1fb128be57081ff145d298625291871021297e62e927703f62982527c61b055626d2517cae1040a2702493c9170706246246ec8dd121a07fc4934a258e1e1c2411f933504c23d349d349ff892a46324fac2ad292527761ba841e936b0e6c1d648e9825e23a4260439b825e0e6a4d3c315065a0d4a4d0ccc30a0e321a4bdc3811629243e2e693ff0ce10e8625383a10ddd04a618a8128920f120ca6b48dd840a243a1cad315072920b62a789b4900b173457047698c72350c1e1812f0ff2166c11583ac8e0b027c04d8282889b3ad404580530899167607d844c875b359c3b440b5875a2a3405a455f8f7e48c438e8704891f02ac0824395a0e23042058c48f01610a5e2e68d6f14e620b43df40ab862a18f42a788050156188c2af8da9017217142ce85f7052e0e548c488dc8b3b20142af92490f561de46c5811d120e0de474a923115c216740ff93a91401241e05588050abe4a34680846513c656bc475ce81256a232a470c43f1e752376756885f18e511ae87d846a90bf2374044455f8156217c92483790f561de474a855915c255940ff8a830abe29da42fccd501550a5e09780b4815702ac30586030c22185c40282971b1602e443f810d013a153c0ab8713101902ae4028297017221fc6c5936d0155137683a9429213902ae4028297017217146c5887f021a027412b957908460c5419c863d0a9e13740a8885f026e4a2444685970b5641a47c6914d034a03a461380aa911b4d943eb94190dad217e05c887f1b16171418a885f111a0d348e388c709aa134c0dc84730a2d223674088cb03be346226ed48102620074a4d4297aaf2223491382970f56492214bc54f0ef21c747128595052e137477548dd81f602c2463c6091e7904a609480b4900b231c4028410918f10440f88625113f470c29e8ae08e2700cc7a44705a7524e7c9d3455fa4921ea438987ab0e3a1894193855f118e1c1444e474584f252022dbc5b70e8a065a44dc1b904d51036470840d249d223657092dd158522261068410910f11eca6b480583e24b4a2afc6411bbe14f42af480380623b6a253c4a72781086610c88a08fd3481401084731066195c0df85390cb64c741a28ea30c2a1334304833705d60064a70824b07d63b342c585b084a3168c6b541ad835a09423ccc3f51c691c9e33c8b7e8e170aac4014693a6da0672327c2a3054a27722afc7ab0f520de42fd44f58b9a384c97f4411aaf249243d587791fa605d427a870b08221a4c0ff8e250c9d104692487b10d221eac3c586250abe141c92487ab08222912385d2490f5246c43858c7919021734a468c708e174bcc2838cbc89eb55e47e9879924921eac3bc84f50d2607fc7128c6b0a021c9a27ad2490f561de4284870b0f621a4427f84f48f3305d452f47378a0628b2393cc751f12288a385cc991f1228ba349d2f31451157e29e855f1bbd17669f58ae08abf173439b4489a5e6327a208c1ff043e3a6216ecb1b0a0e2cc216ac5d31cbd0b1e71f88ea852f16540fd81ff0d2507466ee8dfd046a33f20c0cae103fe293a0bac63d02ea06040e88297058e150c6a882470726170c70886812b46542c8e283170bb250ec0bf42c783a2150c14b82470b86568c0c0831718ca526c16e827f015e0a7a14bc1d1052e3f9c0c0817503a20a5c163863d06060b5414c84a50822027c24490f5113e) (q (ReplayFast.packedGroup 6 0x435c142d0e31fd64362123c16521bd08f607e90c4836f35246a38668821314f405c8db308f629da058c31f054a0dd2002cc63016208f4211869b000a2ec412385cd0bda07f41f14005816208f40db8a0b063e0cec39687310e561b3c38e878b0d2246c414282410b9a51ec977837504be36442f78109000906de0db84a301620c7ca2b8ae0894702c4224c2410b9a0c7c1ba85f525f106de0588449048606da224c23d09610ea6396939c874707dca3741b7847a06da1cac62f0646174c97c437b84820dd62e686b8850b29142828a34849f51e471b8702848f2f742828bec847b08f4142869a847b1a6c59580b103ee08f41238cae847b02c412b8375041a318c18a86771aea08f41278b5d0746101426b90c1075236e21bacb2b016207dc18a825706ea32bc6ba8b5d24fe37121bacb2b016207dc123ce2d048d0a1663180b10b824b843c4824703f707ec9cc423d8cee169c3b540b19de6318c14280b10f12221c34d419b833608f4691434f862e0aa2188d3a90e124cd4152831700e208f4188817b19c50c1e31a942285db0cec39886910be2147491f42a7a7be1cc419d4285872a3bcc6318247063e04643c483170172171497085cd054e08f414281f127590a9e29e8eed0bea16ea124c88d11d5091e5de8bd683fb07dc3ca87970f3a1b3c91886d50d82098497b82bb04760cec19f82a702be06948988505049106de57c850515f905de82894df2a09050e34082ec8253008462592b702fd04663108317017202c46c58ce3021a04647588ea52526517c070868304aa31d208ccd8b062e338c08680b1025201c47408209023104a609486571b160c5c671810d013a18840a18a8f072234041ba90091b4d050e6c5831719c604340588143119504a632b8d8b062e338c086809d0c421834307860b1dd204a42f282470c8e0e5c3f585b0828734ac92741298252362c18b8ce3021a02745478391069e3402094c60b1dd2362c18b8ce3021a02c40388e810233081c66691aa816304a418385671a02081c10483171b16338c086811923be04a470e8d8b062e338c0868a8f060e159c680817b251a128c23286210b8606dc7ef88b50162178c3a8844906f61cfc0da814302ee552c23c85cd03f911261b68d8b062e338c74087f5026e05a426841b79a020c5c6718d8b021a4a3423281b71d020d3e804924e836f0a5439f95af043606dc33c8b3f019d04a670e862101720c5c2e18071184e362c671810d069e04a43e68571072e4624756924f181a4024224434f9b160c5c671810d0172170c26e43079c3a3b9418b8c5d1b160434671422f845e2fca182cd8b023a1edc9d4422f967a08bc616831f067651bc39692310e3a4ea444e811d047a07c41828071159e09046654305990e14246c742a9863e02e49ce872d24621c749d4901b274d08be5f9822f174a0c9c18282a90b861884ab785e31cde21f2154ccc9199614f41178ba5055255bc31683270ce21efc3c587a127d213dc65c4305959e08bc5d28ccb17e655bc31686d0845f0d3c33c8cc317e60c1c59e8a51045e0c1418c89ab159e28940bd933703e2232c4d04a259ff6315a4d5c2a5069307dc51292f6845f0d3c1a4822f060d0d3e18382f1062a0d641a78cc3135626849c28c578a0a32924d5ccc318be16c42418e591cae45ac62b8eb109290d3e5818307997232541a78b3d13560c1c6648ccb0a7a55445284307967a332c1838acf0b86352a183cbf32752486c1834d4b8c463ab42f1956f253e11e46a58e5b16aa23fa4d5c11d1356363e6a18ca498f316ac8b9487d9d5a0d3e65c84ff19850c2e18f8d8e860f0a941209519061605ec18c88ff10fa0c540cb8b55023a066407a80a323fe19e463c8acf01760c1c66482051eea0aea183c2c317e60d3c9f88307080931e647f887d062a065c5aa81990cf202e4138827718f23bdc010935d104931e65288cc90b5631e40ff8ddd1d5932562808ca4973303b43c8452981da14a259dc6210ae2196430e47ad945e3a5c42447459a0a1eb43a28b9904211d163a2820c95af0c8c4f0411b8c2e186408d4acb8c461bcc31984a5192a350c32b81e707362b5a526c7cd1d19286e27e85108b9f173c92947c58f5a082a2e7c5cf16764a5c53446b986161ae43e292ed0b75173e5268b3b1595101e2088406819f37f450d801f1b7200c40198e131e22033c2e74e13803e36e40c345cf8e02173c20483cf084137f6019822c9437007c6dc8033045a286c9b9936519fe39d40104a1b8c22182423c8a1b0fc936e675a808b01ae03ec93086828c6318c497d4d878c423b8a6bbd01127512e8e5d188fe9acf0a8c191921e9ac712943198b7199aa12fc1c98b712ad1353e2d08d6c98e307c4208470d843a544c97545b9aaca35e2213c5ef084e16e2368d431064e3a9a12ec1ff04ba1c0c38686d125ee17e475f424383ee51e4121944c986307dc03c8f04965b00646a74a8f8412081c01a475985f218d41814687a88229e225dc0ed01010e1e21983cd0d4e1cec986835d0efa0e1c2ba8b2c875b054432683ad0d0e03ec8a581611f92155c25d87168d0f0eb40a892bd009e3f240b0914a89770fbc6c0914b1f0e45248a1832f22890eb61d68151097616942ab808f01f2358c7de44bba24a2d546bb43ad82a219346b3863524520eb404792bd0f1e014c02890f70eb2) (ReplayFast.packedGroup 6 0x59c7fc8499020e14646f38de90872110c86d91db21c213f422d8510850b01147b9819300aa089c0008de71bd24364142848d088602248ed816709a10a1605390d706ba437c03480451ee6063481480950326015411380011bce37a405d90c50ef609c46f991db2102430c870804b03ae53343a1865103060a12053c0451ee641340c690290342089c00080a7088217941db83e3a4a23c321dbd0d90a3208f407681cb0dba4d141db9081201a0f5c86f43b7a0ce4312053c0451ee641340c690290342089c28c823d21ba03c40e586dd0dc24d1434480a7076e3c34572900d04f642045c390c4876f437405390d908a641341138519047a03c400090df07a6128a053c001014e54a478640a7808a3dcc826818d205206841138519047a437407881cb0dc21a2436e9345032600046f480a7201a42043a5904504f62e1c88c83e717c909ee211843d0c1a1212053c3b721b901161138519008a435c13d8f0d209a029c86e83b701ce08f4a7683e30d3a438433e8d68814f12c4814818f209a09ec786804521ae089c86f809d01ce146411e8001014e179486c83d729da1a7433e81cb298a069487090d5083643122f2c3e51bd9029e01c80e71bce37a4211843f014e476c35490e10cfa5312258d04d04f63c3401c80e70146089c28c823d000205ec7a581990dba1b6c3309345264a53b405383cb08462e5c29c4429a1ba3c341dbc3df21bd09ee826842921ba089c02290d7076e000486f80a30a3208f429985390cc2066413d90d907a6114c251c45503063fe222ac1a32ab6115436c427b80ba0fa4266827b02560222214c227008a435c1db80010a3208f41f984a3048a3fe4095904d2ab61b74972827b0851011602283b781d24132022c04521bd032e23393ae808b00041db8ff9008a12c481482270a3208f41ee94ed0d3a19f47a5904c808b0edc7fc80cb21b20f3c0228423086610b486e935921b50116022823d00021374258c1831e19032e82683b71ff201141138519047a032c21180a70d5219f40e581a70961032e826809d008a089c28c823d0002183c05386a30d521b0c33e81cb0196069c0d290e121aa11cc20c87f50922436c7399536876f089c3f780450bca1d1c35483b7014e4364211860f885a17be20c90da8bcb089c28c823d0cfa13deaad904c876f0d741e780450a3208f4a6583b721ba032c82688ad04ae54ec86244dda9da039c5c944b1899a438222ad2b114ca0edc008934087c703c411e803929da1a6499280a71b6a108c2f24227844e001213dc05d021a345c0984227847a09ec86e90df044e0f8c22a812b12fd115613d90dd08aa437a1f1c00107b20f7c86b8f0d00ba022a113d0e30796437c13d90dd095e08f400084a507c643646968cd5044e3c34718867f09e21156296904c87c70f9c66a427b99aa0f8c000827b08ca126a13dc45507960f8c000827b21b2437c25790db09624384234849a89630d8c11e845f2099115624a83e380020f8c86c846725f90f8e66a90df047a110421b8f7321b611541f184a382ce091222ac43721b6413486f84af00023fe422a90e302560f5c1138f0c88ab0d8c11e845f299243843a384690a2e47dc0dc84298ede40a21f1cf0d07ae0d8c22c927b29d908f611e904c865f108c1d34247aa82436211ec1510002091c786823d1ff2054c3a08fb485bf10cc342423d847a3ed40b090de847b091c78681830003137400090e1209a069c11e90dd0a4a115425180e505be12143ad875f264a19f40e580a702a2010c01c90811e1a062c86242df847a437421990d7047a437406b842308523dfc86d4285820e3fe2000c23d21ba0a1486b82df065e3c34a5286970d3a4ac4532867d2a82436426690df1ff2000486a81af209a14b46c9432f85be0a1486b823d21ba039407985ef1ee6413486c84cd21be3fe4296869b0d5219f4aad42df85be41342f790d9099a437c0ad8ff885bf0a1486b823d21ba3c3416f90d921be0cbc26e42df899a2d22142c23d21ba0b7c22b8453050a439216fd0df07c60b7c78684b102ca413216fc4f70c1e186c068805305be13541b2868124c10b7e16f84f689630f8c27b8f0d09623fe416fc2df24c112c611e90dd209a14b425180e50d1a000682681a3094608f486e80e5282a1c4415e800106620ce432343e3a09a43541f181a509623dcc251823d21ba00e486f852d0ce3551434e867d1b25191e296816528ca551227bc4dd09ee4132306c45121b513de3238f0d0072437c27b84a3047a4374aa28699264a1ab486b86710c191ab63238f0d21be00e425195450d324c9434dc23d111e4372323c0f31ee608f486e864721ae10cc2f790d921be413429684f70946039444786a90d5a19f4344848501961ed40ad8683899a3fe2323c5ef21b213dc06b8de71bd20d941f4873521c517be0798f7321be13dc11e90dd0bde435c3238671884610a42f24647847a4374229904d21be128c145875d0eb64c3499287a501e63dcc306c0e5014d17be82680f31ee608f486e843323c20a2a2f2d4dd21b513de11e90dd21c213dc29090de89ef43842588f73209a0f8c11e90dd08aa128c07280d709ee1d742428423085210cc86d8f7f21ad13de01c84a3268a13da2ddd30d2a5913deaa290de89bb3dcc258c0f52189128e11e90dd21be0f7c1f1cf0d01f243121bac3dd07ae))) (q (ReplayFast.packedGroup 6 0x438c3b084cd003e05cc044400f89620912003d0df21c2001c872800f06ea3c3402690dd01d609bc7b9404d800e439486f800f06ea3c34026925121ad013600390e521be003c1ba8f0d21c2064486d83cf21b20a147b984cd088d003e00390e5048e43540d290df21c2064486d8099008a3ed4000800f1e1a00ec076954505361a6434e958b264a19f4862881300a606840dc8f730a5a40a413290dd0d7a1d5486b400f800e439412390d521c200046f38de904f60194026958b218a204c007953f21c5003e0228fb521c2001c8728001048e435413d8065009a562c40981b92052040c0de8ff9034a437c11e90dd01d614b49438f7308aa435c00790d880cb438403490d900ca1a0a026c24721aa437c0d2819121b602649f693250d8e1b640298f73047a1ed402690dc80a706940228fb5047a03ac14081c904ae431419c953a800f091c86a81a521be064486d8099008a3ed4149800721ae07cc7b9804101d203ac02983e30537018c1ad4053808a3ed40f98f7301d2091c86a8293034a437c870819121b602640298f0d00c60f5c98890d90e9e1a0a029c3cb03e63dcc0228fb501d2001c86b824721aa0a4c0d290e10322436c04c800100a602240b984cd21b201a49f6932505360a020f9c00721ae437c87080011bce37a40f983cb06da3c3413790dd08d21d5422082fc86db00041ef83d721ba436422085e483e7091c86a8293034a437c0c890db013201147da81f31e1a018c01d80ed06b74b24aa241f3800e435c12390d50526437c87080450002379c6f4800f21b201a40f990dd08d21d5422083f305fb0c5c7fa91db092d07ce0d2819121b6026411e879a801f0fa42668b62800f091c86a8293034a437c0c890db013201147da823d06f212d40538f0d001e001c03490d905163dcc14281f3084a437426183ed119d07ce0c890db06be01147da8049047a0e1439e81f302410a2e2169130801f064486d809921be091c86a81a50526029c78680451f6a003c1428f7301d210b46dd93ec850b0f2c75a400f8322436c04c90df048e43540d28293014e3c34007827b81e203a486e8f73009b1e14871400f8322436c04c81a50526029c786835f008a3ed425a8049047a4c449f686bf0e764c6c1c28423085a3dcc0268a5704ae1e7c862800f1be6518c86140a780c60f7407692c9014d091e02290e1048e4314705841a848f437c870819121b601147da823d0002437407580f10a5a3dcc04d849121ca091c786803b02ce0f7caa290d70d2e1a8402c86f50d12431413d80bb1be62e1c12b90c32102075ca31424781d63dcc86f90dd21c2064486d80451f6a0a1486c824721ae109414582fc848f438c1fa824685fb1094a61424781d6091a142c001013606fc23980e284df437c02283cb07a6474c25890d8848f3ad47b941b183621b349fa89688323091c7b9819121c24134237903921ae0a1486e90df04de108c8f883d9008a3ed425a804906b60db41c290d905171cec3ae828a84df091c7b990df050a43740c890e1209a14b4237903921ae0f640228fb5096a08f4998841906b654d486c4191850a437486f823d0a4241340d380f103961b7436482fd21ae064413742fd81e2148411e81a703961b7436483d904dd0a1612386e31ee5091e86f80451f6a010482680e9048e03ac87082852052473486b84b524de3fe417e85190ea10a16826824721c203ac86f8285037a0eda123c401048e01147da804121be08f400080e9034e148c47a80eb0396108c8e686dd21ae4c34a6690d907da10a2123cf0d01ce091a214c46d0931091e86f90db008a3ed4786803b047a091c86e83df00fa1a7433f826f8a4201147da823d096613c2123d0df1e1a00042328247093601147da803b047a09ba123d0df008a3ed4786803b047a091c137c423087210dc7b990d707ba1372123c51921be01147da8f0d007608f4123807b0d3a19fc1378daf21ad09be00092b321c5091e786800108524acc7a19119246a0f945c390d91ee609bc12390288853146486f80451f6a00ec11e90d707ba12d43b642df808a3ed401d823d08ca119c86d8dc321b103ae87182df01d6000467c42df85363c3411e84290e490a6e12b800105364312075d0dd21ae03ac1ec90de81d7437486b823d008a3ed486f8011911e1a9c35f80eb096a1e7c00882de896313340b944a387a6437a0c8c3cb06ce000425181911e8643720c8c47b079601140c8842889470f2c0008437225e10a2223cff9085f01147da82750d8a4c942178d88887b09d47fc43b780021f72142c0451f6a0a1478680ed0d7a473486b4285808a05cc7fc8fb5020608f412290d70f3e1ef435d426f8a3241340228fb5047a00040d380e903961b743ee92e5036a09bc7fc4247a1be01147da8103047a473486b8227a99a4d4c3cf41a1847a06f427b8ff882cf52949608732814f00fcaa24045a1be089c0228f73050a08f405390d702ce4374826818d2052068428c80f103961b743708689261a0f6412383b70832121421290da876f11442f74285847a029c0b390dd008a3dcc826818d20520684113851901e2072c37086890846437c223828b240a43620b3c0a721ae01147b9904d031a40a40d082270a3208f40b38f0d007e03b40e586dd268a01f41ee90de82cf01147b9818d2052064c02a822700020a1423383ed0112) (q (ReplayFast.packedGroup 6 0x53ac1aa9361189902160328015010a0c0c0068bb5240e15cc52b86670a920192042c00d213e15bc032808502d64a9c1f680cc810b00342b9909f176a481c3338a571bad01960068065010602142b9856d07d2563c3e640858b8635f488c4069862e3dba032c64d001a011495e9237240e013c88c94870531011607c9118801b01440438569001a027c70b8317014d0036043838d07320e5c0348045001a399c00a8579151e03241e5808507e60fa40f08065001a323c060800d2b6205b439380048183030437d81ef207901966ff956f001a01940b6917280cb55bc117806521d65374068c53300090326064808707320fcc066d3d900090326006808700d20e340228a8f07d2399c00a80c1115240f2060c29905f64462043c00d1cce03042f180868183014404f8e17062e170c053ce1d1199021e0348045001a399c02880150f9a2934403856b213e021c333800507da295c042800d014e15243fe40a7814e041417d95b1045d029e41285150819021e3108051008a1f342b5909f07f20efc32f865900a200d46998531000901a60228051257a03443e680690ad6427c32f80fb0a720012034c04500a24af406a864d073250a409f40458c4200540068e67008a01a404383e900a201f42f182fb2b61021e02883e900fa041411740698c42014402283e900fa15a41cc801500d24af40c582ff24c204da03ec029005e2d0a032c06523363f940668f9a80d30fa40a0832b0c1234742fb800480cb43b48d28577232d0166a679172809b2d848304045809a0504018802f0052049400680451cce53a495383ed0bc60544000917322da45ac80791550522328c22b84b51f9a0434834903b01e24a0a029c5d326a901363268d1d062e427ca404045895a00c4014802f001a014400a804d0782011431d814b0d021f8c17781bf00a6021407140538c9a062c181802f04aa0d042388d1c808b0054022814105fd0116256805309a6143402683c1006200a4017800d1cce014400a8d1d05f60bfca74812502da011439f8ac3227e0164651869480b344ac25a8fc680a700bc30594e8809b00bc02883f901f64af40a081c0809315cc2b6839d246e03443e6404581b206e408d8034802b18cc4508d6d0009001e1f386f30cae197c33b87170c3e132c26284cd07ca0fa49978473000e00541cc80452b1a0be430c883329ea0bba022c61f0ac2339a00ac3e70de619dc7f88717099613341f4836508e6005456582f90d0220cc1774015800e0f9c3798ff10cae187c26583e507d24cbc1b2905b1ae600d2003c4c5097e0012000d04d002a03ac7b980490002018c0c44001800e005486e852501e2064486d845b034e026411e8791002a03ac7b9804d21ae0164024809b000e143402280011bce37a40328ff900d2021c03e90e500a64312043c01521ba4364251819121b60d8c98680150f92437203ec3650f063fac23a86370b1a038c264861d2a46052408881e1055d01a600a800721ba149407881a7047a1b740e54065802a001c86e852501e2069c11e8001218a019497286dd1345019602282751f69014e00a80eb1ee6013486b80590002379c6f48293051a43548618df304ca11141a1829c809b012400a80eb1ee6001c86e85250322436c11e816703110126003801521ba1494078819121b6116c0228fb50796013486b804906be1094242875d0e76530486f404d809a43641e58015000e437429281a7008a3ed41f490df001e3c32026c3cb002a001c86e81a70322436c11e836321be1f243a3867d0f69007e2218ff511e5005686f801f21ae064486d80451f6a001c029902900ca026422d81a7002a029c786926f009901960c890db0132007c86b800708b6069c00a80a71e1a01147da84b506be08f41e583ed08be4362029c10309fa548436994c6802b030400f80151e1a014c78690d7008a3ed411e90df02f212d41ee84c312f9014e0228fb5003e435c0248007047a0f2c03e869d0cfe437c2918daa802b064486d801f21ae0d7c00380451f6a08f400a83cb07da436409c90de802b014c7fc80451f6a0054081926f2051005686284d721020324060801f21ae001c0d3819121b608f403290c3051a075c87280152b1219f428c81ca80cb014c7fc90c5003e435c00380451f6a08f404f806521ca0a4c86a81bb0dd6436411390de80cb064486d800708b61f5cac481b50a32286c81440538322436c00f90d7008a3ed4003827500a63c342178f731d6a01147da81010322436c22d823d07960fb40d890d880a747dc34e92e50dba03040228fb5003e435c0248007034e08f4000807300fa39e41e58467093a146402981ce803f001c0d380451f6a08f40348ff904ea4b9436e801f0182019200fc00700d23fe40228fb50202007c1e5819121b6116c0d38099047a369407690c5227a3c32034d2511e1a01a4814809d036a437c076800105be038a034cf0d01da01147da819121b6001c0d3823d09fa531c04386d900cb0724029c339199a431200fd0df000e069c0228fb50a460f8c007c03b0ce1001e0c890db008a3ed487090df000e116422e90d921ca007c0078f0d0076551434b8a65099a10f2007d0e10322436c003845921b2114486e804507da003c86b84cd009b01147da90df096a064486d823d1ff205cc08091d305163dca00fd0df008a00041e583751e1a) (ReplayFast.packedGroup 6 0x27144d8820513d500fe46e803e8123173c850408793de2e82042c4a7188901ee2e685c50211019e76c839f11c607b2032c19923fe007e07b801e80b3474c6eb404b8b9a42d2023c3170172066c03840139432137c50a400385320834025908706060a64106804b00b2000c0098aa5155a011c3128de0808f4b74023853f1dad011e0a8908705f60af484a8dc91b8e227c2f985530efe1de435987950bda17c42e480471e0a08ec1f7808302d61fec93a838880b3012c106829900ca000c009804b25a608340018013009601648bc829914ce421c55282fb0de24bc41e18147042e1724953859680cb0c0c8434059a5a626ba02ad21d0009012e001801325e628ba023c57508ae03bc68694a5211a1a5c2c592bf2aaa41fa009c20d0532004c8218003002628345d3833e802701942d980590006083414c80130606421c01f84e502ca296c78e83f519a900fe49a894903ee247a009c0650b660f2c2d5857500b2000c1068299008e012c03382fb00aa3c1401f95450d2e1a6495892bf0caa01ec7f982d702d20b4c83f8faf21120a3c1148013026a422c1f883e7212219ec846407b8796021caa2403f807e00ec8458faf07e20f9c0b49091211a342c7f94055941a01540fc89bf0406275202ac3cb00ce15d402a817105ae0b4c03d80ed2a8a089434c869d1f66431c32a867d034a021486683f107d6432408a90ca810b05443da407b82a23b3c7858f1f03aa069414782290dca1ba432a867d00f61ed4793407b87960fc41f58f21022a3c8a02ac07b01ca03c407480ed038e3c9c75e859500aa123405d407b8796019c0b4857500f602140488ee71e5a3c8c2c393d71e161b2c36681d524f24fd46788228812315d4aa282250d2e2994048858727ae4012048d3d71fed02162ba85850b163cb411290d280f70f2c033816902a215d403d8ee7034603fc1e18f2280f705a40a883cb0aea5514112869714ca01ec04880850b1650547fb409188c24f5c6868ffc810b551434b8a65010901ee53283cb02d20f9c03d8085a82a3ffa03dd2b10aea54b2033c575041a421c78e803d01da5514112869700024ac42c3858b223654b4889404b841a0af431482fb0c82421c0bc8f1d0f621ecc506811d00c600f407695450d221b046899345067621640d28dd12a8e17c2023c0650b660f2c2d58575041a0a641fa83f707de012c17d82bd008d012e8439111222a444c025858f0efa0d747be87430f46295a023c0650b660fd402c820d053205b40b580471fe63e8c7fe84b50986296a023c29900ca16cc1f7816d07ee0fd42d5857500b2083403d80c70d9a4fd4023908b21221df48464047818e1b14942810102a20164023806680f73efc7e08fc3082e1df2032c0590006083414c909522320c0c17d82bd010a01940489003013e05b403d8fc6813f083488c80912006068c84a81f9057a0544795817101da04ac52d84e119a637d2048c2d702d6541203dc1f902a2040406386c5250a019e259812080cb0af488c820d212a26fc4ea820300ca3cac0b6816b1f8e400c06381a325ca1b74312806680cb0af40a8911901da019403d9003010f1a5c5329414810b0a6482f4067aab2373a032c2bd05ae0b4c8688cd12249016614c80590606445a02cc00300b228340a886450f661b0419f816f034a1ec434893cb0f561b3c67785ed0a56115c14980651abe0244033885728a2202a032c0f1106e20e43c84059841a0a648494003853208342e78aa5155a01640328299210e424c17d82bd079615d40428a6913862a4c42288410afa1bb43968795047608dc19f833b0bda17c4076828f034a1754aa3829b269e000a042c299210e0bec15e830302a20f2c2ba808514222c14ab280870dda1e5495f823b0be21a5c07794a5251e3bd2042c51902a2021440a89db103255942dc872d0f2a0cfc19d85f10bae17540d2809181e21e42043d56504ba1bb44048236810b14640a880872aca0974376823b012e018c0424087a43a4f6c5944085aaca16e412e86ed0e5a1e54146823b067e0cec2f880ef034a115c3c84065841a173c14c90870606487465085011969016614c820d0b9e421c1818aa51522001202bc64f056901260428065001a446402c817f0c7601243108057003a00cca4181e3028651642648bf101fa0ffa02bc05900ca27d4733804900ae08241a5880680af4464024820b0532015c02d9486810b0194024805913ea18eca5a82eb100e0aac38586670f8901660328001057a003404e809f0122026c0508f8d1e72440c8b1903b01ce0a2402c8087201e45cc0d4810725b501660a3800d00ca399c0428001013e440c1448f3901363e34073809d207602848b18067002a021c02c8c8b0fce13343f9916d22e213ac0d6408781b6019473385e6810b028406d809f1206179c3f34065809200341e581dd00ca15d41e18957057a327c042809d013e026c0508f8d1e72440c8b1915b2076039ca7784590e8e4c348fb813d201e0b8c8a681ab2a61021631080650a8601240ee8957001a05fca1a8637078615e41284065a4b601265da8175002a427c63b400d802a00345da81750092027c04d80650b862f82032c09b013e381c7c2884680930034032808507d20e64024816b254e15b432f94eb000901260328085073a0fa400680150c4248dc07c82ff060601f4024865f0cce))))) (q (q (q (ReplayFast.packedGroup 6 0x3ae0eb896b12e225bc075811103de3f7cac1896d08021e320f7c96f12e207bc4b2817709c2489a0f7c1d725aa25aa0ebc97103ae0362075c0eb249104a60f786750b8a18cc18b9045237e17142a7806f023607fc1ab8713264204a20f9c271030d07be0bb88dd03e60de41c081ee83e739dc49541ef99aa24c20ebd50d00dd05de4c281d712a617340378177125a17b43ca923125d603620ebc5cd00de05dc49681d70bda1e543bc86cf24621e2ca87813d03de260c2ee897301b207dc97b81fd04c217e4a3841ef82ee24b42f687950f1643cc4b0417783ae05dc33b831303de17340f982f30bba178c72d8e5283e717340f9895302ee07bc06c806f03ae1efc3e092310dce4e344c181f9036107ce4a981cf12c107be06c81d700de04f47c4877f0d6e48a48e4895282ef01bc0bb813d0b9a07ba0bbc31702ee075c2d0898312e6172c2f687950f163a0c200938f063200842e187df208a071c002417780de07cc4c185cb0bda1e543bc923101b23e2409e85c31b3605dc0fcc1f1272225820bbc5c32b0205da0f9c97303ae07cc09e81b103e20364a37896083e7173403781efa75a07b60ff80d883af4bcc4c341cf864e4c4a0e4c519000901be0e481cf0382247c491853d0b9a075c48b850700de39b448e8921247a004a0ebc92301b2070448f8913111601ec48641cf924a03640e0891f124614f496981f1007e18949248ddf0f561ea41bc878b039e16fc49341cf81b217ec48941c183821f2c0e4909f25aa004c48b847f039e24946b685a11242174c3158cfb1226127c193850d0e3624420e7ccd507264b5448b92a3213e02340098d430f9605d42b385612492092c3d880170d2218dc16a892083932464280891a8383070400241c7843233540d48d628383247496a8507122d06f69b3817480df248c2e58cd506f201bc48d407d803601f20ddc2f50b2106e617a8a828363150c6ad405180a23a120d6c34d16c906ae2a58b5283530e641b441a38896121a0d0c16d1125062617b87ee82f30c5433c81510c464a8c66a95250a721fbc748877311c20bfc9e186331ada25e4822925d0ac631ea06fc5a12655004e06f8a0500260c7c4f940df81be48a40b740df93c2004c06f8ad71409037e06f8a1909fe285a06fd3d9104a11ec316850d28222872032c6771745004e032801300aa2452009c065143205bc4e5801302f2285425284bf24520474502921f054a27ca009c01301be019450c89cb13c20a8c0b78633094a134c0998189116d05e60328eca8027004c0df833680270544032816f02f252642ab83ad0986004c837417991aa0544032816f0c66272c26384cd2ad212fc50a80132b2101960b78ecd00ca281417989e10c5a4f6423d8a73143901960328915243a037e06f8a1480cb0ce40b78ecd1ada272c0a88cc105f2019418b89f302f20b4c94e81a1023a3c1c7b041a182de35b40a88cc119b505e64f9816f02a235b466089cb02f2047439793a880cb05bc0a88d6d19820194190904511aa285c937850303320afc2218a1282f3350c6b58a15023e3d82032c33902de3b340a882f91ada33044e582d302f204740d089f3264e05ec9e182bf00ca41120d0c5131c1a561a0bcca171a8605e20cdc3310323033ca42418b8cae29820c4c50f142d05e62808a1482df287c9798a1c808f4ea40f8811d008d059e18d813d13c22d0408c8a6d04862db209ec13d17fe059c5b5830d2452316a0b3c13d17fe0af47d68c5b0cee059c2868b7f0a6a31420b3c13d17fe2c3c18a8bc3064e157c63741499a86001209ecbc3063e0a9c62c413995c205240b3813924522cda09cc139026a2cc209cc167029204e42ee8b37027a04fa09cc13f0b86059c0a48b330b9604e459b82f30bc6396c84d41399666189c09c4167827e059c598928102322c620b3cadd000a33540888379064e18b4487414995c2173457e82e5271d05061069094827f05047e98b37027e2bf453189d315c204440fd8b310cee3b020a0c9d316663f4c59b813f15fa2014570922915ba4e3437387970bd904fe5318ae1027e2ccc4318110827f2b84531880513a64f3c5988fd3166e168419c8299000a3e6410c8b19092a2c3423f913a827b49243d886910c72150c2e1862110aa046458c817515c20d8458685a30f32201c125943482731fb45994135a4921eac3bc85d9000904ae25289b4824b45ccad8935482434b445a7411ba3a6023ca4c859c822b07dc9e892f682230014080c10125aa2f2a080cbeb15da040457680051baa2fb2086c079021307fc11d857d0dd9041e95081038ef21e546c2410183fe27ea07fd3d91d5a1dec47f40f198722eec54a8243160d021e0438a7881d71ea48d887b10d2213d2073d42b248d036607580f10202251c33a80e71292392406c40e78202251c078821901ce4b5407f893e820318cc07884a50fa604044a0848101b22524081894b0c5655fc28789448207188c2d086310a86177c90586570cee0e941c987d105f1040607889e325aa24fc4a4848301b103fe23f894081f74f64412847b188d00562d3801481e3250c280894481d73f4c4a740e784321f4c6b685a1129624f467d862b2afe0c9c286871b1275036666a83791f522b82064c4d10ee2161468140c7859e0bfa060c241061502ee2a28570814f2a1418f8a9281431884859409f94aa) (ReplayFast.packedGroup 6 0x4746a18a35146227dc44589b880af18cc02b870f000a1aac66a84a51a860de4ab483b307c1019600d8065139a0a6c70292290cee18cc2ef82f700de0a2c0bc89d10a02273a032c01b2452271457080ad00ca18b412840ad8cee18cc2ef85a70b42033a032ce050c3e19dc4e3813915c20c5431982f700de48a403289d70c02004c8dc848309d210847588d75135e090428289cf19aa129413d88d32219019631985df0aea16b4018c92f000900be19380d2803f5264113401b803e48a405680cd00ca006c017938b030900be30f8e05062a18cc33b85df0c020bdc8dc83450b6e00bc91481871aea00c405a93f30b06134205ace0505ee0c5430f86330cee177c2d0860123720d142db802f041a061c6ba803102f60c642c58155007e4cdc094402f895a045c19581870b11006e33b86330bbe168403282491c0a083491483151c3a0bdc7e5861f042a5014a2c801b029e51546ba802f003a00c405a8cd5026206749f880ff2556478c13240b58c663f2c30085df0b4202d4252820080634dfc44c8878805f516431994050c3e177c00d83a1056d006e017801b006212b408b945516ea25342c4819702264a9a032c6770c66177c30083152452187c6a680fb00ca00bc00d832b0b020a240c881ce8513006c0178e0505ee0c546a686330c3e19dc2ef832b0b0218040468345030e073e08b894c80cb19dc31985df0b42180483c83151c0a0bdc578867700c903ee33b83151c0a0bdc2db8065842a381433b86330bbe16843009079068a019400240cd803e03ec9148e0505ee19dc31985df0b5a358c0668c8e81f7033407d41038a122de207dd2291c0a0bdc33b86330bbe24bc64740cd819a033e33b86330bbe0c542d680cf0c260b0a066c6770c66177c70282f7245224bc6498004815b3814056922905ee19dc31985df062a03344978b2710c2141409c882527b214541de40cd81b218cc2ef8b110b5a358c59384e3053a0b0c58e40ad8cee18cc2ef85a10c02381417b80d9062a02b409e8079019a46e408180fb27b23d5424181388207381417b80d92452138c2748b25027205e46a140fb9c0a0c5417b91b901b204f403c861f053a552c79440cd8c66177c2d08601027a036483c8b1b074e2c9423f84e306fa3d14a97918c815b19dc3008e0505ee0c5407d80cd015a20949ec85130a2a126407b8ea4815b18cc2ef85a10c0241e41d38495164620840568dfb2319033633b86330bbe168430080fb20f20e9c70282f701b20c5458380cd00f2138c1c091b91e8903ee33b86011c0a0bdc06c86330bbe0c5491491b901f620949ec828b0a2a1dcc4ae93c3088635d207dc139000a3814570853d245219dc70e86330bbe180417b80d919aa12946a18bc106f255a42a885850eee46c407d84e915aa2b9c2e681ce81f7129c70286770c3e38741d0831505ee46e414e8eb11aea005c6fc843b210a16d403c8848819b41e458a40ad8c66177c2d0860108460dfc83c8495074e463200fc0cd0aea381417b8677245218cc2ef85ad1ac6040c05680cf003e41d4ab4828928ba1dcc26940cf862a19dc06782c2803f15d407d801f1c0a48a42ba863305ee19dc2ef82910b5902b606681030aea12ac1448e050cee18cc2ef85ad062a184c16184ad0c36185c91482f71ac6187c0568ce720964df42b8924f10f102b691486771c0a15d431985df0b5a0c5430982c305ee358c002801f904a144c18a93d9208a521c24c80ad003d0a2633b80e1280a0f247db41038aea19dc31985df0b5a3bdc07dc613019d03361448e690b4e3814066922905ee24bc07d810305aa29d416f870f0d5e4e3456442dfa452169c70282f7125e03ec53a904f155d0b5629d81ff1d7e49b43bf86b7272229aa081c92924da24d207dce0505ee48a40fb870d01f60aec08190bf12b5040e08e828b000903ee38681f70e1e1a946b2895b1706047c2e9826e819b381491482f701f619dc379892f07ee033207dd2291c0a0bdc734892f0b4e0a2408185d30c5e03ec00242499c0a0bdc33b92290c3e3ac48e58b910041040e91481031706174c91488850cee187c2848b771d62092423c41038a76040c75f40cf9c0a48a40678609062a0bdc5c880210b6e518214ed1b908410a6e283813885130a2457042919ac60012145c3151c0a0bdc91493d9032e54bc0898cda8513172c2ba85e3051248a414590ef043a18ac07d934b02721e4c8d88f8b0a1e2b6a145ce0505ee48a4145882527b2143423d862b28210a2e2e580d90272137c2a085ed0f2e1e4c37391b11daa4e347c583b32a0e2b62144d22904650a166828db084f710fc24a426fa82e17b2132c4bd000909763ac94d084a3173407d4247aa1a2b8211ec4a52ad108a66c082278aae130a101d391022107be7128ae083db1cb43ca93ba83af18ac6c141298252044427f8966825303ac094923d12da075c914895100de08740f785a712d607b41da41ef9ada03aa0ebc0eb025248f44b681d712d614ec06c85d300de1f1c75f41d781d6064e33a85a70bbe1d648f3412983de03644b3896f01d619d42808965032625ac094940703ad064e25385c1073e4b64261909d0c26064c1614129825203aa0fcc11d1de907be4b1850312cd075ea87806e81d703ac4b181ef03ae05dc3d8869106c225ba0ebc0eb12c6075c4b5909f0a1225920f7d24912e1)) (q (ReplayFast.packedGroup 6 0x2860a581ab05a631f2032d21d0c46129431d8085014200b4032800701c6035a028c05102fd038e2d780dba182092a06bc71306e10196032809b8c4618ec01684a503c60284916821080cb00b490e8065010a001c050809b006634646a1409b894a48b4308862319aa026ca2a93011e6e055204dc6110c76035c6f2817f01360b4416b84d8813716cc2cd4065894a0f141e384bd28aa1294016922d0cb248740508317075601945968d3d0e0a33740bf4065894a00b491680a10756515404d8833094a487431d8317097e134c0a580650355026e25286572b3e0ae2016d21d0142021431d84a50c46038c06d802b013600b483e861c81b7038c08b8cd5071612941cd8d43024e036c003863b0c4600d407f8e0103ce0c0c32c8c3302fd03fe06d8007010a18ec85b80db000e02140a6863b066651a2071c11719aa0e2c252839b1a86049c0428413232a05340718035045603fa071ce1101b7350c252863b0236036c05080850ec600b408b812b03d2335407182ef09aa3a4c910832d07824f6428b40e38c46046c31d811713c602144ee80db01421d8c016812b03d2001c0a6926f21f2060c2d581210782038a090c9e30822080208dc11713c618ec18b84a50cb2195c16284bf097a4b5c01081271e620cb45e786fd030606aa06dc11713c60214252862308260f0c8ca814b01b6184425f935d1e6e00840bc92590305036e08b84a50826052c042862301b653ec0fa40db822e1294209814d232a036c2cc8516822f350c05080850c76129431181170cb21d8c08d81e7024215343a68cd48237046c090c1170b8a028425280850cb2188c6ce8b6e8237028408b863b000e17140ee85a90236155ca8285270bc6049208dc0a1010a045c32c863b000e17140ee862313ba16a42ab820108220c0c0908a0f023508062f1822f2ade56c48759051080e0c0a0eec623094a18ec04280a1022e19642e2836f248e12f208bd2a3022e335418b82c50142021431d84a509aa3a4c1b2847328ba0eac0ee865728aa20cc0df82b883bb1fe43b14117862e0b1405080850c761294311814b19aa017408b81ab0e9a0eac41e8034835705e41b3932082f305fc9b08020828737e45f040a18142427c3088d510232170c0428317094a188c25e839325ae00840a181551e6e0b4c1e38e930fd206fc382864882ab05fc92c808a8287008425286231a7e050c0bf92590111050e010861102a9001e04284a50c463354003839f07260e640a186570c2217a476092d70042055679b82d30e45050e00380a18b8633540428317094a1d8c0508561058a06a2003c01b010a18ec2528623000e051cab081b905ea0bac32b81e71021001e66a80850c76001c32b86110bd2177c0a180b92311050e31d84a50c46149c96b83e71e6d001e6a18cd5094a53ec042801b0c76188c3a694f31c221bbc6fc8071248e001c32f85df07e20afc04284a50c4618ec66a94fb1a861d3400d94f31c221bbc6fc8071023a0de45e58b1727521c3c352905c800f0c5c3118143094a18ec6a194f319aa53ec042874d003638443778df900e2491c3b181e9023a4114334827f0c962d5466683ff000e055409c8111275248c43968c4082ab3d745bd4143810a18ec3118cd50e9a1d8c6a184a529f60c5c093801b020235340f48143296a0534199408599aa0ab4155861525461c04042809b006a0d441c78365071654048e98179035648a43898411092a16cc0aa8b5b059e0b341658f57233a460c8cb907b204243b4076809908b2056494841ab82f24a8c15582ad010a026c01a8365071618541a8863b094a06ac7c084d5029a0b8416793771826073e2d6871683574a8c15582ad010a026c01a861506a205e41c583652a02474c1c7830302ab12542d98a0f02aa046a0bdd3c5197d05e695182ab055a021404d803507160d94a8091d3071e18541a8863b094a133c2938513015e3b3424c85391052046c9008154810b1294042959f1d51021631d84a525460aac1568875006a0d9426a82cf05c202141c584952a0205e40bd8713011a4844414801282f718ec25292a305560ab443a803506ca135416782e1010a0e2c24a950102f20c5c3898dd3293620a432f80130bd216cc91a4179855a185418b85c306a238744aa4085862e12942e2808511c622eca4d415599e64ed49bd8c36823716a46124117a3a63de404441019a9a00d207fc637078600740d58cff182503ee9f0835881a718dc7e540cf870e33a2066c1dd2b7102d648285c1023501962ab80ad00ca1c62056c64d1bad019632692e90952066202bc2c7227100c671f92a08037006c0188d07245219dc70282f700ae1cdc51040578c66177c49790790b42358a018c03100ca381417b801b00de48a40568057016a33546a18379023a05e45218a452ac6040205ad229000a27945188a35104a0a8c9ca851518ca26e202bc0ad1c0a0c5433b86330bbe0bdc03792290c3e12bc02b882527b2324c145874500b2143428a847b00261dcc63284e324ce027c280862d2822297c6594057895e0012018c6770c66177c70282f72452146401886770c66177c70282f7003648a42828057016a16846b181c8816b381417b806f002613a428c867720f20e9c3f08a2108fa27fa02bc5051c0a0bdc18a801b00de004c274829d0a32019433b92290c3e0b0c758848300ae) (q (ReplayFast.packedGroup 6 0x3c4d4807b1359003e007898d133a140496a8996801f140c4ce40098012003c32086250011003e0078093001e2b82049c7ab0e3a3b0c455400f8012026404b8d212491002600786ff0d3e0024073400f8012003c6af8844801f002447c80090a0200d4477400981e60024007406b823e359a007c11b012a025c06280b10c6a01ac0078099012e044441380bd0632024c87e824d01fa0b9a049c093012e0bd4094884b0ffe07140fb825b067d02f604a809901c640d417a80bd2049038e4ec8099228e0bd483680bd838a04a2058c06b001e02640498331016202f443583231f1e4f9489040bd801e02c404a80971ac21c8411f8d5f106a13fc41740b1918213fc45e406b812a01ac28680b1017a22544379387275631ba05ec00f00d6143405880bd01fe040205ec095012e045a058c06b0a1a003c04a811b017a209c40e8c9b01c60474058411b801e20ac44a8095012e048205ec095012e02f408880c59ac21c741d440bd801e02f412680c50e5a03fc19d91ad06321f6418380fd83d6094a062c093012e1b3c12f40bd801e025404b80bd1056048444a40bd80d61d4404a809701fa02f4062833110d60c8c81640c5812a025c81582f50252071481140bd812a025c18f931d205901ae00780bd012e046c0359055018a22540e287d9024a0cc443583232209049617a91008243213c79281f71001031604b806b023603140498f7b031a3eec0908d4311720494198886f064e4412092c1bb109e047c3ed4121801e01ac0628093012e046c7bd818d20aa03fc058c095012e20d44158827038a19cc3e7862d0376208a035c00f012a025c035882b104e358439086b10132025c2de883e80d701ac04c8093012e02c412f86ff23621a7c97788aa8163003c05e806b012a025c187871d0e5a1c843588099012e147c19e85bd119101ae08d80c50cd602c4007866d024a0484035882b063e209a092c32328110486437831f10d501ae00780bd00d60484400831f0ffd048604980970242225409481c51ec9048604a8097285a27c4427411b82420316007927f018903f600780bc818b025404b8f63206623b4818800f0a3a02f604a8093012e230408880fd106902c60c6814880d7024c04b82f51eed003e05080048013187c05e8009018a025404c80970a3219d4058831702363ac4822812504da04ac817818d1f72414c035910b0a720f2c0b0800f03963c6436e83f30d7e548488341258c3e19d408d8eb1026a0ca433a8124826b024c04c812b062e046c82282671f0504ae08d861f0cea3ac4092d35d26b214c2090d0090805046e3d3945f04aa1e9c9378099012e355c70787292b563852058c0f3016101ae33a82bf2b4201aa058c0b1109e207407f884a8163025c08d882b104e02c441f411b9abe1ad43ce86752805045e41388230c5a19ca080c895247e21aa07fc0950126025c07ec25f0dfe4cd46b040f3803621944578ec30e421ac4073c097013216f448440e38e3e3b0a044c035000901b696e813480d318f4001404d9876140c6274035894a12fc18b8065243a01a425288e9011202840168035060204141988b611e5e452c0268177135a257c1ef80f2809b0cc45b0914b1e5e05940264035894a12f418b8065243a01a4474808901c6049c050802d0c4643e401a84a728560e4c1b2863700da16a429794bf043612540a790f0806b00b470e84a5097a038c09380a100ca188c01a880d02ae039c47b8175254900d631b84a5062e01a447481271c3a00d425e80650142061427987ae81e718b45394089811203cc0cc40e3a43a019401684a50c1255a45c8802124c21dd4a4f84d30fd2061a050d21d005a12943198d43003655a405083312951028666a921d1a8600b425286332ad20d94093831700d223a4032862301423fc4080880d1bf201c407381b1038d01a690e802d094a188c04e81131a8604bc093818d00d218cc66a84d523120d940508035101a197c0a140699a860634093812f013a4874032802d094a188c07180690c6e1d9407e881702fe0dcc15781e11bf2055c5f085c310a6335207ec02d01c601a407e8105066203fc5b08e4281ff02746a1812f024e1d9431b818d005a12943118373055e078413e40fda71604da034ccd501c6350c0c6812f243a00b408980650c46462403480ff0b5236840bb881701fa22941b291d50dae0eaa07ec31709a214bc77d80fd08d23fd48ed40ffa43a00b4089809d00ca35fc279863e80d3350c071818d243a00b4089809d00ca03fc6bf8069040e18fa07fc5e30b524e2c09b81051885038e90e802d05fd028618b8f9f00ca394c83c409ba0163cd40ae9166810b0bfc8b54065805a48747ee8065005a026c04280ab19aa0e6490e956f0bc60bfc63c40858142021206bd3f9050d028604d8065005a400204dc09b00ca4874016830119aa278c2578519079604144f4956f0bc613bc3b392b125ae4594a64915d07ce45ca026c3310099026e016810500ca278c952408580ca33541cc89e3005a12940bd82dd010a141c5ce8b9505463e849d0408596ee3e84689406599aa487401684a5003618cc6a1956907ce0be42ed4029805600a4080402d894a0214003802d243a01944f18cd50716026c20f802101ae18ec92d80a109a60bac26a8473037e475428b93d90605028602f863b0141035e02f863b0826) (ReplayFast.packedGroup 6 0x188430f86051bba16cc209816928a5039600986210c462d7c5468170800304ac00080e525a2198c33289551a5601343029533199a4dc4944815719ea4542095c0010c3e0bec7208117820a2d82072cd2b0c3e0bec310820d1b96283404f833506463902000c2bd009a188430f8003199a0a7c9b8831d04ae0394000812b00261be46df8ea117be395c2c9830305a20b5c75b81511cd635c422b8293022d04ae2ba861f0c4618141e583c329fe0c0c9258d151b46393472384530582342c1dd8e451aba1d0c0a5932528520a0469d40018c3e188415e85750c4618140ab83cb078653fc181924b0002089480f812b1ca1055e30f86210006095c31180130b66395c7508d2519fa0c0c1ed8c9702a239f40e8832f0e0d04f630185ff0fae11da026c6210c3e16ac026861f0bc655bc75b40ff8c460012078c4e11d5503060ea82350442337a026c5e31d6e01342e985e31d6e188406085cd198d03061318ddd25e60602026c6230bc63adc65186210ba617345708cc725ba18946e78acd08f61424642807111664a32009c04d0036055c078804d01fe19d40098ec1018204f42be816e8183030402681f103fe539c09e415782ae30040788157178a0c7c0d58a9d02ae2f14182888283570c7c0d580f082df1e54a0141678cea449a07fc1b1009a006c0e1815702ce2f140b78005009a03fc2d08f990a0e21da07fc0ff002605bc09e81c78afa07b207fc0c1009a07c4a7380fe82cf004ca3781f1000a059c0ab80c1009a07fc0fb813d29ce001c54e416f809a055c6298005018205bc09e8fdb073e210c61a416f802604e40ff857d0f2a31542f6416782de059c0e1cbfd09fe2fea07fc0ff0279059e0e181670646013400281390546028454d89a50025070e0b3832305d9059e0448b6914da059c0bb8ad48377396c0e1847882af055c02681bb038e006c54341c782ae06ecac98a7a8377174c2ba80c1009a187c0dd83170cd2178c23c8e5b061236e40e1c2f5237106ee02686750111055e0dd81570386004c2e9804d217e17b40fb81670f2a1e5c3c992310daa46c4a2682b328a237c45d482a1042e0c648be41c38376174c3159497002617b40fe8503177d06ee2e9862b009a2b9ca4b801b15e9055e009862b043a174c2f687970f261b7c37391b1271215fc7c585f9076614340ab40c1818203c60b78af515ce2b8418f82a6818306ec09e85c102de03045fb850317f503063338659037604f42e0865f1ca62a640098667009a19640dd813d01e2141c2e0865f1ca605bc0fb829901821ee40b3956103863b042b285e30fca425a078c6670cbe19640dd813d1ca617040788012837706ec0b781c7150e300c9ca82a51751071e0dd81cb153e17340e341cb8b720814a3785cd178d071e42493ac838709742f040c19536237c5fe80c1041d06ee2e293ef0b9a35e43bc8f89002505be00d804c81cf4a2c09c404d809a06ec09e92490f561de43c5816f03de2b843128e95249a2c2407389750f5905be026816f037701340dd92f327dd06ee02692d525e64f520d8c13909fe2c2a0b7c13d2a1a05ba026cb13179231840d88aa10376046402641bf823219e477b88ff170e03aa0ddc013054a565c09e41b1848605ba0d5d457002502461068090834f09c42084195862a1a4c43f418d8b2a060e101813882f7350c4c941798c7a21720b3c16715a905deab281ec82e7169ca68415d805e05720a7c64b1eb100be5038af9175a0a94002802f182a07fc9358c18805f053c60b85a1005d057678d8c1a829f174c0ae8c1525e2306c0a785750bc605cc0bb8005005f00bc31a94d082ef00bc17a8005198211e443d41738aea178c0ae8c1525e2306c0a78e5b10f600120a7ca89175a281c2f6814f0f2905762e985ed0f2a1de457c90ff140d055e71482c8805f055c60b8b57175a00bc503415782ae041460d415782ba30545038c1916ae18b40ab8bf90a7a17347368c0502e64f3c54441738b8a2d1414b415d9a9e00120abc1051836005460a8157091e306a0abc157182e48f40024157982a2d5c57c926d140d053e918944d15f105268d78ad2828717346484137a18252642b8413589324772095c3c30c0a074ca7f8d0525cd049631181e30426485c26040518c2a01446e6400980122e62090c0090f21046e0048230822f00246cb41018b9a2b4207fc1ff002503f600d85aa81e71cfc0cf915081d7170c08c8a3881cf555c1bf897a81c72a2c9b18ab6818b56a45d7408f8bd2006c17c408b996248f4654404f8906071423140459b8e09647014011808a0314045804f038600dc0478eb5002245b47c6917102a241a40b981a70a460514456853728e90316045804f011e0314258915a818b070c897808b009e3f348aa90a122da12d41e784c300262c240fb81ff152e481c09e40118116013c75a81950116013c7e6912f22aa006400e8eb51f1a03148ad801122d6025c232917122c610b407186a71b1241a2071d30d299a45b2008d12f22aa022c0278fcd011e054475a8f8d079a00448b640c5889e45547c6846d08ea119c8b1916b168e0d7c44786a30d86103c12a87e6817b3c547a785771ebd02665908a2d002a0262058ca2d013332345ea82a503fe49ac648409788d23d4204ac67910fe226c4ae40938172521a007c9ad01b2003c85e80931272167c12780ea8127)))) (q (q (ReplayFast.packedGroup 6 0x10428540a9944614245164045815201149798a3e8153030402280a924921eac3bc8f892a2a2f9a054c0a9015a011492487ab2462030c9798a3f157a513457040c3808a04640ba81f1018238b405640c19fa60112056c04525e62f9a054c04525e632ca022c045015200d463b40a9815232d408c8045957e32ec5f48045165d02a60548be9157e2cbc1529395197502a603d8cba810321c4188407f88fe004a03ac709236251dc6bd40698702004a02fc54f00d1016e2d38025011501360ff857c808b090c520403b83fe0ec2011d1bd000300043328623015a00ec01180010bfe18145c08001018205b4174403b8046000432e803b07ee14e407f403b8002199431180ad000205ac72b402380023ad400080c105b20004332862300b10006011804d0002188430f80e50aea016c0228ce11c06378c5608e71257e1a5c01d83cb0b6638e201dc0010c42188c66f807f0102371c01b803b02a234140988d36808b016c33180010cca18840118045041a0a0c38980e5009a187c3118e2f19c2380c6f18e1b158238e42d9805f1c4602e49b7405f8aea000430f83c31c4e114c3be8d0d0e92054493c82ff057a202202dc04d0002188403a820d03be09a412b8d0f00be016c7178ce11a22388c69b843307b621cc0b18e3280eb000471c80011b8e008c6f181d519c200f40268ac11c5e187c02280e50aea18842d983cb19be1a5c95f82231d3a16143458e26808b00046708dc7046a378a011c0010c42187c01185ab1c71008e2ba804d000219943318e391c5e33842c5858701de389c71e83d50186011468880a904fe079470d802305ae387c6ac8293035e046c03a80d71c4502a6000804d0aea338471c858b1c4e161c71e8e2f008a34440618dc7226a188430f80030b9e1044211804d000238bc6708e2707aa004c2ba83fb268e38ac0be83630e863514979840e808b000471c8e2f01de030c6e3803d07aa1884332865d0c3e198c05182870006173c20884230152011407d81e4815302a42dd86a681870004310861f018652f4066820d1c4600dc6888257019d035e9a38e2a8187017ca5e404d818601340008dc6809b0004670804d0002389c06b80ed07e20382076c0e5009a035c078800107fa388c01e83cb0aea00041ae80ed046a378c2c38e3d08c20ee49fa86a101e503b601e83cb0aea000407c869725624afc1dc80ed08c2378c2c38e3c81f30f2c00080f3aa8a367a078c0011c6503b60ea91d881af0134310861f0dee0004670801300020f5c713404d81ca0134310861f1a11013667e8eab0786199432e86630026013406b805d03a606da072c0010f0e38e2070c0011c71030e06180e1000203941f58e3881cb03841fe80e10c42187c30285ab01ca04cc20940e58182000407680e51ab103b60008d370002074c71940e58c42188c0b4828481c31be40098cfd009a3aaa06bc6210c460f943a940c380be000431086650c46198c10687131a1e0ebc22080d68183000470d4071946e0e0c515404d87ba39f200cc5cd17e900060798019000201c407085ff01e203940a5814d028e0af419c804d0aea1884301861f0c46198c30280f92032067c2d983cb025603040e980c31b2a34bc0b2937d2852003c0d18410818700f40618d991bd605940d294b88187075411a8225018603b44538dac818336dc6fb8e651bb203b414780c08257188445d873f041903e6079804d0c42187ca8b40f380e203842ff80e5028e0134301865d0c3e188c731859b099a14d44c88eaa803301c407085ff01ca051c02686030cba187c31180191cc603cc2cd401980e203940a3804d0cba187c3118019078603ce2668dd30a6a264467b401980e2181c07085ff01e20b9c072814d009a1884301861f0c0a40640cf85b301e603e4aa480192a6503ce070804d00e203940a5814d028e19943118cf703a6333ca148e21027a0fea078c07100020d14072814b028e188c956937d032903960708071000201342ff860705d60d14a8d40e1809a1814070858b2ada01c417186650002197416b835281c301c410b82bd00020ce430f8e57068a0bc416b8e6b1b7e35c40d280e1001e01bc09d924925ca1ec436e93cb267a08e2070c6650cba198c0ac815319fa2d540db407181c21884038820d0002013430f862301e2173c44480ab14b60394693800481e304ac6e540e58c42187c00985b301e103863108071041a000430f862305fe372c2e7803f0156296c2728e5080e3000402686650c460a540728071015a1814209816b29e101c60728001052a3874311807101c21f54002407181ca01c400082951c3a0134332865d0c3e181439f8fd505fe003c67283531b462fc40ac8d5c81cb01c400082951c3a0134310861f0b66395c17f80f30e7e0514a93849d1d422d6c0ab83c501ca198c22641578026180c2ff81570b3503ce009804d0c0617fc0b740718002387402686210c0617fc30f8071002616cc079873f02df0f1c2cd840b2702055e8c08bde81e7188ca93800480e3000402686650cba187c30283c300e23f5417f944906a501c6000829501563874310861f0c461f5403882ff133e3942038c00102ae104470e80f303ca01c20abc0010156013431086030c3e07c492f85970b9246cc0ab8adf064e2bba0abc0ab0c4238b444b8b4a81e7000402686030bfe18147ea80f28257) (q (ReplayFast.packedGroup 6 0x48c4017802501564f1c5a58c7120d500be0008679062617140498eb10172061405b945f0422526a012d2490f5246c40128139104a143497f8ae0804b004c273848300962b82008ceb50c7a041400882ff02da521a003c041005e00ec17c80071c120112003c007002601040128045009e3084017897700aa307427484830cc2174c02c8a092372470202cc64b08d6469a027c00700260094020802f12ee015460e84e9008a013c76086310cbe539c8608a0900f2053a02ac045005e010401d8dc0805f01040128045009e00ec5ac802f183a19d4a5582bf1d82143423d862d2afe3082017c041004a011490e8505005d013e00380130082009460f8045009e00bc1c0803b16b218b45d78327121e308a027c041004a307c0208025008a028466a8d4315f62a2c1bc81f88083006c022403b808a006c01d8005000e004c012804f12ee00ec60e84e900822bec45f8cd5006a350c1bc9499151604742108ef50352307a01dc001008a016431a94d100aa0094020800715f622fc66a84a5006a350c1bc8a8b023a3bd460f871b25aa2f3401d839328ba4cc479b4059808a19d40128a09000e004c027897700f20104610802f09c6174c65e85e31eb50156012804500aa3b3460e40558082001c02281cf004a010445f8045039217a466a86570351013e0008025008a174460e82f50082308431a80070026120c0278e09243a051c32b802f09b6075c2e991670a1a03248b7404f8e2e0112020c025008a010460f85a12aa60004022802500aa00bc0208c1f000e004c50485430b422bec31a897700f2047c027824b1dbe043c6d8942901bd013e027813680ab00940228041183e168431a8f9929a23022020c007004a2bec0098045008230742e88977141207fc8c5802f19aa0de40624041804a2824003802515f6004c0ff89071845001e0008025008a006c45f808b183e010450480071842169491e83c30ed2554c60e8afb00fa00bc4bb811f03fe137c7f18db12175001e02280250036022c60f8041141242fc545800700a901060208059008a006c012808b183e01ec6114059808a006c012808b183e016460e8c0709020104050802f07063ea46114059808a006c0128041014200bc0458c1f247a02d46108c070706041a02ad473016a0012020c045003600940458c1f1516010461090bf1411010691e8fe1000900ee1c983a50d010096012803b0bda1e74360939d15d500ee4028025808a00ec0b38055004900ee02280250076174402a403b808a00ec4f38041057e11ec026c04d1d1d010601d89e703fe071c5c5403b804a4874002803b02ce011201dc041015201140448004804b016428c8005004a016c0358058804b00ec020802500b2011405485a11f32141c5b9403b80b205dc01d402580b200ec0bb805b00b21464012806b0009009602d804100b207140128b8e80b3011402c804100ea02a45c580898cea3b045c780ad0f2646c4a3b8f8a80eb022402280b1018219d403a81d881830e5465540b180760a8c19189a500b202c48a98cac8163011433a8ec1147502260028059011102b66c28b8e8113011433a8041067236f202cc059007608142a7825706720224106829905f2421a044c045007608142a7825700b60ce431a94d1041a0a64ab290930e5a0cfc0b282bf2a5e3c1202cc03b040a51bc088403b8076022402c40a980822e3204cc4e90025016601d833901c62adc2828aab1a8604747b08a7e8077016401d8ab900b60ce404c8abb14be08344dd829922ae0ed40849093023a499204cc05900762ae4022805b247a004c08689ba8077016402d80ad008202640008013062e011433a80350162138c14e8eb1007602a204cc05b015a0104022923d016a00d404c811f19da07fc8ab8c8e816b02e42e28f0f091a1052056c0450672370202cc339008a153c02080590cea02b477b81190326066a056c04500b219d402d854f008229c40568aab00ea413a056c0450cea08647608d6280b3016c2a78041011229c455b805900d7087c6b3405b80b624cc4cd806b040a5084094406b933601048a9895880b7266c12b805b1312046403d899880b724cc2118035131214244c7405994e22aac499806b156d013e333805880830ce402286350082013c2e8805b02e6004c0568933053226ec03c80c11556138c2848f29016a2a8a060c0450ba218d40b988310cea3b0400f818703523352056c035009e016c08c804510f60c5c31a81730cea3b042f181bb028617349f1405b80822ae402d803517b1016e18b82a917c5013e020805b0112011402780150025013e55b8339015a013c49940ad956e011417a921d0e2e0a6428d911680b701040448ab88083010402d8a3b03ee51bc5f1405b80b6004c045c0150089016e056808b06324e4c02d812d1f320012045c0ad04ae0ce414c808b224902b602285a70b42004c02d808b863e04444fc850703fa4c1a02dd393271e120c2e98caa808301142e885190c6a016c0b98013011616840568041147a18ac2e9949713f101060fb807904761bb435993cb24621e7439882bb2a12483c08f8040815b07040fb946f0251022e6b6804480b701142e8851904ae18d419c8999053202b4009808b29a228ec10685d300b607dc849816104dd02b602285d1133219d412b83cb197a28ec1068c30808348c436782610576) (ReplayFast.packedGroup 6 0x9840518ea4807300240208cc4805f002408040278b820e4405d400d89fe04e2004c007004e00bc0de81f1001249243d59231001900be0048004801b13fc0c14009804e00bc01c803d001a004c005817503e214649798ae1001238b4270803517b900260ba81f115c238b45db92490f661b043d893cb0c4a33bc19f868f064a190c978823b08ae3c4c0af8008801b00f4013800b020a00e40ba863d0086124c2e183170016255410482070c7600349ac8567019615741bb8e9f151d010e01e80270016041401c81750c7a170c18b800b12aa0824103800d0ace15740218a8f06ee12ac6084043a3ba01f2006c0490e160034181824b0246361a01ec027007205d40f8803d00864bc42e490b924921ec434885f126be4bcc3d586cf086a3212021c03d0072009c0ba81f1005e4bcc31282b126be085c7338acc807b00e4017803d25e6004c92487b10d225424554403d802649243d886910f5648c4979950915c251345e84039a4921eac9188027005e4b54003803925e62b84a2687ba8073009c08c92d5000e4bcc2808ab28013018c0044027807a00bc021804524921ea48d887b10d221eac9188039031a13d40134045a4921eac918800b00724bcc013c02715c2513456440438c7a000c01ecfd3007a49243d5871d2462011c01c403d804e001c9798503190100e601392f317dd00de0168002805f009c01792f3149500be00385030a024bcc51492d51469009e0178035004d00be01d802f01824bcc635403380160012017c03724921eac3c5853d004e00cc96981f10ef200ba01bc03325a649243d5871d2462009c02381ff140100ce92487ab0ef207bc0f8878b15c2009c29e802fa25a3a52013c05f015649243d491b10f561e2c15e8339004e00bc29e86250b9a4ce49cd8d6f27d206cc0ed865309f6001a017c027048e2702013c02724921eacab28804804f49243d491b10f621a4494a850d0bd611ec02f8d5500d900465638b3904862922005c00b002223dc08c8027012a474c0f9801b002223dc08c8175004e002c04a91d3037e0c54007817f0b6e4f0a013c011023223dc2e1801b004e568c0ba8cd701d5009e0088e1d13da23dc00580a90c9a07ca008c02711fe00cc008801b0016037470e93d908d2124c01740338022009c00d800b11fe037470e8d550926122c017c9b705fd009e0088e1d0fde209428a81ac8023006c00583152372004401380af1c3a19e417f802f11fe56844db402f8022002c18a91b904ee31cc022402781ba05fc13b806a802300d400d802f00160c5433c80a108220e9c0cc889b2372003c2d9802716ce455408982db0b6e0b5c2a3400b8cf20c540c4921d001600cc0178037004e004417888fd134e069c75240378066002c90e802f074e19e40c481510a32095c18a83390b6641cc73f80bf00d61b6c9928037290e3e5407480a5008600e485881a11e8d00de13b912a8067002c47b8119012a06fc05780b300664ccc09a403385e20552005d3d91a4e387433c831500160de401985c311ee231c30986110c2a4d6459d88f106ee4ae454740338016209428693d908f6349c245921d031200dc01984110e2600f4a079454807b19e4035805904e6065447f403783e2104405a8b8903fe01c2019c0b529ae34c2005c6791a4e2c0c9ec83cb243a054428c82570672031405f86dd261a4d14041807300161c9429484bb00d623dc01b803d017238ec1d780330e2608b47b882772a0502e61e581510672030c07e83eb0aea02e485680591f2102e6a779359215e01647c9408382a2146419c80c5017e1b7498688250fde2c0c9ec84931a4e0f2c33c80bd0172020c06188f701fa0fac2ba8f3f29de4d747a040bd879619e492891cd1c760f947a78f5329de15d411985e3017903163f793d9092619e428c8339018a03249288e3b1e0503260418efe818b19e41e5815104ae002c392806b018a3d9c13b9058818b095c1e581510e4a38ec7b5827720bd030e12b90731e8e1c942948f95007a0164858408382a21e3c041816b10d23f5c80b907304ea1fc405f40b9881239fc0418868816b001c05a8c2b253619e42808ca119aa14e404f80b8816b001c05a8339000502d601a80b48183140c00340b98a06320a05bc5cd06764be439687310be61e2c3488426816b140465040b182da155a056c3d107f6004a054c3172901011e0239390800300040c540a180021d1204fc00111c1024e0008f36811700041a34089800253ca03ec001286901de000918680eb00042bd406b800217da02dc00103cd0166000827880ab0004334404f80021872025c0010c76511430e404580023ab2012c0011c32082c2d881e10fd500460828011004900ee2808006804b001c28080ab0911004600880250156004c01d84ed02f6256c08e8d128077009476880ab25e62e7a008d21d00760114012863d002616cc0088c73015649243d586cf0c4a08340a8804b110229d404f8b8313d647bc6e88f092092138403b828d0baa3c4c28281208097000418a8d13023a06740028ead08864f62022c03b1111010627f8006807700ec055863d0082104402282ff1302430401a8013074e12546f74045a43a00ec0024041807601046d48004808300ec055863d130216cc0bc403b805e19e4189803b023a067461f81a711fe0c649998ceb0a1a55ca01dd2490f56))) (q (ReplayFast.packedGroup 6 0x277c8a590990132165200bc001243a19d40474011a43a18cc00d8001047a33541f382f90e2d0036006921d043218cc00084a516e1003690e863300023b042d0854301a6197c32b86611a863acc2b5856d0052005a000c001001a00442d08cb719aa00340088001043208a42d08803005a006c14c84a5074a0e4c2ad818711b200ac8e7804b1c12198401440118002003431d802d094a177c32f86570cc23634a458cd529f600a446181a8801b4874000802d094a003c0088cd507325264012800119aa0e7c008800d005a350c33c93cd024e38748c48350804b0e7c1c98399019603a420e80250a8601dc93f8c3d0416037404180ef015207dc841402581d216c47ab80790156141c02c4011800212941d28d34801b00340978001001a0e94261400d9a86049c90e800d000200b4252801111c6350403381f1060601440124011805a00040628cd51c9e0e4c01b801111b100de32b865b279a3a92008c0e501bd003684f8001805a00dc00d800d0002216c41d88c5101e51bc4514001805a00dc00d80010cea335476694eb0c7653446a1805d094a0a640c3805b009d00060068037003600fc57f802d027233540008bab067e1cc43488d4315c22bbc04988db0ff2004201fc00d1a8600dc66a800100360474016804100a60a6401f814080a7350c01b8cd5000200b4020800d00360474029820d1b0200fc1ab4053808201ac31d84a5005a04946a1803719aa000402e800d0036047414c803f210e192c02780550ff2014c53e403f941a165401f81c51ec201ca035c63b094a00b40928d43006e335402e8041003619840c785e9009e1fe41b585ad13c6107c14c800700d613fc2ca406ba04e13e484740419a8600dc66a863b0cea5344020805b8ff238ec2d6405393c6171a020c02d006e19d41068cd51d9a53ac0068d430002017400d811d094a0104035804f06ae283402989b3063e0c843c093c280a707dc02989fc809f18ec0274053848235dc18f8a0d049d01065648bef18520e8c525400d801a14f40208ae0800302bc000404f809e012c1b28680808300342fc8d43023a00b415a870f0d4a14f466a8379145e1562006c02d041a01046a1803719aa0de400d863b094a0a64006800100ea2b8404986110ff20dac2a6805b01ce155c2d69505138e27244d7805300f9039e020802d00ea2b844f181390a0e29749e989cc812700dc66a84a50c76039c4f1838b149e013c32b85e90de6107c1f3809281cf00dc66a800101b204e46a1805d0c7612942ab80990842013c1558681074203ac073852722cd0006ab095012aa60f9c00040759a86010408e9551000e33541bc802d1dea13fc4de400d8532047400380750019010601b8cd50c7619d4a688ecd008238ec2934041805a00dc33a820d1a8617440938cd50c7653446c08e4f00ba0de400d811d094a278c25c829900820ccc03a881f10a2239442640758aaa346c3fb4041871e1a040c38074806f010401b40e381463bd409c40419a86049c0718041018b031400340419a86049c071804101d9038e18a802d19aa393c9ec875528d9018e004806301c639dc06e409185fe024205ec0bd0646030a078c33b0e621a4401785ec804f49540134045892a03a407a915e8017002c04b800901e614ec078804522ae42fc02440458012011c68d8044807300e415a4097904a047418a8197290e4f6407b809681eb45a427e903681d70e2c1c78494819b234418040cb873229ba009c5e1001e004c1228f391a3e45b2009d16b0bc2003c8b685331b42004c266915a818b13fc28180c4812b201404a401387a6004a05dc3d7002501e603c80128173138c00940b58906004a059c3cf002502761ef801280a318240284097813a025a057cec7037102b600e80ad001200d405d850900f60332056c119019a00d428480ba812b025401d80ba812b007405f807d0186025400e80bf008a07ec00480eb015a17e41bd83190cf2487418a88ff280a49fc4ae864d01ea1014513840c815b3ae49dc4095808204fa03ed497063e17d41bd4073950207dc4fe405780ae01f2035c12900de090c49a4039854a0a8c035401d816600d400e80c10195007601c80b9003a0c7c039401d815e02cc1d0801d13c600e405c939308f602540048b35073e1704906885f240a02b204ac0390172025419d872d2aca2b82059c0070a0202ca004c00901690066004801881f70024ad9409180120242007c009001d021e0048086814f002405340f980121a1a079c009045d03c600485ce81df002464c40ed801234e2075c009288503a60048b5a81cb002447d40e380122402070c0092895037e00488e681bb002443340d780122ee2067c00918d903360048b1e8197002464440c98012303a062c00918fd030e0048b04817f002457940bd80122b8a05dc009165102e60048c2e8167002465340af8012242a055c009148d02a6004881a814b002455a40a380122b12050c009152502560048ad081070024423407d80122e6a039c00917e901c60048bd280db0024542406b80122d42031c0091161017e0048a0280b300245154049801229a2023c0091385011600489da80870024508403d801228da01cc03d006600e201ec035007300245fa8ae1054a2b4401c83190692294a01cc00900720c545fa8ae1054a2b4447f940514a607dc97b870f047e) (q (ReplayFast.packedGroup 6 0x5c005803b000a00a400480530001001600a8003801e0034009801f002e000c01780508007003c00680050042002c02280030646001a001c00f000a00e400680170005001e0068013003e005c0078009000a00e4003833b27261cb403f923116f24bac553400f801a001401c800b0026007c00b800f0032009c01a8043005a002c891911f016602ec88e803d1e3d003e08c800c800b0034009801f002e003c00280110232262a008c017001a004c00f800f0a1200c2002c0170012001c0188013003224dc0fb8004801f0034004800700f2004c00f8017001e00440158115054a0092008c00d0026007c00b8119018200ca007c009000e047c05c80110032003a008c0b900160074006c03b00160034008847b004600dc9c9400d8012001c026847b009d0006000800c807b012ca75403780020102019c00118d100c6000899480570004558402980023272012c00117b5008e000803b0065008601c803d03210076009804908420112007cfc5001e015200bc00b0c56174c6c28793007e46c46a94009807620140008009271e0c7c57440098012005c00dc01d0025005e014802b0036005c0048015217e0092004c0010036008401280290026007c0158019006636143cb87930daa46c47c5850d004608e4004803901b202e402b952f01a1008e01080250052004c00f802b1b0a1e5c36a80230dce08d4ab58ae0804700a401080250026007c11d823700f2002401c80d880430004014803300d2006c02385590ef21e543bf86b30a9e083400c9093047602742f8401b8052095c0108013003e00ac31585d315c215042f687950f2e1e4c348878b0dce46c49dc93891daa37c4337801b076606cc28681db1d1212842fe4021800200940198ae1004201a4a06402195c200940008033002600dc00e85cd062e00ac2f687950f861de43c58df10e724fa418c80310802008401140078002004c003801f007600cc519862b0ba6525c4fb400780020164003805b007628c202dc0010076458202cc03b00b1001600282bb096612dc84987572251001600080050e1e1a4402985f080b3000401989cf28de27da003c007000200ec4fb40078002001c280850300660d3c510402f8a1200ba001c001000a000c0818001000a000c5c240578052015603c8f2880a711ec008400f8162003a01ec03d001d00e601c800e80a30004019404b8002012a01bc037001d00d601a8cd928ba14c2027c0110015012e01a8004801300240a440039a9e000a024ccc10005011e004882c808b21ec001404380122d32020c009176500fea558002807b4da4001403985ea000a01bc64b000500d633a8002806700240ae403180122bda017c009181500b6004833080570024580402980122722012c00915fd007e2d08002803b1694001401b80122b4a00cc0090531005e0048a58802700040098004802b0054001400d809a005c3ca9565137228d42e6807b001a288200bcebb1469004e6b6800280230afc001400f80063b3400540098036000e00080030012025402440098012000e01980028013002400e8011001e00bc0098018802300ec01e400f801e090c01d80a4801f01b40fb826e8013000c04b8004800700740018009001e033c07080b6801f173400180090a1201c418f938e800705740018009801e007400880ad02320a94004926b03e20202008c01d001e004400980a1014e03c2009c01d04860252008c0430892011a007c0d7017e003c0368019084617b40fe805e801f0464004807b0039003629e800d0bd63f643ca842b27f9003621888d68017000400240038a120322000c035002e083401a800d0022000c000801708f6002c9ec801f00260024252800f06f2130408e8d1b0a7a007200fc0b50145004e05a81388017487401a800b1a85003e05a802480174e0c000800d0602335400b80630006002400884a5023a017405a80e30026045c19885a9229618dc069809d2ad21bbc7978715221d000e005801f001a005c0088001006a487400193f719aa027c22082452b6e0c54007819d23121dcc6948891011600a446a4003801a005c01a800280170034000800b0056030c05e93928057003400b8cd506f2350c08e801116de0024000921d01a600e401880f28017007c90e801700220034000849516de034c005401fa43a003400082ff003d00a604380f9064e03ea00fc01f22d5009609c80570145007e0068017002216ca00bcd4325aa3354006921d002e004400085670ad2007c04280cb0026376c06d80cc803f0034008800108f603a49ec83010025005e9b3800d243a003c00880170002009400f8301092a4d9c0748028803f00340088025000238746a080e9092a487400b801e8053402c8b3815b20c9007e007801f05fe026a012d21d001a00040e6800d0022005c90e800f00020cc418081170aae319a00bc00110da350400b865b001a00a401291c5005605a4063402b802e00040858029004a18dc3308011001a48740c7877316fa08f4135800708320112014c0170cce00440068c48804b003400080170cce21b408580110f9a018200bccd5073e000400b921d0ee5005e06a81b5006a3a2a008c0011fc20034032909f0b560034000921d012100366a180010c66487411e8011001a006c25294fb002e0be4046817f0e2e02242d6858b006a0cc414c921100de) (ReplayFast.packedGroup 0 0x30036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39710 : (runProg 6 (evenMask 217) (s39710,get4 s39710 0) p39710).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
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
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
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
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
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
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h24 h28 h30 h46 h52 h56 h63 h64 h78 h80 h84 h87 h90 h93 h107 h108 h109 h117 h120 h127
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s39710 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4139 u84 84),(R (R Z7244 u24 24) u108 108),(R u1 Z5 1)⟩,⟨Z880,(R (R (R Z5111 u84 84) u93 93) u117 117),Z880,Z880⟩,⟨Z1871,Z5593,Z1871,Z1871⟩,⟨(R u121 Z2950 121),Z6448,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z166,Z4345,(R Z7491 u28 28),Z166⟩,⟨Z1125,(R Z5229 u93 93),Z1125,Z1125⟩,⟨(R u56 Z2044 56),(R Z5739 u117 117),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3321,Z6628,Z3321,Z3321⟩⟩,⟨⟨(R u1 Z389 1),Z4688,(R Z7649 u28 28),(R u1 Z389 1)⟩,⟨(R Z1445 u84 84),(R Z5347 u90 90),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6028,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3528,(R (R Z6789 u80 80) u108 108),Z3528,Z3528⟩⟩,⟨⟨Z618,Z4843,(R Z7787 u108 108),Z618⟩,⟨Z1726,Z5466,Z1726,Z1726⟩,⟨Z2642,(R Z6256 u28 28),Z2642,Z2642⟩,⟨Z3784,(R Z6985 u24 24),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4194,(R Z7285 u52 52),(R u65 Z24 65)⟩,⟨Z938,(R Z5138 u84 84),Z938,Z938⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5627 u109 109),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6500 u24 24),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4393 u93 93),(R (R Z7529 u28 28) u52 52),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1235,Z5256,Z1235,Z1235⟩,⟨Z2083,Z5777,Z2083,Z2083⟩,⟨Z3359,(R Z6682 u52 52),Z3359,Z3359⟩⟩,⟨⟨(R Z462 u14 14),(R Z4763 u84 84),(R Z7699 u24 24),(R Z462 u14 14)⟩,⟨Z1558,(R (R Z5374 u90 90) u109 109),Z1558,Z1558⟩,⟨Z2459,Z6084,Z2459,Z2459⟩,⟨Z3594,(R Z6831 u24 24),Z3594,Z3594⟩⟩,⟨⟨(R u7 Z707 7),Z4884,(R Z7843 u108 108),(R u7 Z707 7)⟩,⟨Z1756,Z5497,Z1756,Z1756⟩,⟨Z2694,(R (R Z6308 u24 24) u80 80),Z2694,Z2694⟩,⟨Z3835,Z7040,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4245,(R (R Z7393 u52 52) u108 108),(R u1 Z40 1)⟩,⟨Z1032,(R (R Z5170 u84 84) u109 109),Z1032,Z1032⟩,⟨Z1963,Z5666,Z1963,Z1963⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6534 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),Z4443,(R Z7566 u52 52),(R u7 Z305 7)⟩,⟨Z1358,Z5292,Z1358,Z1358⟩,⟨(R Z2187 u110 110),(R Z5843 u117 117),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3417,Z6723,Z3417,Z3417⟩⟩,⟨⟨(R u107 Z523 107),(R Z4788 u90 90),(R (R Z7732 u24 24) u52 52),(R u107 Z523 107)⟩,⟨Z1633,(R Z5419 u93 93),Z1633,Z1633⟩,⟨(R u57 Z2518 57),Z6148,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3642,Z6857,Z3642,Z3642⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z5069 u84 84) u117 117),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u107 Z1796 107),(R Z5525 u93 93),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u126 Z2815 126),(R Z6348 u80 80),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3883,(R Z7121 u24 24),Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z88,(R Z4296 u90 90),(R (R Z7444 u28 28) u80 80),Z88⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R Z5200 u90 90) u109 109),(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨(R u7 Z1996 7),(R Z5703 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3203 126),Z6580,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4524 u109 109),(R Z7594 u28 28),(R u71 Z331 71)⟩,⟨Z1381,(R (R Z5323 u90 90) u117 117),Z1381,Z1381⟩,⟨Z2256,(R Z5986 u24 24),Z2256,Z2256⟩,⟨Z3475,(R Z6749 u80 80),Z3475,Z3475⟩⟩,⟨⟨Z559,(R Z4814 u93 93),(R (R Z7755 u28 28) u108 108),Z559⟩,⟨(R u1 Z1668 1),Z5441,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2596,Z6200,Z2596,Z2596⟩,⟨Z3696,Z6910,Z3696,Z3696⟩⟩,⟨⟨(R u65 Z845 65),(R Z5090 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1839 u52 52),(R (R Z5559 u93 93) u109 109),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6404,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z4006,(R Z7165 u52 52),Z4006,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4162 u84 84),(R Z7250 u28 28),(R u1 Z12 1)⟩,⟨Z909,(R (R Z5119 u84 84) u109 109),Z909,Z909⟩,⟨Z1885,Z5601,Z1885,Z1885⟩,⟨(R u121 Z2954 121),Z6460,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z189,(R Z4353 u117 117),(R Z7513 u24 24),Z189⟩,⟨(R u7 Z1141 7),Z5237,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2058,(R Z5748 u117 117),Z2058,Z2058⟩,⟨Z3325,(R Z6640 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u1 Z404 1),(R Z4715 u117 117),(R Z7671 u52 52),(R u1 Z404 1)⟩,⟨Z1464,(R Z5353 u90 90),Z1464,Z1464⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6046,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3563,(R Z6804 u52 52),Z3563,Z3563⟩⟩,⟨⟨Z625,(R Z4851 u109 109),(R Z7799 u108 108),Z625⟩,⟨Z1736,Z5471,Z1736,Z1736⟩,⟨Z2647,Z6272,Z2647,Z2647⟩,⟨Z3801,(R Z6994 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4202,(R Z7322 u28 28),(R u65 Z28 65)⟩,⟨Z943,(R (R Z5144 u84 84) u117 117),Z943,Z943⟩,⟨Z1928,(R Z5639 u117 117),Z1928,Z1928⟩,⟨(R u57 Z3022 57),(R Z6508 u24 24),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z270,(R (R Z4406 u93 93) u117 117),(R Z7535 u108 108),Z270⟩,⟨(R u57 Z1248 57),(R Z5264 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2119 121),(R Z5817 u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3376,(R Z6692 u108 108),Z3376,Z3376⟩⟩,⟨⟨(R u78 Z477 78),Z4769,(R (R Z7708 u24 24) u108 108),(R u78 Z477 78)⟩,⟨(R u63 Z1568 63),(R Z5380 u90 90),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u46 Z2467 46),Z6104,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3613,(R (R Z6835 u24 24) u108 108),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z716 7),Z4892,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1760,(R Z5509 u93 93),Z1760,Z1760⟩,⟨(R Z2713 u120 120),(R Z6318 u80 80),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3858,(R Z7075 u80 80),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4254 u90 90),(R (R Z7409 u52 52) u80 80),(R u1 Z44 1)⟩,⟨Z1047,(R Z5178 u84 84),Z1047,Z1047⟩,⟨(R Z1974 u110 110),(R Z5681 u109 109),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3106,(R Z6544 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R u7 Z312 7),(R Z4455 u117 117),(R Z7580 u24 24),(R u7 Z312 7)⟩,⟨(R Z1365 u28 28),(R Z5299 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 Z2230 107),Z5855,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3427,(R Z6733 u80 80),Z3427,Z3427⟩⟩,⟨⟨(R u107 Z532 107),(R Z4793 u90 90),(R Z7736 u28 28),(R u107 Z532 107)⟩,⟨Z1641,(R Z5424 u93 93),Z1641,Z1641⟩,⟨(R u121 Z2547 121),(R Z6164 u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3649,Z6862,Z3649,Z3649⟩⟩,⟨⟨(R Z779 u14 14),(R (R Z5075 u84 84) u90 90),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1814,(R Z5530 u93 93),Z1814,Z1814⟩,⟨Z2825,(R Z6360 u24 24),Z2825,Z2825⟩,⟨(R Z3978 u84 84),(R Z7128 u28 28),(R Z3978 u84 84),(R Z3978 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4313 u93 93),(R (R (R Z7451 u28 28) u52 52) u80 80),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1108,(R Z5206 u90 90),Z1108,Z1108⟩,⟨(R u71 Z2012 71),Z5712,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6592,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4564,(R Z7614 u108 108),(R u7 Z336 7)⟩,⟨Z1390,(R (R Z5330 u90 90) u93 93),Z1390,Z1390⟩,⟨Z2260,Z5996,Z2260,Z2260⟩,⟨Z3503,(R Z6754 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z575,(R Z4819 u93 93),(R Z7760 u28 28),Z575⟩,⟨(R u65 Z1694 65),Z5447,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2605,Z6212,Z2605,Z2605⟩,⟨Z3727,(R Z6939 u80 80),Z3727,Z3727⟩⟩,⟨⟨(R u65 Z853 65),(R Z5095 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1848,(R (R Z5564 u93 93) u109 109),Z1848,Z1848⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z6412 u28 28),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨Z4024,(R (R Z7191 u24 24) u80 80),Z4024,Z4024⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4170 u84 84),Z7258,(R u1 Z16 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5125 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1895,(R Z5609 u109 109),Z1895,Z1895⟩,⟨(R u121 Z2958 121),Z6476,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z194,Z4362,(R Z7517 u24 24),Z194⟩,⟨(R u7 Z1148 7),(R Z5243 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2071,(R (R Z5764 u109 109) u117 117),Z2071,Z2071⟩,⟨Z3335,Z6652,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z422 65),(R Z4753 u84 84),(R (R Z7689 u24 24) u28 28),(R u65 Z422 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5358 u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2423 u43 43),(R Z6058 u24 24),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3570,Z6811,Z3570,Z3570⟩⟩,⟨⟨(R u78 Z686 78),Z4861,(R (R Z7813 u52 52) u108 108),(R u78 Z686 78)⟩,⟨Z1744,(R (R Z5484 u109 109) u117 117),Z1744,Z1744⟩,⟨Z2655,(R Z6288 u52 52),Z2655,Z2655⟩,⟨Z3823,Z7009,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4224 u109 109),Z7338,(R u65 Z32 65)⟩,⟨(R Z967 u84 84),(R Z5151 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u46 Z1935 46),Z5653,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u121 Z3046 121),(R Z6516 u24 24),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u78 Z288 78),(R Z4416 u93 93),(R Z7544 u52 52),(R u78 Z288 78)⟩,⟨Z1296,Z5272,Z1296,Z1296⟩,⟨(R u46 Z2147 46),(R Z5823 u109 109),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3384,(R Z6702 u52 52),Z3384,Z3384⟩⟩,⟨⟨(R Z490 u90 90),Z4774,(R Z7715 u24 24),(R Z490 u90 90)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R Z5397 u90 90),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R (R Z2501 u108 108) u110 110),Z6116,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3617,(R Z6840 u28 28),Z3617,Z3617⟩⟩,⟨⟨(R u7 Z723 7),(R Z5058 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1764,(R Z5514 u93 93),Z1764,Z1764⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6328 u80 80),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3862,(R Z7091 u108 108),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4264 u90 90),(R (R Z7421 u52 52) u80 80),(R u65 Z64 65)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z5185 u84 84),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R u7 Z1981 7),Z5687,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z3120 u108 108),(R (R Z6554 u28 28) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u71 Z318 71),Z4474,(R (R Z7586 u24 24) u52 52),(R u71 Z318 71)⟩,⟨Z1372,(R Z5308 u117 117),Z1372,Z1372⟩,⟨(R (R u107 Z2237 107) u108 108),Z5960,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3443,(R Z6738 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z546,(R Z4799 u93 93),(R Z7743 u28 28),Z546⟩,⟨Z1654,(R Z5429 u93 93),Z1654,Z1654⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6178,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3663,(R Z6870 u108 108),Z3663,Z3663⟩⟩,⟨⟨(R Z784 u14 14),(R (R (R Z5080 u84 84) u90 90) u109 109),(R Z784 u14 14),(R Z784 u14 14)⟩,⟨Z1822,(R (R Z5538 u93 93) u117 117),Z1822,Z1822⟩,⟨(R u56 Z2829 56),Z6372,(R u56 Z2829 56),(R u56 Z2829 56)⟩,⟨(R Z3986 u90 90),(R Z7143 u52 52),(R Z3986 u90 90),(R Z3986 u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4322,(R Z7461 u80 80),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1114,(R Z5214 u109 109),Z1114,Z1114⟩,⟨(R u71 Z2019 71),(R Z5726 u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6602,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4624 u109 109),(R Z7630 u52 52),(R u7 Z343 7)⟩,⟨Z1426,(R (R (R Z5336 u90 90) u93 93) u117 117),Z1426,Z1426⟩,⟨(R Z2264 u43 43),Z6004,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3512,Z6759,Z3512,Z3512⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z4824 u93 93),(R (R Z7766 u28 28) u52 52),(R (R Z594 u80 80) u108 108)⟩,⟨(R u65 Z1701 65),Z5454,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2611,(R Z6226 u52 52),Z2611,Z2611⟩,⟨Z3752,(R Z6957 u52 52),Z3752,Z3752⟩⟩,⟨⟨Z864,(R (R Z5102 u84 84) u93 93),Z864,Z864⟩,⟨Z1856,(R (R Z5577 u93 93) u117 117),Z1856,Z1856⟩,⟨(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64),Z6424,(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64)⟩,⟨(R Z4035 u117 117),(R (R Z7198 u80 80) u108 108),(R Z4035 u117 117),(R Z4035 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4183 u84 84),Z7273,(R u65 Z20 65)⟩,⟨Z919,(R Z5131 u84 84),Z919,Z919⟩,⟨(R Z1919 u109 109),(R Z5613 u117 117),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z2962 121),Z6492,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4374 u93 93),(R Z7522 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z5250 u109 109),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R Z2079 u120 120),(R Z5770 u117 117),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3352,(R Z6668 u52 52),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z431 65),(R Z4758 u84 84),(R (R (R Z7695 u24 24) u28 28) u52 52),(R u65 Z431 65)⟩,⟨Z1553,(R Z5366 u90 90),Z1553,Z1553⟩,⟨Z2454,Z6068,Z2454,Z2454⟩,⟨Z3579,Z6823,Z3579,Z3579⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),(R Z4877 u109 109),(R (R Z7828 u52 52) u108 108),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨Z1752,(R Z5490 u117 117),Z1752,Z1752⟩,⟨Z2662,(R Z6298 u80 80),Z2662,Z2662⟩,⟨Z3829,(R Z7020 u52 52),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4231,(R (R Z7358 u28 28) u108 108),(R u1 Z36 1)⟩,⟨(R (R (R Z995 u24 24) u28 28) u52 52),(R (R Z5165 u84 84) u109 109),(R (R (R Z995 u24 24) u28 28) u52 52),(R (R (R Z995 u24 24) u28 28) u52 52)⟩,⟨Z1954,(R Z5659 u117 117),Z1954,Z1954⟩,⟨(R u121 Z3059 121),(R (R Z6526 u24 24) u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u78 Z293 78),Z4431,(R Z7559 u52 52),(R u78 Z293 78)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5286 u109 109),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2160 u58 58),(R Z5830 u109 109),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3390,(R Z6712 u52 52),Z3390,Z3390⟩⟩,⟨⟨(R Z517 u43 43),Z4782,(R (R Z7723 u24 24) u108 108),(R Z517 u43 43)⟩,⟨Z1606,(R Z5403 u90 90),Z1606,Z1606⟩,⟨(R (R (R Z2506 u80 80) u108 108) u110 110),(R Z6128 u24 24),(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R (R Z2506 u80 80) u108 108) u110 110)⟩,⟨Z3633,(R (R Z6846 u28 28) u52 52),Z3633,Z3633⟩⟩,⟨⟨(R u71 Z746 71),(R Z5063 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1788,(R Z5519 u93 93),Z1788,Z1788⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z6336 u80 80) u108 108),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3875,Z7112,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4291 u90 90),(R (R Z7436 u24 24) u80 80),(R u65 Z68 65)⟩,⟨Z1082,(R Z5195 u90 90),Z1082,Z1082⟩,⟨(R u7 Z1990 7),(R Z5694 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3197 126),(R (R Z6564 u28 28) u52 52),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4494,(R Z7590 u28 28),(R u71 Z324 71)⟩,⟨Z1376,(R Z5317 u90 90),Z1376,Z1376⟩,⟨(R u107 Z2241 107),(R Z5972 u80 80),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3469,Z6742,Z3469,Z3469⟩⟩,⟨⟨Z551,(R Z4805 u109 109),(R (R Z7750 u28 28) u108 108),Z551⟩,⟨(R Z1658 u80 80),(R Z5435 u109 109),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6190 u24 24),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3689,(R (R Z6879 u52 52) u108 108),Z3689,Z3689⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1829,(R Z5545 u93 93),Z1829,Z1829⟩,⟨(R u63 Z2836 63),(R Z6386 u108 108),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨(R Z3995 u93 93),Z7153,(R Z3995 u93 93),(R Z3995 u93 93)⟩⟩⟩,⟨⟨⟨Z161,Z4332,(R (R Z7472 u52 52) u80 80),Z161⟩,⟨Z1119,Z5220,Z1119,Z1119⟩,⟨Z2024,Z5732,Z2024,Z2024⟩,⟨(R u126 Z3306 126),(R Z6616 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4643 u109 109),(R (R Z7641 u24 24) u52 52),(R u71 Z366 71)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5342 u90 90),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u46 Z2304 46),(R Z6016 u108 108),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3521,(R (R Z6782 u24 24) u80 80),Z3521,Z3521⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R Z4834 u117 117),(R Z7772 u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1712,Z5459,Z1712,Z1712⟩,⟨(R Z2634 u52 52),Z6240,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3776,Z6976,Z3776,Z3776⟩⟩,⟨⟨Z876,(R (R (R Z5107 u84 84) u93 93) u109 109),Z876,Z876⟩,⟨(R Z1865 u108 108),Z5588,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u57 Z2946 57),(R Z6436 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R Z4126 u84 84) u90 90),(R Z7217 u28 28),(R (R Z4126 u84 84) u90 90),(R (R Z4126 u84 84) u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4142 u84 84),(R (R Z7246 u24 24) u52 52),(R u1 Z6 1)⟩,⟨Z881,(R (R Z5113 u84 84) u93 93),Z881,Z881⟩,⟨Z1873,(R Z5594 u117 117),Z1873,Z1873⟩,⟨(R u121 Z2951 121),(R Z6450 u24 24),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z182,Z4346,Z7507,Z182⟩,⟨Z1126,(R (R Z5231 u93 93) u117 117),Z1126,Z1126⟩,⟨(R u56 Z2047 56),Z5741,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3322,Z6632,Z3322,Z3322⟩⟩,⟨⟨(R u1 Z392 1),(R Z4696 u117 117),(R (R Z7650 u28 28) u52 52),(R u1 Z392 1)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5348 u90 90) u117 117),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6036,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3530,(R (R Z6791 u52 52) u80 80),Z3530,Z3530⟩⟩,⟨⟨(R Z620 u14 14),Z4844,(R Z7789 u52 52),(R Z620 u14 14)⟩,⟨Z1729,Z5467,Z1729,Z1729⟩,⟨Z2643,Z6260,Z2643,Z2643⟩,⟨Z3787,(R Z6986 u24 24),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4195,(R Z7295 u80 80),(R u65 Z25 65)⟩,⟨Z940,(R (R Z5140 u84 84) u109 109),Z940,Z940⟩,⟨Z1924,(R (R Z5628 u109 109) u117 117),Z1924,Z1924⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6502 u24 24),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z247,(R Z4400 u93 93),Z7531,Z247⟩,⟨(R u57 Z1239 57),(R Z5260 u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2093 57),(R Z5779 u117 117),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3372,(R Z6684 u52 52),Z3372,Z3372⟩⟩,⟨⟨(R u78 Z467 78),(R (R Z4764 u84 84) u117 117),(R (R Z7701 u24 24) u108 108),(R u78 Z467 78)⟩,⟨(R u63 Z1560 63),(R Z5375 u90 90),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2461,Z6092,Z2461,Z2461⟩,⟨Z3596,(R Z6832 u24 24),Z3596,Z3596⟩⟩,⟨⟨(R u7 Z710 7),(R Z4885 u117 117),(R (R Z7844 u52 52) u108 108),(R u7 Z710 7)⟩,⟨Z1757,(R Z5499 u117 117),Z1757,Z1757⟩,⟨Z2695,(R (R Z6310 u28 28) u80 80),Z2695,Z2695⟩,⟨Z3837,(R Z7042 u24 24),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4246,(R (R Z7400 u24 24) u80 80),(R u1 Z41 1)⟩,⟨Z1038,(R Z5172 u84 84),Z1038,Z1038⟩,⟨Z1966,(R Z5668 u117 117),Z1966,Z1966⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6536 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),Z4444,(R Z7568 u28 28),(R u7 Z306 7)⟩,⟨Z1359,(R Z5294 u117 117),Z1359,Z1359⟩,⟨(R (R Z2188 u108 108) u110 110),Z5845,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3422,(R Z6727 u108 108),Z3422,Z3422⟩⟩,⟨⟨Z525,(R Z4789 u90 90),(R Z7733 u28 28),Z525⟩,⟨Z1634,(R Z5420 u93 93),Z1634,Z1634⟩,⟨(R u121 Z2535 121),(R Z6156 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3644,Z6858,Z3644,Z3644⟩⟩,⟨⟨Z775,(R Z5071 u84 84),Z775,Z775⟩,⟨(R u107 Z1799 107),(R Z5526 u93 93),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u126 Z2816 126),Z6352,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3884,(R Z7123 u24 24),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4306 u90 90),(R (R Z7446 u28 28) u80 80),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1103,(R Z5201 u90 90),Z1103,Z1103⟩,⟨(R u7 Z1997 7),(R Z5709 u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3204 126),Z6584,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4528,(R (R Z7595 u28 28) u52 52),(R (R u71 Z333 71) u87 87)⟩,⟨Z1384,(R Z5325 u90 90),Z1384,Z1384⟩,⟨Z2257,(R Z5988 u24 24),Z2257,Z2257⟩,⟨Z3498,Z6750,Z3498,Z3498⟩⟩,⟨⟨Z561,(R Z4815 u93 93),(R (R Z7757 u28 28) u52 52),Z561⟩,⟨(R u1 Z1672 1),Z5443,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2598,Z6204,Z2598,Z2598⟩,⟨Z3712,Z6920,Z3712,Z3712⟩⟩,⟨⟨(R u65 Z847 65),(R Z5091 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1844 u52 52),(R (R Z5560 u93 93) u109 109),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R Z6406 u24 24),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩,⟨Z4010,(R (R Z7168 u52 52) u108 108),Z4010,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4165 u84 84),(R Z7252 u28 28),(R u1 Z13 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5120 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1888,Z5603,Z1888,Z1888⟩,⟨(R u121 Z2955 121),Z6464,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4354 u117 117),(R Z7514 u24 24),(R Z190 u84 84)⟩,⟨(R u7 Z1143 7),(R Z5239 u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2061,(R Z5761 u109 109),Z2061,Z2061⟩,⟨Z3326,Z6644,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z415 65),(R Z4716 u117 117),(R Z7674 u108 108),(R u65 Z415 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5355 u90 90) u109 109),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u46 (R Z2370 u14 14) 46),Z6048,(R u46 (R Z2370 u14 14) 46),(R u46 (R Z2370 u14 14) 46)⟩,⟨Z3564,(R Z6807 u24 24),Z3564,Z3564⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z4854,(R Z7801 u52 52),(R (R Z651 u93 93) u109 109)⟩,⟨Z1740,(R Z5481 u109 109),Z1740,Z1740⟩,⟨Z2649,Z6276,Z2649,Z2649⟩,⟨Z3803,(R (R Z6997 u28 28) u108 108),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4203,(R Z7333 u28 28),(R u65 Z29 65)⟩,⟨Z958,(R Z5146 u84 84),Z958,Z958⟩,⟨(R u46 Z1929 46),Z5641,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6510 u24 24),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R Z271 u14 14),(R (R Z4407 u93 93) u117 117),(R Z7537 u52 52),(R Z271 u14 14)⟩,⟨(R u121 Z1276 121),(R Z5269 u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5818 u109 109),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3378,(R (R Z6694 u52 52) u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u78 Z479 78),(R Z4770 u93 93),(R (R Z7710 u24 24) u52 52),(R u78 Z479 78)⟩,⟨Z1574,(R (R Z5390 u90 90) u109 109),Z1574,Z1574⟩,⟨(R u46 Z2469 46),Z6108,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3614,(R (R Z6837 u24 24) u52 52),Z3614,Z3614⟩⟩,⟨⟨(R u7 Z719 7),Z4896,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1761,(R Z5510 u93 93),Z1761,Z1761⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6320 u80 80),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3859,(R (R Z7078 u80 80) u108 108),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4259 u90 90) u93 93),(R (R Z7412 u24 24) u80 80),(R u1 Z45 1)⟩,⟨Z1049,(R (R Z5179 u84 84) u117 117),Z1049,Z1049⟩,⟨(R Z1975 u110 110),(R Z5682 u109 109),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3115,(R Z6548 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u7 Z315 7),Z4462,(R Z7581 u24 24),(R u7 Z315 7)⟩,⟨Z1368,Z5301,Z1368,Z1368⟩,⟨(R u107 Z2232 107),(R Z5864 u117 117),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3428,Z6734,Z3428,Z3428⟩⟩,⟨⟨(R u107 Z535 107),(R Z4794 u90 90),(R (R Z7737 u28 28) u108 108),(R u107 Z535 107)⟩,⟨Z1643,(R Z5425 u93 93),Z1643,Z1643⟩,⟨(R u121 Z2548 121),Z6168,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3651,Z6864,Z3651,Z3651⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z5076 u84 84) u90 90),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1818,(R (R Z5534 u93 93) u109 109),Z1818,Z1818⟩,⟨(R u56 Z2826 56),(R Z6362 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨(R Z3980 u84 84),(R Z7130 u28 28),(R Z3980 u84 84),(R Z3980 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4315 u93 93),(R Z7454 u80 80),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1109,(R Z5208 u93 93),Z1109,Z1109⟩,⟨(R u71 Z2013 71),(R Z5713 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u63 Z3230 63),(R Z6594 u52 52),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u7 Z338 7),Z4570,(R Z7621 u52 52),(R u7 Z338 7)⟩,⟨Z1391,(R (R (R Z5332 u90 90) u93 93) u109 109),Z1391,Z1391⟩,⟨Z2261,Z5998,Z2261,Z2261⟩,⟨Z3505,Z6755,Z3505,Z3505⟩⟩,⟨⟨Z580,(R Z4820 u93 93),(R (R Z7761 u28 28) u52 52),Z580⟩,⟨(R u65 Z1695 65),Z5448,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2607,Z6216,Z2607,Z2607⟩,⟨Z3729,(R (R Z6944 u52 52) u80 80),Z3729,Z3729⟩⟩,⟨⟨(R u65 Z854 65),(R Z5096 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1850,(R Z5566 u93 93),Z1850,Z1850⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),Z6414,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩,⟨Z4026,(R (R Z7192 u28 28) u80 80),Z4026,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4174 u84 84) u117 117),(R Z7261 u108 108),(R u1 Z17 1)⟩,⟨(R Z915 u90 90),(R Z5127 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1897,Z5610,Z1897,Z1897⟩,⟨(R u121 Z2959 121),(R Z6480 u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4364,(R (R Z7518 u24 24) u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1149 7),Z5245,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2074,(R Z5766 u109 109),Z2074,Z2074⟩,⟨Z3339,Z6656,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4754 u84 84) u93 93),(R (R Z7690 u24 24) u28 28),(R u65 Z424 65)⟩,⟨(R u126 Z1541 126),(R Z5361 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u107 Z2432 107),(R Z6060 u24 24),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3572,(R Z6814 u108 108),Z3572,Z3572⟩⟩,⟨⟨(R u78 Z695 78),Z4862,(R Z7821 u52 52),(R u78 Z695 78)⟩,⟨Z1746,(R Z5486 u109 109),Z1746,Z1746⟩,⟨Z2658,Z6292,Z2658,Z2658⟩,⟨Z3826,Z7010,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4226,Z7340,(R u65 Z33 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R Z5152 u84 84),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1937,(R Z5655 u109 109),Z1937,Z1937⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z6518 u24 24) u108 108),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u78 Z290 78),Z4422,Z7547,(R u78 Z290 78)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5273 u117 117),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2149 46),(R (R Z5824 u109 109) u117 117),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3385,(R Z6704 u52 52),Z3385,Z3385⟩⟩,⟨⟨Z493,(R Z4776 u109 109),(R (R Z7716 u24 24) u52 52),Z493⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R Z5398 u90 90),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R (R (R Z2502 u80 80) u108 108) u110 110),Z6120,(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R (R Z2502 u80 80) u108 108) u110 110)⟩,⟨Z3619,(R Z6841 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5059 u84 84) u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1765,(R Z5515 u93 93),Z1765,Z1765⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6330 u80 80),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3864,(R Z7096 u24 24),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4266 u90 90),(R Z7428 u80 80),(R u65 Z65 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5188 u84 84) u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1984 7),Z5688,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z3121 u108 108),(R (R Z6556 u28 28) u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4482 u109 109),(R Z7587 u24 24),(R u71 Z319 71)⟩,⟨Z1373,(R Z5314 u90 90),Z1373,Z1373⟩,⟨(R (R u107 Z2238 107) u108 108),Z5964,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3445,Z6739,Z3445,Z3445⟩⟩,⟨⟨Z547,Z4801,(R (R Z7744 u28 28) u108 108),Z547⟩,⟨(R Z1655 u80 80),Z5431,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6180,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3665,(R Z6872 u52 52),Z3665,Z3665⟩⟩,⟨⟨Z811,(R (R Z5081 u84 84) u90 90),Z811,Z811⟩,⟨Z1823,(R Z5540 u93 93),Z1823,Z1823⟩,⟨(R u63 (R u56 Z2830 56) 63),Z6376,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,⟨(R Z3988 u90 90),Z7145,(R Z3988 u90 90),(R Z3988 u90 90)⟩⟩⟩,⟨⟨⟨Z141,Z4324,(R (R Z7466 u52 52) u80 80),Z141⟩,⟨Z1115,Z5215,Z1115,Z1115⟩,⟨(R u71 Z2021 71),(R Z5727 u109 109),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6604,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4631 u109 109),(R Z7632 u52 52),(R u71 Z361 71)⟩,⟨Z1427,(R (R Z5338 u90 90) u93 93),Z1427,Z1427⟩,⟨(R u46 Z2297 46),Z6008,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3515,(R Z6760 u108 108),Z3515,Z3515⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),Z4826,(R (R Z7768 u28 28) u52 52),(R (R Z595 u80 80) u108 108)⟩,⟨(R u65 Z1703 65),(R Z5456 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2612,(R Z6228 u52 52),Z2612,Z2612⟩,⟨Z3754,(R Z6961 u28 28),Z3754,Z3754⟩⟩,⟨⟨Z866,(R (R Z5103 u84 84) u93 93),Z866,Z866⟩,⟨Z1857,(R Z5579 u93 93),Z1857,Z1857⟩,⟨(R u57 Z2939 57),Z6428,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4036 u117 117),(R Z7204 u24 24),(R Z4036 u117 117),(R Z4036 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4184 u84 84),(R Z7274 u108 108),(R u65 Z21 65)⟩,⟨Z922,(R Z5132 u84 84),Z922,Z922⟩,⟨(R Z1920 u117 117),Z5615,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2963 121),(R (R Z6494 u24 24) u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4380 u93 93),(R Z7523 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),Z5251,(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R Z2080 u120 120),Z5772,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3353,Z6672,Z3353,Z3353⟩⟩,⟨⟨Z436,(R (R Z4760 u84 84) u109 109),(R (R Z7696 u24 24) u28 28),Z436⟩,⟨Z1554,(R Z5367 u90 90),Z1554,Z1554⟩,⟨(R u46 Z2455 46),Z6072,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3589,(R Z6825 u108 108),Z3589,Z3589⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R Z4879 u109 109) u117 117),(R Z7832 u52 52),(R (R u78 Z703 78) u110 110)⟩,⟨Z1753,Z5492,Z1753,Z1753⟩,⟨Z2663,(R Z6300 u80 80),Z2663,Z2663⟩,⟨Z3830,(R Z7036 u52 52),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4232,(R (R Z7360 u28 28) u52 52),(R u1 Z37 1)⟩,⟨(R (R (R Z996 u24 24) u28 28) u52 52),(R (R Z5166 u84 84) u109 109),(R (R (R Z996 u24 24) u28 28) u52 52),(R (R (R Z996 u24 24) u28 28) u52 52)⟩,⟨Z1956,Z5661,Z1956,Z1956⟩,⟨(R u121 (R u107 Z3060 107) 121),(R (R Z6528 u24 24) u52 52),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z296,Z4432,(R (R Z7562 u52 52) u108 108),Z296⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5287 u109 109),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2171,(R (R Z5833 u109 109) u117 117),Z2171,Z2171⟩,⟨Z3412,Z6713,Z3412,Z3412⟩⟩,⟨⟨(R Z518 u43 43),(R Z4784 u90 90),(R (R Z7725 u24 24) u52 52),(R Z518 u43 43)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R Z5406 u90 90),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),(R Z6130 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3635,(R Z6852 u108 108),Z3635,Z3635⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5065 u84 84) u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1790 u43 43),(R Z5521 u93 93),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6338 u80 80),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3880,Z7115,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4292 u90 90),(R (R Z7437 u24 24) u80 80),(R u65 Z69 65)⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z5196 u90 90),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R u7 Z1992 7),Z5696,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3199 126),(R Z6568 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4498 u117 117),(R Z7591 u28 28),(R u71 Z326 71)⟩,⟨Z1377,(R (R Z5319 u90 90) u109 109),Z1377,Z1377⟩,⟨Z2253,Z5976,Z2253,Z2253⟩,⟨Z3470,Z6743,Z3470,Z3470⟩⟩,⟨⟨Z553,Z4807,(R (R Z7752 u28 28) u52 52),Z553⟩,⟨Z1659,Z5437,Z1659,Z1659⟩,⟨Z2589,(R Z6192 u24 24),Z2589,Z2589⟩,⟨Z3690,(R Z6880 u108 108),Z3690,Z3690⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5086 u84 84) u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1831,(R Z5546 u93 93),Z1831,Z1831⟩,⟨Z2837,Z6392,Z2837,Z2837⟩,⟨Z3999,(R Z7154 u108 108),Z3999,Z3999⟩⟩⟩,⟨⟨⟨Z162,(R Z4338 u109 109),(R (R Z7481 u52 52) u80 80),Z162⟩,⟨Z1121,(R Z5223 u93 93),Z1121,Z1121⟩,⟨Z2030,Z5733,Z2030,Z2030⟩,⟨Z3317,Z6620,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z367 71),(R Z4644 u109 109),(R Z7643 u28 28),(R u71 Z367 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5344 u90 90) u109 109),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2306,Z6020,Z2306,Z2306⟩,⟨Z3522,(R (R Z6783 u28 28) u80 80),Z3522,Z3522⟩⟩,⟨⟨Z599,Z4838,Z7777,Z599⟩,⟨Z1713,(R Z5460 u117 117),Z1713,Z1713⟩,⟨(R Z2635 u52 52),Z6244,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3778,Z6979,Z3778,Z3778⟩⟩,⟨⟨Z877,(R (R Z5108 u84 84) u93 93),Z877,Z877⟩,⟨(R Z1866 u108 108),(R Z5590 u109 109),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u57 Z2947 57),Z6440,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R Z4128 u84 84) u90 90),Z7231,(R (R Z4128 u84 84) u90 90),(R (R Z4128 u84 84) u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4144 u84 84),(R Z7247 u24 24),(R u1 Z7 1)⟩,⟨Z882,(R Z5115 u84 84),Z882,Z882⟩,⟨Z1876,Z5598,Z1876,Z1876⟩,⟨(R u121 Z2952 121),(R Z6452 u24 24),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z185,Z4348,(R Z7508 u108 108),Z185⟩,⟨Z1127,(R Z5233 u93 93),Z1127,Z1127⟩,⟨Z2052,(R Z5743 u117 117),Z2052,Z2052⟩,⟨Z3323,Z6636,Z3323,Z3323⟩⟩,⟨⟨(R u1 Z396 1),Z4702,Z7657,(R u1 Z396 1)⟩,⟨Z1458,(R Z5350 u90 90),Z1458,Z1458⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6040,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3531,(R Z6795 u24 24),Z3531,Z3531⟩⟩,⟨⟨(R Z621 u14 14),(R Z4845 u117 117),(R (R Z7792 u52 52) u108 108),(R Z621 u14 14)⟩,⟨Z1734,Z5468,Z1734,Z1734⟩,⟨Z2645,Z6264,Z2645,Z2645⟩,⟨Z3789,(R (R Z6990 u24 24) u52 52),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4198 u93 93),(R Z7301 u80 80),(R u65 Z26 65)⟩,⟨Z941,(R Z5141 u84 84),Z941,Z941⟩,⟨Z1925,Z5632,Z1925,Z1925⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6504 u24 24),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4403 u93 93),Z7532,(R Z268 u14 14)⟩,⟨(R u57 Z1242 57),Z5261,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5781,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3373,Z6688,Z3373,Z3373⟩⟩,⟨⟨Z470,(R Z4766 u84 84),(R (R Z7703 u24 24) u52 52),Z470⟩,⟨(R u63 Z1562 63),(R Z5376 u90 90),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2463,(R Z6094 u52 52),Z2463,Z2463⟩,⟨Z3609,(R Z6833 u24 24),Z3609,Z3609⟩⟩,⟨⟨(R u7 Z713 7),Z4887,(R Z7848 u52 52),(R u7 Z713 7)⟩,⟨Z1758,Z5501,Z1758,Z1758⟩,⟨Z2700,(R (R Z6312 u28 28) u80 80),Z2700,Z2700⟩,⟨Z3839,Z7044,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4247,(R Z7404 u80 80),(R u1 Z42 1)⟩,⟨Z1044,(R (R Z5174 u84 84) u117 117),Z1044,Z1044⟩,⟨Z1969,Z5670,Z1969,Z1969⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6538 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z308 7),Z4448,(R (R Z7578 u24 24) u28 28),(R u7 Z308 7)⟩,⟨(R Z1363 u28 28),Z5296,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2226 107),(R Z5848 u117 117),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3424,Z6731,Z3424,Z3424⟩⟩,⟨⟨(R u107 Z526 107),(R (R Z4791 u90 90) u109 109),(R Z7734 u28 28),(R u107 Z526 107)⟩,⟨Z1637,(R Z5421 u93 93),Z1637,Z1637⟩,⟨(R u121 Z2541 121),Z6160,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3645,(R Z6859 u108 108),Z3645,Z3645⟩⟩,⟨⟨Z777,(R (R Z5073 u84 84) u90 90),Z777,Z777⟩,⟨(R u107 Z1805 107),(R Z5527 u93 93),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u126 Z2818 126),Z6356,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3886,(R (R Z7124 u24 24) u108 108),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4307 u90 90),(R (R Z7448 u28 28) u80 80),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1105,(R Z5202 u90 90),Z1105,Z1105⟩,⟨(R u71 Z2007 71),Z5710,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3206 126),(R Z6586 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z334,(R Z4540 u117 117),(R Z7596 u28 28),Z334⟩,⟨Z1388,(R (R Z5327 u90 90) u93 93),Z1388,Z1388⟩,⟨Z2258,(R Z5990 u28 28),Z2258,Z2258⟩,⟨Z3500,Z6751,Z3500,Z3500⟩⟩,⟨⟨Z564,(R Z4816 u93 93),(R Z7758 u28 28),Z564⟩,⟨(R u65 Z1689 65),Z5444,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2599,Z6206,Z2599,Z2599⟩,⟨Z3715,(R Z6934 u80 80),Z3715,Z3715⟩⟩,⟨⟨(R u65 Z849 65),(R Z5092 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1845,(R (R Z5561 u93 93) u109 109),Z1845,Z1845⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R Z6408 u24 24),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩,⟨(R Z4018 u109 109),(R Z7172 u52 52),(R Z4018 u109 109),(R Z4018 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4166 u84 84),(R (R Z7253 u28 28) u108 108),(R u1 Z14 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5121 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1893,(R Z5604 u117 117),Z1893,Z1893⟩,⟨(R u121 Z2956 121),Z6468,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4355 u117 117),(R Z7515 u24 24),(R Z191 u84 84)⟩,⟨(R u7 Z1145 7),Z5240,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2067,(R Z5762 u109 109),Z2067,Z2067⟩,⟨Z3328,(R Z6646 u52 52),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z418 65),(R Z4751 u84 84),(R Z7678 u108 108),(R u65 Z418 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5356 u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2401,Z6052,Z2401,Z2401⟩,⟨Z3566,(R Z6808 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u78 Z683 78),Z4857,(R Z7808 u108 108),(R u78 Z683 78)⟩,⟨Z1741,(R Z5482 u109 109),Z1741,Z1741⟩,⟨Z2651,(R Z6280 u108 108),Z2651,Z2651⟩,⟨Z3805,(R (R Z6999 u28 28) u52 52),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4206,Z7334,(R u65 Z30 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R (R Z5149 u84 84) u109 109),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1931,Z5645,Z1931,Z1931⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6512 u24 24),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u78 Z284 78),(R (R Z4408 u93 93) u117 117),Z7539,(R u78 Z284 78)⟩,⟨(R u121 Z1277 121),Z5270,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z5819 u109 109) u117 117),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3380,(R (R Z6696 u52 52) u108 108),Z3380,Z3380⟩⟩,⟨⟨Z481,Z4772,(R Z7713 u24 24),Z481⟩,⟨Z1585,(R (R (R Z5393 u90 90) u109 109) u117 117),Z1585,Z1585⟩,⟨Z2472,(R Z6112 u80 80),Z2472,Z2472⟩,⟨Z3615,(R Z6838 u24 24),Z3615,Z3615⟩⟩,⟨⟨(R u7 Z720 7),(R Z4899 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1762,(R Z5511 u93 93),Z1762,Z1762⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6322 u80 80),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3860,(R (R Z7080 u52 52) u80 80),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4260 u90 90) u93 93),(R (R Z7413 u28 28) u80 80),(R u65 Z62 65)⟩,⟨(R (R Z1070 u87 87) u93 93),(R Z5181 u84 84),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨(R Z1976 u110 110),(R (R Z5683 u109 109) u117 117),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R Z3118 u108 108),(R Z6550 u28 28),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u7 Z316 7),Z4464,(R Z7583 u24 24),(R u7 Z316 7)⟩,⟨Z1369,(R Z5303 u117 117),Z1369,Z1369⟩,⟨(R u107 Z2233 107),Z5956,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3430,Z6735,Z3430,Z3430⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z4795 u90 90) u117 117),(R (R Z7739 u28 28) u52 52),(R u107 Z538 107)⟩,⟨Z1650,(R Z5426 u93 93),Z1650,Z1650⟩,⟨(R Z2556 u117 117),Z6172,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3656,(R Z6865 u108 108),Z3656,Z3656⟩⟩,⟨⟨(R Z781 u14 14),(R (R Z5077 u84 84) u90 90),(R Z781 u14 14),(R Z781 u14 14)⟩,⟨Z1819,(R Z5535 u93 93),Z1819,Z1819⟩,⟨(R u63 (R u56 Z2827 56) 63),(R Z6364 u28 28),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,⟨Z3982,(R (R Z7135 u28 28) u52 52),Z3982,Z3982⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4316 u93 93),(R Z7455 u80 80),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1112,Z5210,Z1112,Z1112⟩,⟨(R u71 Z2016 71),Z5715,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u63 Z3231 63),(R Z6596 u52 52),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u7 Z339 7),Z4571,(R Z7625 u52 52),(R u7 Z339 7)⟩,⟨Z1392,(R (R Z5333 u90 90) u93 93),Z1392,Z1392⟩,⟨Z2262,Z6000,Z2262,Z2262⟩,⟨Z3509,Z6756,Z3509,Z3509⟩⟩,⟨⟨Z586,(R Z4821 u93 93),(R (R (R Z7764 u28 28) u52 52) u108 108),Z586⟩,⟨(R u65 Z1698 65),(R Z5450 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2608,(R Z6220 u108 108),Z2608,Z2608⟩,⟨Z3732,Z6950,Z3732,Z3732⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5098 u84 84) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1851,(R (R Z5568 u93 93) u117 117),Z1851,Z1851⟩,⟨(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64),Z6416,(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64)⟩,⟨Z4030,(R Z7193 u80 80),Z4030,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4181 u84 84),(R Z7268 u108 108),(R u1 Z18 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5128 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1898,Z5611,Z1898,Z1898⟩,⟨(R u121 Z2960 121),Z6484,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4371 u93 93),(R (R Z7520 u24 24) u52 52),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1222,Z5247,Z1222,Z1222⟩,⟨(R Z2077 u120 120),Z5768,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3341,(R Z6660 u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z428 65),(R Z4756 u84 84),(R (R Z7692 u24 24) u28 28),(R u65 Z428 65)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5363 u90 90),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u107 Z2434 107),(R Z6062 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3574,(R Z6816 u52 52),Z3574,Z3574⟩⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),Z4863,(R Z7823 u108 108),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨Z1749,Z5488,Z1749,Z1749⟩,⟨Z2660,(R Z6294 u80 80),Z2660,Z2660⟩,⟨Z3827,(R Z7014 u52 52),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4227,(R Z7356 u28 28),(R u65 Z34 65)⟩,⟨Z973,(R (R Z5153 u84 84) u117 117),Z973,Z973⟩,⟨(R u46 Z1939 46),Z5656,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u121 Z3048 121),(R (R Z6520 u24 24) u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u78 Z291 78),Z4424,(R Z7548 u108 108),(R u78 Z291 78)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5275,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2151,(R Z5826 u109 109),Z2151,Z2151⟩,⟨Z3386,Z6708,Z3386,Z3386⟩⟩,⟨⟨Z514,Z4778,(R Z7717 u24 24),Z514⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R Z5399 u90 90) u117 117),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),Z6124,(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,⟨Z3620,(R Z6843 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u71 Z742 71),(R Z5060 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1771,(R Z5516 u93 93),Z1771,Z1771⟩,⟨Z2735,(R Z6332 u80 80),Z2735,Z2735⟩,⟨Z3866,(R Z7097 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4288 u90 90),(R Z7431 u80 80),(R u65 Z66 65)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z5193 u90 90),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R u7 Z1986 7),(R Z5689 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z3123 u108 108),(R Z6560 u28 28),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u71 Z320 71),Z4488,(R Z7588 u28 28),(R u71 Z320 71)⟩,⟨Z1374,(R Z5315 u90 90),Z1374,Z1374⟩,⟨(R (R u107 Z2239 107) u108 108),Z5968,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3446,Z6740,Z3446,Z3446⟩⟩,⟨⟨Z548,Z4802,(R (R Z7746 u28 28) u52 52),Z548⟩,⟨(R Z1656 u80 80),Z5432,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6184,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3666,(R Z6874 u108 108),Z3666,Z3666⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5082 u84 84) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1825,(R (R Z5543 u93 93) u109 109),Z1825,Z1825⟩,⟨(R u63 (R u56 Z2833 56) 63),Z6380,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩,⟨Z3990,(R Z7148 u108 108),Z3990,Z3990⟩⟩⟩,⟨⟨⟨Z157,Z4328,(R Z7469 u80 80),Z157⟩,⟨Z1116,Z5216,Z1116,Z1116⟩,⟨(R u71 Z2022 71),(R (R Z5728 u109 109) u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3302 126),Z6612,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4632 u109 109),(R (R Z7633 u24 24) u28 28),(R u71 Z363 71)⟩,⟨Z1430,(R Z5340 u90 90),Z1430,Z1430⟩,⟨(R u46 Z2299 46),Z6012,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3517,(R Z6768 u24 24),Z3517,Z3517⟩⟩,⟨⟨(R Z596 u108 108),Z4828,Z7769,(R Z596 u108 108)⟩,⟨(R u65 Z1704 65),Z5457,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,Z6232,Z2613,Z2613⟩,⟨Z3756,Z6964,Z3756,Z3756⟩⟩,⟨⟨Z873,(R (R Z5104 u84 84) u93 93),Z873,Z873⟩,⟨Z1860,(R (R Z5582 u93 93) u117 117),Z1860,Z1860⟩,⟨(R u57 Z2941 57),Z6432,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4042,(R Z7211 u108 108),Z4042,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4191 u90 90),Z7275,(R u65 Z22 65)⟩,⟨Z926,(R (R Z5134 u84 84) u117 117),Z926,Z926⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5625 u109 109),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u121 Z2964 121),(R (R Z6496 u24 24) u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4390 u93 93) u109 109),(R Z7524 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1232 u87 87) u120 120),Z5253,(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨(R Z2081 u120 120),Z5774,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3355,Z6678,Z3355,Z3355⟩⟩,⟨⟨Z440,(R Z4761 u84 84),(R Z7697 u24 24),Z440⟩,⟨Z1555,(R Z5368 u90 90),Z1555,Z1555⟩,⟨(R u46 Z2456 46),Z6076,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3591,(R (R Z6829 u24 24) u28 28),Z3591,Z3591⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),(R Z4881 u109 109),(R Z7835 u52 52),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨Z1754,Z5494,Z1754,Z1754⟩,⟨Z2664,(R Z6304 u80 80),Z2664,Z2664⟩,⟨Z3832,(R Z7038 u80 80),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4238 u117 117),Z7378,(R u1 Z38 1)⟩,⟨Z1023,(R (R Z5167 u84 84) u109 109),Z1023,Z1023⟩,⟨Z1957,(R Z5664 u109 109),Z1957,Z1957⟩,⟨Z3071,(R Z6530 u24 24),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z302 7),(R Z4439 u109 109),(R Z7563 u108 108),(R u7 Z302 7)⟩,⟨Z1341,(R (R Z5288 u109 109) u117 117),Z1341,Z1341⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z5839 u117 117),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3413,(R Z6720 u24 24),Z3413,Z3413⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4785 u90 90) u93 93),(R (R Z7727 u24 24) u108 108),(R Z519 u43 43)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5410 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2512 57),Z6136,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3637,Z6855,Z3637,Z3637⟩⟩,⟨⟨(R u71 Z749 71),(R Z5066 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1791 u43 43),(R Z5522 u93 93),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6340 u80 80),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3881,(R Z7119 u24 24),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4294 u90 90),(R (R (R Z7440 u24 24) u80 80) u108 108),(R u65 Z70 65)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R Z5197 u90 90),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨(R u7 Z1993 7),(R Z5698 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3200 126),Z6572,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4506,(R Z7592 u28 28),(R u71 Z327 71)⟩,⟨Z1378,(R Z5320 u90 90),Z1378,Z1378⟩,⟨Z2254,Z5980,Z2254,Z2254⟩,⟨Z3471,(R Z6744 u108 108),Z3471,Z3471⟩⟩,⟨⟨Z555,(R Z4809 u117 117),(R Z7753 u28 28),Z555⟩,⟨(R u1 Z1663 1),Z5438,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2590,(R Z6194 u28 28),Z2590,Z2590⟩,⟨Z3691,(R Z6881 u52 52),Z3691,Z3691⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5088 u84 84) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1833,(R (R Z5547 u93 93) u117 117),Z1833,Z1833⟩,⟨(R u63 Z2839 63),(R Z6394 u52 52),(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z4002,(R Z7156 u52 52),Z4002,Z4002⟩⟩⟩,⟨⟨⟨Z163,(R Z4340 u109 109),(R (R (R Z7484 u52 52) u80 80) u108 108),Z163⟩,⟨Z1123,(R Z5225 u93 93),Z1123,Z1123⟩,⟨Z2041,(R Z5734 u117 117),Z2041,Z2041⟩,⟨Z3318,(R Z6622 u52 52),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z370 71),Z4674,(R Z7646 u28 28),(R u71 Z370 71)⟩,⟨(R Z1443 u90 90),(R Z5345 u90 90),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2310,(R Z6022 u52 52),Z2310,Z2310⟩,⟨Z3524,(R Z6784 u80 80),Z3524,Z3524⟩⟩,⟨⟨Z612,Z4839,(R Z7778 u108 108),Z612⟩,⟨Z1723,Z5462,Z1723,Z1723⟩,⟨(R Z2637 u52 52),Z6248,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3780,(R (R Z6982 u24 24) u28 28),Z3780,Z3780⟩⟩,⟨⟨Z878,(R (R Z5109 u84 84) u93 93),Z878,Z878⟩,⟨(R Z1868 u108 108),Z5591,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6442 u52 52),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4130 u84 84),(R Z7240 u24 24),(R Z4130 u84 84),(R Z4130 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4150 u84 84),(R Z7248 u28 28),(R u1 Z9 1)⟩,⟨Z897,(R Z5117 u84 84),Z897,Z897⟩,⟨Z1879,(R Z5600 u109 109),Z1879,Z1879⟩,⟨(R u121 Z2953 121),(R Z6456 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z188 u84 84),Z4350,(R (R Z7512 u24 24) u28 28),(R Z188 u84 84)⟩,⟨Z1128,Z5235,Z1128,Z1128⟩,⟨Z2057,Z5745,Z2057,Z2057⟩,⟨Z3324,(R Z6638 u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u1 Z398 1),(R Z4714 u117 117),Z7661,(R u1 Z398 1)⟩,⟨Z1461,(R Z5352 u90 90),Z1461,Z1461⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z6044 u80 80),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3534,(R Z6802 u108 108),Z3534,Z3534⟩⟩,⟨⟨(R Z623 u14 14),Z4847,Z7798,(R Z623 u14 14)⟩,⟨Z1735,(R Z5469 u117 117),Z1735,Z1735⟩,⟨Z2646,Z6268,Z2646,Z2646⟩,⟨Z3792,(R Z6992 u28 28),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4199 u93 93),(R Z7309 u24 24),(R u65 Z27 65)⟩,⟨Z942,(R Z5142 u84 84),Z942,Z942⟩,⟨(R u46 Z1926 46),(R Z5634 u117 117),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u57 Z3020 57),(R Z6506 u24 24),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4405 u93 93) u117 117),Z7534,(R Z269 u14 14)⟩,⟨(R u57 Z1245 57),Z5263,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2117 121),(R Z5784 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3375,(R Z6690 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u78 Z473 78),(R Z4768 u90 90),(R Z7705 u24 24),(R u78 Z473 78)⟩,⟨(R u63 Z1566 63),(R Z5377 u90 90),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u46 Z2465 46),Z6100,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3610,(R Z6834 u24 24),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z714 7),(R Z4890 u117 117),(R (R Z7851 u52 52) u108 108),(R u7 Z714 7)⟩,⟨Z1759,(R Z5504 u117 117),Z1759,Z1759⟩,⟨Z2706,(R Z6316 u80 80),Z2706,Z2706⟩,⟨Z3854,(R Z7049 u108 108),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4248,(R (R Z7407 u80 80) u108 108),(R u1 Z43 1)⟩,⟨Z1046,(R Z5176 u84 84),Z1046,Z1046⟩,⟨(R Z1971 u110 110),(R Z5680 u109 109),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3102,(R Z6542 u28 28),Z3102,Z3102⟩⟩,⟨⟨(R u7 Z309 7),Z4450,(R Z7579 u24 24),(R u7 Z309 7)⟩,⟨(R Z1364 u28 28),Z5298,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2228 107),(R Z5853 u117 117),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3425,Z6732,Z3425,Z3425⟩⟩,⟨⟨(R u107 Z529 107),(R Z4792 u90 90),(R Z7735 u28 28),(R u107 Z529 107)⟩,⟨Z1639,(R (R Z5423 u93 93) u109 109),Z1639,Z1639⟩,⟨(R u121 Z2542 121),(R Z6162 u52 52),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3647,(R Z6861 u52 52),Z3647,Z3647⟩⟩,⟨⟨Z778,(R (R (R Z5074 u84 84) u90 90) u93 93),Z778,Z778⟩,⟨(R u107 Z1808 107),(R (R Z5528 u93 93) u117 117),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6358 u24 24),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3895,(R (R Z7126 u24 24) u52 52),Z3895,Z3895⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4308 u90 90),(R (R (R Z7449 u28 28) u80 80) u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1106,(R Z5203 u90 90),Z1106,Z1106⟩,⟨(R u71 Z2010 71),Z5711,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3208 126),(R Z6588 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4548,Z7613,(R u7 Z335 7)⟩,⟨Z1389,(R (R Z5328 u90 90) u93 93),Z1389,Z1389⟩,⟨Z2259,(R Z5992 u28 28),Z2259,Z2259⟩,⟨Z3501,(R Z6753 u24 24),Z3501,Z3501⟩⟩,⟨⟨Z574,(R (R Z4818 u93 93) u109 109),(R (R Z7759 u28 28) u108 108),Z574⟩,⟨(R u65 Z1692 65),(R Z5446 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2602,Z6208,Z2602,Z2602⟩,⟨Z3725,(R Z6938 u80 80),Z3725,Z3725⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5094 u84 84) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1847,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1847,Z1847⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),(R Z6410 u28 28),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩,⟨Z4022,(R Z7188 u80 80),Z4022,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4168 u84 84),(R (R Z7255 u28 28) u52 52),(R u1 Z15 1)⟩,⟨(R Z913 u84 84),(R (R Z5123 u84 84) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1894,Z5606,Z1894,Z1894⟩,⟨(R u121 Z2957 121),Z6472,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z192 u84 84),(R Z4356 u117 117),(R Z7516 u24 24),(R Z192 u84 84)⟩,⟨(R u7 Z1146 7),Z5241,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2069,(R Z5763 u109 109),Z2069,Z2069⟩,⟨Z3333,(R Z6648 u52 52),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4752 u84 84) u90 90),(R (R Z7688 u24 24) u28 28),(R u65 Z421 65)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5357 u90 90),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u63 Z2404 63),Z6056,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3568,Z6810,Z3568,Z3568⟩⟩,⟨⟨(R u78 Z684 78),(R Z4860 u109 109),(R Z7810 u52 52),(R u78 Z684 78)⟩,⟨Z1743,(R Z5483 u109 109),Z1743,Z1743⟩,⟨Z2652,Z6284,Z2652,Z2652⟩,⟨Z3806,Z7003,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4223 u109 109),Z7337,(R u65 Z31 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5150 u84 84),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u46 Z1933 46),(R Z5648 u117 117),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u57 Z3033 57),(R Z6514 u24 24),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u78 Z287 78),(R Z4415 u93 93),Z7540,(R u78 Z287 78)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5271,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2136,(R Z5821 u109 109),Z2136,Z2136⟩,⟨Z3382,(R Z6700 u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u78 Z484 78),Z4773,(R (R Z7714 u24 24) u108 108),(R u78 Z484 78)⟩,⟨(R (R Z1600 u87 87) u93 93),(R (R Z5395 u90 90) u109 109),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨Z2488,Z6114,Z2488,Z2488⟩,⟨Z3616,(R Z6839 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5057 u84 84) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1763,(R (R Z5513 u93 93) u109 109),Z1763,Z1763⟩,⟨(R Z2716 u84 84),(R Z6324 u80 80),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3861,(R Z7084 u24 24),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4263 u90 90),(R Z7416 u80 80),(R u65 Z63 65)⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R Z5183 u84 84) u117 117),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z1977,(R Z5685 u109 109),Z1977,Z1977⟩,⟨Z3119,(R Z6552 u28 28),Z3119,Z3119⟩⟩,⟨⟨(R u7 Z317 7),Z4473,(R (R Z7584 u24 24) u108 108),(R u7 Z317 7)⟩,⟨Z1370,Z5305,Z1370,Z1370⟩,⟨(R (R u107 Z2236 107) u108 108),Z5958,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3441,(R Z6737 u24 24),Z3441,Z3441⟩⟩,⟨⟨Z540,(R Z4797 u90 90),(R Z7741 u28 28),Z540⟩,⟨(R Z1653 u80 80),(R (R Z5427 u93 93) u117 117),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2560,(R Z6176 u80 80),Z2560,Z2560⟩,⟨Z3661,(R Z6867 u52 52),Z3661,Z3661⟩⟩,⟨⟨Z783,(R (R Z5078 u84 84) u90 90),Z783,Z783⟩,⟨Z1820,(R Z5537 u93 93),Z1820,Z1820⟩,⟨(R u56 Z2828 56),Z6368,(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z3983,(R Z7141 u108 108),Z3983,Z3983⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4319,(R (R Z7457 u80 80) u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1113,Z5212,Z1113,Z1113⟩,⟨(R u71 Z2018 71),(R Z5725 u109 109),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6600,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),Z4583,(R Z7629 u108 108),(R u7 Z341 7)⟩,⟨Z1393,(R (R Z5334 u90 90) u93 93),Z1393,Z1393⟩,⟨(R Z2263 u43 43),Z6002,(R Z2263 u43 43),(R Z2263 u43 43)⟩,⟨Z3510,Z6757,Z3510,Z3510⟩⟩,⟨⟨(R Z593 u80 80),(R (R Z4822 u93 93) u117 117),(R (R Z7765 u28 28) u108 108),(R Z593 u80 80)⟩,⟨(R u65 Z1700 65),Z5452,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2610,Z6224,Z2610,Z2610⟩,⟨Z3749,Z6952,Z3749,Z3749⟩⟩,⟨⟨Z859,(R Z5100 u84 84),Z859,Z859⟩,⟨Z1854,(R (R Z5573 u93 93) u117 117),Z1854,Z1854⟩,⟨(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),Z6420,(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64)⟩,⟨(R Z4034 u117 117),(R Z7195 u80 80),(R Z4034 u117 117),(R Z4034 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4182 u84 84),(R Z7270 u52 52),(R u65 Z19 65)⟩,⟨Z917,(R (R Z5130 u84 84) u109 109),Z917,Z917⟩,⟨(R (R Z1918 u109 109) u117 117),Z5612,(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨(R u121 Z2961 121),(R Z6488 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4372 u93 93),(R Z7521 u24 24),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1229 u84 84) u87 87),Z5248,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2078,Z5769,Z2078,Z2078⟩,⟨Z3351,Z6664,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z430 65),(R Z4757 u84 84),(R (R (R Z7693 u24 24) u28 28) u108 108),(R u65 Z430 65)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R (R Z5365 u90 90) u109 109),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6064 u28 28),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3575,(R Z6818 u24 24),Z3575,Z3575⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),Z4866,(R Z7825 u52 52),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨Z1750,Z5489,Z1750,Z1750⟩,⟨Z2661,(R Z6296 u80 80),Z2661,Z2661⟩,⟨Z3828,Z7017,Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z35,Z4229,(R Z7357 u28 28),Z35⟩,⟨(R (R (R Z992 u24 24) u28 28) u52 52),(R Z5155 u84 84),(R (R (R Z992 u24 24) u28 28) u52 52),(R (R (R Z992 u24 24) u28 28) u52 52)⟩,⟨Z1951,Z5658,Z1951,Z1951⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6524 u24 24),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z292,Z4428,(R Z7553 u108 108),Z292⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5285 u109 109),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u46 Z2154 46),(R (R Z5828 u109 109) u117 117),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3388,(R Z6710 u52 52),Z3388,Z3388⟩⟩,⟨⟨(R Z515 u43 43),Z4779,(R (R Z7721 u24 24) u52 52),(R Z515 u43 43)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R Z5401 u90 90),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R (R Z2504 u80 80) u110 110),(R Z6126 u24 24),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3632,(R (R Z6844 u28 28) u108 108),Z3632,Z3632⟩⟩,⟨⟨(R u71 Z745 71),(R Z5061 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1787 u43 43),(R (R Z5517 u93 93) u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2738,(R (R Z6334 u80 80) u108 108),Z2738,Z2738⟩,⟨Z3868,(R Z7103 u108 108),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4289 u90 90),(R (R Z7435 u24 24) u80 80),(R u65 Z67 65)⟩,⟨Z1076,(R (R Z5194 u90 90) u93 93),Z1076,Z1076⟩,⟨(R u7 Z1987 7),Z5691,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3195 126),(R (R Z6562 u28 28) u52 52),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4490,(R Z7589 u28 28),(R u71 Z322 71)⟩,⟨Z1375,(R Z5316 u90 90),Z1375,Z1375⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z5970 u80 80),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3449,Z6741,Z3449,Z3449⟩⟩,⟨⟨Z550,Z4803,(R Z7749 u28 28),Z550⟩,⟨(R Z1657 u80 80),Z5433,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6188,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3670,(R Z6876 u52 52),Z3670,Z3670⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5083 u84 84) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1827,(R Z5544 u93 93),Z1827,Z1827⟩,⟨(R u63 (R u56 Z2834 56) 63),Z6382,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩,⟨(R Z3994 u93 93),(R Z7150 u52 52),(R Z3994 u93 93),(R Z3994 u93 93)⟩⟩⟩,⟨⟨⟨Z160,Z4330,(R (R Z7470 u80 80) u108 108),Z160⟩,⟨Z1118,(R Z5218 u117 117),Z1118,Z1118⟩,⟨(R u71 Z2023 71),(R Z5730 u109 109),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3303 126),(R Z6614 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4636 u109 109) u117 117),(R Z7634 u24 24),(R u71 Z364 71)⟩,⟨Z1439,(R Z5341 u90 90),Z1439,Z1439⟩,⟨(R u46 Z2300 46),(R Z6014 u108 108),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3519,(R Z6779 u80 80),Z3519,Z3519⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R Z4830 u109 109),Z7771,(R (R Z597 u80 80) u108 108)⟩,⟨Z1706,Z5458,Z1706,Z1706⟩,⟨Z2632,(R Z6236 u80 80),Z2632,Z2632⟩,⟨Z3775,(R Z6972 u28 28),Z3775,Z3775⟩⟩,⟨⟨Z875,(R (R Z5105 u84 84) u93 93),Z875,Z875⟩,⟨Z1863,Z5587,Z1863,Z1863⟩,⟨(R u57 Z2945 57),(R Z6434 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4124 u84 84),(R Z7216 u24 24),(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4192 u90 90),(R Z7283 u108 108),(R u65 Z23 65)⟩,⟨Z928,(R Z5136 u84 84),Z928,Z928⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5626 u109 109),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6498 u24 24),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4392 u93 93) u109 109),(R Z7526 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z5254 u117 117),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R Z2082 u120 120),(R Z5775 u117 117),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3357,Z6680,Z3357,Z3357⟩⟩,⟨⟨Z456,(R Z4762 u84 84),(R Z7698 u24 24),Z456⟩,⟨(R u63 Z1557 63),(R Z5371 u90 90),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u46 Z2458 46),Z6080,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3593,(R Z6830 u24 24),Z3593,Z3593⟩⟩,⟨⟨Z705,Z4883,(R Z7842 u52 52),Z705⟩,⟨Z1755,(R Z5495 u117 117),Z1755,Z1755⟩,⟨Z2665,(R (R Z6306 u24 24) u80 80),Z2665,Z2665⟩,⟨Z3833,Z7039,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4239 u117 117),(R Z7381 u52 52),(R u1 Z39 1)⟩,⟨Z1027,(R (R (R Z5168 u84 84) u109 109) u117 117),Z1027,Z1027⟩,⟨Z1962,Z5665,Z1962,Z1962⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6532 u24 24),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4440 u109 109),(R Z7564 u52 52),(R u7 Z304 7)⟩,⟨Z1352,(R Z5290 u109 109),Z1352,Z1352⟩,⟨(R (R Z2185 u108 108) u110 110),Z5841,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3415,(R Z6721 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z522,(R Z4787 u90 90),(R (R (R Z7728 u24 24) u52 52) u108 108),Z522⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R Z5413 u90 90) u117 117),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2516 57),Z6144,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3641,Z6856,Z3641,Z3641⟩⟩,⟨⟨(R u71 Z751 71),(R Z5067 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u107 Z1793 107),(R (R Z5524 u93 93) u109 109),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z6342 u52 52) u80 80),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3882,(R Z7120 u24 24),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4295 u90 90),(R (R (R Z7442 u24 24) u52 52) u80 80),(R u65 Z71 65)⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),(R Z5198 u90 90),(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨(R u7 Z1995 7),Z5700,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3201 126),Z6576,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4508,(R (R Z7593 u28 28) u108 108),(R u71 Z329 71)⟩,⟨Z1379,(R Z5321 u90 90),Z1379,Z1379⟩,⟨Z2255,Z5984,Z2255,Z2255⟩,⟨Z3472,(R Z6746 u52 52),Z3472,Z3472⟩⟩,⟨⟨Z557,Z4811,(R Z7754 u28 28),Z557⟩,⟨(R u1 Z1666 1),(R Z5439 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2592,(R Z6196 u28 28),Z2592,Z2592⟩,⟨Z3692,(R Z6883 u52 52),Z3692,Z3692⟩⟩,⟨⟨(R u65 Z843 65),(R Z5089 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1836,(R Z5549 u93 93),Z1836,Z1836⟩,⟨(R u63 Z2842 63),Z6400,(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z4004,(R Z7163 u108 108),Z4004,Z4004⟩⟩⟩,⟨⟨⟨Z164,Z4344,(R Z7490 u24 24),Z164⟩,⟨Z1124,(R (R Z5227 u93 93) u109 109),Z1124,Z1124⟩,⟨(R u56 Z2042 56),Z5736,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3319,(R Z6624 u52 52),Z3319,Z3319⟩⟩,⟨⟨Z387,Z4686,(R (R Z7648 u28 28) u108 108),Z387⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5346 u90 90),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6024 u52 52),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3527,(R Z6785 u80 80),Z3527,Z3527⟩⟩,⟨⟨Z615,Z4842,(R Z7780 u52 52),Z615⟩,⟨Z1724,(R Z5465 u109 109),Z1724,Z1724⟩,⟨(R Z2638 u52 52),(R Z6252 u24 24),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3783,(R Z6983 u24 24),Z3783,Z3783⟩⟩,⟨⟨Z879,(R (R Z5110 u84 84) u93 93),Z879,Z879⟩,⟨(R Z1869 u108 108),Z5592,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u121 Z2949 121),(R Z6444 u52 52),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R (R Z4135 u84 84) u93 93),(R Z7241 u24 24),(R (R Z4135 u84 84) u93 93),(R (R Z4135 u84 84) u93 93)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39710 ok39710)
