import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s37329 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3228009) (lf 7674611231267590848538) (lf 90117)) (node (lf 8338730055520019054755) (lf 981901273039798296) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979623499) (lf 116555749425210) (lf 58829979623499) (lf 58829979623499)) (node (lf 66527500755017) (lf 1130525566220091472) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1138699) (lf 85770967580700) (lf 1044928579018211370) (lf 1138699)) (node (lf 4228259887) (lf 8265060165114212745244) (lf 4228259887) (lf 4228259887)) (node (lf 62127843434569) (lf 1117002666804592712) (lf 62127843434569) (lf 62127843434569)) (node (lf 974947) (lf 882806691161735176) (lf 974947) (lf 974947))) (node (node (lf 11879456905) (lf 100064887128118) (lf 11879456905) (lf 11879456905)) (node (lf 12953526455) (lf 126456722931776) (lf 12953526455) (lf 12953526455)) (node (lf 2040033) (lf 138003608412254) (lf 2040033) (lf 2040033)) (node (lf 3187075) (lf 8191120057635816423436) (lf 3187075) (lf 3187075))) (node (node (lf 981870491076804746) (lf 125353654567012) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 14161633475) (lf 9150449846254446313516) (lf 14161633475) (lf 14161633475)) (node (lf 6510338141) (lf 138001058578458) (lf 6510338141) (lf 6510338141)) (node (lf 3457325) (lf 8560145015501272629268) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1138823) (lf 3449251) (lf 7010510435711887654948) (lf 1138823)) (node (lf 56628540137507) (lf 109961632350236) (lf 56628540137507) (lf 56628540137507)) (node (lf 981897982089117834) (lf 900825486107148352) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136355080077512) (lf 6124985639985762959368) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 81000834017453136398098442) (lf 14228185172) (lf 882809992917844030) (lf 81000834017453136398098442)) (node (lf 105564995944592) (lf 8412724189696705167388) (lf 105564995944592) (lf 105564995944592)) (node (lf 114912724066449) (lf 1026932872743518284) (lf 114912724066449) (lf 114912724066449)) (node (lf 1728691) (lf 7674755336560062316552) (lf 1728691) (lf 1728691))) (node (node (lf 12013723795) (lf 105562176880704) (lf 12013723795) (lf 12013723795)) (node (lf 11584834533905444192282) (lf 126457528238156) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 12765570287955624935450) (lf 1130517864806744072) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3227913) (lf 8560145011103226118156) (lf 3227913) (lf 3227913))) (node (node (lf 1302559) (lf 900805692213133336) (lf 1302559) (lf 1302559)) (node (lf 125907840311491) (lf 900819985864540214) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369789603) (lf 1130500274633703462) (lf 15369789603) (lf 15369789603)) (node (lf 3277119) (lf 693636810684973078) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1409392645) (lf 3441023) (lf 999889283538534436) (lf 1409392645)) (node (lf 90068884532267570048622602) (lf 9150359765465805717532) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 112713566560397) (lf 1026926275673751616) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194637) (lf 7674521149379438624776) (lf 7584194637) (lf 7584194637))) (node (node (lf 385041) (lf 16643981323) (lf 1044949475108126800) (lf 385041)) (node (lf 12013838485) (lf 119858310889516) (lf 12013838485) (lf 12013838485)) (node (lf 14295916739) (lf 116555749605460) (lf 14295916739) (lf 14295916739)) (node (lf 1693419988264583272) (lf 7453151215494289850380) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14295408773) (lf 1026932874287022156) (lf 14295408773) (lf 14295408773)) (node (lf 96111964126363120197550110) (lf 125359358771296) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6241869853) (lf 1130517865075179532) (lf 6241869853) (lf 6241869853)) (node (lf 3178773) (lf 6125012668180596998164) (lf 3178773) (lf 3178773))) (node (node (lf 14966841503) (lf 15301640216) (lf 14966841503) (lf 14966841503)) (node (lf 8412670172896167501956) (lf 9150485880549023481910) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 125909316706469) (lf 1130525563669954602) (lf 125909316706469) (lf 125909316706469)) (node (lf 3457353) (lf 7231916392896497319958) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1122439) (lf 116557292929048) (lf 8560145025396877279270) (lf 1122439)) (node (lf 97318390292645) (lf 7527136358968959959068) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465227) (lf 9150539933640156676168) (lf 5436465227) (lf 5436465227)) (node (lf 925743) (lf 7674593206973476683784) (lf 925743) (lf 925743))) (node (node (lf 1695903) (lf 94567328989228) (lf 1044946171204288582) (lf 1695903)) (node (lf 105015777091735) (lf 12885426234) (lf 105015777091735) (lf 105015777091735)) (node (lf 117112149942421) (lf 125351842627684) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056429) (lf 7010456379322219577356) (lf 2056429) (lf 2056429))) (node (node (lf 1261021641035644936) (lf 1008926172627337306) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1153027620231119024) (lf 7084369473998944649260) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 14832738461) (lf 1130493676490096662) (lf 14832738461) (lf 14832738461)) (node (lf 3178785) (lf 8191102047635353419796) (lf 3178785) (lf 3178785))) (node (node (lf 2617548835) (lf 105557411708952) (lf 2617548835) (lf 2617548835)) (node (lf 57729259970569) (lf 1035933474257109050) (lf 57729259970569) (lf 57729259970569)) (node (lf 6912794663) (lf 138001460543550) (lf 6912794663) (lf 6912794663)) (node (lf 3359067) (lf 7674728322658879438870) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 155659) (lf 3441003) (lf 101165405093914) (lf 155659)) (node (lf 1315106069256880132) (lf 1026943867054456856) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 99740291179273090748661770) (lf 119853881704506) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66528037642313) (lf 6051162634893771505672) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 614411) (lf 11543863340) (lf 936849889374634032) (lf 614411)) (node (lf 385067) (lf 918820093407363100) (lf 385067) (lf 385067)) (node (lf 62128917192781) (lf 8412670172889455689804) (lf 62128917192781) (lf 62128917192781)) (node (lf 811059) (lf 1044936277747367944) (lf 811059) (lf 811059))) (node (node (lf 1543675923) (lf 126452897726522) (lf 1543675923) (lf 1543675923)) (node (lf 136352328261814) (lf 112163608428616) (lf 136352328261814) (lf 136352328261814)) (node (lf 136354475966664) (lf 1130485978969063432) (lf 136354475966664) (lf 136354475966664)) (node (lf 3252619) (lf 8560081960708442816524) (lf 3252619) (lf 3252619))) (node (node (lf 1946378253) (lf 1117019160485757030) (lf 1946378253) (lf 1946378253)) (node (lf 55531042021443) (lf 918828889097732140) (lf 55531042021443) (lf 55531042021443)) (node (lf 123710025212113) (lf 1130514567479771162) (lf 123710025212113) (lf 123710025212113)) (node (lf 3309873) (lf 8560172037099036901396) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1204363) (lf 3187075) (lf 8560081973902582349860) (lf 1204363)) (node (lf 1324114369164197927) (lf 123155772080156) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 44535388921869) (lf 8265096213702441074752) (lf 44535388921869) (lf 44535388921869)) (node (lf 59930565173291) (lf 7231790284410349322248) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 112711552868493) (lf 15301927012) (lf 107764488126532) (lf 112711552868493)) (node (lf 12886352016) (lf 1026906484061798428) (lf 12886352016) (lf 12886352016)) (node (lf 8265082710607389065360) (lf 112157703094348) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 958549) (lf 8560226073697495678984) (lf 958549) (lf 958549))) (node (node (lf 1220629) (lf 918844284475113544) (lf 1220629) (lf 1220629)) (node (lf 4362575917) (lf 119860995244116) (lf 4362575917) (lf 4362575917)) (node (lf 122610245066955) (lf 1130484879725854732) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178765) (lf 7674755338759085572108) (lf 3178765) (lf 3178765))) (node (node (lf 778271) (lf 1008892084880637976) (lf 778271) (lf 778271)) (node (lf 125908377215173) (lf 1035927976698921014) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876069) (lf 137999849930790) (lf 1876069) (lf 1876069)) (node (lf 3522881) (lf 6272631657866327261206) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630814725) (lf 1105931) (lf 828759099599880230) (lf 4630814725)) (node (lf 11544125578) (lf 7527091322972686172188) (lf 11544125578) (lf 11544125578)) (node (lf 114912724033677) (lf 105560633327680) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315497005) (lf 693629114103578632) (lf 7315497005) (lf 7315497005))) (node (node (lf 385055) (lf 94561892663307) (lf 1044939574134489150) (lf 385055)) (node (lf 101167016476820) (lf 11543593004) (lf 101167016476820) (lf 101167016476820)) (node (lf 1728659) (lf 1026940569324912730) (lf 1728659) (lf 1728659)) (node (lf 141303956299961) (lf 5682272791614206427148) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 30238650343447) (lf 112157702848523) (lf 30238650343447) (lf 30238650343447)) (node (lf 12886466718) (lf 136354475212896) (lf 12886466718) (lf 12886466718)) (node (lf 6241820749) (lf 1130493676355878932) (lf 6241820749) (lf 6241820749)) (node (lf 3162391) (lf 693635711173345300) (lf 3162391) (lf 3162391))) (node (node (lf 4362313753) (lf 16643981336) (lf 4362313753) (lf 4362313753)) (node (lf 1468229558448218178) (lf 954863184077553718) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 130307497435301) (lf 1130511270421233712) (lf 130307497435301) (lf 130307497435301)) (node (lf 3342667) (lf 855785094336987158) (lf 3342667) (lf 3342667)))) (node (node (node (lf 40133852209157) (lf 126452897726488) (lf 936839987327451174) (lf 40133852209157)) (node (lf 130303739125925) (lf 8412580074508629049372) (lf 130303739125925) (lf 130303739125925)) (node (lf 5302214727) (lf 9150566955237920948296) (lf 5302214727) (lf 5302214727)) (node (lf 876591) (lf 7010528434717234380808) (lf 876591) (lf 876591))) (node (node (lf 139277) (lf 1116987274916986924) (lf 8560226109981379395658) (lf 139277)) (node (lf 105015642841255) (lf 14630469690) (lf 105015642841255) (lf 105015642841255)) (node (lf 121510330671253) (lf 1117019159479009382) (lf 121510330671253) (lf 121510330671253)) (node (lf 1941725) (lf 7674539165976971395084) (lf 1941725) (lf 1941725))) (node (node (lf 50031738724379) (lf 119856096477274) (lf 50031738724379) (lf 50031738724379)) (node (lf 1597507) (lf 954857684640153644) (lf 1597507) (lf 1597507)) (node (lf 6510338139) (lf 138001058545686) (lf 6510338139) (lf 6510338139)) (node (lf 3178789) (lf 7231916391796985692180) (lf 3178789) (lf 3178789))) (node (node (lf 3422871587) (lf 7516667928) (lf 3422871587) (lf 3422871587)) (node (lf 128107132035269) (lf 954873077803057210) (lf 128107132035269) (lf 128107132035269)) (node (lf 135255501365474) (lf 1130525565012131902) (lf 135255501365474) (lf 135255501365474)) (node (lf 3162463) (lf 999881586957139990) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 548883) (lf 3457393) (lf 8191210137324945391642) (lf 548883)) (node (lf 15369281699) (lf 125351439925272) (lf 15369281699) (lf 15369281699)) (node (lf 120410416455883) (lf 125351439925306) (lf 120410416455883) (lf 120410416455883)) (node (lf 136904835916005) (lf 7231754255613330292744) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1663115) (lf 1105978) (lf 7453340386469849055280) (lf 1663115)) (node (lf 1450033) (lf 8412670146501176623132) (lf 1450033) (lf 1450033)) (node (lf 101553310987325458780586000) (lf 9150539935839179931724) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023651) (lf 7453367386077380771848) (lf 2023651) (lf 2023651))) (node (node (lf 3422740499) (lf 7516667915) (lf 3422740499) (lf 3422740499)) (node (lf 34638576115755) (lf 125357748158536) (lf 34638576115755) (lf 34638576115755)) (node (lf 51133398278171) (lf 1130496974085505032) (lf 51133398278171) (lf 51133398278171)) (node (lf 3416479) (lf 909828289194442764) (lf 3416479) (lf 3416479))) (node (node (lf 85837127663780156267462668) (lf 136348502524010) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 55531042086981) (lf 1008900882047959084) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101305041) (lf 1130496975964553252) (lf 15101305041) (lf 15101305041)) (node (lf 3522871) (lf 8191264177221939052564) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597587) (lf 3416479) (lf 7231979450987862016036) (lf 1597587)) (node (lf 126455045701766) (lf 10469900316) (lf 126455045701766) (lf 126455045701766)) (node (lf 100344827939109294114947084) (lf 8265123235300205346880) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 58830516477995) (lf 8191020976244990836744) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 112711552966797) (lf 15436177510) (lf 1044942878038360132) (lf 112711552966797)) (node (lf 3959840787) (lf 85769424027676) (lf 3959840787) (lf 3959840787)) (node (lf 1008921229187940496) (lf 9150566961834990714964) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 974903) (lf 6051198665889813790732) (lf 974903) (lf 974903))) (node (node (lf 83418980732527781374738436) (lf 109958276907019) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35738356244535) (lf 14227947604) (lf 35738356244535) (lf 35738356244535)) (node (lf 9224371956933029675210) (lf 1130494775330652172) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293453) (lf 6493929535256949604372) (lf 3293453) (lf 3293453))) (node (node (lf 4228112407) (lf 1116978477548142616) (lf 4228112407) (lf 4228112407)) (node (lf 117111747289221) (lf 8043645207327418089526) (lf 117111747289221) (lf 117111747289221)) (node (lf 107598678076773038304280612) (lf 1130531060959739942) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227973) (lf 7674584207470803320854) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221568645) (lf 9060614155) (lf 101166210400294) (lf 13221568645)) (node (lf 26941055131685) (lf 918820090991296540) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886822541) (lf 8412634141893413404744) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307430383788) (lf 6493992579054663139336) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1187979) (lf 954857688331354156) (lf 999906875724578884) (lf 1187979)) (node (lf 30239992635415) (lf 105565330604086) (lf 30239992635415) (lf 30239992635415)) (node (lf 51132995625029) (lf 1026943867457142880) (lf 51132995625029) (lf 51132995625029)) (node (lf 1153058410315186360) (lf 7010438364923710062604) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1252030385236402194) (lf 1008922874092453972) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 4362592305) (lf 136354743648356) (lf 4362592305) (lf 4362592305)) (node (lf 14832853205) (lf 138001058529300) (lf 14832853205) (lf 14832853205)) (node (lf 3326231) (lf 6493992585651732906004) (lf 3326231) (lf 3326231))) (node (node (lf 6509764625) (lf 1026915279751708696) (lf 6509764625) (lf 6509764625)) (node (lf 44535120453701) (lf 1035927976967716918) (lf 44535120453701) (lf 44535120453701)) (node (lf 1062975421309026468) (lf 1130525564072607792) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3178833) (lf 1044936278686892054) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1188989885655097348) (lf 10470088732) (lf 7010555475006696325162) (lf 1188989885655097348)) (node (lf 130303739076749) (lf 7822320292945868685340) (lf 130303739076749) (lf 130303739076749)) (node (lf 647239) (lf 9150593976835685220424) (lf 647239) (lf 647239)) (node (lf 7584194609) (lf 8560054936911655288840) (lf 7584194609) (lf 7584194609))) (node (node (lf 3288473609) (lf 918834388870463542) (lf 3288473609) (lf 3288473609)) (node (lf 135802505322647) (lf 868410) (lf 135802505322647) (lf 135802505322647)) (node (lf 2023647) (lf 137998105485324) (lf 2023647) (lf 2023647)) (node (lf 7986733119) (lf 828753600296828940) (lf 7986733119) (lf 7986733119))) (node (node (lf 85232590831888008332066826) (lf 1035951068658057312) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5033746499) (lf 1116987273641410604) (lf 5033746499) (lf 5033746499)) (node (lf 12913153249393756454942) (lf 1130514567211335702) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3211559) (lf 855785094202769428) (lf 3211559) (lf 3211559))) (node (node (lf 11476967587) (lf 1116998268757737496) (lf 11476967587) (lf 11476967587)) (node (lf 128106595131529) (lf 109958679560250) (lf 128106595131529) (lf 128106595131529)) (node (lf 135255501365414) (lf 1130517868833275972) (lf 135255501365414) (lf 135255501365414)) (node (lf 3408225) (lf 8191291199919214952470) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 936833390257684506) (lf 1138821)) (node (lf 15369281669) (lf 94568469331996) (lf 15369281669) (lf 15369281669)) (node (lf 8043708269824413548682) (lf 126451354222650) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136355080093924) (lf 8559919828922833928200) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 42334217805837) (lf 12885426187) (lf 7674728336952530599984) (lf 42334217805837)) (node (lf 11216124826914795126800) (lf 9150539909450900865052) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 114912858317001) (lf 8412724216084984234060) (lf 114912858317001) (lf 114912858317001)) (node (lf 2056403) (lf 909801896486158344) (lf 2056403) (lf 2056403))) (node (node (lf 10403094675) (lf 1035933476472012864) (lf 10403094675) (lf 10403094675)) (node (lf 11584834534455804051498) (lf 136352864600136) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 52232909840411) (lf 1130511267736879112) (lf 52232909840411) (lf 52232909840411)) (node (lf 3547567) (lf 855760899712466956) (lf 3547567) (lf 3547567))) (node (node (lf 120956816408724) (lf 10469212184) (lf 120956816408724) (lf 120956816408724)) (node (lf 112713432342723) (lf 1035922479409578028) (lf 112713432342723) (lf 112713432342723)) (node (lf 6913040483) (lf 137999715713060) (lf 6913040483) (lf 6913040483)) (node (lf 3473723) (lf 6272586621870053474326) (lf 3473723) (lf 3473723)))) (node (node (node (lf 872488965) (lf 3539325) (lf 882795691616272420) (lf 872488965)) (node (lf 58827831877675) (lf 8043555121041219354652) (lf 58827831877675) (lf 58827831877675)) (node (lf 130306155323595) (lf 1008911876761583680) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315742821) (lf 828744803935240200) (lf 7315742821) (lf 7315742821))) (node (node (lf 7527046286980976582794) (lf 1106032) (lf 127555697705030) (lf 7527046286980976582794)) (node (lf 12282388643) (lf 105564659515436) (lf 12282388643) (lf 12282388643)) (node (lf 5704933395) (lf 1026937270790029396) (lf 5704933395) (lf 5704933395)) (node (lf 2023655) (lf 828743704692031500) (lf 2023655) (lf 2023655))) (node (node (lf 14295408787) (lf 954875280517398604) (lf 14295408787) (lf 14295408787)) (node (lf 4362592287) (lf 126458467762266) (lf 4362592287) (lf 4362592287)) (node (lf 1810525) (lf 1130507969470382092) (lf 1810525) (lf 1810525)) (node (lf 3244303) (lf 675621312663830548) (lf 3244303) (lf 3244303))) (node (node (lf 12819095707) (lf 13422362648) (lf 12819095707) (lf 12819095707)) (node (lf 7822338331541218279556) (lf 8043681236124437119030) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 130307766132963) (lf 1130511270018580522) (lf 130307766132963) (lf 130307766132963)) (node (lf 3227975) (lf 747680006213517334) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074183301) (lf 196619) (lf 1044936279760633894) (lf 11074183301)) (node (lf 59926403964941) (lf 85769020981276) (lf 59926403964941) (lf 59926403964941)) (node (lf 8707854109071898132620) (lf 8043735289215570313288) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584178223) (lf 8560027915313891016712) (lf 7584178223) (lf 7584178223))) (node (node (lf 1302667) (lf 1008900883859898412) (lf 8560226106682844512324) (lf 1302667)) (node (lf 11437512784544503578646) (lf 125356540198966) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 102762974726246480931749908) (lf 1117015860944175200) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 892989) (lf 8559964867118130970636) (lf 892989) (lf 892989))) (node (node (lf 1677910037) (lf 116557293158484) (lf 1677910037) (lf 1677910037)) (node (lf 141300197744825) (lf 917610) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101305037) (lf 1130514567077117972) (lf 15101305037) (lf 15101305037)) (node (lf 3277083) (lf 828753600833699860) (lf 3277083) (lf 3277083))) (node (node (lf 10625756967207314882576) (lf 100059450884120) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 44535120453641) (lf 918839882200645690) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047274535) (lf 114361558278224) (lf 7047274535) (lf 7047274535)) (node (lf 3342675) (lf 8191210135125922136086) (lf 3342675) (lf 3342675)))) (node (node (node (lf 900799099506311300) (lf 819740903416971292) (lf 936849888971980842) (lf 900799099506311300)) (node (lf 1062944631225090188) (lf 900805694897848348) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14966972619) (lf 9150611991234194735176) (lf 14966972619) (lf 14966972619)) (node (lf 62129454063665) (lf 7674638242969750470664) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5436219409) (lf 1008906378532012043) (lf 5436219409) (lf 5436219409)) (node (lf 9076653869361651925142) (lf 116561118134336) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843413) (lf 138000118751274) (lf 1843413) (lf 1843413)) (node (lf 17249018049) (lf 6494019602851450667020) (lf 17249018049) (lf 17249018049))) (node (node (lf 120407060603027) (lf 123152819290123) (lf 120407060603027) (lf 120407060603027)) (node (lf 6644392003) (lf 8265006130714777223212) (lf 6644392003) (lf 6644392003)) (node (lf 14967070927) (lf 1130494776270176282) (lf 14967070927) (lf 14967070927)) (node (lf 3195179) (lf 7231979442191768993812) (lf 3195179) (lf 3195179))) (node (node (lf 12013854883) (lf 109958679560216) (lf 12013854883) (lf 12013854883)) (node (lf 15638012041) (lf 112157702848570) (lf 15638012041) (lf 15638012041)) (node (lf 66527500755045) (lf 138003608223814) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391845) (lf 747682205236772890) (lf 3391845) (lf 3391845)))))) (node (node (node (node (node (lf 155653) (lf 3309929) (lf 8560054946807259938842) (lf 155653)) (node (lf 1351717) (lf 116555346771992) (lf 1351717) (lf 1351717)) (node (lf 58829979639883) (lf 1117009263874179130) (lf 58829979639883) (lf 58829979639883)) (node (lf 66528037642341) (lf 1044949470611832912) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 106507) (lf 85771236016156) (lf 8560226092389193351210) (lf 106507)) (node (lf 401455) (lf 8412634117704157593628) (lf 401455) (lf 401455)) (node (lf 62128917192783) (lf 1117002666804641864) (lf 62128917192783) (lf 62128917192783)) (node (lf 974931) (lf 101164197134344) (lf 974931) (lf 974931))) (node (node (lf 14026940553) (lf 100063074762763) (lf 14026940553) (lf 14026940553)) (node (lf 16711622839) (lf 12885770304) (lf 16711622839) (lf 16711622839)) (node (lf 2040009) (lf 1130480481410842632) (lf 2040009) (lf 2040009)) (node (lf 3195139) (lf 8560054939110678544396) (lf 3195139) (lf 3195139))) (node (node (lf 981871590588432522) (lf 125351842578443) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 15235375299) (lf 8412616112101741101100) (lf 15235375299) (lf 15235375299)) (node (lf 6510338129) (lf 1130507970409906202) (lf 6510338129) (lf 6510338129)) (node (lf 3178801) (lf 882786895523250196) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1204359) (lf 3473785) (lf 7010528450110397169700) (lf 1204359)) (node (lf 56628540203047) (lf 112160655638556) (lf 56628540203047) (lf 56628540203047)) (node (lf 1679437) (lf 8265060184905422045248) (lf 1679437) (lf 1679437)) (node (lf 7315742795) (lf 6493920521460625080328) (lf 7315742795) (lf 7315742795))) (node (node (lf 81000834017453136196747268) (lf 14630838362) (lf 104465953243198) (lf 81000834017453136196747268)) (node (lf 12886352044) (lf 1008892085552283676) (lf 12886352044) (lf 12886352044)) (node (lf 123709085556881) (lf 9150611993433217990732) (lf 123709085556881) (lf 123709085556881)) (node (lf 1126035161941164210) (lf 8191264170624869285896) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 12013756563) (lf 105560632983563) (lf 12013756563) (lf 12013756563)) (node (lf 4362575931) (lf 13691076684) (lf 4362575931) (lf 4362575931)) (node (lf 12765561280206010400794) (lf 1130525561388253192) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3260681) (lf 882782497476739084) (lf 3260681) (lf 3260681))) (node (node (lf 253979) (lf 918820090991050776) (lf 253979) (lf 253979)) (node (lf 125908377182403) (lf 918834384642457654) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007363) (lf 138001058676774) (lf 15504007363) (lf 15504007363)) (node (lf 3350935) (lf 7674539171474529533974) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 3539327) (lf 8191291207615796346916) (lf 2483134469)) (node (lf 90068884532267569981440010) (lf 819740897981153308) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121509793849485) (lf 9150611986836148224064) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584194605) (lf 8191029983444245594120) (lf 7584194605) (lf 7584194605))) (node (node (lf 647185) (lf 16644137080) (lf 7674728344649111994430) (lf 647185)) (node (lf 12416491669) (lf 123156845821996) (lf 12416491669) (lf 12416491669)) (node (lf 14295916691) (lf 1117009263874408532) (lf 14295916691) (lf 14295916691)) (node (lf 1693419988264583272) (lf 7674512144379207122956) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 954848892909928580) (lf 112157300195339) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115691372703) (lf 126458870415456) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510321749) (lf 1130525561656688652) (lf 6510321749) (lf 6510321749)) (node (lf 3195157) (lf 6272586620770541846548) (lf 3195157) (lf 3195157))) (node (node (lf 999903581552459926) (lf 15435874328) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 56630151028807) (lf 8486421108292781178934) (lf 56630151028807) (lf 56630151028807)) (node (lf 130307766132933) (lf 138001058758704) (lf 130307766132933) (lf 130307766132933)) (node (lf 3162443) (lf 792716002487304214) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1237127) (lf 119855827861528) (lf 7674728331454972461094) (lf 1237127)) (node (lf 97318390292621) (lf 7822284264148849655836) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465223) (lf 8412697192288196706376) (lf 5436465223) (lf 5436465223)) (node (lf 876647) (lf 8191102041038283653128) (lf 876647) (lf 876647))) (node (node (lf 927828394321723526) (lf 94567060602924) (lf 1044949469739221062) (lf 927828394321723526)) (node (lf 101717107859607) (lf 13422362682) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832804037) (lf 1117018059967381604) (lf 14832804037) (lf 14832804037)) (node (lf 2056413) (lf 7231817308207136849932) (lf 2056413) (lf 2056413))) (node (node (lf 1269787) (lf 1035947770123173978) (lf 1269787) (lf 1269787)) (node (lf 140750441922744) (lf 7379517379178834346028) (lf 140750441922744) (lf 140750441922744)) (node (lf 8265136760400524181660) (lf 1130494776001740822) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3211553) (lf 6494019607249497178132) (lf 3211553) (lf 3211553))) (node (node (lf 2885984291) (lf 109955995090968) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874249) (lf 105560230330426) (lf 57729796874249) (lf 57729796874249)) (node (lf 65427854647335) (lf 909831586185822270) (lf 65427854647335) (lf 65427854647335)) (node (lf 3391835) (lf 8191237156723686408214) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 286731) (lf 3457387) (lf 909828290133966874) (lf 286731)) (node (lf 1315106069726666756) (lf 123152416636952) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 99740291233317385855918090) (lf 119854284357690) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13282160193960349040712) (lf 6272523563778688778248) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1155211) (lf 12214919222) (lf 1044936280431722544) (lf 1155211)) (node (lf 4228243495) (lf 9150503880653881835548) (lf 4228243495) (lf 4228243495)) (node (lf 62128917192777) (lf 8486457149184428113996) (lf 62128917192777) (lf 62128917192777)) (node (lf 679987) (lf 8191210127429340741640) (lf 679987) (lf 679987))) (node (node (lf 1812111379) (lf 7114014731) (lf 1812111379) (lf 1812111379)) (node (lf 34638710399019) (lf 116561655005256) (lf 34638710399019) (lf 34638710399019)) (node (lf 1794139) (lf 1130488177992351752) (lf 1794139) (lf 1794139)) (node (lf 3318163) (lf 855785093665898508) (lf 3318163) (lf 3318163))) (node (node (lf 6241361947) (lf 9060614250) (lf 6241361947) (lf 6241361947)) (node (lf 46734412161093) (lf 918828889500385324) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101321425) (lf 1130517866014703642) (lf 15101321425) (lf 15101321425)) (node (lf 3359031) (lf 936830091722801172) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335435) (lf 3219847) (lf 855785095276511268) (lf 1335435)) (node (lf 10847144912193109418018) (lf 125354795368476) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 51132458688581) (lf 954868681233039424) (lf 51132458688581) (lf 51132458688581)) (node (lf 59930564976683) (lf 666607516339306504) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 95118293049477) (lf 15301959780) (lf 909834889216999492) (lf 95118293049477)) (node (lf 1466419) (lf 1026906484464451612) (lf 1466419) (lf 1466419)) (node (lf 941365585509941392) (lf 1117004865827897420) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 991351) (lf 8560289124092278980616) (lf 991351) (lf 991351))) (node (node (lf 46730922074131) (lf 954873081494143048) (lf 46730922074131) (lf 46730922074131)) (node (lf 4362575901) (lf 123159530176596) (lf 4362575901) (lf 4362575901)) (node (lf 122610245066907) (lf 1130485979237498892) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195149) (lf 8191264172823892541452) (lf 3195149) (lf 3195149))) (node (node (lf 2080595991) (lf 1026906483658555416) (lf 2080595991) (lf 2080595991)) (node (lf 117111478853765) (lf 100062672142390) (lf 117111478853765) (lf 117111478853765)) (node (lf 59930162520133) (lf 1130514568285077542) (lf 59930162520133) (lf 59930162520133)) (node (lf 3547567) (lf 6493992586751244533782) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9463472261) (lf 123154362793995) (lf 7010555472807673069606) (lf 9463472261)) (node (lf 94569476931722) (lf 8486322014807327686684) (lf 94569476931722) (lf 94569476931722)) (node (lf 121510062301325) (lf 1116998268758081600) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906676941) (lf 7674539163777948139528) (lf 15906676941) (lf 15906676941))) (node (node (lf 647199) (lf 864785690750451723) (lf 8560226103384309628990) (lf 647199)) (node (lf 11946721428) (lf 11543642156) (lf 11946721428) (lf 11946721428)) (node (lf 14698569923) (lf 1035947768177016922) (lf 14698569923) (lf 14698569923)) (node (lf 17249018089) (lf 6051207673089068548108) (lf 17249018089) (lf 17249018089))) (node (node (lf 10256632915856673923090) (lf 1117004867103031372) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 105565935550622) (lf 126459138850916) (lf 105565935550622) (lf 105565935550622)) (node (lf 6241820701) (lf 1130494775867523092) (lf 6241820701) (lf 6241820701)) (node (lf 3227927) (lf 7674539170375017906196) (lf 3227927) (lf 3227927))) (node (node (lf 6509797401) (lf 864785690750451736) (lf 6509797401) (lf 6509797401)) (node (lf 1468229558850879559) (lf 8486484158687564480566) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 1062977070778040516) (lf 138000521019440) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3375437) (lf 882806692101259286) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1188963496839159812) (lf 9329000472) (lf 1044926379994955814) (lf 1188963496839159812)) (node (lf 97318390243469) (lf 864776897476165660) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989323) (lf 8412724213885960978504) (lf 6375989323) (lf 6375989323)) (node (lf 843855) (lf 7231889363602151653384) (lf 843855) (lf 843855))) (node (node (lf 3288473613) (lf 100059450884107) (lf 8560289163674697580624) (lf 3288473613)) (node (lf 105015642841239) (lf 15033172026) (lf 105015642841239) (lf 105015642841239)) (node (lf 990909030104334484) (lf 1117019159479058534) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140754267504860) (lf 8191048000041778364428) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 50031738740763) (lf 1117012563415990362) (lf 50031738740763) (lf 50031738740763)) (node (lf 4765294659) (lf 1035922479140782124) (lf 4765294659) (lf 4765294659)) (node (lf 6510338127) (lf 1130507970141470742) (lf 6510338127) (lf 6510338127)) (node (lf 3195173) (lf 792714902975676436) (lf 3195173) (lf 3195173))) (node (node (lf 3422904355) (lf 900825483422728216) (lf 3422904355) (lf 3422904355)) (node (lf 114912455598217) (lf 981894675969933370) (lf 114912455598217) (lf 114912455598217)) (node (lf 1108013067185963174) (lf 1130531062570352702) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3277151) (lf 1044917583901933590) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 548899) (lf 3482023) (lf 882790194058133530) (lf 548899)) (node (lf 11611185285) (lf 125351842578456) (lf 11611185285) (lf 11611185285)) (node (lf 120410282221763) (lf 125351842578490) (lf 120410282221763) (lf 120410282221763)) (node (lf 128108608659657) (lf 630578719320277000) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1155085) (lf 475147) (lf 7674701315354766327856) (lf 1155085)) (node (lf 62126769446959) (lf 8486457122796149047324) (lf 62126769446959) (lf 62126769446959)) (node (lf 101553901283135817486237712) (lf 981896876067078220) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023635) (lf 7674728314962298044424) (lf 2023635) (lf 2023635))) (node (node (lf 5570224147) (lf 918839886160166976) (lf 5570224147) (lf 5570224147)) (node (lf 34638576115739) (lf 126457259802696) (lf 34638576115739) (lf 34638576115739)) (node (lf 51133398212635) (lf 1130500272620437512) (lf 51133398212635) (lf 51133398212635)) (node (lf 3449251) (lf 936849886958714892) (lf 3449251) (lf 3449251))) (node (node (lf 86322065875085) (lf 136348770959466) (lf 86322065875085) (lf 86322065875085)) (node (lf 55531042021381) (lf 9150593961442522431532) (lf 55531042021381) (lf 55531042021381)) (node (lf 17248821457) (lf 1130500274499485732) (lf 17248821457) (lf 17248821457)) (node (lf 3359035) (lf 8191291198819703324692) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597603) (lf 3441021) (lf 855774093852000292) (lf 1597603)) (node (lf 1035927981061849222) (lf 136349911810076) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100344827939109294114897932) (lf 981890278997311552) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13355929156955920744490) (lf 8559955857719852957704) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 6346382602072256233604) (lf 1106026) (lf 111063023042630) (lf 6346382602072256233604)) (node (lf 1499315) (lf 1116978477548830748) (lf 1499315) (lf 1499315)) (node (lf 1728595) (lf 1008922871877861460) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 6124985642184786214924) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182981044251920580612) (lf 109960491778120) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 35738356244527) (lf 14227996756) (lf 35738356244527) (lf 35738356244527)) (node (lf 9224371956933029675162) (lf 1130496974353940492) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326221) (lf 828744804740546580) (lf 3326221) (lf 3326221))) (node (node (lf 6375596055) (lf 11543085080) (lf 6375596055) (lf 6375596055)) (node (lf 125907840311429) (lf 864791191127326774) (lf 125907840311429) (lf 125907840311429)) (node (lf 107598678058756990325784612) (lf 1130500274902138922) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3342661) (lf 8560027923010472411158) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10000375941) (lf 85770966892568) (lf 909828290939273254) (lf 10000375941)) (node (lf 33538393350187) (lf 954848888547131420) (lf 33538393350187) (lf 33538393350187)) (node (lf 8707854109071898132676) (lf 918844282260521032) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584178279) (lf 7231862342004387381256) (lf 7584178279) (lf 7584178279))) (node (node (lf 1187975) (lf 981879282806915083) (lf 1044942872669372484) (lf 1187975)) (node (lf 34638307581975) (lf 109963377180726) (lf 34638307581975) (lf 34638307581975)) (node (lf 12544308438262509879364) (lf 1026943867859796064) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2056411) (lf 7231799293808627335180) (lf 2056411) (lf 2056411))) (node (node (lf 12282159251) (lf 1026937272333533268) (lf 12282159251) (lf 12282159251)) (node (lf 4362575921) (lf 15435907174) (lf 4362575921) (lf 4362575921)) (node (lf 14832853197) (lf 1130507970007253012) (lf 14832853197) (lf 14832853197)) (node (lf 3490073) (lf 7010501419716539875348) (lf 3490073) (lf 3490073))) (node (node (lf 6510092313) (lf 94565113888792) (lf 6510092313) (lf 6510092313)) (node (lf 57729259987013) (lf 1035927977370370102) (lf 57729259987013) (lf 57729259987013)) (node (lf 1062977070777794724) (lf 138001461477438) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3211601) (lf 7231979443291280621590) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1188989885655154697) (lf 10469212171) (lf 8560081977201117233194) (lf 1188989885655154697)) (node (lf 792728653582860428) (lf 8043681221830785957916) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 778319) (lf 8486529204579442917448) (lf 778319) (lf 778319)) (node (lf 7584161873) (lf 7010555456314998652936) (lf 7584161873) (lf 7584161873))) (node (node (lf 5435957257) (lf 954863185889493046) (lf 5435957257) (lf 5435957257)) (node (lf 135801968320663) (lf 917562) (lf 135801968320663) (lf 135801968320663)) (node (lf 1826967) (lf 137998776573974) (lf 1826967) (lf 1826967)) (node (lf 778303) (lf 7010510422517748121612) (lf 778303) (lf 778303))) (node (node (lf 85232590957989897477251082) (lf 123152416636939) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 5570617411) (lf 7527136367765052981292) (lf 5570617411) (lf 5570617411)) (node (lf 15101321435) (lf 1130517865746268182) (lf 15101321435) (lf 15101321435)) (node (lf 3227943) (lf 101165002440724) (lf 3227943) (lf 3227943))) (node (node (lf 12013838499) (lf 918844280247222296) (lf 12013838499) (lf 12013838499)) (node (lf 15638077641) (lf 1117002666804314170) (lf 15638077641) (lf 15638077641)) (node (lf 135255434215590) (lf 1130525565414785092) (lf 135255434215590) (lf 135255434215590)) (node (lf 3440993) (lf 8560226081394077073430) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1204357) (lf 3375481) (lf 1044919782925189146) (lf 1204357)) (node (lf 1026915284114751620) (lf 100066027552796) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 927853687049044106) (lf 7517061178) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 128108541542600) (lf 5534689829625983565832) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 80999653353768227677749252) (lf 13422878792) (lf 8560172052492199690288) (lf 80999653353768227677749252)) (node (lf 91882494649641645491191824) (lf 8486484144393913319452) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 123709085573325) (lf 1008918473831350348) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056371) (lf 936823494653034504) (lf 2056371) (lf 2056371))) (node (node (lf 12013707411) (lf 105562176831552) (lf 12013707411) (lf 12013707411)) (node (lf 11584834534455804051482) (lf 116561923440716) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 50033349713947) (lf 137997836664840) (lf 50033349713947) (lf 50033349713947)) (node (lf 3383707) (lf 7453340366678639755276) (lf 3383707) (lf 3383707))) (node (node (lf 120956816408716) (lf 774704900767711256) (lf 120956816408716) (lf 120956816408716)) (node (lf 117111478853827) (lf 1035922479812231212) (lf 117111478853827) (lf 117111478853827)) (node (lf 7181475939) (lf 1130514568150859812) (lf 7181475939) (lf 7181475939)) (node (lf 3506491) (lf 828747003898052630) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1409359877) (lf 3359103) (lf 7674728330355460833316) (lf 1409359877)) (node (lf 58827831861283) (lf 8264916049926136627228) (lf 58827831861283) (lf 58827831861283)) (node (lf 114912724082829) (lf 1008911877164236864) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315742797) (lf 7010438362724686807048) (lf 7315742797) (lf 7315742797))) (node (node (lf 7527046286980775231620) (lf 917515) (lf 936859785516154954) (lf 7527046286980775231620)) (node (lf 12282388627) (lf 109962706092076) (lf 12282388627) (lf 12282388627)) (node (lf 12470404363979179180050) (lf 9150611997831264501844) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 16577781943) (lf 7010429357724455305228) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537312389) (lf 981896878281670732) (lf 10537312389) (lf 10537312389)) (node (lf 34638576148527) (lf 14630600794) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510321755) (lf 1130511268005314572) (lf 6510321755) (lf 6510321755)) (node (lf 3260687) (lf 7674521155976508391444) (lf 3260687) (lf 3260687))) (node (node (lf 14966579355) (lf 13690830872) (lf 14966579355) (lf 14966579355)) (node (lf 8412634141899923931268) (lf 8412616117599299239990) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108474425541) (lf 138000118366250) (lf 128108474425541) (lf 128108474425541)) (node (lf 3260743) (lf 7674593214670058078230) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221666949) (lf 94560952975371) (lf 7231979452087373643814) (lf 13221666949)) (node (lf 26941055082509) (lf 85769423634460) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854107422429315212) (lf 8412670170690432434248) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 925799) (lf 828753600028393480) (lf 925799) (lf 925799))) (node (node (lf 1695883) (lf 1035922481355735084) (lf 8560289157077627813956) (lf 1695883)) (node (lf 101717107957927) (lf 126456051843126) (lf 101717107957927) (lf 101717107957927)) (node (lf 12544308438262509764628) (lf 1035953265735155812) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 761917) (lf 6125012663782550487052) (lf 761917) (lf 761917))) (node (node (lf 13745439023113) (lf 116557561593940) (lf 13745439023113) (lf 13745439023113)) (node (lf 141300197744817) (lf 16643981418) (lf 141300197744817) (lf 141300197744817)) (node (lf 15101304989) (lf 936830094205911060) (lf 15101304989) (lf 15101304989)) (node (lf 3293467) (lf 7010510426915794632724) (lf 3293467) (lf 3293467))) (node (node (lf 10625756967207314849808) (lf 864791188308672536) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 57729259986953) (lf 954868679756480570) (lf 57729259986953) (lf 57729259986953)) (node (lf 57731273252903) (lf 138002669437008) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391829) (lf 8560145016600784257046) (lf 3391829) (lf 3391829)))) (node (node (node (lf 109960357789828) (lf 981870490002604060) (lf 1044936280029069354) (lf 109960357789828)) (node (lf 1062946280693858444) (lf 9150485866255372320796) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 122059751022794) (lf 1035937872975020104) (lf 122059751022794) (lf 122059751022794)) (node (lf 13577312604388730732592) (lf 8191147077034557440008) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 9731940489) (lf 1008906381418037302) (lf 9731940489) (lf 9731940489)) (node (lf 9076626847213796245654) (lf 119859653066816) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1745097) (lf 138000521404464) (lf 1745097) (lf 1745097)) (node (lf 17248821441) (lf 828755799320117260) (lf 17248821441) (lf 17248821441))) (node (node (lf 711654513434574986) (lf 1117015861950873696) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 13624713411) (lf 8486367059599694495788) (lf 13624713411) (lf 13624713411)) (node (lf 14967070879) (lf 765696606900404250) (lf 14967070879) (lf 14967070879)) (node (lf 3244331) (lf 855765297758978068) (lf 3244331) (lf 3244331))) (node (node (lf 15235080355) (lf 1008918473160097816) (lf 15235080355) (lf 15235080355)) (node (lf 1044949476249731208) (lf 1117004865827602490) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 57731273498697) (lf 138004279394374) (lf 57731273498697) (lf 57731273498697)) (node (lf 3424613) (lf 8560036932408750424090) (lf 3424613) (lf 3424613)))))) (node (node (node (node (node (lf 286725) (lf 3359083) (lf 792718201510559770) (lf 286725)) (node (lf 1315075282931302404) (lf 116555749425176) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 58829979607107) (lf 1008926169741606970) (lf 58829979607107) (lf 58829979607107)) (node (lf 62129454227529) (lf 5460866824533992112136) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 221195) (lf 1116978478823964700) (lf 855785096081817648) (lf 221195)) (node (lf 3154468903) (lf 8486421093999130017820) (lf 3154468903) (lf 3154468903)) (node (lf 53331750395977) (lf 8043735291414593568844) (lf 53331750395977) (lf 53331750395977)) (node (lf 974899) (lf 936849886690279432) (lf 974899) (lf 974899))) (node (node (lf 14027202705) (lf 100064887177270) (lf 14027202705) (lf 14027202705)) (node (lf 136902151184567) (lf 12885819456) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101239497) (lf 666607519493423112) (lf 15101239497) (lf 15101239497)) (node (lf 3219847) (lf 7010555458514021908492) (lf 3219847) (lf 3219847))) (node (node (lf 1286173) (lf 125353654616164) (lf 1286173) (lf 1286173)) (node (lf 1017928978064244931) (lf 900814490588217388) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1585320401457348688) (lf 1130511268944838682) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3244337) (lf 7674728321559367811092) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335431) (lf 3506553) (lf 8560054952304818077732) (lf 1335431)) (node (lf 1324087980348203042) (lf 116558702215196) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 44535388921925) (lf 918839884616663104) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315742763) (lf 828743704423596040) (lf 7315742763) (lf 7315742763))) (node (node (lf 95118293082253) (lf 14630871130) (lf 936853188446388286) (lf 95118293082253)) (node (lf 11879678096) (lf 1008892085954936860) (lf 11879678096) (lf 11879678096)) (node (lf 123709085524113) (lf 1035940071595622476) (lf 123709085524113) (lf 123709085524113)) (node (lf 991349) (lf 8560199052099731406856) (lf 991349) (lf 991349))) (node (node (lf 14161240211) (lf 105562445316160) (lf 14161240211) (lf 14161240211)) (node (lf 4094124077) (lf 13691125836) (lf 4094124077) (lf 4094124077)) (node (lf 12765570287405265141786) (lf 1130531058946473992) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3293449) (lf 909804095509413900) (lf 3293449) (lf 3293449))) (node (node (lf 253975) (lf 954848888546885656) (lf 253975) (lf 253975)) (node (lf 125907840344261) (lf 954863182198292534) (lf 125907840344261) (lf 125907840344261)) (node (lf 15504007331) (lf 1130507971215212582) (lf 15504007331) (lf 15504007331)) (node (lf 3408193) (lf 8191048005539336503318) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630618117) (lf 9059893259) (lf 8560226089090658467876) (lf 4630618117)) (node (lf 94569476931722) (lf 7084369465202851627036) (lf 94569476931722) (lf 94569476931722)) (node (lf 121510062301381) (lf 1035933474525855808) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315693645) (lf 8559964864919107715080) (lf 7315693645) (lf 7315693645))) (node (node (lf 253963) (lf 819749693805658123) (lf 8560172060188781084734) (lf 253963)) (node (lf 12349489316) (lf 125355869110316) (lf 12349489316) (lf 12349489316)) (node (lf 1794259) (lf 1008926170412744794) (lf 1794259) (lf 1794259)) (node (lf 206716307161204) (lf 8191020978444014092300) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1237015) (lf 112159515033676) (lf 1237015) (lf 1237015)) (node (lf 105565935550622) (lf 15033253984) (lf 105565935550622) (lf 105565935550622)) (node (lf 6510321741) (lf 1130485979774369812) (lf 6510321741) (lf 6510321741)) (node (lf 3227925) (lf 7010456383720266088468) (lf 3227925) (lf 3227925))) (node (node (lf 4362330137) (lf 868376) (lf 4362330137) (lf 4362330137)) (node (lf 1468216364308684866) (lf 918834386655871030) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 130307766132901) (lf 855780694075883568) (lf 130307766132901) (lf 130307766132901)) (node (lf 3195211) (lf 7674638250666331865110) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1368199) (lf 123154362794008) (lf 8560172046994641551398) (lf 1368199)) (node (lf 130304007577771) (lf 8043645193033766928412) (lf 130304007577771) (lf 130304007577771)) (node (lf 6376005711) (lf 981894677043822664) (lf 6376005711) (lf 6376005711)) (node (lf 7181492271) (lf 8560036922513145774088) (lf 7181492271) (lf 7181492271))) (node (node (lf 1187857) (lf 94565516541963) (lf 1044957166320730182) (lf 1187857)) (node (lf 135802102669479) (lf 13690830906) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832803989) (lf 1117018059967430756) (lf 14832803989) (lf 14832803989)) (node (lf 2105581) (lf 693631313126834188) (lf 2105581) (lf 2105581))) (node (node (lf 32437539397651) (lf 119856096428122) (lf 32437539397651) (lf 32437539397651)) (node (lf 140750441922736) (lf 864785690750566444) (lf 140750441922736) (lf 140750441922736)) (node (lf 1826911) (lf 1130496975025029142) (lf 1826911) (lf 1826911)) (node (lf 3244321) (lf 828755799856988180) (lf 3244321) (lf 3244321))) (node (node (lf 3422855203) (lf 125351036928024) (lf 3422855203) (lf 3422855203)) (node (lf 12101532530700077006856) (lf 105560632983610) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 128108608643239) (lf 1130514569895690302) (lf 128108608643239) (lf 128108608643239)) (node (lf 3490139) (lf 8560172038198548529174) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 548875) (lf 3285391) (lf 936849887898239002) (lf 548875)) (node (lf 11611185315) (lf 123152819290136) (lf 11611185315) (lf 11611185315)) (node (lf 99740291233317385788735498) (lf 123152416636986) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13282196222757368004680) (lf 6493884492663606050824) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1269899) (lf 12214255627) (lf 7231979457584931782704) (lf 1269899)) (node (lf 385063) (lf 8043735265026314502172) (lf 385063) (lf 385063)) (node (lf 53331750363153) (lf 954875278302806092) (lf 53331750363153) (lf 53331750363153)) (node (lf 13651122103079349665842) (lf 8560145008904202862600) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 3422724115) (lf 9329000506) (lf 3422724115) (lf 3422724115)) (node (lf 34638710399003) (lf 119860189937736) (lf 34638710399003) (lf 34638710399003)) (node (lf 52233044189259) (lf 1130493675550572552) (lf 52233044189259) (lf 52233044189259)) (node (lf 3326211) (lf 882806691430170636) (lf 3326211) (lf 3326211))) (node (node (lf 15944730714125) (lf 7517061131) (lf 15944730714125) (lf 15944730714125)) (node (lf 55530505183301) (lf 954857686519414828) (lf 55530505183301) (lf 55530505183301)) (node (lf 17248821471) (lf 1130525562596212762) (lf 17248821471) (lf 17248821471)) (node (lf 3408183) (lf 1044916484390305812) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597579) (lf 3375485) (lf 101166076182564) (lf 1597579)) (node (lf 127005875298467) (lf 126454307012636) (lf 127005875298467) (lf 127005875298467)) (node (lf 42336231399437) (lf 954868681635692608) (lf 42336231399437) (lf 42336231399437)) (node (lf 7181459531) (lf 7453151213295266594824) (lf 7181459531) (lf 7181459531))) (node (node (lf 112710479093893) (lf 15436144742) (lf 936856486981271620) (lf 112710479093893)) (node (lf 3959873587) (lf 1035913683316555804) (lf 3959873587) (lf 3959873587)) (node (lf 1008921229322190992) (lf 981901274113589332) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8121147495) (lf 5534689831825006821388) (lf 8121147495) (lf 8121147495))) (node (node (lf 46731190542357) (lf 1026930675263766600) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094009373) (lf 125358553464916) (lf 4094009373) (lf 4094009373)) (node (lf 122610245001371) (lf 1130488178260787212) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244301) (lf 8560226075896518934540) (lf 3244301) (lf 3244301))) (node (node (lf 4228112411) (lf 85769020735512) (lf 4228112411) (lf 4228112411)) (node (lf 125907571875973) (lf 7379562420672666271798) (lf 125907571875973) (lf 125907571875973)) (node (lf 57731139018789) (lf 1130517866820010022) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178821) (lf 7010501420816051503126) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10000343173) (lf 126452897726475) (lf 855785095410728998) (lf 10000343173)) (node (lf 11476942986) (lf 864776894657544220) (lf 11476942986) (lf 11476942986)) (node (lf 130306155323533) (lf 7822338331533634011208) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906676909) (lf 8559982879317617229832) (lf 15906676909) (lf 15906676909))) (node (node (lf 647215) (lf 918828891043889196) (lf 8560289153779092930622) (lf 647215)) (node (lf 12349374612) (lf 136350985551916) (lf 12349374612) (lf 12349374612)) (node (lf 14698569875) (lf 1035947768579670106) (lf 14698569875) (lf 14698569875)) (node (lf 17249018041) (lf 6272568601973985820684) (lf 17249018041) (lf 17249018041))) (node (node (lf 1252017190694215698) (lf 981901276059746388) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 12819284126) (lf 15301689444) (lf 12819284126) (lf 12819284126)) (node (lf 6241755165) (lf 1130496974890811412) (lf 6241755165) (lf 6241755165)) (node (lf 3277079) (lf 8191048004439824875540) (lf 3277079) (lf 3277079))) (node (node (lf 6510092317) (lf 918828887084204056) (lf 6510092317) (lf 6510092317)) (node (lf 1468229558850871362) (lf 1008906379606097974) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 1062977070778040484) (lf 1130514568956166192) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3457357) (lf 101165136658454) (lf 3457357) (lf 3457357)))) (node (node (node (lf 9740205143287027277828) (lf 9060614168) (lf 8560199068592405823526) (lf 9740205143287027277828)) (node (lf 130304007577765) (lf 864776897878818844) (lf 130304007577765) (lf 130304007577765)) (node (lf 647243) (lf 1008916274808094792) (lf 647243) (lf 647243)) (node (lf 843823) (lf 765686708141637640) (lf 843823) (lf 843823))) (node (node (lf 5435957261) (lf 864791188308672523) (lf 5435957261) (lf 5435957261)) (node (lf 100617327796375) (lf 15301640250) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827027) (lf 136347495825514) (lf 1827027) (lf 1827027)) (node (lf 974943) (lf 7010501415318493364236) (lf 974943) (lf 974943))) (node (node (lf 50031738707987) (lf 1117012563684425818) (lf 50031738707987) (lf 50031738707987)) (node (lf 5033730115) (lf 94565114003500) (lf 5033730115) (lf 5033730115)) (node (lf 6510338079) (lf 1130511268676403222) (lf 6510338079) (lf 6510338079)) (node (lf 3227941) (lf 7674638249566820237332) (lf 3227941) (lf 3227941))) (node (node (lf 6644129827) (lf 1026926274868150296) (lf 6644129827) (lf 6644129827)) (node (lf 15638012101) (lf 1026930672914726970) (lf 15638012101) (lf 15638012101)) (node (lf 127558852821158) (lf 138001863196740) (lf 127558852821158) (lf 127558852821158)) (node (lf 3318163) (lf 7674755344256643710998) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 9518817198302440800260) (lf 3359091) (lf 8560172040397571784730) (lf 9518817198302440800260)) (node (lf 15369347237) (lf 126450951569432) (lf 15369347237) (lf 15369347237)) (node (lf 120410416439491) (lf 1117018059967332410) (lf 120410416439491) (lf 120410416439491)) (node (lf 136904835899593) (lf 7674476113383164837896) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 24740957921293) (lf 1138746) (lf 8560145030894435418160) (lf 24740957921293)) (node (lf 62126769446957) (lf 954848890023739420) (lf 62126769446957) (lf 62126769446957)) (node (lf 101553901350691461298487312) (lf 981896876469731404) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2023603) (lf 8191237149027105013768) (lf 2023603) (lf 2023603))) (node (node (lf 5570256915) (lf 981890277923356683) (lf 5570256915) (lf 5570256915)) (node (lf 34638576050203) (lf 13422641224) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909905995) (lf 138001058430984) (lf 52232909905995) (lf 52232909905995)) (node (lf 3482023) (lf 1044936278015803404) (lf 3482023) (lf 3482023))) (node (node (lf 121506572181645) (lf 136348502524016) (lf 121506572181645) (lf 121506572181645)) (node (lf 97926090784102505085681668) (lf 1026915280154820652) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1153045214564942032) (lf 138001058660388) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3391803) (lf 8560226080294565445652) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7158066364012550996100) (lf 3473789) (lf 7674701308757696561188) (lf 7158066364012550996100)) (node (lf 126456052375686) (lf 774704901707366428) (lf 126456052375686) (lf 126456052375686)) (node (lf 114912724082885) (lf 981890279399964736) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941613) (lf 6124994647185017716744) (lf 1941613) (lf 1941613))) (node (node (lf 7526974222789667537028) (lf 868363) (lf 114361557975110) (lf 7526974222789667537028)) (node (lf 1466531) (lf 100067101294636) (lf 1466531) (lf 1466531)) (node (lf 6107603027) (lf 1008922872280514644) (lf 6107603027) (lf 6107603027)) (node (lf 2040055) (lf 6272559594774731063308) (lf 2040055) (lf 2040055))) (node (node (lf 10182981046451145187332) (lf 109960491827272) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 4362592315) (lf 136353669906516) (lf 4362592315) (lf 4362592315)) (node (lf 9224371956933029609626) (lf 1130500272888872972) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162383) (lf 7010438369321756573716) (lf 3162383) (lf 3162383))) (node (node (lf 6375858207) (lf 475160) (lf 6375858207) (lf 6375858207)) (node (lf 125908377182341) (lf 7527172402059630149686) (lf 125908377182341) (lf 125908377182341)) (node (lf 107598678076771388835266596) (lf 138001058709546) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162439) (lf 828753600967917590) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074117765) (lf 85771235328024) (lf 936849888703545382) (lf 11074117765)) (node (lf 26941055131661) (lf 981870486714007580) (lf 26941055131661) (lf 26941055131661)) (node (lf 8117504253868195217548) (lf 918844282663174216) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 925803) (lf 7674584199774221926408) (lf 925803) (lf 925803))) (node (node (lf 1302673) (lf 981879286095626284) (lf 8560199085085080240196) (lf 1302673)) (node (lf 65424633159703) (lf 116560447045686) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544308438262509879316) (lf 1035951066711900256) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 958525) (lf 7453160222693544607756) (lf 958525) (lf 958525))) (node (node (lf 12282224791) (lf 1035944471588290644) (lf 12282224791) (lf 12282224791)) (node (lf 1441187619047702576) (lf 15435956326) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 14832853149) (lf 1130511268542185492) (lf 14832853149) (lf 14832853149)) (node (lf 3195163) (lf 7674584206371291693076) (lf 3195163) (lf 3195163))) (node (node (lf 10625612833327407104016) (lf 94565516541976) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 40136939708425) (lf 100063075188790) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892455) (lf 16845832262) (lf 1892455) (lf 1892455)) (node (lf 3244369) (lf 855766397270605846) (lf 3244369) (lf 3244369)))) (node (node (node (lf 79174032212100) (lf 10470121500) (lf 101166478835754) (lf 79174032212100)) (node (lf 1062946280693907620) (lf 8412616103305648078876) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14027448523) (lf 1026930673317609544) (lf 14027448523) (lf 14027448523)) (node (lf 7584161841) (lf 7231916385199915925512) (lf 7584161841) (lf 7584161841))) (node (node (lf 401425) (lf 981884780365135883) (lf 401425) (lf 401425)) (node (lf 7010591510958326464662) (lf 16643981370) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2023575) (lf 137999716098084) (lf 2023575) (lf 2023575)) (node (lf 210014640521278) (lf 7453232280287582666764) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 85232590957989897410068490) (lf 123154631311456) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 6644359235) (lf 7822284272944942678060) (lf 6644359235) (lf 6644359235)) (node (lf 15101321423) (lf 1130525562327777302) (lf 15101321423) (lf 15101321423)) (node (lf 3260711) (lf 936849887495585812) (lf 3260711) (lf 3260711))) (node (node (lf 15235063971) (lf 981894675969933336) (lf 15235063971) (lf 15235063971)) (node (lf 14027399305) (lf 1035940071326974010) (lf 14027399305) (lf 14027399305)) (node (lf 1908841) (lf 138002265882694) (lf 1908841) (lf 1908841)) (node (lf 3490145) (lf 6272631660065350516762) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1335429) (lf 3408249) (lf 8560226083593100328986) (lf 1335429)) (node (lf 1368103) (lf 10469457948) (lf 1368103) (lf 1368103)) (node (lf 981897982156300426) (lf 136347495776314) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1117020816129425608) (lf 5682263782215928414216) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 81000833945388945089052676) (lf 13422362635) (lf 936845484885590064) (lf 81000833945388945089052676)) (node (lf 11216124835161333678096) (lf 981870487788011548) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 123709085573321) (lf 9150593979034708475980) (lf 123709085573321) (lf 123709085573321)) (node (lf 1859795) (lf 999873890375745544) (lf 1859795) (lf 1859795))) (node (node (lf 14161191059) (lf 105560230330379) (lf 14161191059) (lf 14161191059)) (node (lf 11584834534455803985946) (lf 123158993305676) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 12765570287955625001034) (lf 1130514566271811592) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3178761) (lf 7674701295563557027852) (lf 3178761) (lf 3178761))) (node (node (lf 990878240020267148) (lf 85765799510040) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125907571876035) (lf 94565517049900) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504023779) (lf 1130525563267301412) (lf 15504023779) (lf 15504023779)) (node (lf 3522875) (lf 7010456384819777716246) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483101701) (lf 3383707) (lf 8560172045895129923620) (lf 2483101701)) (node (lf 90067113590792198824411146) (lf 774704904928591900) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121509793849541) (lf 9150593972437638709312) (lf 121509793849541) (lf 121509793849541)) (node (lf 7315742765) (lf 7231799291609604079624) (lf 7315742765) (lf 7315742765))) (node (node (lf 139275) (lf 1138800) (lf 1044946176573243466) (lf 139275)) (node (lf 12416606373) (lf 112161729380396) (lf 12416606373) (lf 12416606373)) (node (lf 1745107) (lf 1035944469642133588) (lf 1745107) (lf 1745107)) (node (lf 2023607) (lf 7231790286609372577804) (lf 2023607) (lf 2023607))) (node (node (lf 117108525670533) (lf 1008918475777507404) (lf 117108525670533) (lf 117108525670533)) (node (lf 4228341815) (lf 14630649946) (lf 4228341815) (lf 4228341815)) (node (lf 6241869909) (lf 137998105100300) (lf 6241869909) (lf 6241869909)) (node (lf 3293455) (lf 8191029990041315360788) (lf 3293455) (lf 3293455))) (node (node (lf 12819095703) (lf 14227767320) (lf 12819095703) (lf 12819095703)) (node (lf 8412670170696942895236) (lf 900819988146356278) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108474425509) (lf 1130514568553513002) (lf 128108474425509) (lf 128108474425509)) (node (lf 3293511) (lf 6494019608349008805910) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221798021) (lf 94567328481304) (lf 855775193363628070) (lf 13221798021)) (node (lf 90673421238059478307651596) (lf 1116978477548388380) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854109071898083468) (lf 954873079279550536) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584145487) (lf 7231871349203642138632) (lf 7584145487) (lf 7584145487))) (node (node (lf 1302663) (lf 94567060553772) (lf 936859778536783942) (lf 1302663)) (node (lf 101717107957911) (lf 12214681654) (lf 101717107957911) (lf 101717107957911)) (node (lf 14295916741) (lf 1035953266137808996) (lf 14295916741) (lf 14295916741)) (node (lf 1711431637323710524) (lf 6272586616372495335436) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1677910025) (lf 1117009265149542484) (lf 1677910025) (lf 1677910025)) (node (lf 141300197695665) (lf 16643981424) (lf 141300197695665) (lf 141300197695665)) (node (lf 14832804045) (lf 1130525562193559572) (lf 14832804045) (lf 14832804045)) (node (lf 3326235) (lf 747678906701889556) (lf 3326235) (lf 3326235))) (node (node (lf 10625756967207180632080) (lf 900819985864507416) (lf 10625756967207180632080) (lf 10625756967207180632080)) (node (lf 57729796874309) (lf 981890277923356730) (lf 57729796874309) (lf 57729796874309)) (node (lf 56631493189671) (lf 138003608961118) (lf 56631493189671) (lf 56631493189671)) (node (lf 3424597) (lf 882787995034877974) (lf 3424597) (lf 3424597)))) (node (node (node (lf 109960827576454) (lf 1026906486276390940) (lf 8191210146121038413866) (lf 109960827576454)) (node (lf 3288719403) (lf 7822338307344378200092) (lf 3288719403) (lf 3288719403)) (node (lf 1712209) (lf 9150620998433449492552) (lf 1712209) (lf 1712209)) (node (lf 974965) (lf 8560081958509419560968) (lf 974965) (lf 974965))) (node (node (lf 11879456909) (lf 1035927978913873974) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651826838) (lf 123158187999296) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2040021) (lf 138001460928574) (lf 2040021) (lf 2040021)) (node (lf 141303889002688) (lf 7010528436916257636364) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 8043492070650799079562) (lf 1117015862219309152) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 14161584323) (lf 864785693569187884) (lf 14161584323) (lf 14161584323)) (node (lf 1008928926708908190) (lf 1130496975293464602) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309867) (lf 7453340371076686266388) (lf 3309867) (lf 3309867))) (node (node (lf 12013887651) (lf 112157300195352) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 1035944469373550650) (lf 1663051) (lf 1663051)) (node (lf 66528037642343) (lf 1130517869235929162) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457381) (lf 6494019610548032061466) (lf 3457381) (lf 3457381)))))) (node (node (node (node (node (lf 548869) (lf 3391851) (lf 8560081968405024210970) (lf 548869)) (node (lf 10773348923200854310916) (lf 1117009263874179096) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99739700883462732043010058) (lf 1035947767908483130) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66527500738633) (lf 5682227753418909384712) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 352267) (lf 11543830572) (lf 101166881488944) (lf 352267)) (node (lf 4228243499) (lf 918820093004709916) (lf 4228243499) (lf 4228243499)) (node (lf 62127843418185) (lf 8265096220299510841420) (lf 62127843418185) (lf 62127843418185)) (node (lf 811091) (lf 999900281473581064) (lf 811091) (lf 811091))) (node (node (lf 1204243) (lf 105557411708939) (lf 1204243) (lf 1204243)) (node (lf 16711688377) (lf 136352327729216) (lf 16711688377) (lf 16711688377)) (node (lf 16711950549) (lf 1130484879457419272) (lf 16711950549) (lf 16711950549)) (node (lf 3227907) (lf 7674638245168773726220) (lf 3227907) (lf 3227907))) (node (node (lf 1946378261) (lf 126452897759334) (lf 1946378261) (lf 1946378261)) (node (lf 1613893) (lf 900814490990870572) (lf 1613893) (lf 1613893)) (node (lf 15101321437) (lf 137999044624410) (lf 15101321437) (lf 15101321437)) (node (lf 3260721) (lf 8191237155624174780436) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1597575) (lf 3539321) (lf 7010555471708161441828) (lf 1597575)) (node (lf 1324114368627269666) (lf 119857237147676) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 59928820162635) (lf 9150503900445091135552) (lf 59928820162635) (lf 59928820162635)) (node (lf 59930565173323) (lf 7010429355525432049672) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 112710479126669) (lf 15033491552) (lf 1044939579503476798) (lf 112710479126669)) (node (lf 105564995944592) (lf 9150593952646429409308) (lf 105564995944592) (lf 105564995944592)) (node (lf 1008921229322191048) (lf 1035940071998275660) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 958565) (lf 8191291192222633558024) (lf 958565) (lf 958565))) (node (node (lf 7748434236364146507923) (lf 918844284206678088) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094124061) (lf 136353133035596) (lf 4094124061) (lf 4094124061)) (node (lf 122610379350171) (lf 666609718516678668) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326217) (lf 1044912086343794700) (lf 3326217) (lf 3326217))) (node (node (lf 516127) (lf 981870486713761816) (lf 516127) (lf 516127)) (node (lf 112713432342661) (lf 981884780365168694) (lf 112713432342661) (lf 112713432342661)) (node (lf 1035953273856082082) (lf 1130511269750145062) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3440961) (lf 8559982887014198624278) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630683653) (lf 85770966892555) (lf 828755801064947750) (lf 4630683653)) (node (lf 94569476931722) (lf 7379517370382741323804) (lf 94569476931722) (lf 94569476931722)) (node (lf 130306155323589) (lf 1035933474928508992) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315693613) (lf 828747002958528520) (lf 7315693613) (lf 7315693613))) (node (node (lf 647179) (lf 819749699509993516) (lf 936853181466984510) (lf 647179)) (node (lf 12349489300) (lf 126455380754476) (lf 12349489300) (lf 12349489300)) (node (lf 1728707) (lf 1026940568922259546) (lf 1728707) (lf 1728707)) (node (lf 141303956300009) (lf 8559955859918876213260) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 30238247673875) (lf 112159246647372) (lf 30238247673875) (lf 30238247673875)) (node (lf 12886466742) (lf 15033303136) (lf 12886466742) (lf 12886466742)) (node (lf 6510321693) (lf 1130488178797658132) (lf 6510321693) (lf 6510321693)) (node (lf 3277077) (lf 7231817312605183361044) (lf 3277077) (lf 3277077))) (node (node (lf 6509813785) (lf 917528) (lf 6509813785) (lf 6509813785)) (node (lf 12027736546106405347394) (lf 954863183674900534) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 128108474179749) (lf 1130507971886301232) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244363) (lf 8560081966206000955414) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1122313) (lf 125353386082328) (lf 909818389160575014) (lf 1122313)) (node (lf 95119232770189) (lf 8265006121918684200988) (lf 95119232770189) (lf 95119232770189)) (node (lf 663631) (lf 981894677446475848) (lf 663631) (lf 663631)) (node (lf 876623) (lf 6494019600652427411464) (lf 876623) (lf 876623))) (node (node (lf 1140957193) (lf 94567329038380) (lf 8191291228506517274698) (lf 1140957193)) (node (lf 135802102669463) (lf 14227767354) (lf 135802102669463) (lf 135802102669463)) (node (lf 14295802005) (lf 126451354255462) (lf 14295802005) (lf 14295802005)) (node (lf 2105565) (lf 7453178237092054122508) (lf 2105565) (lf 2105565))) (node (node (lf 50029725442067) (lf 119855828041818) (lf 50029725442067) (lf 50029725442067)) (node (lf 140750441873584) (lf 918828887084318764) (lf 140750441873584) (lf 140750441873584)) (node (lf 53332690034767) (lf 1130500273559961622) (lf 53332690034767) (lf 53332690034767)) (node (lf 3277089) (lf 7010555462912068419604) (lf 3277089) (lf 3277089))) (node (node (lf 2886000675) (lf 7114014744) (lf 2886000675) (lf 2886000675)) (node (lf 14027399365) (lf 1116998268757737530) (lf 14027399365) (lf 14027399365)) (node (lf 135805324288167) (lf 1130517868430622782) (lf 135805324288167) (lf 135805324288167)) (node (lf 3539291) (lf 936831191234428950) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 286739) (lf 3309935) (lf 7453340374375221149722) (lf 286739)) (node (lf 125905692565667) (lf 1117015860944044056) (lf 125905692565667) (lf 125905692565667)) (node (lf 113813212455107) (lf 123152819290170) (lf 113813212455107) (lf 113813212455107)) (node (lf 13282196226605860044872) (lf 828739306377019400) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 1400971) (lf 12214951990) (lf 855780690921766960) (lf 1400971)) (node (lf 516143) (lf 8265096193911231774748) (lf 516143) (lf 516143)) (node (lf 62127843385361) (lf 954875278705459276) (lf 62127843385361) (lf 62127843385361)) (node (lf 2056439) (lf 882780298453483528) (lf 2056439) (lf 2056439))) (node (node (lf 1812127763) (lf 9060614202) (lf 1812127763) (lf 1812127763)) (node (lf 33539064422427) (lf 123158724870216) (lf 33539064422427) (lf 33539064422427)) (node (lf 52233044189211) (lf 1130494775062216712) (lf 52233044189211) (lf 52233044189211)) (node (lf 3350935) (lf 101164465569804) (lf 3350935) (lf 3350935))) (node (node (lf 1946329101) (lf 9329049706) (lf 1946329101) (lf 1946329101)) (node (lf 55531042054213) (lf 8412724198492798189612) (lf 55531042054213) (lf 55531042054213)) (node (lf 141302345490641) (lf 1130494776941264932) (lf 141302345490641) (lf 141302345490641)) (node (lf 3424567) (lf 7674755343157132083220) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335443) (lf 3391869) (lf 936849888569327652) (lf 1335443)) (node (lf 100066766635142) (lf 10469851164) (lf 100066766635142) (lf 100066766635142)) (node (lf 44535388872717) (lf 9150539929242110165056) (lf 44535388872717) (lf 44535388872717)) (node (lf 7181262891) (lf 7674512142180183867400) (lf 7181262891) (lf 7181262891))) (node (node (lf 112711552835717) (lf 15435874315) (lf 999906881764573252) (lf 112711552835717)) (node (lf 3959840803) (lf 1035913683719208988) (lf 3959840803) (lf 3959840803)) (node (lf 1008921229322158224) (lf 981901274516242516) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8121147447) (lf 5682263784414951669772) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182728842672787832836) (lf 1026930675532202056) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1564735) (lf 126458065109076) (lf 1564735) (lf 1564735)) (node (lf 120410684874907) (lf 1130493675819008012) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260685) (lf 5682272796012252938260) (lf 3260685) (lf 3260685))) (node (node (lf 6375596059) (lf 85769423388696) (lf 6375596059) (lf 6375596059)) (node (lf 125908377247941) (lf 7822284278442500816950) (lf 125908377247941) (lf 125908377247941)) (node (lf 107598678076773038304280644) (lf 1130525563401519142) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3195205) (lf 738672806958759958) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074084997) (lf 9060565003) (lf 882806693175001126) (lf 11074084997)) (node (lf 1417261) (lf 900805692213379100) (lf 1417261) (lf 1417261)) (node (lf 121509793800333) (lf 8043699260418551283784) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906480301) (lf 6272631650169745866760) (lf 15906480301) (lf 15906480301))) (node (node (lf 9961593105864873607178) (lf 918828891312324652) (lf 936856480001867844) (lf 9961593105864873607178)) (node (lf 1499191) (lf 12214288438) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 119854284488794) (lf 1744981) (lf 1744981)) (node (lf 16712016057) (lf 6493929530858903093260) (lf 16712016057) (lf 16712016057))) (node (node (lf 1252030385236410391) (lf 981901276328181844) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 1581121) (lf 15301738596) (lf 1581121) (lf 1581121)) (node (lf 15101305051) (lf 1130500273425743892) (lf 15101305051) (lf 15101305051)) (node (lf 3293463) (lf 6272631656766815633428) (lf 3293463) (lf 3293463))) (node (node (lf 4362280977) (lf 1008900880973791256) (lf 4362280977) (lf 4362280977)) (node (lf 1646665) (lf 1026920777712959542) (lf 1646665) (lf 1646665)) (node (lf 1044961022799544484) (lf 1130517867491098672) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3490125) (lf 936849887629803542) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1188989885118226436) (lf 136348502523928) (lf 8560226090190170095654) (lf 1188989885118226436)) (node (lf 130304007577741) (lf 9150449837458353291292) (lf 130304007577741) (lf 130304007577741)) (node (lf 6375989319) (lf 1008916275210747976) (lf 6375989319) (lf 6375989319)) (node (lf 13503521123394619293742) (lf 8191120055436793167880) (lf 13503521123394619293742) (lf 13503521123394619293742))) (node (node (lf 139273) (lf 900819990360948790) (lf 139273) (lf 139273)) (node (lf 105015642742935) (lf 15435874362) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728663) (lf 137997837049864) (lf 1728663) (lf 1728663)) (node (lf 974911) (lf 8560027917512914272268) (lf 974911) (lf 974911))) (node (node (lf 85231410240267290920763402) (lf 1026943869403299936) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5570601027) (lf 94565516656684) (lf 5570601027) (lf 5570601027)) (node (lf 6376087583) (lf 137998776188950) (lf 6376087583) (lf 6376087583)) (node (lf 3162407) (lf 8560081965106489327636) (lf 3162407) (lf 3162407))) (node (node (lf 11208532131) (lf 105560230330392) (lf 11208532131) (lf 11208532131)) (node (lf 13490495625) (lf 109958276907066) (lf 13490495625) (lf 13490495625)) (node (lf 1108013067185963174) (lf 936856482484977732) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3342687) (lf 8560199059796312801302) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 1106053) (lf 3391859) (lf 909811792090808346) (lf 1106053)) (node (lf 125905692565637) (lf 7517061144) (lf 125905692565637) (lf 125905692565637)) (node (lf 981897982156300482) (lf 126450951569466) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1117020816129425608) (lf 8190984947447971807240) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 24740957888517) (lf 12886007872) (lf 882802288686039088) (lf 24740957888517)) (node (lf 11215908654132681342992) (lf 954848890426392604) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 101553901350691461298454544) (lf 9150566957436944203852) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2056419) (lf 8560172030501967134728) (lf 2056419) (lf 2056419))) (node (node (lf 10134659219) (lf 1008911876090232843) (lf 10134659219) (lf 10134659219)) (node (lf 32439015923739) (lf 13422690376) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232909905947) (lf 1130507969201946632) (lf 52232909905947) (lf 52232909905947)) (node (lf 3514795) (lf 7231979437793722482700) (lf 3514795) (lf 3514795))) (node (node (lf 86321998758028) (lf 136348770959472) (lf 86321998758028) (lf 86321998758028)) (node (lf 97926681079912863791333380) (lf 1026915280557473836) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859683) (lf 1130507971080994852) (lf 1859683) (lf 1859683)) (node (lf 3440955) (lf 8560289130689348747284) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1089541) (lf 3506557) (lf 8560145024297365651492) (lf 1089541)) (node (lf 1400875) (lf 7084324429206577840156) (lf 1400875) (lf 1400875)) (node (lf 121510062301387) (lf 8412724209487914467392) (lf 121510062301387) (lf 121510062301387)) (node (lf 7584194667) (lf 6493929528659879837704) (lf 7584194667) (lf 7584194667))) (node (node (lf 7527046280383705464964) (lf 1138794) (lf 122058139484230) (lf 7527046280383705464964)) (node (lf 1466515) (lf 11543199788) (lf 1466515) (lf 1466515)) (node (lf 5704933443) (lf 9150593983432754987092) (lf 5704933443) (lf 5704933443)) (node (lf 16712130743) (lf 6493920523659648335884) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537312403) (lf 954875280248963148) (lf 10537312403) (lf 10537312403)) (node (lf 4362592311) (lf 125358956118106) (lf 4362592311) (lf 4362592311)) (node (lf 9224362949183415074970) (lf 138001058463756) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211535) (lf 7231799298206673846292) (lf 3211535) (lf 3211535))) (node (node (lf 10671579287) (lf 12885426200) (lf 10671579287) (lf 10671579287)) (node (lf 8412670172896167502018) (lf 7822320307239519846454) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 107598678076773038304034852) (lf 1130507971483648042) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3211591) (lf 7231871356900223533078) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221601413) (lf 1105944) (lf 999900283486847014) (lf 13221601413)) (node (lf 24741897609229) (lf 1026906483658801180) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707800064226900869260) (lf 9150503904843137646664) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584178255) (lf 8191093033839028895752) (lf 7584178255) (lf 7584178255))) (node (node (lf 1695889) (lf 1008900880973791243) (lf 8191291225207982391364) (lf 1695889)) (node (lf 11437512784544503578662) (lf 119858981978166) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12544308434414017740820) (lf 123152819372128) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 893021) (lf 7674521151578461880332) (lf 893021) (lf 893021))) (node (node (lf 819742003734659206) (lf 116557561544788) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115691389105) (lf 136354877866086) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101305045) (lf 137998641971220) (lf 15101305045) (lf 15101305045)) (node (lf 3244315) (lf 8191093040436098662420) (lf 3244315) (lf 3244315))) (node (node (lf 10625756948515482959888) (lf 1116987273641295896) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 57729796874311) (lf 900825483422728250) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274567) (lf 138002266783818) (lf 7047274567) (lf 7047274567)) (node (lf 3342673) (lf 7674701301061115166742) (lf 3342673) (lf 3342673)))) (node (node (node (lf 900799099506311300) (lf 774704907143184412) (lf 909828291207708714) (lf 900799099506311300)) (node (lf 1062946280693907596) (lf 900805694495195164) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14966989007) (lf 1026930673720262728) (lf 14966989007) (lf 14966989007)) (node (lf 7583965233) (lf 792708305905909768) (lf 7583965233) (lf 7583965233))) (node (node (lf 663569) (lf 981884783653765174) (lf 663569) (lf 663569)) (node (lf 9076653869361651925158) (lf 112163071557696) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135254830104726) (lf 137999850315814) (lf 135254830104726) (lf 135254830104726)) (node (lf 17249018081) (lf 8560036924712169029644) (lf 17249018081) (lf 17249018081))) (node (node (lf 120407194837147) (lf 123154362925152) (lf 120407194837147) (lf 120407194837147)) (node (lf 5570650179) (lf 8043645201829859950636) (lf 5570650179) (lf 5570650179)) (node (lf 15101321375) (lf 1130493676758532122) (lf 15101321375) (lf 15101321375)) (node (lf 3309863) (lf 1044936278552674324) (lf 3309863) (lf 3309863))) (node (node (lf 11476983971) (lf 1008916274136809496) (lf 11476983971) (lf 11476983971)) (node (lf 128107132035209) (lf 112157300195386) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129454243941) (lf 138002668585030) (lf 62129454243941) (lf 62129454243941)) (node (lf 3514795) (lf 828753601236353050) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597573) (lf 3424633) (lf 828753601907441700) (lf 1597573)) (node (lf 30239724199971) (lf 105563585773596) (lf 30239724199971) (lf 30239724199971)) (node (lf 981896882577490058) (lf 900825485704495168) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 136355080093896) (lf 6051198663690790535176) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 81000834017446539126980612) (lf 13691314252) (lf 8560226095687728234544) (lf 81000834017446539126980612)) (node (lf 106114751766673) (lf 981870488190664732) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085556937) (lf 1026932872340865100) (lf 123709085556937) (lf 123709085556937)) (node (lf 1859763) (lf 1044909887320539144) (lf 1859763) (lf 1859763))) (node (node (lf 10403111059) (lf 105562445267008) (lf 10403111059) (lf 10403111059)) (node (lf 11584825526706189451290) (lf 125358016593996) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 12765570287955625000986) (lf 936823497136144392) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3211529) (lf 8191210129628363997196) (lf 3211529) (lf 3211529))) (node (node (lf 120956816359564) (lf 864776894657298456) (lf 120956816359564) (lf 120956816359564)) (node (lf 117111747289283) (lf 864791188308705334) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369789635) (lf 1130496976098770982) (lf 15369789635) (lf 15369789635)) (node (lf 3244351) (lf 7231817313704694988822) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4630585349) (lf 3408255) (lf 936838887815823396) (lf 4630585349)) (node (lf 90068884478223274941366282) (lf 774704905331245084) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886871749) (lf 1026926275271098432) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584194661) (lf 675614715594063880) (lf 7584194661) (lf 7584194661))) (node (node (lf 253969) (lf 16644104312) (lf 999913478834339920) (lf 253969)) (node (lf 12416606357) (lf 116559775957036) (lf 12416606357) (lf 12416606357)) (node (lf 14698586323) (lf 1035944470044786772) (lf 14698586323) (lf 14698586323)) (node (lf 2039929) (lf 666609715362562060) (lf 2039929) (lf 2039929))) (node (node (lf 14295474325) (lf 1008918476045942860) (lf 14295474325) (lf 14295474325)) (node (lf 4228341791) (lf 136354072559706) (lf 4228341791) (lf 4228341791)) (node (lf 6241869901) (lf 1130514566540247052) (lf 6241869901) (lf 6241869901)) (node (lf 3326223) (lf 8559964871516177481748) (lf 3326223) (lf 3326223))) (node (node (lf 14966579351) (lf 15033171992) (lf 14966579351) (lf 14966579351)) (node (lf 8412670172895966150788) (lf 900819988549009462) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130307497681061) (lf 1130517867088445482) (lf 130307497681061) (lf 130307497681061)) (node (lf 3342663) (lf 7010555464011580047382) (lf 3342663) (lf 3342663)))) (node (node (node (lf 7231862348606289805445) (lf 3892510731) (lf 7674701309857208188966) (lf 7231862348606289805445)) (node (lf 90673421238057828838834188) (lf 7379562406379015110684) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1695823) (lf 954873079682203720) (lf 1695823) (lf 1695823)) (node (lf 925775) (lf 747672309632122888) (lf 925775) (lf 925775))) (node (node (lf 1695879) (lf 94565113888779) (lf 999910174259494982) (lf 1695879)) (node (lf 105015777091751) (lf 12214730806) (lf 105015777091751) (lf 105015777091751)) (node (lf 14295916693) (lf 9150621013826612281444) (lf 14295916693) (lf 14295916693)) (node (lf 2105595) (lf 828747003226963980) (lf 2105595) (lf 2105595))) (node (node (lf 1677893641) (lf 1008926169741606923) (lf 1677893641) (lf 1677893641)) (node (lf 106115624272048) (lf 819749694074175532) (lf 106115624272048) (lf 106115624272048)) (node (lf 14832803997) (lf 1130488178931875862) (lf 14832803997) (lf 14832803997)) (node (lf 3522845) (lf 7674593213570546450452) (lf 3522845) (lf 3522845))) (node (node (lf 1335331) (lf 100063074762776) (lf 1335331) (lf 1335331)) (node (lf 44535120437257) (lf 1026926274868150330) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986798663) (lf 1130511271360757822) (lf 7986798663) (lf 7986798663)) (node (lf 3490133) (lf 7453367393773962166294) (lf 3490133) (lf 3490133)))) (node (node (node (lf 109960827576452) (lf 85771235967004) (lf 8560172049193664806954) (lf 109960827576452)) (node (lf 3288719399) (lf 8043699236229295472668) (lf 3288719399) (lf 3288719399)) (node (lf 53331750412361) (lf 109958679838792) (lf 53331750412361) (lf 53331750412361)) (node (lf 958563) (lf 855785093397463048) (lf 958563) (lf 958563))) (node (node (lf 14026940557) (lf 100062672109579) (lf 14026940557) (lf 14026940557)) (node (lf 9076653868811560468630) (lf 125357211287616) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843401) (lf 138002266234954) (lf 1843401) (lf 1843401)) (node (lf 3162371) (lf 7453250294686092181516) (lf 3162371) (lf 3162371))) (node (node (lf 981871590655615114) (lf 125351439925259) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 15235326147) (lf 864785693971841068) (lf 15235326147) (lf 15235326147)) (node (lf 1843297) (lf 1130500273828397082) (lf 1843297) (lf 1843297)) (node (lf 3391789) (lf 7674701299961603538964) (lf 3391789) (lf 3391789))) (node (node (lf 15235113123) (lf 112157702848536) (lf 15235113123) (lf 15235113123)) (node (lf 50032947060803) (lf 116555346772026) (lf 50032947060803) (lf 50032947060803)) (node (lf 62129454243913) (lf 1130525565817438282) (lf 62129454243913) (lf 62129454243913)) (node (lf 3506533) (lf 828755800259641370) (lf 3506533) (lf 3506533)))))))
set_option maxRecDepth 524288 in
private def p37329 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cd439c87010e121c743dc9205a40a01ba917c8190f7148b63bb87ed0f7948ae04382830da648ac233867719ce333460c823905321e0c38087350ede033c913816b1af148ae6d68df7244e11c43bb870b0f7a0f2a914c1df0499489e0f38226a44b372c911c5e12441466e04586d3233548861b883cca43f45ac90ec02f0499483e112918903be09346d9520d88e2372a8c3c62f06e214642064d51811a461a382c08704aa03ac901421d843a476c8ce87051aa236d28fbc74b0295370e083810f236635f26a8c21d0e0a019436f80871b860d9c1a38349059e0bbc06a81a1038206e46b491f7241a056403a804d1aa147ce087920aa3df2d6411c8af2a3db01ac001814aa24f013c893429b8536033a6a4c075009a013c6a44dc3843a1c146e15171809a01d251cc09108ea038a382d1db233a019437186d305be0d1c1a6822f069e036407081a1038206e401981df03de066c21087051afe34d46c98db31ba237340c4851904ae28e2382d17123da1c1412882551a5d45c6371819b0da634cc6c88d7d1b7a370412d81890a3228e210ec065043a07bc8f9821d0dbe47bc8b881a1038206f40dc8367068e0b3c907521ba426033a905d20b019d485640c874a988f31243318c46a41f022c8f58dc3242a483a90ccb030caa2c1290bc655138d485602a806500e947de1418d691b02043c07a814b23ee484e3a5921190321ce2907d2011ad2483668a828301e236048fb815d021e482e39d9209a282052a8b8c6df22e10a6e39e829b0f131c2c3c452078c5e2d62902c007078d480e1419184a40302140438d7ca3ff03e40788d20a3e320a43a4421d843a019434d91f1045d47f601e80ef02ba47ee03591f9819e46068c0871ca3ef377423980cea3eb01948f9c2df045d1d6640687588e0b0a24043846d0c5e08fc3bc87050e6e03d4067421d8d3608748f8c2df058947be36f91cd81aa45c26cec2390cc62bba388cac90cc62b1a10ec02f236600cc00e86e1011647ac13a821d0da60cbc1a39179069a0d3c05980e1034207040de818508421c446b38d651aea358414180871b391c463708275239a47b4317871115b947b614480871b9a366c6ff8d9d84a203d423991848e231b4c3178ac915e22cec19282ad0d620b5c3c687110f2a0c6c28c8d9d04a237428e6cdb31afa37046de80f5050602140878473239947ae0fb824ca3d30d5c16f8346a3cf0b3c1a79144a3cb09fc06791850e720d3c38483470ee60b3c11251e3869e0b3c1a351a7a34e1dba8f0c1ab0295451614b91450449477e414876ea39b14648e651dd90561d528edc6e104ee09ec8ebc08f23ad476613d91d783e209328eac8290f69474e38487b9078947463aa91cf90561cda8e6c1710eaa472e38291c98e6e033a8e3c76103ad471608791b6a3870d24071834f08be47060ea80cf23021d828dfc6d3237b02340bf517d8d361a3c031806505f645f28ddc10f2373033c8dbc739236b1c243a5814ca36706e48b551b1822e055a8d7c00300d546b63a6880d0ee946ae0a5806b23531d248d3c8290e3946960ea91a3825e46863b1919f90561d0a8cec08f0491466e21d841ca26f024489b51998e161dda8cbc3230db946560258074900f20c4403519385c2055a8c8c0fd0549463e3bb80cf0e161cf28c3c6d3230d46361f79172a31702348c3518983ce08928c3c11f0305461614b9183819e1e0c8c0c8290e6945fe02980b2a2fb03741a6517b959617f4563517981aa0d328bbc06522eb07bc117517380c201ea408c06503de08c238ac715102145c61b38348a2df1b8434b804f00a217428b6c05107d545ae3699169811a060a3c8c0e106911c6638c879083f707e40fd86a28e2f1c5c41240a7814e117238dc81b0e3620ec8abc6ab0de91e9e8ab87928e27207c38987a706a9459e15982c6a2cb44ec01a516383e2015410d51618d621bd28afc83d0f15457635286c4a2b7154c37547dd90421f723a9c7170ea545663f287f70f351f8641e87e0a2af20f440d51558e261e3c16c5153805e00c42d351518ac2029c0cd514f8aba192c1d784528963161440f88210fe5129e25380d70961453600d80310771091e04781f1048d452e030810100e9452603083f900f5451e37b8620a28b1dbc4148782a2871eec8a0c80d0e9944fe06d80df006944f636e87fb104220ca89dc1f303ea1a8a89cc0911a4644de23c8420a26b1b3c284513387ea01da898c55908b144be2308494a25b018403a47e990521fa2895c117028544a62ac845ca24f01841fb8078a24b193c375512388ee12ba890c06107e201e288fc3c5223b124488dc7b50b1f20a43e845898b1e1624375511988ee12bc06a857ca22f347428c8d22a22b02441bd911487d7018408183eb00ed445621a84750831444e26384c90d42444416247a58dba0d5441788310f49444610c82110069443e3278699221b1584375510b8a7e100431d851d8a3a1b743f09109907a20b2122c1f70489441e35286c30b62441640e87f990621fe2881c64f2203156437544a58a76147a24ec49d094a038a87fc81b21fb20f441d50fb8d4a43e635786c494db29b4191832b14b529b6536832717c943de26084c3006943ce87990f58c7a2d62879c2151595195e32b8659019d43c632182950cf543be156833106460c62360c6a50d8143b6243848b1939) (ReplayFast.packedGroup 6 0x4ba979cdb3062a371a978c08f23d54bbe07e82a09a6f06140c4924f1a6d4bb6047826104954bae94081d4a3eb07bc8fa52e9862a05ba973d27f0e594b96087814aa5c70c5411e52e183720d2296fc08704794a0e94180ce903f1a9440f52dda2d604640cf52db86460cd41aa52d9907e1e564188794a5af03bc0d281d502964b5690a8764a5a745ac08c8d5102ba057c6a2467180c219c2968c7d70f461cca967c77d0fda1cc2927c08b01fa09ac927470f8e1e1f5a966c20305951b0e36192cb8dba2074418882ea303033c8c0806ca55b006c02592a7833e0602941c80d0e75480e06a80dd22e11f6e35287da8e2f1c5c3ef48b386ae0d1a40fc6ab0d851f8e34d92a68f1b09ac0cf478ba406368236ac8310fc51b16410881e8a4b1cf4067417f9b0635446b540a195e21b7c050832f066a0cf45818add06020d8a050c9c50a4a028445988b70dc61b4c96592cd0252057c36282e11abe34240dc91b302fe006c94146c5a5962bc456e8347055a1ac416c878b0f1a20f4418881b0f2a0c6c36a86c525594b3696681bd1aa20b840ab81171a8d4b366af929b1a894b2e6b491979aa23602292c6d3167614944e281d302b22d1428084f916b62cc43f3c6a50d561f6e36284b50a7a207426a879390621f6a292c0a11606149434d82c725363602292c3570fce14943c992ac8fcf2bc44598325064e2b2451791db014a02ac03a89c502ba0564685929b1a0d1e4e35586a50f2620f440d86c48143360c6a88d6b014222cc4e2815d02b2345c6a98671820245c2292caf1255e0c0456e40a19b0635446b586df06ca371c58180a1049e4ae46db82550a4a34e2050cdc706a603d46c18d511ad606943708ac9014209dc292d2b11aa605644e240a195e208dc18e879d0f56210c3f38793107a20b43698b3b014211cc23686f50d061492050c283159233f457886d3167622d406791830e6a19c441491970e52150429f8a2f164602840588d38a59310846f252bf849a36da5d9c34f17664afa963cb6d066a2df2962cbb317c54b0e3798d8ca5830d5c6c04bb3867a0cd45d952bf866e2eaa95ed2651bc94aee2368de4a573023412452b783720d3295ac5f9220d35460db8d50a563023436992b0a56702343698039007634e46a992b18232064c0c052af855a0cf418d52ad860e2d6a3a1c74310561c7a955cac92553195456552a7a5360b1a952cd7d0c5e362288bd1171a1515be0b5856f1b194a8e347869909ed4a86087926ea53f09f413f8d9e9b8737046e181b302a14a762378da8a48703ec921529b823246ca8bfc0d501b245fa94bd2971a52061c6965297831e06246a3519380c606f48c95283a4e6067a93ec1a51ae148260d281a31abd47960d081a3034a35f46a88d648cd7482439d8775019e19ac11547018522087434b868f0e0217cc8f2804b009e476c8ce871124bb4a0c92e8d32a3cb1c04030807501aa45e41808348a293013c8a447098b1615f2380d20324f61c0438484711a351c26901927b0e0203d43848d11010e4a4a384c08f04920934127802f03be46cc8f280851a151c0607a8701011e092412691db004a00bc01991b30e124a54042885902ba357a384c6d308be119c2368473084237f46ff80ff0382038a380c0f5252e1c2422f846708da11c46dd927d0e021c7494c8d7102ba199c4e25299a4ca35bc01c815d00d54a5e043885902ba3592384c0f50506033c39a87390e021c2438e8773252635940ae806b138a00143318226a5270a0c06787390e121dcc39a87010f064a4a94ac08f0492093412781df23c94a4e8c49227059e196c1a3834f05394a46369841d24ca108c947c03901394a360f385e104554a2e8c482290bc236ea944c8190ee54a1e6b28d4d1a224a160ad814aa507096c12a8d90a5031d9493fc8190e4149f614187350ede033c3359226a407480c93dc1bd24f30b841a6521f810202140438d791b3e06e490f52778c5e36aa939c0fb00e9480e10e87059ac649c414187051b3e023c124824d049e476c00e8025005e07c48d98d8f01ea06946bc808523fa460c68786770cea03ec03c8dad07ee36c2382c21d1ac649a49388283010e03d40d280cf0e6a1c043b0878324e60b3c1a39179069e1c14901829d1a62093c12886770cea022c6c78dad1b62015489380b31a1e061493ac15d03a949ce04381a524de49c62388da8a4df033c9098150a4d3041c0879268a4db03e4067526b907a1e4a6fdc5d90bc237ea8ffc0f101d647fc8cd8d02a4d346cc6bc526781c20d32932c6d30122107469e843b1bed498e2eb8ce6988b311432d8c46a4c3196c14c525f8cea1764673525d84a234ba92dc03b00d549666d585e11be91cae415872aa307460c14c5257859e462292acd7924a717846c351098d1a1b748848814907720ec37a52518d4a455c41dc6dd221220ea927c0550165493604381e7244e08fc925c771249320ac3bc5211a4221dca923c1a30312033c04e92458e6a20a439452438116012c05952418caa305a91fc6d3199a30640b48aaea47b1b8c025804d033948ee01c870b00de089c38e80130e021ed41e3519b88ea466a91cc46d08e237d2902c7bf0e1f033c387873e8e171dbc3bb87010e161c743de9204a46f1c2491ac739019d48ce8ff82830da648046be8dbb1b7e34442388677199a30640b59231819e)) (q (ReplayFast.packedGroup 6 0xf541e387b910321ce45d9c0ef019d1e7e34b868f0be6305a32bc333037e358c0e08d6b0d361a3c17f865717661c1439893211abe021414580ef034203843cf87770fda1cf439280cf0806119c23892991ae11e7e14583370449195e19981bf1ac61cc40e08d6b0516195c113876f8bc235ba398c0d903be079c1268d648caf0ccc0df81c11ad64c846af8d6301de1e7c042828b0d361a3c17f81a10dbe1ddc3b787ed10521cf43c1873126060d9414e865725891cc60df833301de4c846af80851ac607046b5828b03421ddc3f6873d019e1dcc40c877b0e6237246b281e7062a199c1214dc9a64206fc6af808501de036412492f5049e4c9c695479f810a0a2c0d080e101b21b4c8f687770ee61fb440c873d0f3e033c1a083151aca0934019842108da35c26cac24f0491351e3178db6988b0a3407880cf0e6a1ce441488190f061dcc14e82270ca617546224d37827e13aa40bc831102e1a325d8c335159d22ce0f383150e43093c11e4705866e4c4232ec6d317620cf45ee433b8de63692199c333067619743828721059e22cc6d147218e0a0ccc19d865d038236bc94e9269243e4c846bc815d01de068497292d70e9a06244068d310e764bd406782891b3d1c1619d83330cba05143828da08cbb0574077865d0eca2064390874b00d605740d080030299197669b81c102ba03bc0d081db03aa06146a387490e9a20a4406871d0f061cec3ba806b006e00040028039007e19746e885831b2919760d0827f053a033c32e82269b2b035406c8d351b924cd46e74d47834205748e286df264a0b3c1a38d3706ce4c846ca8d77029a04241618d46a38b34dc0ae80ef26420364996871d0e4220a440c87490f0a36546bf827f052e093c12882491af936560d0810f029934de99282cf038205740779321034222cc6c08ddd021e34dc6ca9339265934de9908d81010a057407781a101c2036497e8d371b6a07548e282850ece033c406846508d611bc39792911bad0cee199815d01de4c840d0833b24e24ca499b8d831b8e043c97292d70e9206140c48829251e34e438e806d249e00f46cb5337a4e206840ae833b01de0a2c8d5532b8caa2f4a938c33b26420ccc0ae80ef034235e46d2810f25ca4cdc96b874b1a6206140c388191a961e7c8bf933b1b3e0a1c18a834086774c84199815d01de4cac6bc8da5266e34c419d8185030e352c8bf933b24e2352c6d186e1058609d299dc24f25ea099c6d08d8f05021e1e01e829700d649fc3c2433ba66e34c49908d790666057407781a101b20754998876706760c544068d9f0f0e092497a824f052e368299bd3211af20214199815d01de068406c818903aa4cc43b38315101a367c3978249049e00e404d5271810a068497a924f1b3e363c143831503c64cc40c38d4b22fe093c11e8779105649c48e45331821e02143ab816ea6574c840ae80ef03420b4c6c1810f265646d60c291b503a94cae99082d31b06021407781450342035406c928f266e379c99d8037007200f401f8d391b2e377c05980b5249e093c22093031bca09fc23091848667057407781452642068406a80d9069e0ccc167834726560b4c6c1808526624a3c99b8de7267600dc01c803d007e34e46cb8ddf016a493c22093031bca09fc23091f900e54cee9908d83021e057407781a126754cde94793211b06043c0ae80ef03424cdc99dc06d26731c74414874902994cde06a80d9006e00e401f8d39266a377a95fc0d903be079c95f528f879e4cdc6f3928f1bbe0f546f0533787b23782947d3211b06043c042815d01de068407080d5029a1d2441487290ec24cdc0eb857f0952108c224928f1a714cde06a80d9030e06246a98d3900a64cd622480b4a6634c84167834705a6360c087815d01de06840c2933103ae46d68da8764a667162c6f353318dc64c840cd82cf068e0b4c6c1810f02ba068407080d50afe05343a488290e3a4cc41e78de107aa0f646ef8de7089212a2998c15d265f03bc0394757a36a1d5a995c34f06660b3c1a383371b490cce0ae80ef2642068419993251af2021497287490e9a20a4406871d0e7649c4067932b1b1e4cb601e806aa65703bc06a80d900d600dc01c8d31249e02cc6d08267253d4c9e01c9326a6530574077827f23554c9e0c4809a86670ccc992c15d01de068414691aa86671b8c990819b030a057407781450342038406c86d31af2021408792e50e921d343a58829101a206438e873b0eae05bc0b883331b5610748cd84411b5236b46d383d9264700fc0364333810a068434d868f0a3236bc0e082ff1b4a2ecc1998403019d4c860dd931f9aa24a8a98ec28704fa371a98dc039007634c49588d4aa6330d4414e517581ba45d298bc3d5078d4c562ea8230a627160c24b5229869e0aa28f6c0d9231208949148d64a35747b43f68777044a003c00291aaa3db1c943a791eca423484411453118da60cd45d3530f82ba053a986c0d505514c2e19e8906a6130d3c12782a0a60f4bd4695530588de35ba981cdc705a6359a980d2150ead4bfe5d98be2a39f005406791cf0e051df63f6877c9b27364c8eb8db2a5fb07c497647b190321ec297dc11723254be61f683b88f7f1e8c3df52f786ae0aa297ac08b04c60922922d245019d474618a80cf23a205ba2c7c0cf092e163c39a4743807603bc0c3806d0e86) (q (ReplayFast.packedGroup 6 0x12440e5806c8683062c978932124020a3c23881a1019e1cdc415877902d245d439c88190e7620343d083410312059c0c2874b1aba06fc9888d44a62f056c0a64d45830e4a446a25311a642062c978920103424a446b28d2b1ac245fc390c1e30e414a460ae814c9abb45d4238932103164bc490081a1051e033c39d880d0f4205a41a08185065e070c0c3818925221bcc6ae52919abe062c07080dd01b21b8c369869b0dc2045c69d8143058a139c98882e32522114a988c0e101aa0364369841d016a34fc28c8d429a77062c978828f08e245d499092010342035406e805b00a634cc9848d3a8683062c14781a101aa03740f783409abf4c840c592f1240211c40d0828f019e1ce440c874b0e6a20a43b08d5f264e4cec9889317260f4c1c90f53178e6a20a438e917503164bc40c28187249e35346c88053007a4c5c6dc83d500dd4cee6af93272642062c978920108e2068414780cf0e6e20ac3bc8315267a08f4127933aa67b357c99383152642062c978920108e2068414780cf0e7620343d0917501aa03740ef828f068308bc167922906814cee8ba933981aa0a9299bd32103164bc4900847103420a3c067873b101a1e8439c88190f7245d406a80dd078e175499ac23505420b3c1a78340a613033c39d880d0f421ce440c87b90e6e20ac3bc83d506d60f1c2ea8231046a077c167823d26120d02998c1ed03d61924884532783164bc49909325a54a0282206c62f08194c5e06a80d926694c1e990818b25e235f40d09306a623062c97893211afa068469981890de63704983c1bf1aca05749729331066207526afc4712642062c97892010342038406e80d90da6107421084352336108c6af8db9051e4c140674d5f80661bcc6af53058e7220643dc836900660f5498a83c69abf0a1c238932103164bc49008d5f037e36346f993071a85357e14384712642062c9789201260a35b46958d5f260f00fc9235305a642062c978920108e2068414380cf0e7220643a5873510521c7406e815d260a361401f83d500d94c1697282cf045d4b5e0ae93308b1f160c2c752c9a3d2377295ed1e91ad147be93f87d4a2eb062c8f79175043a371a8bad1ef241a45d294ec32d22114a6614383150022004c0ba8405048545d6990818b25e248048f78db3050e0684067873910321d2c99091ef1afe062c9788db3062a068437086f31ba206fc6b3815d021e052c99882cf030a061c0c48d4f1a6a45d413a917ea5231084019822ea51f1bcc6e85271a40a0f2a934c3a10ba1487e3798dc0a3e7062c9788db72642480407080d90da600f40f18015047e0da431792c8a3df062c97880e101b21b4c36f86e1043a0d943b791ef243e49a41a88db71ba647cc01981ef084209d46f2862f159147ce0c593211b064bc490081a101ba08bc16782e31bc235ac238815d23e549a60c5821d0dbe0d948f7921f25e21dbc93451f7903247da934d32103164bc490081a10cbe461290fc295243147be36f818b043a0d9497893210da6487c8f78c3517ca312411c8d7d1b6e1bcc0b68169067a37040df92619aca494e0ae92d6a3df4bc41a891ef1b6d487e0c592f1043a1dbc36f83652642068437186e124a60d4490f8d83012606240cd8277147d494e900829b0cce312290fc0e106a2487c233846d08e24af290fd32103164bc490081a1230547b60ae92e4a38b37a40df8d6a9b931cd40674cf3a3363792622c351062a2d923b7d31d050236da398d2011afa0cce0f3837883170ccc0de818b0ddb0a341478da48caf00f4102418b81de0ccc0de86572642062c6d78de91b1a1bb46e083150e6211c46fc47318dda37040f393211b1a02140d080e101b21b4c06787370e7220ac40c87790f72090c3178dff084237e41b4837b0bc24c5c6f946eda642363404281a101c20364369824d0066077c2108dff08da0de42f08df8831703bc19981bd0dda062c398833b0ede06f437992be8edf11cc0d08085019e1cd44148783037a0de437980d91b6e371c124824f24c11cc619981bd26421bcc6c1418b8dbe0ccc0de86ed06ca11cc99081a1010e062c6bc8d831afe079c1a88c448ddb11cc07793210342038406c86d30dda02846bc873124024a9406784210e7249546c3836906f620646c287b9262d1cc699081a101b2093497a81df1a5a020c92983788ddb11cc07781a1010a033c0c5873510521ca419981bd0de6021406c8db704924bd412793271a710c5e3798db6831711cc07781a1010a033c39c88190ee61cdc41587c50ef21d5439a88290e520ccc0de80e101b21b4c0c5841d0842108c18b837b08fa466c37683771a7a062494846ed810a369c698803f031202721bbc5e1244d0c5e19980d90da603840de847303420214067873710561d543bc87c503161074211873510521f443798de71bc2160c1ec84908317021423981a10da61bcc6d292bf19fa379428c862f181208fc205840d061e0c5c376818a8667195c19993210342357c6b18d75010a1cc498283771aca0a343b7837901e2039c9838d6686f3463c11343778666358c14286571aea4c1439893211abe021467981a10da637246b885190c5e3024376830f062e03bc067873710561d543bc87c5047e102c206818b8c9200441bb83792212062c0b84dc9a642357c04281a101c2036436984211ade0da41bd85e11ada) (ReplayFast.packedGroup 6 0x35048bf8da70de60a24067873910321ee439a88290fa203348ba933b1bce47a46ed533f84aa11d499ecd3b26294c9e06b82a8a4f70f541e24da781de3504379828922fe11cc0d78085019e1cd439c882910321f449938da726791e2e3c58da29b4f1dcc3dc82890122033436985691b8649ec88a8475083a1084013836901c6369c25186630cb6335a99ecde11b524a4c6e5532788e602140d78d410de60a24067873910321dcc3dc873510521f448bf80cd22ea4c9c99dc0cd1b864cde6f0933186920d5c6ea5327a4f637da990c0cd246f369491b8348a6230b3c1a6517581221b4c8ba527b851203346d68de703ce17841a682cf045548fe1bd80fd08b945d623a810522ea10826e1c3d901221b4c2b483c509220da4211841e9a83033434786990de635049788db7069a0bbc27b4d419a8245fc06681651b861bb4141828d0692368491bc3571b45370e3698091049a00cc20f8423084211d4124824f0d1e1a5c2f98473035e0214067873510521ca43e89315262202c42b48dc3247e12546d685e11bed370e32a865b248205a45564d418de645fc23981af010a367c6db828d02ca48dc3a580cd069a0b3c6e18d6524f636d20b2c091019a039407880e701e60594126802501c611d46e792f51a814c5601c809ea62335046988d3d07b24c262f09230a2ff14649848dbd051211cc0d78085176614649848dbd051206bc066873910321d2c3b986f31bca0d34167918922fe36aa984c51908e606bc042930901e2039c6e692f51a7d4c2604791eb049a36ac0ef828d24b20de2983c46106e24c161ec83c69bbb0d5c6ee517f85de47b48bf4da78f721dcc1e383d5244e369a6afcd5f019d35b6047824d004a35b2974c255188935b6370808f0492093407181f11ad94b9600883c4a5af077c00981e7078e4c546d551e3a48a026a8bac02701c536e612892aa9adb03fc13d4d5f8e7249fc0374cf39a86466c70047579bd2379c69c851919e505966e08d331b7e14648cd8dbc819b03bc9908165019a361a0c5c31502e90336066875702ca03846af923908ce062493240cd83164bc4066816523c60a248ba8173a3d236d2066c18b22ea05946b680cd26424bc490081a1019e36e40b94721a5e236d20b9c73710561de43aa920103421c840b9921f062a3782390d21f1bc20c54390521fa43e36da95ec73f019d47f63798dfea3e7150418a862f0a32146c94c82410486102468086ef065a4cc28bfcd750a3235c20e1c6f31bf103360e180cd0eaf06fc0e081652642062c9789201034235bc8bf810f02ba1d5a8f1d1e3050e37828f1d2f11b7545fe6b78dbb1bc2043c97440cd838606fc6af818b25e205946dd80cd02ce05a40c29175264248040d080e1030e0624233846d24ca35c46ac8d3f249e45fc6cd824f03c608f43bd88190e964a428c3c8190e0d377e14791e29abf070c0e081bf1abd1c860c281870312355c69e924f22fe1c846cc4d5f830a05948ba932103164bc490081a11ade36ec6f08189050e34f492791fd1b31070e6af917503164c840e18db9a3d205946ea4d6d88e637e26afc165037a35566fc83418de637820b2d32103164bc490081a108e205946be8d550512033a0b2c6d302ca0d046aecc090caa302a1a0c1651bbe0d040d08d5d1abe070496b8d6a9abf377c238932103164bc490081a11abe033c1448db9021e35926afcd6d1abb377c23881671aba07046dc8d5e82cb05946ef834108e24c840c592f1240206848c392bd019e47cc95152bd9bbe0d048ba932103164bc490081a10e6e20ac3aa8171021e4af46b5518782ca377c1a084712642062c9789201034205b48c380cf1b7247ce0e091e3851236da6dcc18b25e2068407080d90da60a246b28dc10a324a446de874d084220341b4837b0f760f141ea8db8a30f0d040d0873910321d2c6b6856503824a448e24d6d8e7220643a5873510521d846ef93210342070c6b6815d03aa478c9724d6d9bbe11c40c580e101ba03643698d750a3235c4210930506f635b26efc34108e24c840c592f1240206840a281bd238a36dc14480cf0e6e20ac3e28ddf230e37926efd32103164bc4900847103420d046db8289019e038406e80d90da63646210930506f6377a0b2c1651aba07046ae81bd2545357e6ae81bd22ea062c8f4847126424bc490081a1019e1ce440c874b252235a26aec185068211c48ba932103164bc490081a11b6e0a240c38189019e354c69c8737249e45fc4158d97049e1c0c3bc91f2868311c4990818b25e248040d0828f019e0d046aac47103164c8407080dd01b21b4c9938421260a0dec6c24341a642062c978920108e2068414780cf0e7220643a5873510521d841a0930706824c840c592f1240211c40d0828f019e1cdc41587790eaa45d406a831502de003c11e824f0549351627385089a77108c20e4341a642062c978920108e2068414780cf0e6e20ac3bc875522ea035406e80d9030a0d0469d92971a8a0c549848175001e042c11e8d55049e015c0594d45830e353269dc341030a357c990818b25e2480423881a1051e033c39b882b0ef21d5406a80d91a8a0c540ba81890022003c69d823d049e02cc99b83d91a8135160c28d5f2642062c978920108e2068414780cf0e6a20a43e8871d22ea035406c8dbf07b20624699924f00a602d46c88423007a)))) (q (q (ReplayFast.packedGroup 6 0x4b22915cdcd24b248aa6ebc25302ca11e491b934d1bca47a46eb534da69a059c14480d7010a18bc9a892c9a592305a9a8c5d5260e1edc152882b049e1de4120534da46e059423c8253019a05a40b6934d1bca0d341a482cf05de0d3c9a7d2531ae14d3622f808502ce0a240b580cf26971ce440c87b9268b0f64988c371078948de129816502ce11e40669311246e37941a483571bad48de34786970be6094c066862f182e178491b531184a605940b3828908f2117c04280cd02d6033c39c88190f721dcc99081e70bc24c1c11593111bc9059e1298167268a4bc410e8db6a68b059423b816707b211e422f80db02c61a5c34785f302e60924127922302d63064919c5e123d63682911c769010a4d146e6867723051da6141828d1b4105ce0338db31b3e1784919416784a6059c97881731b6d059e0b2847908ee117c04286970d1e17cc3b4929d2692059c97a8d9f051a488c8f2920482cf068c0b353498dc61b84049842908b22fd65fb866317e91da6129845f010a03340b5816926921da40b392f51b6e0d241ab8db482cf059423c845f1a66059c698534982ca11e422f8dbd1b56059e14681668ed300e41b88429013a1cb440c87b90ed1094e0778252a6830b4c96bc62f175547ce23b8df699ef019407146579bfa18bc32b4cf5862a18bc57841eb8eaa1de43e281ea8caf1a5c34791f31b59094e0b280cd0da6195c18a825308f215f467b92d72216199c67a52d788e233de3698165019a094c23c857d0afe0244210837b06d210742118657050e06b404280cf0e6a1ce441488190e521f443dc8cf71bda00fc8858dcb2532499412a809ea5330f7c248510b81221b4c210837b004e1074370917501c603f48944cff8a3a13cc6b74cf78ed20f141ea858b1be1094e91c825299eb0cbc36f8dcb06ca15be1a88be284a7195c14381ad010a033c39b882b0eaa1de43e2825303d637d228ec1ad010a15ba129c657050e02140d680cf0e7220643dc873710561f143bc8755062a05942b280cd0da607ac67f82530afa33c428e83c499e30f64312c58b1bf914763bc8755010a0044009837302de090c11e8541065a189428e42538cae0a1c04281ad019e1cdc41587550ef21f140f58cff19ee019439c88190f721cd441487d1062a05942b284771bfa0f6496b8243047a093c0f68dcd23d6094c33b83c709260dcc88541ed81ae0a920f5c315050e06b4042851b0a264a6431784090486243412084230c92003c0f181ed03d6093c377816f030a0cb404c910919e233d402a80ba99ef195c1438085035a033c39b882b0f8a1de43aa83150d2e1a3c2f98cf7253b496460cd241183133de34786970be60c5414381ad010a146c28992990c5e10241218c170482192400781e703da07ac2ef816f19ee4a7232bc1ad02ca02143698657012211e42108033268209342388dbaa6831b4c23c8091084200cc12686d308f2024421083691b764d043dc88190e720a3c0674657a4720a3c0d68165010a033c39c88190f72195c9788dbd1b76366697883711b324d0606686d30afa0f141ec87569b330dc497884771b7e1da61ec83c48caf4d049a481ad010a0a3c067808f0492093412781df03e21cd441487690cae36629a4c28f010a06b4067873910321dcc3dc93451b564964113934780260f329a2c085019e369c6cd53438b1636b26cdc08f0e6a20a43b48249049a093c0ef81f10cae363a697c0cf0e7220643dc8d4087ff077c1bc4167811e021406792fd25ea0924126824f03be059c6fa873710561c0c39a88290e5202146cc8d3d007a0ffa0b3c085019e1cdc41587030e6a20a43948d2f007a37cc6d58d3106e2059a697c73710561c0c39a88290e5202146cd8d2f06e200e40b3c16701354d061478085035a033c39c88190f7236f499fcd9f244636ea384c4770e114cee16991aa99e70a041458da08eaf162c6df456f821e0b4c93741658eae15bc6fc816519e61cf46f481a31bbb37741448471010a079c6f9c5e106f11cf66798085035a0c5439e4cf381ce03cc679473d851237cc3698df908e20244067873510521ca439e8dd1246247ac700919b08ea4cf46a151eb8cee198c60d473d9be637e42388289019e1cd4414873910321ee439e80650e6e20ac3bc87d1019a45d470091eb260a175411881df0cc6090a8f5c28901221b4c1b48013083e090c211865509251cf66fc84711b5e17841e541658eae15bc6fc8471012202146e091eb1b5e0a342f081650e7a37a40d6933a82cb05942b7533b9be648c46fc4df38da637e41ea83d91be64454700456f81de15ba98ac5d7182d4b2632d8c1aa52736bc34b868f1bf247ce2f98dc38bc2305a2b7c7571bfe11b46e18de90e7a3704317856f1bbb36bc964821c8adf1d5c39e8dc1010a058c6ee8dd1252615bc5784ddd819a37741a4473d810a033404791eb1b5e09341a6828d03be0b3c11287770fda1cf48bfc1a3019d370e3ab846d010a06b414780cf0e6e20ac3aa87790f8a370c9788dc10c5e0c548f98243001e05ba6e1c7571b5e37e42368085035a0a3c6d3c0cf0e7220643dc92229a8317841e643ffa62a026c1ff816782ce00523abc0ef1a8245fc6d386f30512024423981af010a1b4c06787350e7220a440c87290fa21ee499d821d1b8e37846e18de7267e1d5a99ec25526794cee2398085035e) (ReplayFast.packedGroup 6 0x1e840b380cd069a0bbc16781a325e202141ec93530f8e11e43908289019e1ce440c87b90e96374a206c3710819374e1e2801106e205446b8472182ce47a439047c79bba37023d0c7a11bc2059c97887a102ca1b4c6dd83151ab91e860b38165010a0f643d081ad035618946b584791bca0dc499b87c710321ee46e947a182ce4bc46ef8165010a033c9a8873710561f143d08de908f237941b893368f43059c9788ddf010a033c39d880d0f421ce440c87b90e6e20ac3bc875526a2035c032816526aa0c540ba8011001e4c1411e85d5049e4cd29aad2f11b8211e46ccc73910321ee49788d991b794d461ec8167010a033c39c88190f721bcc9a98dd3a6a2374a9a9c56525454d4603282e3046a4cc62ea83ca8c4b06b40d78de882cf03340b393310c4a11c46fb934da2ea48e2312c4630c4a4d0a998d34d02ce0334998534d8346059c066834906ae368c0668167069a0b3c042828d0bc2484690880cea3130a148c44d478da6023c6a38964a68b3694919c6d30d2e1a3c9a2416782ce36940b286d30d2e1a3c9a28de082cf059c919934d08e247ae369845f019a47aa9a6c471038548ce9198167269a06b404280cd0dda033c39c88190f7248ac36991eaa69b059436986970d1e11dc8f98dad268b17cc20b5233a466059436986970d1e17cc0e184178bc2332c32a8ccc88171bcc700416788ce102c6d2816702ca033436993450afa15fc6f086d30d2e1a3c1ec84170bc217cc3da8ccb105219543e88496a68b059404284791bc237942f08371260e4cdc6f6c7b7116720ac3e2440b88ce059c20586ed116533fe04780e2916702140d680cf0e7220643dc841719fe36a239fc0910839105e1ec8416881706b40b3808508f21bb4067873910321ee42058da9268a36aa205c085035a033c39b882b0f8a1de439a88290e5211e406d81650e7e0f646fa88b30816101c31780071bd91cfe04281ad019e1cdc41587c50ef21cd4414871d08f205949a68df511661cfc203534d810a06b4984534388ca37e2938c0cf0e6a20a438e806f000a0de20b3c16724e2378299bc40d080e36dc21492f51a7149c60b381c2a4671bcc6d74ded9b764bd41248d3d049e027a459c28b01ae036c0428423084a10a46f68d3d25ea015c6dd88b3016d059e042846307b2059c37692711bd206bc91980cea4e3059c3768463010a06b493880cea667367c97a8d30a4e3118c920c3d924671ce440c87b9082f0f141e5836906e24c8492c416787b2118c04281671bd236940d786ed0bc249c2129cd3925ea36da0b3c46308fa02140d686ed08f6033c39c88190f721cdc41587550e6a20a43e8871d035a036c1ec846302ca021436983c506d2001c008841f00da05c421181cb092105960778253082e1b4c0b280cd02ce47ae2be858b1bed094e066841723d6119c978808504a60d3416782ef034636ec6b78289254147ae20b8165019a094c31285de9baf05ac57945df8d2e1a3c2ef8dca8c4b1a6c3478349069a0d5c27982fa84a7105c1298de0882f059436980cd02ce15f41298625082e375c10e9332a2ff033c39a87391052206438e87b91be301b400383c49baf105c312816702ca0214238922b0ed245fa39fc00700dd105e31286d302ca03340b3857d0afe094c042846307b2105c978821d1b6e371c1448677092e1f543eb88190f461ee439f83cb019e05ac8f5441787b2118c31286d302ca03340b3857d0afe02143b48dd702d6033c9a584169baf1a3c34b85f324664902312c6d302ca03340b3857d010a375c885933724721d5c14481a3019e1894317837100ca033439b8739105620643e287b908120f141e68423079e0f542ea8231003a00ac0198cf7020a37c427c83b88eaf4bc436987570af94cde6eb80cd0da605940b3857d22164bc4129808508c64cdc6f28dbd069a0a2416782ef03464a846b8533782ce059436980cd0afa15fc1ec8463010a0dc41e287b50f7220a440c87d10e72125c24884010cc2033c0b584ff17dd48de07e8cf6a2fb175491b4dd782ce059404280cd08e2375c8be922b22ff1ee440c873922fd48ae23886d3019a15f4915836906e24c8492c8cf107954c8636992c9812210828bec289051a1bb41a48d9f1b5a0d5c047810522fa038a915c4710da603342be83cd0bc24d0a6ebc16708e21b4c0b280cd0afa15fc04283d92456105c6eb92c9051245fa6ebc16702ca1b4c066857d0afe094c1ec922b082e11c434786970be602146eb9240a5931b4c92c85e1012210846cf8033049949062389241246f0f2c88d8496882f11c436987350e7220a440c87d10f7212441e283cb08460da420b9258a4570f64129816708e21a3c34b85f30da60594066857d0afe02141b883c50f6a1ee441488190fa21ce424b830f1baf05ac067828d26410c3e32d8c1882cf094c0b286970d1e059c6f091f3061e372c10e85df8cee17cc213cb550cc62d62187c0cd04a64cdc0b3c25302ca11dc34b868f02ce379c187821d1b5a17cc2f08b530caa2d52187c0cd04a6059423b81671bce0d241ab8dda82cf094c0b2847908be159404283d902ce0a246eb922b043a379467e8dc70a2618bc33b8c1b02d60c3c06787350e7220a440c87d10f72124c98384270bbe20ea915c16508ee375c0b3828907b211e422f808502c61a5c34785f3245618bc9a580cf02d6)) (q (ReplayFast.packedGroup 6 0x1d5e04691bf0306008c08c80e301fa067a1a0c34100d91cf68ea871c8e43059406686d31b0636dc1bbc08d06ed1c260b280cd0da6361c1bb8dba8cbb059406686d31b1236f41bbd21d03050c5e0d881b51aea35446c6423d81124814983416581de05920c5cda50da61a5c34785f31bc21784665417386a22f720b3c7050cb905960b2817308e611c43ab416582ce062c10e81650da61a5c3478b3b0cc617cc59c418b82ca0c5c0c583771bc1062e18b8173034602140c58167047a4bc43b780cf0e6e20ac3e2873510521ca40b286d30e12379c2068de50122466c23a933d1a711c2618b816506ef0c541bb45df8cc60f321bbc6d31ab90c5e11e92f11b6a08f49788db70346062c0b3876f02ca1b7c18b870506ca197218bd2f1010a0b3c17192a11ac908f60d1818b010a1bb406787350e6e1ce4414882b10321e0c3aa87790ee60c5c1bb8de102ca05cc39086ed034602143698315181205d4007823d04aa499493b81650e12489a1bbc3171bc20c5c6d481a3010a1bb4067873510521e0c0c581650bbe0ddc384c6d30cc6196c4b48c088bbf0c5c6dd4377811e033c39a88290f0648441bc82cf03be1c14125824f052d0c5e0d180850dda033c39c88190ee60c5c2ef831506ee36922efc68f0d2e17cc0b286d31812198c60343178d1e1a5c2f986ed0346062c0b280850da60c5c6d28db7011e1784665837903be19541258417849e460a18bc1a3010a1bb406783171b36367a18bc16502ce05cc20b868f0d2e17cc0d180850dda033c39c88190ee6033418b8d6d0da64a2c2f0833d180d0c5e0b28173082e068c04286ed019e1cdc41587c50316036c23b8317049a177c1244317862e1cf220bc68f0d2e17cc36984171b59189621184aa8bbf077c127878a8317059c0b2818b1b9608749198da08317059c6e581671b8e06b4042828f019e1ce440c87b90e6e20ac3e281731b9e0334369818b25e21f1c384873c8317373c6668477245505ce233817302ce062c10e85de831705cc0b286d3031618949788de10cee302c18a8dba8c4b062c0b2862492d30cd414e478b810a033c39c88190ee605948c28225059e1c12312c6970d1e17cc6aa418b82ce372c0b9c16702ca1b4c34b868f02e608742f98d55067636842f08655199505ce0b3817307b2059406686d31ad24bc40c5878b0c4a15f433b8d550afe45f23c5cd6925e2377c0b28167031605cc1ec80850da6033c39a8737105220ac3e887c50f1636dc33b840d12d2124c69d8de48f1735a49788ddf010a033c39b882b0eaa1cd441487d10e3a05940b3818b02e60f640668d93062a1e2a6c9c6d30cee125c379857f0afa37026b4c16702e6059404286970d1e1bb42f99241019e06b46e38d558cee0cea666d28f1b8d05ce0b381650da605cc978821d031633340d686251b6e11e433b8de50c5e333a666c16502ce05cc978821d0316377c1ec80850da6033c39c88190f7219dc667866307951e2e0b2808502ea000c037418b8da64bcc6ae417387b2059c0b286970d1e17cc3b48173035a0cec33b818b1b8d0cee3698ccf0cc633320c5cda103161784385417382ce1da404280cd019e05cc39c88190ee60cec1a682cf251a1e2a19dc1670ed205cc04280cf0d1e1a5c2f983d9067635546d78da508f20c549a5929c8677059c3b4833b1aab021498447c78de6371a0b9c16701b6058c23e83d902e60924126824f00660214067873510521f443e3922307b21b4c20f84231a8f19dc24941738d1e1a5c2f981728f8f36846c981e11be51ed606d824d0492077c12791448f434a7c1428da086831c7441487b50789062e066834d059e036c9078da082cf03340b3818b068211cc3abd1eb1bf10d060c5845f08d211bc9a686d31c0237f4885857c8317117c369846308c24d0c2be910b1be9059e0d1816725e203340c58341069a0b3c17780851b760a24067873910321d2c6ee434183160d040b3806502ca033439087570de637523abcde7020a45d46a380e28e4347cc6aa418b8682059c9788085019a062c1a682cf05de1c843d0810f26a61f1c3ab828924dd1c860c58167019a0d34177834125e2059404293530f8e11dc23c8dbf1bfa0a2439047a18316059c066834d05de0d049788165010a35cc6b29175051235c4390c0cf081a22cc39b418b8682059c9788165010a033436987a11bbe033c39b882b0f8a1c84379818b0e7a15f48858d99081a33c23d0c34102ce4bc404287a11bbe033c6b48de708ee37a26b4c73710561f141a0816725e2059404293550e7a11dc23c840d1bf91e861a0816725e2059404280cd1bbe033c39b882b0f8a1bcc390cdb71bce45d42068de48683068c1a08167019a0d3417782cf23d24bc46b443418e42059c3d083411baa37826a3cd471bc937569788165019a1b4c6fc857d221636ec18a8c091b2318bc6fa434186821e86390816725e2059404280cd0da60f643d08ddf019e1cdc41587c5031636dc6f4840d0afa442c6f2418b8e7220643dc873710561f143aa816725e2059404280cd0da61cf42be910b078a3664008818a8e7b05940428dc10e7a10346ff47a18e42059c978806502ca02143698ddf019e1cdc41587c50de636dc2068de501223642390c1670f4247a43908dd49bbb47b46b74d69810a36d414480cf0e7220643a591ed1ad1374e96a81da8e43) (q (ReplayFast.packedGroup 6 0x25a404680cd0306041c8df818502fe0d341678349069e19ae14492608a2b05fc11480cd069a0b7c1a486df0a2a0d9c32ec6d3011a03340c18107237e06140bf834d05de0b3c1a4834f25e201943ab92d324c2035c04391c28a2b05fc11480cd083b0d3416f81651b0108a6077817f019a1b4c34d868f04520d241a6834f059e10740468d51237e060c17d8185005e041c1ab824d0f42498220ec17f019a0d240b28d7904fe4b046bf42298452059433380a0845308a4205c6d3011a03340c18107005e46fc0c28d5102fe0d241a6824d069e0b3c9699261010e4702114c1c302ca35fc6c48d7908da05946c4808902fe033406792950e7235f440c877324ae0d320e1c17f02ca033434d868f06920d341ab919705f505fe0b281c302fe06940e1816502fe360c369808d019a060c08c8d5302b603bc92d871d10521d24083814c83871074114840b25e21c240d386d30122059406685151b0e060c018842108f2070a28ac6d30122033432e8515030600c42108479254514560b285148cbb05946a885159afe48040788471019e1ce440c87b90cba4c841b4837b24f63612205c1a7083a33cc369822901220594066840b1b96361c6d480f11aa2060c08c85148817107411486d3012203343a5818300621084335847508f2102a3a5ccf302ca35fc6bc925508e203c432e932106f636141ea92710e161c1600582268cbb11e43e3422982ca028411492f112d23544666822925e225a4369808d019a060c08c810701de35440b280a1051e19746b88d591b7a056c04391b70cce033a32ec22925e225a4369808d019a060c08c810701de354414780890cba11b4067465d82ca02849788c188453197469d8d51045206c46b742298cba1bb469d86d3011a03340c1811901de35443b786ed083a197469d8d510d361a3c17f874d08da4ae404486d3011a03340c18119020e03bc6a880cf0e6a1ce441488190e3a1d2c3bb82292636358c6a5815b00d508a604480cf0e7220643b9873510521e0c394824f02ca028414c91850ca61c141bc8229080200140f082d3013e35841338d2a8eef359c6a78c071b4119760b280a10cba4bc44b48d5101de333414789690da6023406681830232041c6a8923902ca02843bb8089019e306639c88190e96332c31793171a991dde6de8d711ab2021c0ad91b88e4337343178db28cbb069c20e86ed0e421b4c04680cd03060464083802f0d361a3c6a882ff01de48e432e87770afa13fc2c592d31ad20f646788dad176702246d34777883a1bb498f87208cbb093432e47218d1e1a5c2f9923902ca36246bc85e10e420cfc60c4721811205946bf80f11b4d14566b787211aad143628a850d22111dbe6d58d711ab21c86169815b23551c2698e876f1b6510760b280a1019a1b4c20e8d8302fe02340c192b3006204646a9815b0e12021c144862f1bca10846f0845f08ea11e40778de71bd20f640d991808e131c8420ec0cd0dc61b4c37087090eee4bc43ab8d5d12d211f4048841d084248fc67b47778eee1c2406687571a751d36369808d019a060c08c81071aa20594050808908da18bc6cf8d4d1aca056c169814b0e9a203439d8bb28eef1bb43848165019a1b4c6aa8091084200cc018836922d635e492a8471079a1ef43f68777049a05949138d7c9aab1c2406686ed0eae35526b4c9dd067a278a6aad23902ca35e46c489690bc20dc497e83cd1aee1ef40f087ed0eee089a3abc6e30da61d5a4b4c16526491c260b287091aaa0c5c4b4828f01be4bc46ae8d510da6036c0668183005e041c8df818508be08bc1678d6922ea03bc6b98dbf010e49ba6b4c0d702ca0284154834f24c218bc9a74d5d82ca02840668d8b22ea4a924b4c1650e12355406d80a1019a1b4c4b48d87030600bc1268dbb0c5e37d48ba8df69aab036c0b280a1019a1b4c23b84791b1637f40c1862f005e09346df49698e1203344b49175081525a60b283170dda036c06686d312d235440c1802f020e046412680ef0cb925a622f80db02ca02846bc8d89254a022497a824d1a5a077c0738df28e13117c06f80db02ca033436980f312d21c2418b8d5525e20a3c69d8d51030600bc08381191b7635bc6ab808702b6033c1178739059e47da6aac16512d21c2418b86ed1aa91c2606d8165014211e46c887089aab03cc22f80db019a1b4c69d8d51030600bc0838119049a36ec6d48d6f1aae021c169815b2415197622f81650142197404380cf0e7220643a5862f1b5635c46038d588cbb117c06d80670cba367c6b2808905a6033c90992869a7705946c3496981be036c0b280a1019a1b4c4b48d51030600bc08c824d051e19ac11885d51a7611e466683d901e6117c06d823d0cba35c46ac80870076056c8c04d3b92d219ac06f86d301b603340c1802f04621754126828f07b203cc22f8165062e487c04380cf0e6a1ce441488190e3a1ee41e3800725a601b2335c0db0da603340c1802f049a04640838d5102ca028498f84790cd633360d88d71199718bc6b2466b851e0594050866b1672178493b4c0785a64a12335c0f308be036c11e8dab0cba35c46ac808703ce0b4c0ad866a967317846cf496982ca02844b492f1167125a60b2828f07b203cc22f80a11af217844b48b39a54a11e4961496982ca4bd491d8d2c8f8f059496147c59aa213da3c5c28b1b3d) (ReplayFast.packedGroup 6 0xfac22d4731817e4ba468146f1862a021405f86d31a2634d4030810301d2062451a8a5914aa095c2008403248e01046a44515835a02143698db31a660624075835103b229ac532876708064a0a286c73b019d108636f816506ca108418986e30dc209dc0cd850d062a14540b9851925d2350a0b9c6d302e514563698d351ba2062428c8a548a1b1b4c6d98d331b8206241a8851914c9108605f86d31a22344c88b831502e51076230926c8627012c030927280ef13fc03b42538dbe1b8c2ca86d31b6637046df83510a32160c618418b8dbe05941b286e30d361a3c37084590336062c27982ff04a5062e37186d30dbe16540c583150626146452a8c05039a2f720c5c6df0dc616546d98d331b8236fc21483510b06308a0b2c16501b206840c58d831b1235e4044828b264a4bf497a8249049a11b46bb8d2d049e0074021841d01d2060a20ec0bf1a1610b42148d8507d6362a205cde71bca1b8c3708d3908b2066c2148189150d0c46027914a84a71b8c37084590336102c18a8253083a0b4c6d683111a6110766b983111a55102e6df8d9f1a663594214818905a62922189cd431c020c460c4842914a1094e3698bab174e10045d1418b810a059491c83111bca36946f092bf06e217841898d6b021e062c3178db704a64bf46cb8043002a1c0c41587b72441062e3478da51bc2178405f8d170d2e17cc371818b182e05a4556920303310c4e6d28de10bc21a3c34b85f30dc61b4c0a291c50a32062c3178db704a64bd40c4819b15350c4634781650d2e17cc34d8421083a0594376868f0d2e17cc91c80850342035406e80d90dc61a6c18982ff062208dc97e92f5049209340cd824f03be102c2868da91ac64ccc6c78371021e062402180e9002a1d2c04d450d85a635bc69585e101d20de2205c0bf0a2a14346d48d0f0bae102c6d8450d8a2a14342058dfa8a2b1b4c5d48bcb02d2292a286c0bf1a36340c2f0818914950c4634786970be61434188840b0a2a36a46cf8db1062a18bc98a441d8d1e059434b85f30d361074210cdab24b2108417f8d7105a64cac5e84421837e47f220ec1650dda1a3c34b85f3247202140d086d30d360c4c17f842101264bd41888515266636b418a862f01ee1074604451585a61cc418a8d6486230c4418a92d68a1b02fc68883150de1108634786970be61b8c3708459033610846d68d3108524d240c4833d1491108637086e308b21dcc28684208627059406c81bf0eae14543b4921e82cb0c4c05f81651a150c4e18980bf1a2e05960b2808f0ed31da4126477385a635cc695833d269110863698421179514362f08df71a7a10a43318bc488432f442008bc286270594047824d004a4bf497a8249049e02140d6842102021432186c313061a1bbc8844421a47202fc68e84210eae1dbe082847701c51da608087468eaf02fc3a6c6f31a451d2e8c3872c8e8f0094286c01d00e9108605f8d0f1a423434681828b008610a40768183a48a027a0b2c6970d1e059499281ad1bca36946db862f0be637840c585e102d6305a0b2c50d264a1a3c05f86970be6059468b8de51b4a378403081010e8d059634786970be61434992869b03060bfc18a81651b5635c492c82d3175105962869325062a1a6c347818305fe059490085150de21d2c23b84208e97040403086d30afa13fc03e474994860cdc526473185a635bc6658dc288430c5436984210c5e3022210c31524724b5c39884211b591cc61698d6f199617843cf46f1817e343c9a08d088a1b4c9434d868f03060bfc6db8dbd1b3e3594169831199f21b4c34b868f1b7617cc59c8ba917962f44185c313061a146c28986ef0c5a188c88442298de20c2c188850c8307060c992868f0d2e17cc114810100c61cc46f28da51bc21d1e9a285e10c5e305c0b48aad247a01d2398c68f0d2e17cc18a929d09e6145618a862f0de64a4a210c0f7083b472c0f5440b87ee186c8b78078845302fc34b868f1a1e345c68e83150c5e17cc6e18d1a838702fc07b8d20830736f423680bf1a22040403181652402060c06780e9232a34ca0c1c46d0e7220643dc933e80ff014403f417f809649ca0b2c165050e0a146d241658f1636da066c5830ae102fe066817f045202fc1a4834d069e0b3c17781650306482420e84790ead060e05f821d02fd05960bf80bf019a0d3416f87e3017e4bc44b440bf82fe0334369840b012202fc0c18031084211e41a4834d069e0b3c20e40bf881602440e18229017e03240bf8165019a1b4c6bc8d7f0a2a35f41a4834d049a0d3c16780330f6a108228ac1c302ca35e42058d870452032c05f80c901421a5c34785f324aa3674563922723b61c2c8cd83d91b15102e06686d3081602340c1802f049a102c6a885148cd704bc32ec80d0e8d1456114816501424794317927c883b1b4c04680cd0306041c8df81851aa208a492981a91ae9102e0e18229017e03240bf8165019a35e46bf8969011e4674126824f06920d340ef91e6845305fc077840b043a05fc11480ef081603341a682ef059e0d241a792f101221b4c20e91bf030619740c281070cd51076066817f01de1074205c2290122033436981c30a2a060c018842108be1da42054515838605fc0b286970d1e35e46c38d7f04fe17cc23885e10e6222bc94a422981de05fc11480cd069a0bbc97885150da6))))) (q (q (q (ReplayFast.packedGroup 6 0x12ea3b9c7a30fdd1dae3d187d68ed31e8c3d947678fda203a3aac7ed10051d3640687ea8e9720343b3470390561c0a39dc82b0f5d1ce6415876a8dbb20e436e4737906e1b7239ac82f0db91cc641686dc8e4320d436e470d90661b72346c8150d1912ee3ec84ba802b1c3400a47078e0e0052381c70300291bfe37f801487ff03bc1ff4709821e478220cc091083102ee04580ba816f022c05b422f80ca08ba20dc0910835107e048841e84670194119423180ca08c211ac0650469091604782448497023c12545338da614ca29ac6d30a6914de36985368a631b4c298415780c6055a03ec06100f902d604580b48167022c05940b9811602e203cc06100f105f6046817c82f702340bd4181811a0602126c08f04990c5e0d683168de302fc6914667817e348232bc0bf1a3918c605f8d1a8c5b02fc68c462b817e344a311c0bf1a21177e05f8d0e8adf02fc686451b817e342228ac0bf1a0d144e05f8d02884302fc685441d817e345a20bc0bf1a49102e05f8cee8807192c37543ffa5d601aa1f5c06323610d4e37e86ea8677204c3c0430b81e2496a129c6fb220109263278274845306c48d5417f8f461f220b2c0cf00ea0d5c03dd30d069101de04180eb04b6010c04d407580ee02fc1248077017e05fc03d816525e21c2436f836500ee01d40448d51017e344c07a8d0903620d441148d070212056412981bb1a4611ac8dc4253817e354468491b5237d08a605f8d111a2633bc36986e125620464681827722d609549638b7703762d9431586310452348a0b2c077017e0594124c0751a2d05fe03a8d1c82cb01dc6a8869b0d1e0bfc36f807b06ca092403ac25302fe0184371807524e603540b242538232480c8b542499aa202fc6878d131a120b4c1a88ad083d704240ac814a83d300c41df40cf817e345203dc07700f602fc0678d1682ff013404686e30da64ab20b2c19f237d01ee03b807b019f0404030808d0dc61b4c03a919500360134953407b82c6028404680bf1a3a18bc688824d005e45ac0dd874c80ef01ec03b92f1264901ee03b92f100ca02fc370816500f6345c6f28dc71b6e18bc067810302fe01e4026804f009648f413a925d252e28f20bfcdc7017e345c34b868f07ee37ac2f48de10cea498a067c07b1bca01dc9788db70c5e02fc68b806502fe102a03dc6df02ca0d9403b92f100f637346de835103d501ee03b81650dbe0d940f4807b019e0c5419d8065049105ce0f7821a819f1b7c1b292f10e124bc408180651b76033c0259132819f11b490081ad1b6603d4067873910321ee41b883510dc6066c69981890bbe29aa03dc07702ca1b7c1b281e925e2094c18a833b02e6019403a86d301aa035c2be84ff00f5094e3698db319f236fc1a88677189230d41858be482e7094c37983151ba20d440b9433b8dc61b4c370804d009648f4028929708b6295452c840114a10926081807483d34bc405f856f1a2505960f48077017e059468b41e983d202fc68e816500ed07a603b8165017e4bc467a8d1082cb0c4408092f100ca1b84152919504f101de03b8d791b1202240b28d8319e635fc05081a706a203d4992808f08da033c39a88290f06461498c824f0ca60ffc125407780ee05946f280850dbe0d940d192bb03d2371c07a8da504fe033c39b882b0ef202fc68b80610492040c1fb840300f236dc00c83ea83d3371c07a81a31b4a09fc67e80850d2e1a3c2f58deb067619d42ec925f0a36144c6238379242218b4311835303d21ac4884440384fe02fc68b806103ce18bc11f825104aa365c69c804f24e509266e380f51b4a09fc6f386770806023c20b82488807481c6db433b9b8e1a5c34785eb1bd619d419d43eb8206018437083f7224e01e400e804b04f6092a186c061009e01e20b3c0cf0cee1cd44148783053901de0b28cf3035a021434d868f0dbe0d9403b80d902ce36ac6e6835101ea1bcc6ff81bf05fe35c496282d3173e0c5433386551b7a365414d416780ee036436f816506ca0fac0df841d0492093c34d868f05fe059c67981ad010a0c341a880f5258a100c8c2430d8d361a3c17f8da119f64c0c5d881670a26146c18692c4883b1a6c34782ff0dbe0d94679841d02ce0d4407a92c50806332c317851d1b3d107639092f325fd0fae0b283eb251d05ce3178be280ef059467981ad010a02fc36981731a3a37341a880f508421bcc6ff818b009603ec03b845f083910866e683510dbe0d946de81eb862a2f8c32a8be482e705940b9842103d50c363168623061a2e7a210ccf301ea0d440d6808508da10760478249049e46121f5c16507d60c4c3ab43eb8dbe0d94371819b0da60d443798d011a8606245328a4d061629aa0f5ccf31b4248341f581ad010a34d407480cf0e7220643dc92248317023c37091d9049105ce36f816506ca33cc0d680850d2e1a3c28a84210ade01840b9808b01f6038c22f84770be6062c18a8657083a1cdc41587550ef21bc400781eb02e91bc63178242831736fc1a88677188d05ce21086df02ca0d9467986d3031611dc2be857f02e5195e32b8df68adf02fc688862f062a15ba28accf30da61c846d08db325e648346048be3066e07ac4158771251a372a03bc57d00c201da1f5c0bf0626344a0b9c6e30dc209dc0cd85150de21cc418a81730dc61b841a88c4517c64974200804f17b2) (ReplayFast.packedGroup 6 0x1ba40cd4d7b9af60b4c797818f1d9135ee045808d1e82063c76d483d811e023418f8d7b10794426045808f011a3b740c78f42a1ff43fc13b49858b36261287fc0d10551439e10a82789bf30c946fc496582d225924c7c69f0595239e473898f0c862382473c6370c7a239a4c2c5b10c0622f24c0c9810c7e18e44c74981930218dc4c24e7381160234700ce011ce51c66357871890834554420471985b2457438c88268dff079c37f50df82d220f418d50dd8c7a24027ecc4af08b13e96048808d098a14da7cec71709a93d1601480d902ad3c9606882a49ad335a43864d8f9b1e134a361c6a50d8539ce7a2818f1dc138060c381891d7537fe0fb82309bfb46a40a54dfb80ae02da585cb2d16360e345854df98c7a08e4398926b063137de0fe81ff0d4537d608284ac9be7078437f4de988364b242a98d9e9bcf022423587b49bcb07841024de1837205ea63dc6070c0631ea6d3c63f1b4d377e2fe86010bf231da4a0d1050d8116d62cd85b4925b017459c4927925a249c1c78940925b0e441c5892c9bbb0ca414a87a49bab1c544114d259a4a0f2a6e8c039085202726e7c519080d373612a809b259e4b7a6e5c109021e3aba6e4c44d1b2d371e09191689b87017401a4dc18b4636fe35d86a29b7b1744325864d017536ee23885d7078d36de33b829c9b6b069490d814e9b6706e41a247f38a8616143f887f30f261b1426d84d507a61a0c3604db189f213fc1dc4daf84de36b607e80b69b570cf487d90ff0de936a62b080b1033d294e529832b17b5369e2cc85b09b4b1be43754da18aae35326cfc4c50a65367608c817a9b371a3c3754d8b8646362a6ccc0ff09590f066c784da876f0edc00f83c09b2f03fc05b4d9580ae11046c9c37b0771364634f85d09b1f1e8c39b4d558c7235526c6c7930ff216bc34384d29b170cd418e4d89842a0b2a6c2c3af09d5360e35e84f69b031af417c42c985660b226bfc56522ad35de1d785d09aeb15942994d738c061b023eec7dd0f2d35c637d83629adf1fc42c24d6d8b4200d2290c5690a4135ae3d1882522b935a63ee84d49acf1aac8ae4d658d8a1354341915c9ac712243208430827b04f42754d618b42167c01a4d5d89aa04a40cf4d59897e14c26a4c53d1a91355e09f82ca84bb0a5412e4d558112021c6a748098d8a20226a9c6c522b9353e2cd86329a9b1bec3754d4b855a0cf41904d49896a148a382c7bd245e4664382923488db022423687b49a8715848a880e31a7b022c0cd4d3b8aa614da69cc057016934d639f92c906f644a2698cd35035634c269acd351f3a06cc8084d35836206b40da8fa49a6306bc0d68fd89a5b1cac3db4d2b878e349639e806e9a470a0c1478e729a43348471d81b51c8534860d881b31d1534763ef914302a107ae02080e91a3607ac8f887289a37063c04d4d198ab6067a68bc03f07aa0f1c39e806c9a2b17847924d138a9e15640be801b0169344602580b48af315e426285309a1f06dc08f817a9a1b193c22d4d0b8ce6175c3374d09824605ea683c1011a0701448904d01836e055a67ec351034e0ffa67dc1b105a6052a67cc4c50a9e15cc2984cf584360ad41634cf381da0114217809e99e305ec8de81250a6133be2c986ea999b0fd403e4ccb820a0a92623c03d00dd3116622846508de4372622d0e708c6437a618c5a70d45308e2af86ea9833021c14391d0982f20041dc481984de2062603c35d0dd530168d3822497bb0acc1624bd1820a0aa25e5c4650f692f1607e82a8978700e41ef842f00da2eae973809c975306fc0ab4ba7803244b25d1c55d0dd52e7e0a1811b05892dde1b583c48ec7075c04e872b0ec52ce640083bc953700e40c483fe85d70bc417586a294cb4a040eb4a55885e02721f8c3f122e5292e3fe872c94931b3c3104a4381aa0d224b4c2710dd5065607f8195089602d241ed26b0e6120e601983ba906f44ec10d48358f6a471a419d1a303ad20c60a6930102e120be12780b6905b0b3c937482b809e44b2414c5db10430dac1e34819889a02da40ac1bd07d5204e31f8734901f1f44248480d8b8e0ef2405c72d0e8a04ba402d27f00e5200e07f8449016d20061bf837d0d451c2603591a90e111ff63b682048ff7013489647f782ba1c223fac6cf0c3d0bf635e82f685eb0bd434a82fc8fdf48b41e341838106060a3f6c0e9248d08f6234823c8fd7021c97147e581e64a623f1c46526251036044840c8a3b0a2c28e47df88d648823a1c10b0e8507ae0d281ea8fb3069494847d7834a4ca23e7c46326091f36142924c8f9302fc88b47c78da644e22d9c6a70b6516d635385b482df02140b7409f8106027a051c083014508fe043823e82e302140b84175810a05d204dc083013510260448408880f0224203409d8106027226bc6a909ad136e35484da89b31aa426c44d58d521352121c0870485134e35484d28483021c12045b78d4e16da2d7c6a70b5d16c635385b08f87018c8b8478f90421e3a3e0c8210ff51cd641887348eff20c43bf470790321c1a3dcc81910011db640c876c8e8b20643a247b59052372237fc8290dfd1eae41487c28f531eac3d4479d8f561e723afc7ab0ebd1ece3fb87f48f5f1fdc3f247a38fee1f7a3d0c7f70f9d1e7e409880a8f17204c3e6478190261f023bcc8130ff91a3641e868c8eef20f440244bb8f46)) (q (ReplayFast.packedGroup 6 0x122c45c4223a65a1c7411187b49a2f0dac68b50e782ba215a7cdc8570a063e6a86ecf331c4a41de03180611c73056471c4f3382ba057c7994fff845646b40a84f9b9f360c1c6d04f9b81be034c2578d929f33018c0308e4302b238c2745c06300c2390c1698e8a9ecb05740af8f3a9e87157c2b083b89e5f034c1544df180c601847e6815d1d0536866d088569b9b193410a8d910589368645381d3112d364e03180611f9e05747424d6f8b3a17ba468c8d11add35ee06f80d3095d35ce1fc807c9acb44b400e822e95371c8c3dd83d91be1265e13f837893271c2c11349858d3a1a84100497d8aaa067a4b6c1e112030a34113404b809624024b2c0512319258613282a492bb0dec20c495b86d20dac20c84411d25254614180eb246914ae29591688eb707ec117416f862a09543ad816f0006003c4a8475b8eb61d643be872f0fd6001404d495184fa37324a7c4c707061a8a4a5c285045524fe0c98d9c927706c40a849058aa610442bc48318356043c0c381591061240607d807891f7066c68c811922d123de40e87f90b5d23ce25e88f18d7a1a8a474c04d22e523861c788d98b3616ba46ac55b0b29234631f85430c0a231e1c78d8c88670cb421948778b3a21da3c5c5cd0b9601746c944338c920264390878b0865225615b81390595223e32780b104ed07a600d81e8910b015c05d487f8c361f8243cce5b209e0f54828483d917a195445b47e18df21b42010c0211129189e35285471271008631385010042265c32a89928c4f0084313875f111e0ab43f0883d1e8225b4474808b011a21e47a1888490f3252c045808d013205a476f483d92fa264c7a0896d0a7623a431e82390aba3d044b683250116023441e81691af622123f0c0210c4e23a44be888f0fc2257243bc6130b951f864c986598a861aa443f46298b9a1a7c16246278df24552202c091011a155429a42af855e3b5c2128ed2855f10a42168fe084b3068c54d409781b6034425740958d420b1a010c75f1e8a024431380210c52096443c88fb10ee025467c88f6812b23cc2a590dd064a1a940b484b50e621f846a4851f08d605a4479854b21ba0c940458081011e023448289010472101476e8f99107a025404b81b305620abc3818659239121de7a088f702d2023c0468fff0472240212ccf45228a1d7c31380210c52231c7a0887711a209646d0896084b31a94045808f005602342a08169055a0c947ff8edf1f36096436e879d06360b4c1178ff691a31b948aa48cf854a0d9a463c62700421d7c3148877118e233c32a895a90ff0ab443f48cf847218f41568325011600a400c808f0a9620f477d818d02863d92463c9570c4e00843af862910ee0c942a586af0d4a239c49c4889864a220e352912090ff0cf46fc46299fea354c048808f0c5215842aa893f12c225d411c840120ed21ee3d184d28c53354c4a888fb0d5e022c046819d02523e9431447378a9224e2314c7db12c1008631386290e6e00847a083250d4a3fd443d853b21f2207439a863d10fd008643b80210a72150c29d8fa5129d21f62b08458804315fc19280db01b20084045808d032e350c09488f10c92359489348779106195443f4737864a1a9486e88791fea23cc2a187370f46150c045808d0336065c2aa8129222e23da314c6290c4d21d639a885d903a207a314c547064a1a943148735103a43ec44746298c7a22da313c75f118e2174468887510ee152c19382ad0d5e1a94048808f22ba207439a887d119e222440b88e10c4e18a483b48898122023425984b51a76235243ac6af1aa623642a1915d103a1e4c49d485d90ea157c2ab885c90eb21d427c885d90ee21740e588d890eb022c0468d7a8ebf3d1418388c30ebe225443a88889277022c046819b032e1554094911711a921f631d88e090eb223c8b788bd005608bc1ab8e731e5e1abc352887d0c6a193c43a832712ca442c7a0893b0e6a22ac40e8d72927715342a0893a90fb1abc045808f04f2080c161915d103a1fe44b2887d0c7e261443f4e738116023c32690e692cb4424739831512c945be045808f04ee09cc31a864d117a080c45b88ab111e166c30186af220d3cbe79782c3011602340cb51398dd209da3afc75f11293fd6045808d1e87157c6bdc13f0339354e045808d22712e9e838825b1df921560688ba68ebf093c06882a510a9064636e875f03212596045808d1af639ca42ac8550dce03648a849399aa61c32452c25704a23c1242acf45060e230c49c916f10aa259443a910902d2442c7a088a492cb08e47d2896490ab215411c886b10fe072c4ba4855849e0344045808f011a3b747cc88551fea096c1528ffc90ab023c04682c322123d0c0ac8854a2eb3bb412a9026a2e3166c2d8516f8df6093c8aac0d901a20a948a8c34d06c9442688481892212022c04781871d69451606c8091069a01d24b2c96510fd24e6045808d127244e62ad819a9273036c06c8021011a24e46a188f09acb150c6b24939864a1a94324893922671c343628d669acb1a9439b870d0f463592893c6a511e6448696590f89273022c04685390a9215140ce813f12a123c619286a501160234478893f21f21b14890870d0a72150c0ce813f1271448631e8944a22f12d426a4f41812202342a88f40a21700a400c81429e8312fc29b4f2f8116023c04682791db7) (q (ReplayFast.packedGroup 6 0x1bac15f84f109da100a493c927126e0e344a94f91879e0184013801707ae0f4c74986671d4e139c1dc90b70b1a178a2dcc0c71e961c0c1e78061004e005c3188e9b1d3a16342dc83dd215e3a3a2dcc061018e3a7427680c700c23a7c7a58e9d0e060f3c2dc48678a7a445a2dcc0611d061b3c2c685870c6213c437582bf08071a8c2dc8620818f3d2c38180c7080613e44334f8781be034c21c84aa90cf0f541ef8387017e0f3c06f80d300c63e1c2c585910b263fa40ae88610dd60e3c255864b10cd3e1e0318023002e40b47f3814305860614077815d034a3e4481f4d85804e005c1e783bd0b5203bc03283d907c642e4828880d1b09100e7a580c70e06100c2c6858b017e0f3c01380171f0e42bc85490ac9f0f1c0c7a580c70806162c2c685871f0e13e407780bf079e018c011801702860b0c0c286eb216e40ec1ec8fdd21a240e281dc0ef00c63f8481d90d1834a3e4285bc027002e0ef432583b8a15f139c820c3bd07723e4e32585e288073e1c0318023002e03bc20190d1216e3fa427381a502860b0c0c28f912081100e7c383cf07b20f6c7c985910b2613e405f80df01a6100c86d90af0d9e1bac821c4ab1f2f192c3104403817e009c00b83bd08060ee27c9c0ef00c6008c00b90d71fe243ac27381a5101a050c82181851f2329949964f87817e0f3c03180270046005c7c384e7077a0ee40a1864b221a164c2c6815d1fd20f647f84f8780c63e1c1ec91209f0f3e1c0ae8fe09f0f162c0ae8fe29eaf03d4088497b879e187a4bbc3cf0c4124f6030897b079e3a0c7ab8e9f01be034c25789771d36121c49e864b1ec30b0c2ee4f578c1225da7a6c2d3218d3d2e06388a68e071c0c682c0611c56018c8738f388e070f3c06f80d31a0a0f641ed87031f2a3e5c750c58b095d1c0e06388a7079e34141ea83d90e0538c606f80d309551c0e030851500ca018c013801709f238c47c98f611e7a3e1c2c98db1101a46040ae84351eae03bc996884519f23e4401e81e10e3e46541b88f4d021e1c0a718c4f900c214540318027002e15cc2c58f3b1f0a20348c083b90b1a3d548ca8f4b01de3d94087932d1c4f46a43ec4d059a0a052628081489a0b018471880c700c214541e78d0509f2161c2c5858d1d413416030897b1c9638bc23183d71c4e03dc4258d049c4f018c03081a51c35341603080651c42018c70d8d0505a10dd603080651c42034c145827f1c4e4bdc71142d18bc20a3491a922f079a00441ba837324de0b5416886c10d1a206a750ce2f1f0634ac8c086ea8be31c5c36040c780c215fc24685f1018e38bc725c3cf1af5031e2bf85f1091a0f3c06f80d300c2031c2578e9a932f0f4c74940c7932e12342f880c7079e037c0698061095e0b0c72a4e158b3618e42d8499781be034c1e780610be212342578e84818f17c41e780df01a612bc06348478b3a17322f1c023002e044e8868142818f01842468ea704060f3c0a48d451d260dac02483d31d52044c0638e79028e1776310861f0b3a17420a3c0d30c42193415240c780c6018472081a500ca39840f08d1f01ea031c088411380c2020c04288451c2a392c0e58193108d044613f91c90a4a265c38191990bc617740888113044a1a340a3881b0d8221ba063c06500c2398413f80631c82037c06e80c7078611a41138ea10ee21c0c08789591c9517c624683cf0292018c2f88d45236a0f546bd90e71fc146de04287eca36b037c0698063095e439c7f347f385164cea2f8c48d079e037c06987f30be20f6c44fc4af1f2917c624683cf01be034c44f45ed8be21a442f647f3891a0f3c06f80d30fe6227e2578f8a8fe712341e7814907aa35ec7c287f30c4217d40a483af117e227c40f854509611fce0a487f2a36305747e5510987c20f5485c502da16a36d61ea90ac901b009c00b880c8fe722fc3f988a09b0b40b401e932d03c23612440c18f030e3b92246c88107be12341e7814900c644246da8d45224305747ee4db5a2122204246806302be057479c4d858e3e1ce41044d37897a15746c24d2f85a60a2c6da49598a5a15f2440c3cf02921234030850900c638fc245912102b2072c715813f110112de32780b108b9123623f848d091605241eb83d907a2265440f881d10361e4c87e8d3712b2150c26d84d30d0612dc697815910d934be428806500c6018471a86f5034e0a2c6974d37a362122c2428947079e448425e8149039622042ae8d37075e18828d8c14907ae0f441ec83cf00c2449c74b8d451c6605648904e8b81ba0b3c1a58e8a9bdb37b420351ad866a455a8d3c55f1a6d468e1b88406a32f06ac8dd519581ba008c886817ca31b15f43784e1da30e38140c48e1ca30f063c0c38e069b4342a47414149829236828c2c0611d060f5c7444d2b80c238cc1eb8e2a800b004c0028d2aa24f018c0308e4507ae38fa87cc15d1fd5437601f806d072e1cec38f4f83a1ba0f641ef8f82a1bb01847cdce2b07a238a2454c06300c243720a4c4fd224e05242818027002e3e6c87c83bd0d9e226c03088a111520e3c74041499f36449c87c86cf004e005c28183bd2152226a0a3c149028e473a854c3d907be42a287cd0f9114d460601380170b860ef28bec6b7060a1f828b7c3d907ae3aaa8aac6b50da1451632686eaa24f1ad418387e0a2432194884c48b10d943e630a889b1173) (ReplayFast.packedGroup 6 0x35140a185610eea11bc1c384031b0a1bec797822100d20dd40d485f107ca058408884e70446008c00b82c3004e0f3c1de8fe9016e15946c985cd0d9e35141108069028615846c2877500ca123c2dcc6b90be5123e24785e10b71123e032806101ee39821f2c6fb08de0f9491a922f242a4a24247861e8b7326243f38954891f019403180610baa0f34184801100260b3c0a8822b1c690f9637d806507ca248435e840b8be6187a1f2cf2f00c2348a0b0c0b70eea11bc08883cf1fd2139c01180170446050c1618027077a15946c985cd0d9e35142b085f51b0a100c37d8f2f044201a41ba857f070e018c0308967129a25ac40f881d104620943c987810ea6135c1f281610966123c0d984f70ae21af43a689211a4614321bac57f0ac2159406e806300c200942858d9f0692093449f8d2104ea348c2b885b90e9a102c2868e7901da3832110c8510caa213a034c77507b2088c088802309ce005c1618027079e0ef47f480b70aca364c2e686cf1a8a100c37d8f2f028615846c2857f030a16a4237838700ca018c07781a9044201a40ae8fbb1f8a3ec413f81e1246a1db41044221835217c40eb850b0ec21fa42b84111816e1dd41e780610a2a0dd408885590442227c3ef83db1b0a3e523efc1b308de01940308e2f1c42246471984350892176c7168e050fbe03a4917828d2469227e05b877504460dd4088846f070e0f3c03085f50d9e227c717891907ca11243c08e05104603a440f8995121213e44068e1e913f0dd408890e704410f0e0a38986844315640308515079e018c6c28f3a82230dd40308515016e1dd42378223079e019403188db07b6227c3678d7b1e763d7c6ad81b307863b0c227844108a23e3c1b889871eda022413f80f107b6246c91a8069245e04441e6800f044249ba1e1c0610a2a0f3c6bd86cf08460f0c7b6814712ee261e6038f2e92ef138c89a43c381ce00e40328f5f002e009413f83c303063d5412785c70435227e06f80d3113d236e03080df01a612bc7174375816e1dd42378223079e01841ec83d71c66236c1d783750afe44d21bac0611232171c70f837500c6386c0d9842312ee03dc387c70f092925de24789089233020c0448e05088238b2484c06100ca38840f0837500c6386c0d9865b06f1236e3ba83d904460f5c0308e330d9e25da3bac7751a09218e0f082248eeb01843188223016e15941e78063004e005c2738fe907720ef420187750dce1b3437d82c31b2617342fa8f2f10c633e46cf852f088213dc13d86b90d7a236c40f89950caa264246dc81d0f2a236c47ec65b0cc6262a46dc8db123224244c388fd12c708e487748638446139c00b82c3004e0f3c1de8fe9016e15941dc80610c62100c3668d930b9a17d41c3806310c6259c4b5894d0d561b0440e879309ae12cc27b86b90cb6258a38bc717103d364e031886d8d3a1a4427b4863879e088c0308631004e005c27383b908061b3445f84e70d561f6c45045f190c221bc43688630a7a136c35586090be11dd66a286cd0805088e11183cf0eea018406780df01a612bc6c2c0c719dd088e030822309ce38947b983d91ee9088e03080b7079e01940318d8508de37c47428fcf20aa0f6c0d990c1101a40bc6c9803d01de01ac38e91d523e2053c3ec80090022088c1e64df1816e36141e7856500c60f6470891849b0b42d40308e831be236123bac061019e0f3c37384e31c86385c3ba8f729c87018406784e30dce1dd47124e17879e009c00b84e30772111405b856500c60f641ed90c11c23203416289378d421a5427b492181ba1bec1a5491b81e209fc487c7b523721c748d740c781be034c06348e3817e1baa46ec71b103d1dd6013801720811c0e2ac83b8878709fc0f0825b0306027c1e1872d2512089a2f1c06112a618aa2dcc8e30caa2372205c0dd06920184205898b121e248411c83351cd1102e14a86551235031e22384aa816f3d2c38183cf00c2009c00b80c7016e162c2c885930de23a1c74e840b1d560f4c8578e948817018437886cf081639ec0a386ea8817018c0308e43034a03d406f80d30956018437884031d2a1bac211806100ca398c13f8e9d004a3e1c327844d1d46092c70b84691cde011412a81828807139c20540b7818e3d2c38183cf00ca018c0308027002e16e405b86f11d4e3a1c7318e4307a2118c74a84e707723fa416185e31cae1bec0f08e8b034a03dc7978e7b04fe08943ba9289228248d40048150816f1c0c7a580c70b723e441e785870b1a100c1e88061004e005c49b80b7019e42bc740493780ca018401380170bbe42bc72e440b9fd2178a05bc061004e005c012840b016e384427383b90bc60b0c4a9856f049a09d449b8db99b72188a708c0610c5a1baa05bc0d300c2005c7f48e970d9e1884325864d0b8a02dc72980431c21102e031806108163fa474b8e3d034a03dc367846300c240e47358087050a1ed4394862101be034c0308027002e192c32685c5016e106c7298e111d22095c214809ea0730094125864d0c413fa627390b68817018401286eb082e09343678623081624dc4a986ea8817079c043846301be03740318061004e008c07c86eb0816146c990865722d648241b8811092a7037c03080272642059249bc0610c561baa201c5b9018e01843818f4b1d0a3e4475480610d9e199c2c68587079e)))) (q (q (ReplayFast.packedGroup 6 0x1a41e780631c7e04240ac81a5029a48543b2847f09023a6c2c8848f01d21232247c5910afe01840318e3f034a056431881d7031e12363ef8e12890315fc03080631c7e06940848159029a48543b287510ee618c406e80d30046005c07b81d7030a063c0c38e131c9202d4059817d1a26193c28586eb0b1a3a74232857088ff01840318e3f00d206940848159029a48543b283cf1af63a6c07b848103ae06140c7847f1c2512062c1848c88ff03dc03080631c7e06940848159029a1d3c3c4914100ca397c0698017016611fc736848f04c6122c2408e77109609fc286447f81ee01840318e3f034a04240ac814d242a1d940328e5f01ba008c0438285237211fc0eb817b030e3922247c0d3002e02cc127806500c2397c1318e7704fe03d414c42d1831e03a404e4221804e005c2ab870283a3063c3b141618d3a13aa034c3cf01be034c0b084af00d10446284855d016f12f42754069822201a403080b71d063a041e88e84816f01a408882210972058405b8565079e019403180610d9e14240d484df09ee1ae40e88e8f1cbe3a6c239828d01ee160c4258971127a196c4b7838d0e1d074603481110972088436783cf016e159403181610a12137c27b86b9035217d4032806108de1e040e883d10b0639742f0897083a301940308e611a3e17844b88869131221340e882d0844301841108e8f1d360f7474f42218d9a3a5c1e88ea882c305840888069016e0f3c03081a90442033c7418e8108de0f441b58e850b22123c3f687df1c1d1fb639980df01a60184011808301d2011495e828b095639fc211809d030a06246f08e46891f0184741846f0f7e3502110c161022201a405b83cf00c2123c1108e8f1c56211474f80611d1e213c709804501d218c40d4856510a2164c3f6485180c2384c74785951d361b9437d842f058611747978947122609ec73b82951199213e36780610c6215943ef85950dca3d823efc5930fbd21160308631079e0f7474d8593108a384c3efc7df0dd5211603083dd1d36164c31881a9079e03a402287ed8dd6037c0698061004a12ac211864f0872092c74c8e6d08d60a140c18255054a39da110c4f904411f7e06f80d3089a12aa110c0b70aca01a4088848f04420f3c03087df1c520f4c719850106e91fa603286b90bdd1f7e0348111016e008c00b81430aca123c11086e50b2a03743ef844d0872066c67c91688fbf0f3c718448f8046005c2c885570ab6050c25c4221816e123c034811100c21bac2c986cd04421e0603180611c7a1dd61e88e408d9b0f5c4cb4221816e15946c980690222123c3758593097213e416185d10d9a01843c083d10eea347c1104781879e01842ee8e968eeb0f3c4934221816e15946c980690222123c0b086eb0b2612e4011801709f20b0c2e881430df61b3423781a901be034c03091290442114c25b8193054e367c3ba8e9312b6395473c81e100923d5a3bac3cf07a2188474b44b980c23e0c717448f8aca018c95143758dca1ba41ba859484470f3c03180610a3638f41e883d31c8239142c885930d9e123a0b0c11100d20f3c03280611cbe396c72e83d107a6398473285910b261b3c03080650bbe123a088c3cf00ca02fc088816107be0f8411190511eba41a483586cf1af612e42c9848f86ea1baa111c223091e1dd42c9859111c51dd6725848f844605841f083df022201a41e790b51f16438c161848e8ea70b4c3eb45f182ba15ae532806a8973008c00b84e50286156c284448f8d9e1772201c6b909ed088e1118161007e0f7c0888069016e0f3c06f80d300c600948168fcd1f0e06cc25590b30846193c226846b01de092c7879075050a060c12a82a5210d088e0b083e10222018c11190e71fd5088e0b083df022202dc1e786cf028e088c1bac0df01a6410a111c6e90dca15940318fe7213a16540d9815d108a21942b5891a813f096c04f416180d2044403190e71fb90446034806307aa088c8d8837507b20f54034811102c23e12088c3750b2604442ac83db07aa02fc034840302ba088a201c3cf00c63f943678f970dd50f9613f87ec86eb088c1ec83d500d20f3c031815d1af63f82111c11107b60f641ea80b700d20f3c06f80d306ea088c81684af08de100a111c0b7079e01a41ea83d907b604441ba846f01be034c20184af1f0a01a41ea83d907b6037c06983cf016e11bc0888375080612bc86c8565017e0f941114403836615fc28084f910de218440f881d0f26135c25c84b5029a15c43b9875087cb364c03280630d7213dc2f784df0d9e0f9438b886e86eb02fc2b280df01a6018c7e58fe11e6e3f94367886f095e207c2c9881d0f260dd427c83e590c20afc6c986b909ae12cc35143758c2e13e47c94111816e04441ed83d907aa11bc03483cf00ca018c71890ad1fc237bc83186cf036603bc0ae884505a221ba111c6cf12f505861ec83d500d2018c7f090ad0046005c2bf84f902860614161815d207504461ed83d907aa01a41e780df01a612ac86c4069879e037c0698027002e1dd403483b909ce044411183d907b605847ca422380c20f3c01380170772139c06f80d31a5638bc0b0cdb10951044605b856500c60f3c013801700d20ee426e84f70d2a139c1dd85c7059501a605b856500c64a8c1e782230222139c01180170586009c1de8fe9016e15946c985cd0d9e) (ReplayFast.packedGroup 6 0x2a6e10b85d094ff166c52a4a658c6e339252ac6ab220d294e40e86c093db072c4f64a0199da18fc67145f181de17c247dc55b11f505be140816e8867153421949a58d6236aa4cbc1ad1831051e2fc8146821b03d4086499581e62a6a452c8a522e925460418950932703e46db4991836634724c5c4711a1508f6079823c91ef18e447b48a988fa22a204fc043013d1b361ed86cc91c318e44704989807a37924c3c5f918f525ee0768a5492ef010468d45218a7614824b7c0ed17851fae14387ea8fc703dc3f1440d88d210323a1c15f0e85256e0fc895a891b06ec24642d180820b4225bc561096d20b60af90768b6b18e42da48198bee369a3e3c11f1a01195e07f8818817f02fc3e345e3810a361c0438d7d25e235e434b868f12dd043e3698181006246f407092c9037201d2012c025049a008c06e916b2402018c030851b0842043c31880270da6037c964865708d2178c03285df04fe06ac03a80f5105a0d32295c1bb0a5511fe2f2847e832b014c0ca49718bc224624b7c5e10be622ba4b5c4890b09259e8bf8001001a0d024adc2db046525660f7823292ab00341e249538c7e16ba4a6c0e7013a4b9c037494b8d3e17ba4a3c15d0fe524f633d8dd5103d249e35082fa9243057c01d8cfc87930dac1e44919800a264a489c1e7129524265298323064e298a46dc53d11b5240685e862f20f523de1c885b491c7238c47b86410c7e327a47bc8e319c2191465448e38c6e18ec31c8ca091b7152c2a48a7e919b28042a089a490c3181443048b98c0a17fc3048cde91530f64065489f8d7621be2ce85e890d32c642fe8b1290cb2c44430c60916a1214e1c8838f161121462fb86050c0631f2425cc791bbe31ca295c1250a5520be1fa804a844b07841458224901b03ec68847ed83e2086a3efc4bf0a651e06076846703051dce2d280348c4b049429791688ad701241ee85ad072d123623c89588903024403182f305da07ec3518383006911fe34886970d3a112e0fd823087cb1ce43b843c386d6118c67991d30e59088e0808d7283a319142d741478d5a166447b86c08193191488340c78bc22402034c0c700c601843f6851b0ad6032403483cf03a200ec1ea83d907b6057c11184230896051c6bd8ff31dae1b3c1e182d1091a3f120a3c423079e018c030851b00ca1ba43738553232a11fc22284371f6e3f947698f9f1fbe051c041846907ca3f0223fc55d08460f3c03280630f023eec7f98ed71f4610f4406808305a2042c7f687731f61112e11183cf090211fc225878089030f3c06f80d3095e108c0af80ef07b2018c030851b01be037403287811f76114422089871fda3f14044846906e209fc185871d0f561ed420381a90a1615f47f84223879e057c07783db07b200ec03180610a36037c0698065004e005c25487811f763fcc1dc83bb0d9e138c2d485c707863ec47e281e1265a1c7c3958739021a081c4178ed6844315840cf41d180c21fb403180c71c96390445c88a6821b063c08640c78fda032403483cf0442088c1ea803b0b22162c2c9857f00c6018428d80df01a61bac24080c71fc63b4c077815f035218940e842238442018c03087ed0a3615ac0648375079e031c111422180c601843f6856b01920f3c3c0884b1c82449c36787df04411db6396876d040d088603480c90ad61fb43c0884b00c6018472091270d9e0f3c110851b02521bac37d91470612213e2e3884d85660b2a425c0c900c601a409483d91eca215a3c0c0630f020f541ec8fe0908b157427548338a7a12d426947ed80d2056442b47df8b8618823b9c72906e237ca389c713103d1d8e0d280f523711c3e1678db286970d5c1a5414792a6037c06986cf17a2051c2578591180d1c0e28c88308ad701a409484b99152215a10fc041010604240d282d101d21cb439492150e0e1ed410f814a88ff009c00b844f0e050dd62c985910dd507760d9814c821b096c04d40cb81960f7c1f090e28197433c1f190d2819301a423f803b079e019403180ef02be0dd425c87630ad6032406581a5034e3f347dc8fe71f860f7c1f188b906163f747f5871d0e3e1c8c39386cf23be467c39c874b0ed6077438784cf0262003c08682250e3221ba387c06300ca3ee40138017101a0ee41de8faf084616a40f08495052a081a2b5c47f00d2057c031856b1fce4274387830a8ad711fc034815f01de00ec45c856a8ec712e423f80ef00d200ec031877311721d8c7e681a50be11d8e3b988b908fe0f8c1ef8763097201a40af80ef00760f3c3ef8109034a20ca3efc0610c62018c01380171fba3fac3678f4307851dce25c837508fe01a40328063216a41a47f381091e5e0d3c1ab8f4d24a51d8e25c847f00d2057c429470f8212389a25cc37500d203740118185030e12e40bd90188973008c0c280dd00d211fc1ef817b09711c0e27183b88973061c0c2815f01de018431880d300ca018c00b88811ff240247d09013016a0694227844108a2405c4c3808908c24014185827f23f1123e395809a86eb0f3c06f80d306ea12ba246d2e706150dd61ba80610c620f3c240c5910fbd0dd623f806902be04a468c885301ba0614011806908fe1204440817d0a9e063c78783cf091a031c79183e11e4e162c3678374891b01843188cee89030614030863101a6005c05a8559079e1f7a23fc0610c62)) (q (ReplayFast.packedGroup 6 0x448222bc32f0dd9115622b86e908a91fbe2f087ef018d26560d290628fb30f7c991434182ba26541ec91410fb20044001834090f71a9c43d51bb853e038a8dac53f0e1946ce02d914d028546be0268078a343016c1dc519f840616da7b0c5fd1ec146561268278a30b15a48b04d3d811a34f28c1c08b0122116a8c0c08d012214da8bfc15305f545d6235851923453fa67dd8fe8a2e30cc41aa516f8d261a5409351598b3e0e8c2e5416f81d605ba71bc15f02b238da8a3d1dd0e3d276619a89d8a27b11d425451358d7617ba7d8c3b51f6144ce8b980cea24f0d240dc819aa243168410785cca22f131c1c24e538d7a394a7dbc2191f6d32760cf819b026e3272882c2b31b813cce11c8d8a9c7315cc6cf4e259e6638e471250998c56426428950eb874613042754ca18d72328264ec08d0069324664e8cb70a8a324264ec5430a923272838c8a520e23bf412d9022a1af45a40cd506b812241aa868c6d321a12d7e19b833516bd434e19a831aa1a33eec4784db98c5636e42b750cf95ca152457350bd826e05e40ce4f6d82f23db2478c4c511e142de37592dd033542ce11c8318a15f01448b94e5f81aa397a84ed0851e16096c8154f87856e3e1a153ca43054d42668ce92ab04aa188a843c72b12f701144bd5077837245a283ac0250336067c046904102324a6c02d807520d70dec01a5069883e167c1bd85d0a0c704240a64c4588d631126dcd19d1b71410e317823ea08300cc01786d322d246cc070903fa64201d281dd0171cbb3fa472e45178f2a205c28b831aa07345a40cc502f8d4a21d280cc323255d405e15988f0a0270c9495750098826114a73cce7921320f5484e4f838aaa13340bc8f831c5a14da7c1c5551f0614cc20d8179227d40160bb85329f6f44447ec8fb69ff31aec7dd86a29f6f04dc1634bb19f6e2ec45684ff1a1ca45bc8754e8387ae0f8c7414feb89da13c489d4fe98d7a32827f1c5cd0d3e167c2d082cb1fbb04dc01a4fd9856a0adc01a4fb187463ec27ddc2b91f75200e02b880285bb0b743514fcd89ea13bc3514fcb898a3e0a7ddc2bb00693ee623b84a89f6f0cdc19e8ae0913701a444d4fb1827e3eba37ac33506461bd496c831c9f5f225416582b500693e8609f82cc9f3f0b3416582b306113e5e10a827a9f2702c443e4f9180b63e441dc4baf97b60cf45d74f918566200208dc11b023a1a8a686c5611a193e1e8b4819690d321a458b4f838aaa14c27b9c6cf21593db6266853282ab15dc0aa84f69ec3190436147378d4a1cda7afc55b1a993d763558940881f44c469a840f226d38f67f08e3d07b23f727abc2371eab0ff43194f4d8bf633aa7a5c6070c062c5a7a1c6a719bd16d62da88329e7719443754cb186120b1264bc30706c5128e251853d0a7e3242251ccb10a92325a24dc4a30936038a690ce551a413c8e35c86a30ee7168c3b94ed39c2e00d2753c39f09d53a8e3018a549d3b01741dd8e998066086a28fc68b0a3d1c6e355871a9a0318e46804e9580ba20da749c4c70b4637ba47bc3910f4623da748c4c71b813a2e96884909d0f1eac3944e7b81f219dc14191828f831a9c3e04d018d8244148b845b59a0216d2737c33706a915c6286874d0ae139b609d80ad044139ae161819e972f04fc0cc4b95972a18dc31e8639172d234624588d09a37126468d47c18f821c32734c12909b5398e40083ba9cc3159446e4e5f81c212a272ec4c72221395e14a8af89cab11e439f4e53898e1a8a725c4750e7d392618191669c8f04ec10c82ca9c870eb42e74e4195860a5457e4e318dca0d9a716c479083538ae11785ee9c5316742e744b1896245726dfc01d00660ee238bc59d1b7d135e38b84d69c4f10442294d238116024406880db1fb108a614582d302b603c411449398d4a24e2690c73f1a4213da5c5cd2308b504c609891a103ad2e265c4863b0c7a18dc5c54ce38c96338a291c1630a452e265c48ca90c922e72710c5470a8a2a1a670c37b083d2e26320864317112e5667086430c7e2e52670cce10c8e2e7270fc15709ed386e2a3853b1539385e35d85a50d45384e34e8693045a17ca708c05b077537c635291329bdf1ae43514c99993215142a38a829bcb15345144c999932153455049418c72250446c487b8c8e1cd23ffc87b0ffd029e2b080a69bbf0e441c78c529b6f19141c88c869b5701741de4da7872236326b2c1011ac9363e3aa87bc8f471e8c3ff45998b321ab495a4d6d8ba617341d98d6c9b0f1aec17d4c878d52363a3e0c7c111ed2a3e25984d495032a046438a7d0a8a2a3a643c5470a9a321a540c5490a86152c5404d8580aa02d26bec29104e935ee07f80b48f471e8c26d4d799b1a21726b5c3830b4d357623a841a9ab71ae42f44d4fa27a16c26a4c475095d350635985f299df035c6774a09839a07245044d2b82d229d2691d2c908ea11724f6c9ed14d126b60e689ac827b15741d8813c9a4303840ab4d1f805e093268ec0e119dd337e31f8cde9a3712840714d13898e00d2688c6391a9d342e2b0881d0f263572682d1591a9134063d187fe99df093401992c899c70e9443b417d836e047c0be4cdf8c0621d265eccc10cb632f265fc6550cc632fa650c4c90d45327e26481531b0531f631c8c3698f704b43ed4c739ad6136a38dc71b22b930661d285d0874f0e9c22e4bc38766) (q (ReplayFast.packedGroup 6 0x1bcc75d422b83620b4c005923524de4a24007822a801700240058ffea5e706940d392eb9d5a0bbc75d52e9820a3b0c9748ebf020238140828ec301ca0d02974c4631d7d4b9e0ae92e382ae3ab22c7c4650b1d4b7e030810101c54b760c2817aa5af069c14087b4a5ab05ec75752d3810e0a1c91a52d19d720b8c7594dc39002370a965ceb905c63ab23a3c3c70baa176c75987470461494692880f708c202241118eb705064b0c3079234a58748bc8e5525187a23af402883cf22e536ce75b80f9050619dc6ff829904a23ad26c7c3571d71351e0f781f90595264e96185e10f7a46644b6406f81e601ba305c60b078d262e07c8679092d25c61718eb88f0b0f643bbc4710795182e6c7860a8ecf48743aac2df1d710cce04383328cdf36cc757460f83520694762856d89e63ab219cc3d912e100363c289930f0a175c1eb82830cee03e42318d2705320ca400683c70f7a48bc3aa87670faa182c307898b0cde351c24b854510f61cc441f87771aaa48d419c856d22ad003633b828301f21e1414c83290bae0f5c231800d07961ef491787550ece1f5491a860f0cde351c24b83390ada151492847858bae0f5c2318785245e0f2a963c1a30f8e3aba962c6f31d894b0e2f0836b08e20f32960c26b10054afe30992bb8c9a1772052c0a5033d49d616291671f5701640a14b61866a2b9a5afcb5f16c20cf45b24ecf81de49d221ec43d180d3b2e765825704a23b3a765cecb04aa3eaa802c55520093e3e95d8f8f085a3b0a95dc42f084a3b026afc2811abd36ee1b58dba9f93021c7e451fd884a47f24edcdff102209e2293c1bb0a4e46f24ecc9d913b54ab695892aca36f01148db52b58d3e0afc15e82b5056e0e1402f8034a567150c2a38a24a5634ac40e981cb143d4ac657e81c914514ab64df89b7039a2662955c103235d4a9e1958323149d4a961ec83d11d2d4a8e080807ca5431e2c1db529f803a00cc1de4c8b8a961534645529d897a37ba94bc64b252d4a6625a812d09a91e9e87d87a721dd4a5e2ae83af23053f26143920a9ea3095c12a8f509ca3193c8864e0d8d2a1a7c2f44ddd8c863772705c15d1f91032e2fa83db0195375606c8348910322046ea4e099c16394470482511c19394612a82571ca1252e34a894aa52b3ac42d68ebc9bdb0dc423483d3085a37b41e352458312075a733c4e70779393e3df92449c17382c727825b1ccd35b63258d6c9c6f192c2e541618aba0ebc0b08d769a7718ec2a68734985300c42658d3b1c6e14c2531cc290a8e298a54dc64d076a2a6a949c2791c3703f405a4cc59c362a8c2a08cc4a52318dc49c528f865a151c39a528d87222362945c31106cd4a1e31f86c28e7b1cf48e544bb887603fc23a84aa802b12ec00a422784fe089a038c73d00e11eb68ea87aca50b112469c47d981e61f620b3c0f902cd4a0e35d82fe9afb0c8c19890ef06aa08dc6be4529870214a49645281823600d293ecd8d14a50ba635185f303f60ba241cc01d10710ba6174822ea4f70ca41aa5277845e45dc15a82c4a4e7193410a8846a4e319342e64fe99fd200d2936c6e104ea36e2932c58303b1498e078827d0a1949860c7804101d2026c32482d0826304240d28130a4bf01546cb525da07e0dec03a525b867a0ab418c42058ee21ce410252598c96174a92bc119023a14ca92ac55f09d540460d181a9034e4042926d0a30bb64132923c27f0bb6483a801c087010a400a4b8c47112e149160d380f7257941b6354854b0e69419e7a4906d0bc243827a4c5d90bae419a771c187031e3b8a6eacebf03123d223b6c5f916a22d742fb8b568cf7375433d45f98bf22d3c2fe8b4a8bf317e43018b54813f010c12d876d013d0b9611a823105ca07ea920c02d077548fe01c80431cb148f623c852d12b948ee3b2874502693e367ca83d91f1917c60d285f0a47337dc12552338df60d92916c10f084148ae01c806c9707190c31f8b82a44f035407084aaa44b006c9124f31855a0c6a71bc1bb02f5388e7988e371c453b7604380851db9059e1418166a44b00c41dd4dd3834a374c0a5522382b23ae23b4c7690e6548867ad8f531ef23dec7c085ad0bb62d2a666c1031999487e2ce86110b9948760fb822ea407045c9018156a43705cc909c2b306020164163520f8e0a0f1c1bcc00d00260de2906c3ed0fe919be321863d0cdd48261bd8e2ca40f11cc2338584a403152c49c51fd88c2124a8fcc5a30bdd47de301863f1a9f1a9c36186811a9d47ce09f9166a3db11e420c51eb86860d7a8f3c30122cd4796193873490eb1a94193854d10e947861808bdca2b71b4c8ad51df80ba41aa6ccc43b1b311fc63f886730b0947765898b150ca62c5a8ecc5e10bb242e28e9c6411645474631b863b16492106358884122c1351e07c8d46a39711a49884f998216068c0b84f3182be057479847df8aa21f7a79ec0631f32057c0ae8f3ca38f151439a47ef88e207843f7496b8a8a25aa8e2c0ef03aa4a0403650d987aa43626eacdd50d81470e032806323831a7c34882fa9f3b3e7436044df8d46137c16551bf875221da890cdf704990436020810c93270a0c4c9499582b22652622c565188942f62aa90bc9a1b02c468650638df623525e1c64f1785236631c88d89aef192c6bb409f81d6027a4bbc0e912ed38e62a78e389edb15547b646ed8c9a) (ReplayFast.packedGroup 6 0xb72121c3f3095606ac75c810517a2301c32782a4835712ac2ac84ae82eb0bbc7ff40cd8352379a005c0730052008c0188ebf03563abc005845f08de11a42318ec51d823b0c296841909361232005cebf019a3acc2f0800b1d8a090c0ba8ead208606941bc40cd86963afc0ba8ead020e00bc0668e0507b2465c2ea83cb0f76450411782cf12761d52066c1ab1d5e049475f80310036008c014802f1a5208bc1188ff90bca3b1c066800d1d6d0d2e0058ec5048605d47568023005201cc761847701c606940818e0502ba002c76281ab1d5e3afc0ba8ead2086041c8dc896701120f547608ebd0a5a4452121c023005201cc07280f701c611dc7614225810e4bc475a400b80163acc0178225048626442ea82308487041c0ba8ead044a06cc821824324dd08960058eb3059e05d42b281ab1d5e049401784030465002e0ba8ead00160b4c1128eba80173afc2f081751d5a06cc82181071322002c9374225844a3adc03982cf069508960ba8ead03663afc821801b01ea11fc7028243257a1efc1129172848700bc12147058bc20de223fc0f5005e11fc121c087048511fe0ba8ead208606cc083815d23710de63828379079906ae75f847f1d6617840ba8ead00e638b40d580f513223adc1698ebb06970d2c75c41ab9d7e11c423f8eb30bc205d475681ab010a410c29292bd23321efc8c44e2d9d7e11c423f8eb30bc205d475681ab010a410c167921113233afc0ba8ead020e008c014807301ca03dc0718ec308ee11d476289911d8111fe8cb916f1d8e38b407b80f51d863adc23f83149c5b38b475f847102ea3ab40d580852086041c937516f82c605d42fa916f1c1a17a434e81269c5b00bc7165189a68e031a0bac07302ea3aec0a9834c92e313cc762431581de38120bac023005201cc0ba80e501ee038c76184772589090e1268eb482eb047c75781ad12e23acc0429043020e00c4017824d1d6a079c18a9189048618bc76092ff0a1a1d640ba850b226e4b128c4c0852086492497f91c892e325c48c45197805e08c28c4c02f045d410e821802f045e410c1478754a0873acc1428d1f1d69384e03992788b1f06a42c74dcb8572384c70b4d73836205746b98dcb0e3a47c49874dcb81ee01b41ec8ebe9ae706c40038003007a052c758875110221efc2ea87cf1d7d15b60d38eba8a533afc2b685d70a511fd632d87e28adb3afc1b58463079e0f1c91787d50fc619cc294c3f91d8d1206048807308f24b7c04884791d7e3af40398d291c0a15b42ea85e11d66204467b805f046a08c401792e90a521204756456d88c603dc68b815d0ad9179e2ea85db1d8e0fe43fa447f87ee041403e433f83520f6407b84710512021c3da871d067e11fc2f08eb31022372a23fc087051211c407b83d924610cfe07b92bd0f7e0f649984241854a093c23f8d2908f20c1476093070f6e49244598d730bce410c75a82890c5e103411e8241067e05ac75d8eaf0a560ba2821c4791d824c1c3df872707b203dc1308dcb988e3ac26b9cdff04621d3e75a81df0c170a2482143058baa1784759823505520a944ed864d0c320c1475c414f820601f20a6c76b092101ce75f860b1d66053c75681bd1d760a2c0398ec301ee053419c8e04829b1d3c0a6482987a22dda3a7c0731d86118c0a78ead036e3abc04281a10c163acc07b81bd1d760a2c91a922f044b0f3c1fc83ef1d8e20a475e414f80e63b0c07b8463034203541a08e05044a3aec0dc8eaf010a053c3a79235245e0f2c1e7807c8e9f182c1468eb2829f01cc761846301ee0d04702860b1d6603540a7422580e63b0c23180f7068238143058eb301aa0a2c115814f8bb635cc763407380e638141fa80731c0a053606a807c80e73afc0398ebb03723abc04280ef03823b140de8ead1b964bcc3058eb3034211bc0ee891b232e450475b82850e463ad499680c31d6101ce0398ec70c163acc0d080e101aa0a2c0a68ead036e06fc7578ec5010a03bc98082251d6e46240a787610e9d053e0d0814ea3130d3c5e84225a60203bc0398ec70342038406a8351044a1d3e0ed857f07e612ba112c14d1d5a03bc0db8eaf010a06fc762860b1d660a2c0d08761029f4c0c3da414d82ba182c75982d30342053c3a791990c163acc16981a10fe608948c480f11d623ad475b80c384c2332a039c0ef0186182c75981a11d7e176c1ed920f05163aec979814d235201ca979c1bd02ba3ab2061c0c325e63b14981c46f1d7d4bce3058eb3034206fc0e08ead128e3aea0a6c1a1037a06e40a68eaca52b03c4996460b8c16351e4b88d468c174bcc06a8d731a8e03547638ebf0bae182a3aac7551d75182e763912d019a01f402780511d6e0f3c75e9295199a0dac761867908c6182a979d2f31d5905366e5814ca5e738140ae80ef03424bfc97993030002000c01e920b1d620a0c1448eb725fa3ad2981c15d25e603bc0d0930300d600246fe5303a602068407792f30e1247ec757828f03723aea980c15d1d5a06f475d81bf25894bfe2388ebea5e70b3c6a3cd47045d3e3e90e80871d6938b6167822e8ecf09f49748eb68e9b0a3c75d82890ece3ad23a3d21d1d690336080912d25e63b1c00f8037009e014494a8ccd1d7a3b1c76183dd02023afc231836b0e8e1edc3dd873b0e9a0e5c2118f8f1c5a107c762850b01994bde1ec806e9fff)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26001828b1d7609fc75b8357050a030c75a4003a5fe01bc75683f11c0a05740378ead034a0024759822500de3ab400280e507e238148fd8003007a482c75882cf22ed00260378ead07e238140ae806f1d5a001407283f11c0a349c0698eb700120d3c062871d0e461c943a58789052e0a740d28ecf03b6190c3da8547065a02140c840c5800a03941f88e0500d6183c000814a801300240378ead018a06940a5c0d31d6e01bc75683f112363812062c06f1d5a001407283f11c0a02140628eaf0e1e46aa069c00900de3ab400280e507e238140d291ab1d720b3c1ab80d3010a19ba069c06f1d5a00140d280e507e2243c702400980de3ab400280e507e2381475d81b102ba00243f98eb2801300241f88e0501a600f48bb8eb081a700240378ead1d7606c41f88e05000a0394069800b00e64b9c8fd40d3801201bc7568ebb01a63acc169888c81a73e3c004c06f1d5a3aec0d8800501ca034c1f88e0500160b3c0ba8eb30366021c04480091d6a3b040fb82071d7a477c758815d029646a499642078366002400082cf00de3ab40d8800501ca0fc470282071d6e041476183df02ba37f40364207836602147578009059e01bc75683f11c0a002c039835125ba494a0d9c2cf00de3ab40d8800501ca1ed491a8761242a06cc0378ead036200141f88e05001601cc76181051d6e1fdc1a88eaf25ba3b3a0dac1ef1b8506ce1f882ef1c0905d60378ead1d7606c400280e507e2251c70240c384c20a8a037c00501860fc47028d2900de3acc1a586b909de07ec11792d100df001406181051d8613cc75f8ec508c606a4037828b1d72384c75d40c39d7e3adc6a38eb312e209fc23781a900df00140728704801b00fc1ef806e800b3afc3078005001a3acc13f80f508e21c12006c06500e600347618a391d823afc0068ec300ca01cc0ba8ec508ee33fc07180c31d6905d6002800b00e605d4141837108d2022407a9235245e0f3414180f507e23814236871d001601cc2ea88111d624cb41bc92e682eb06d40d992e2801b00140ba8ec7001a3afa0bac0051d7e05d42ea82830cee081c07a83f11c0a4bdc01b8007007e00f43e78ebd1d621ef42e381ef0f12086c1278298840f0fc4702871d23aa1e120bacebf000a0a441f88e0510223ac401e92f70e4a1e246d94005800a3ada061c62f116d001618a8ec71a52001412180c2818f12ac0d584af0c9e3532061c0051d7e0c140398ec3018e3b040618eb5011e33fc67b8eb302ea018c75683f11c0a069411e828b040d030e75f830507e2381476180c71d824c1c3de91990552090475982851226030c11e82cf258e3ab2120cebf060a0fc47028ec3018e3b0498387b7116600140398cf7011a0a24317840d1d5e08f40b5890c818f031c761417580e63cbc67f40c7800a01cc0488cf71d66031c75f40c388c603dc75c83571d7615b416992d32512244a002cebf000a030c7598175018e3b0a103cd8f1d75031e14680c682eb0fc470280ef08be037c06d80730ede11d41468ec51d8206a45d940c787e2381407b833881870a943748315060a117c76389db01863b0c063921d22ee09e2063c3f11c0a03bc374822d06f2345c75e83e9088a129c2ab83b70b8e4652061c3151d8e0fc470282411d8a0cfc75a82ef2439001675f83f11c0a030c7618d29000a3b0423c8ec5067e3ad44b082a9180e3ae2002c45f1d7e0c141f88e0501863b0c1ec80f7000a1c2c0638eb3062a3b1c1fe824108f5030e18a830508be037c06d8ec707e238140398d2917a21dbc23a82a51d8a3b04061803f007a3af475883e90b8e09b46d286208187093c5e881751d66081c75880c31d6a18bc3e6420792da0f94103417586e20fc470283cd0f6e1eec924914107ee0b3c0da8175261e3ab21fbc22f243a1d3a103c371049e34a44b681e10fde1dc410383cf249216a4310860b1b4a099475a4305862a3b1c1828ebe862b11fc18a80631d5a0fc48738e04862b17d418a85ed062a20f42fa83f11c0a01cc67b845f1d7e38341fb8ec308ea11dc3a68ec11d8a100c8bb8eb101de1202201c3f11c0a02241ed81b501de48c21fbc3f11c0a0f6c41e800b1a5203dc2408eb122ee07bc35d8dc31d7a1d5401f87bf0e4e01ba18ac83d07e2381418a8eb30806204475883f71d7e12061f88e0507b600f422f8d24862b0fc4702828d062a3afc23883db12310fde18a83f187e23b1c1fb847f8bae3afa1fbc3f7199a3b0a1fbcebf07e23b1c0068eb725463afc1f88ec7001a3adc1eb867301ee0fbc75e87550a5248bc76287d5090247f476043f19d7e0fdc75b8283029e3b0c07b83f11d5a069423183f91042488c8578ebd07a2227491a922f08fe1d542f38eb290430fe44dc814f1d860fe41e890af1d790fde9518d071d7a053c7618ebf0a52494476284811d810fc61f88ec3029f0fdc0a743f1801601cc1f881a903463b147578ebf24a23b04296916887e325c41f88eb71a0e3af4080852900f90fc675f88211d7a01441f8482188c60a0c07b83d106d613cc76285831d72002c03991931d760f141a887bb245e1d2c91a81d9010a061496a475588c60f44410447f88c625948b98ebd003a0f441b582310baa0f1a0dac1b3036a4baa201c073069633da1bcc15d25950d2e11a81051d860bbe75c82cf05c60b7c7568d731d750b760ab84ef09ea) (ReplayFast.packedGroup 6 0x459c1638d09201a061c8d2834f06a20d1485241239a12048c06e855318523f620f9c399135901ae01d80ef02be01aa038c3d500e1002e3e38f7502be459c7a280631eea4034085808500760b1c15b82cd03e60614097874104aa039407380f11e26422402a826b00164bf401a905520f20da437f42559eea00ec0c2900d021604bc32e8723058e0b340368069205a07cc02e821b216a171c1ed90c0826b25f458840eb821203ac0208ddb025e1d14396809b04aa48e483c4069859a0f3c109806922e63a12034c069058e0b3410991671e8a3f641b482b7079e369c1068135099e08547ba803b216a0f54856906b076e42ec21181711a1e40347ba810b030e2ea409790bf0e821eac3054da79eea101c0af8e84826b0f3c7ba91731d0a057c1e791731d0a00ec6d3813502660614084810b1f9e343c8064da78cba1c8c1e791731d0a00ec077806a9b43021c13e923493b30414257407196ee00fc038468b837611e48b5803126411296353863f23c90c6e3ca86d506361a2c25248b78c7e22da418c9d910391d8e00c92408acf184c423451f8ad2147a198c331055a43ec38c881d104e05640d48109132a1e543d4921521de3cc41aa8765010e09f40c3883101ea1d8c2b381d69b33022c1394a4582a6049a28fc1690a82147a3a4c749066a0cf452249d98f26219a41dc1270ee51a1619a8731107649ac34289d894cf0aa41394a6394c6152c2a18a669b232c7c31f8b2498fb0d4478e81eb1fad30e663e8c389b1f310431c8c489417282c5098639142d282e31f863714210a1e1458287208d259e4b38c39154607245054d7b866a1c6a6bac5730b2935ce2798d0f1b3d35a634a869b0d4244826b1c6030c122fb41938a748e5f1cbc29b4123824606026acc33d22c1261e0d18986921f19144874d478a7a4a6223dc5ff08f534a61eb92a49853104c61449db810e498a0d6c02f13b505be0d6816e9a4f11a48d1482988c620a2692c64f22b5344e133916299ff013c0b94cf78aba3a9a676d1db213133ae045923699d3039c9154ce58d7247e266ec4751b31325e0c38f98979715446ac4bb387ea4aaa589c0831db92c460db918a961703fc9424a7385663972526c6ad1ec10f0e1e883c2946b119c73d47c18c8a1f0210fc159043d276e00d8f8291ef152447b49d98646434a4d6c553201123c636988f082ab1af40aa49918a8a358a4c7c2b91c2d262602c9164930f03a4922492787a636ea349c693124d25c66d090b492db4b342db496792ce072c0e98a6a92cf26b44f749618a8a0e4493e49478b521862335c445180d1436335850c840308b410048d18a86234249dc6a91ad1246e3fc85970b5d24661c38e68921f15246d3490d825a3e7245cc2ad21bd22de195870c911b2234675866319d9223632a865b19d1214e7058e7e90a3154c32584130742116a102c1e104b6010c102484b85fa055a422c57b2009208635386a918b51fde2d2824c8fe708547cf47ef80b6399a392c7251d963b323e7c59d1bdd1f3622582fa8f7b45e415247bb9f6a057472d478986062f723c2c6cb0dd51dc6159903a8edf0ab440b449388c6124a3b4c045072a1da404e4767866a37c42c0871a8d131a247aa434188c60d023aec1a503ad0ffe0ae81a507fd1d6637c8c968e9f0e9492c451fa2ae20fc3ca86d50a3e0c6a3a6c747146e0c8c51a474786520c94526431588f20c521e0c6a907811cbe0bd8181037614c2337c2af1fbd0e2e337838b163d1c960498ecb1f52096c7de470f803a00bc0a1470b805e00cc6df8d6d07790e2e585866f07162c42384c13b026e1dca382c05b167119be4298b0a8c1f11742a992c908a9182e2358dce8c0f047468945fb8566441476945e79ac2085411e456d842a3eba2abc0531af514a602980b484871ba41218d91059512067ec903f0d4511fe23f85f70bfe2c4223fcb130c0a2d2a23dc5fb169d002600488b908f6181c3008cdc88f722e467285a911723d32236cdbb08e24812206c02f0036086a203c04f22e5100e193893887ef35842e743f19fb20b2a1f4c98f0b9d0f961c881d087630ec442243cd8b3a184c72143798dce11721a5d21323c10cfe109833982760b2a199c2b3058a3604109815300690c66341854b1ad10c561bd92c8860b0a5493d42ef8a9629ca128c47508761cfa061c0c31e123bbc1288f0285431b941b0429d893e44a20dac06503690a66142833284c30414891424387460ed42748fae84830adc09b8d88847b19342e8422584720ab419e83250631081e809833d02c635d438d41f7870e467a0d9c32910f506461098141059505fe01a90f7073e49520bac0ff016505c63278f9282971a7c34882f681a7110467040c593b20cdc19e89e0800f119407684290a3205c43ae875902fe1cbc20380070139030e061907304ae40a2061c25b04aa4092039c6e7033d01be07b8bca801745dc8f382a08013212c4c388511905001607783408007002c16780091d6601bc7568003000a1d9c3a3400b8006002c1418eb68017000c0378ead000a002c3b38eb48017031475d80091d6601bc75683f11c0a057400280e5001601cc0fb80c31d5e1c2401e92ed1d61031614780028187378412591690aaa0292004ceb900de3ab41f88e0502ba001407280091d624cb438f873900060a2c75d827f1d6e0d5c151824f1311)) (q (ReplayFast.packedGroup 6 0x74c453467b89fe226a04ac13f012a495233ac47d0cf519be2a091e487930f2475490d921c5133634f86950d361a843ad85ee88db017467a43c9915234a474f4005988a3a9487490e1000a3fba1c0d015030e3e221a8c3511e9621945a7435196ba218458c4345877a0ee4325884685b7029420342af885e01141e8836b0eaa1eb41cb41518106022477340cd8b060332091cf090312401a052c04f22ee2044188815102e60c4c3a2804f014a45dc896881105820b0c18886bb0246051417c86e5239905461fc889e814b07bc11880a523ce45da052d177055e07bc1fc831105b6054415e8123028a013c10180610d760c0c896831301a225dc1a882ed09fe1a742ce87470fee360c0b98163079209dc2b28345014a18d41c08ab3154e1224545438199220e045378c2f17ce309c6218c4b064e1f021c0c46d06561a141c0446d8d4e1aa465d438197f6300c60a87c118390d4615781ef07de0c4415e804f00c243dc24086a30fee0f221a2c64f06220c4c3a242db809e0d140b984cd055e07bc15e8123028a01841889177225a0c4c068866f05b61d1c17642db80c2013c0f783ef02460abc8fa83f9057a05441889177062644b406880d502e619bc33a80e501ae1aec167824f0baa0f3c1c082db0fee0f240528cf1237a1594285846d06a21c6a3a1c0870106022477f435188ce07ac1a881590f4a3be2236c003010611b47bd8f811ef237b47be446d83620d447b58f6f1ed20a3c23642db83060b6a33ac10717510d161a29176899b13fc0a882af03de0fbc1fc82bd0246013c03092f122ee1aec188912d0626034407283c9033e12044bb81ef25e2051433a8a63059e1c5c2fd8173020e09dc6c1863508ce133233ac6990d3a0bb2266c5651be21c6c53681b1051e195448e926e890343dc27543c987de1ba489c887719fd0546027912d020603448bb86bb059e0abc0f783ef07f20af42ea8123079e01844bb82ed0b3a1dcc0b98107034a05443a887bf09023e141e48f8a8903093c027912d020645dc1678313062205140f58f2d0cea3c1a176ce531fd10b6e2409168855f0b1c159917683071b4c3518125899a132c01a4123809e07bc1889177225a0c4c06888110d7604943a182ed0306184c2f28173058e19bc7488122830745dc1768743009e44b440886bb01a207bc03082c7022e00d44bb8e90824b140c1f78313009e44b40818061062245dc06880d71022060c16d914910761aec0f7897707020abc22a8203164e26b40928ba99d2200d24d6c6bb0d461c5c2cb8b1f1b223a8c592438183de0e04126841b19c605cc327827687030e04882483b80c2013c89680d1102245dc0c182db05861d1c8a4860e8e8f1a7441d466f8dc21d12240c031024a1202157c2af0cde1d1c76a4183830645248bb82b3009e44b440880d100c226b43b98119058d26b68bb88110c1f1aec2f441838c1e45dc02788110d760c441f7834502e6093c159916705f208740c185a3229217a23a3c42f1fd9060e8bb804f225a204435d810301ca035c0688313062207bc09185e51fca3fcc7e38ed91f4e1d1c02281a308ce0a0c0c1460fa2ee013c89688110d76040c07280d701a20c4c18883ef079e01842fa8e0d0bd226b416385a30ee61d1c09b860e8e8f108c157841b1fbe10bc76a460f8bea45dc027912d10221aec08180e501ae0c4c18883ef079e0d142f481730b4626b43a38ba90c9e183a5d4cba90afe4ab23a3c31306221d1a4d6ced7010626b25d4c46709221f549178ba90cf22c144ff81c915112ea67e189271f8126b67e28fe71f463f8414181a308d925f6327829c92ef1a5c2f4480f96ba2b3414a8b068ceb19d4167824f23ce0c4c8b391f518fa2c12247c48f0f6d125e2338677092d1e960d88fc88e8f0d9c3728745a5e209da3a1c2e322ed1c1e2278d38850b15146f241e783ce0a1411f46ff992e451c03543458c26227a185c4cd024d033623080f7019a203a12ac1b91a110636078828308e247ea0b7c0d501c212ba097d07f0c5e4352091c061009a4a02075c38b216101a67a8800280173dd400580eb1a1e4034085808522ce0b341638f45056e01a4844924f25fa45dc789907920aa079c091933902ad048e0208063049e084c7ec83690e0e1cb44bb4069858e0adc075916700d242940de815680d30b347ba800b01d6343c806806902463c4c0c6816f048e41e2034c2c7056e0b348b3800b01d6343c8068f75042601a40ab80d5225a1d0c74241238016015412a80b281d73dd47e781590016459c16682c70d421a540758f130116015412a80b5024640340c3899881d706940ac81091bb201040c780e9025e46941a28745069e1cb43b2809b013a49840eb824f0e8e151407587a480173dd40c29167059a0b1c15b830b1f9e05640058f130cba01041a290a480170c4c005430b80160c4c09ac135032d002e1669167030a3dd4742803b02be0c2c852834500163f3a1a2c109025e1d048f88cfb22ee4152185c2c7056e0b3432e830b068919760cb819f0aaa41da1a2d167068d0c2e185916706ce1b9c95b8198861709ac8c842559eea035407e80fb21123a1401d815f04aa06148b38cfd069a429212acf7501f63a140af803b01fa422412a8fcf1a1e40340858187025e1974391830a84ab3dd407d8e8502be00ec07e908901ca03540d28f750212) (q (ReplayFast.packedGroup 6 0xcf446e85650db2207c40e86db1b1a0c9419186d30caa307c6ef8b8502db394432786fb0d0105ae0c286d3175a148c5b184b90df605ac5de406380c605b45e08bf314f60cf419388b882db0d442c2806305de20840b686af0d0a0ab4361881f067a20743ca8f3114e218fc62f851718cd1a165f6928717e1161603186850b0a358c1938a788d0b018c3428731864e29e432a8a768d0b018c2d586af0d8220743c98be9149e2fac6a389e28b572e841938a4680c70d444108bb700c6318463c8c8317822fcc63486b10c7e0ab425a853d0e621a342cd8c8080c72edc03145178a2e23720b6cbbf17761ffc5c140639042309c35786c100c605b419e86af0d8220743ca88211e6216ac62f8c59134a143c66f45ab855a1abc41089a50a2e319c32a8c648a2f1b0440e8793106614f428b85ab205d05b65f48bf102da2faa031c81d0daa1e4c62d8c630a7a12d44338833205e018c0948387033a1a12613c821177e2eec3ff8cde976f2edc5f7cc830caa32025dbc81f176a20745db8bb9161a2fbc60ecc5f0caa31725f7c821103e207435783250f261b6c36c8d8d096a219c1c3876f0252166c1c5881d0daa2e140cec56103392ee65f8865517dd2ede36a87930db61b645db8ba11772148c6c68325096a219c2b0838716c604a40ce4bb598ee195463a4a719a56318a177c2ef183a29c245cc82118c231e46418bc117e631a453d82ef0c7e22e25c1c63f205d1ffe5db853d1771018e362881d1042018c39a87ff18b246d46264523976e2efc2918bb48d0b1a145c18c76983b152c2a08c588be300f42f84bd78a8e1b0a261c4bd14c51306275851109861304109820d00691fa695387e917ad1f76416863718e9018e03187dd18a130560cf80571b5d300e6018c15085210947864c15a15610bc7884c039e2642ec21690ac97f7365c83b819a975314fc49c4ab38f8e06622c2c58517e51d1e0dc874711aa113476d4a8b83720662539c70f0595120601c91c4817303f405c4017802e12020c1c0170305049600b812485db005c1764989802e26222b6c0170ad90fde00b83f687e3005c1f845e7802e179a385c0170e150cce00b83328c0f005c3034773802e1dca531c0171e451c2600b87088487005c12145fb802e17ea51cc0171471297e00b8dc294a7005c8ef417f802e05fa4ecc0171ff126b600b8d6092ef005c95a4961802e46ea4a9c0171fc522fe00b906a915b005c53948a9802e4342453c0171939228e00b8fb68ee3005c3b848a1802e3f6244dc0171f61126e00b849a9123005c7d7488b802e3eea443c0171a3521c600b8d6c90bb005c6a14857802e4442429c0172225038e00b80e2893b005c24e4035802e00d2424c01721ed05ae46c8e15070e080c0b5482d8c7218fc63f47ff8a7a152462747e986460c9c52f47dd8c8a18e4629475185121ed23a3d22711a91a4e2598c7f0b361dba341c46509211a060588553103a342c3fc8d8d09661a1c1c385310b6212dc208820313b209ea291c6030db60e441fe86810d061ffc4a941d18a920e443a886810d061ffc0e843fd921e294a0cec0b11a1a06741fe85228d0b191c31c8b8485df14f4177467b82d2351c3ee8f308c530aac162458597da180c5f844b996c6394452343958c9e02c413c435b977e180c5e0416d8a7a337a0b5c4b71a1a1e940828d4882931abc36140df8252459a06ec16b02da473a032c90f10b9018e320864518ed01860e689f6804f010c12b81e301364b3c3f54025802e04ec7ee40178292005a011c36b0729005e42b87471116037c342806300c2005c011835b1152214a011c68501ba0d341b14017917e1d1c44586af00ca04a433d88a7113643ec27d88a10fb6228c01180170286155440e87930a861354259879501be1a140128c07112226941038565110e009c7e543738aca2692032c67b117e226c1e7885701be1a1445384fb114212e41ae835700ca1a5435c84f105963cf42b488a306e6072c4384373804a15543f486eb0b8a1862032c747111643ec40e87930d5e2124031858500ca159427b84c512c101962a1806500c60184258815f02b238d471f8e3b06e6118c1458e4e8b0b43ec40e87930a86018c26a84b309ee159434941c7842a193431440df913619ec45388bf01be11f434283f312ee0c0444586af09f622842a184b10aca1fa206fc67b01bd059e325825281bf226c27d88bf1136037c1f68685105a215c180888b21f620943d9881d0f2621241c388a7069e018c03088a10a86136c09487e90aca16140e381668fd3364c3f488ac905b226c06f8387114e22fc27d874710ae2284445854321f620743c9882d09b5037e45f889b00c2037c1fd49778e8e1a1406e88fd869a0d7a06fc7470bea018c06f84c512ee159427b86b9115b23f445647478d0a0c043a3497791161a4e4d2889081bf229c06f80dd0afa364c349881f12c3228c40d90fd11164614454c33d1121059e90381671c45225e32291b490ef1bec1b348658c8224f2288c5110595218609f8d570d424952013c0df004e193c20d46938d0a0094032806306021a4c80b483b86b21baa1b9c8290f5a0dcc26947c182860b2a3dfc32720d91a1634288568f5b118c1e245118d4213aa00ac51100291e96058864f04f51d4632289608e8f018c03291c30d26009480b47458352075a342c8970cf6) (ReplayFast.packedGroup 6 0x1d3e5cd8aa50d5e2ed43a78a85950a24e23a7caa50d5e2eec5f68517107a17d435f8bb51272152459283a51c6e1d3c32586970b3e094c60f4bbb98be31745da8bed0d562eec5d68ce3150624e25ddc6ab18ba2ed45dd920117352eee62e8bb517da338c5418df0976b2fb42fa8c61176a2eec10a874e98c3338c9398b8898bb317462fc4fb17d931763558a311666152c49c8681169d0f3610c83cc9527150464248219526322c4104bf397e62a542a48a8697e7152c2a68c8c95072fcc5414b6b8c6e474a552c51715bd2a465488a970a8e32d2548c5430a962a92541cc8f0a9a2a5a3ffc7ff06520c8c5b547f195061fc45484a9399162a4a62dca230c7628ba3e0c0330062007c10d87c0875704fc04a82c707370eac1cd88a098b314dc2628f6d1c3d315616282cd02762282629c0250595314601288a1058d0a161428b1d0a8e288a541c54b0a922a0a627c2c5058e10347d54a73856a29ca5c1ce2115452dee5c1854b16f5313635c8d6e98972c8c2a68a2e97e32fc49598b2a97db2fb43044b21945a15345904c4396a62b6c5638aef17d62c02422c84504e9310620380ce987708444244c358c9e2e8a5d4cc25175230d2614cc29151214fc54f4c298a9a150464a46cd87460ad42d540cb81961b3474783dd1d35309e7418e8507b642d2610c0ff1b09307e18488a297db2fb45f2c59d0bea356a5b7cbe506460ca45b74be596fe0c945f2488995962b7c4448af2983b28c41968aca970f335c61d8bcd17222fac6074b85970a31fc31e8b86970b18dc3218b8497e7152c2a48a8897e3152c2a18a2886372d145788a2f06362cea5f7c327064a28625f6c6bf06a12fae11c87a697d317d42664be18c9a08542e94bc1874238da5dfc27904ea03f42944bbd8236050a5ddca770bfa29e202ac05500b2067a5dcc035135a394a5ccc32906462ada53bcb9914ed2ed65da85fd23a22d625dacbb519ce18ec653469387461a4a5dbc1250a612e6631b86431731275650b863d13a92ed631b864119492eb651885fd14592e862a48c9497372cbc2fe8b3297072c6c2a68a2496f715245114b638c9a3e5a546c83d0bea173c1f4882d8b3e20b228bc51715192b4e194832515c12a3621386550bfa2d4a542ca7b0bfa2d0c2a18b2e94f72d1c2a18b3294f343d45654a7799ce18f45cd4a758b4208c2304c6090d7e21a2304c6090c022d52538c3251571029605285ce949f300c58446938b3a0ed434945178bea227c28b4a479bea0d9a4f1c3af0a1123be5738325157d15b62d5856c917316ac27543d791020f6c1eb91871c5d21ee2fa92728fbb1f742a1854516351f763ee8b2a908b361413b483f90ae167c3b8482d8b4216aa410c54915091ffe5bd832517c1189e19586268e9b19148e3465d8e9a1974193832d16c91ff6019801f04351fc62a68c888fbf12f427b472f8fbe11e425f4537898a211225fc4bf0aa21cbc08c85368fbb150c2a48b1c8ef71b4c25f86a28e630594676469390922762052c0a507f516ae0a085aa8cbb0cac3a640ab803602ac32e46699a7646d454644b18d5614ec2b484b08a2f1afc3b686bf0a2e13fc1a845178a2e180c5a389c70cd2072c51846698bea1a4c35e883d0cd11a4e28b8603168e2c1428b86030d0b074c4e346818c722d622fccaf305de2b2a28bc6bf06a213fc28b45ab827200d228bcb410d7e1db42d58517107a17d435d85f9188219a68f387090bd117e60e98a12861708b489a417982f20c2a2d5c517107a0acc2fc85ab15fe0c048f391f302521c24596854311e22cdc2b488670f261fc22d5c1d31381161629d86ab0ad219cc2584523824a17ea28bcb411456145c0e58a128a2f28ac2a386a50a2e2bb48f2881d1acd147e1a180e28a2f18dc5a6450f865641b2263c4c714c512e608c814282630564098431b864e0cf48c2856902d20c6c41f435b842600d2198c3270a3d0c86369854f1a990bbe192887a85af1abc4d28331035211cc33481cf0fb615c20b6c0b10ac2066a0b5c33d21fa49ac8b0856502d63cc2031c063163105ae0b187de80c70d44569806315c605ac0b6833d103e237440e881b0aca1e5487e84f9255e31bc0b191850fbe319a0b6c6af02da18fc36086c3103a1e5419e88dd0caa4abc2b2850f02c61f7c632423f8dfa44320b6c35117760cf440f88dd103a206c2b284f90f2a43f463592af230a058c3ef8c6282d705b4031816b0db22ed45718325162e0cf41568ff5027e180c40f88dd0caa207440d86610aca1fe43ca90fd05ae319425f87df179649540b1837b070e0c842db896d03c608fc450877b006e1ff216bd18509f231b20b5c063177623bc5d0835b0b561aac192855f16c604fc260838712822ef2031cbef06a2018c0b5881f103a0b5c60e881f103a0bbc53c882d20d90bbe40f881d0c7e19548368a7685af316c63b8a750fba41b2031c35100c50a6619e82ad0d5643ec40e881b104e26940d4879522be1ea4239925b05ae4b6c07a829880c72ee4031855502d620845da82ef177e1aac40f833d103a23743ca8565255e058c349853285df207c40d90fd103a1e542aa82ef067a4abc8b081630aca367a177c655177905ae0b5816d8e622ee20b5cbef06a2018c5dc8bb5183a207c40e87f90d560c9419186db0db21b4c1fe816b067a23742b282ef18422e1c0b68c5485df)))) (q (q (ReplayFast.packedGroup 6 0xeae357836f937a0ff44dd42ab814a26d435786c1103a1fe470a82030d7e0c247d082c50556195431c86af0d822074403801512722dbc50483aa802b1abc360881d0ff22364352859b102e0dbc70a8049100e355440d84d1002a30024dacaff014a1abc360881d0ff2385410186bf06123e8416282ab0d8220743fc88d9070e3854101859b0c72201c40d8b7315f22b8455084d117d9056e95680a50d5e1b0440e87f90d7e0c245f7815b141627444da4a1396d6284a4dac9bf137a2f2419189b493a33e841018e151381056e35f80a502b627421d5c32317060ff45fc415b8612157c7d0813f0756101c55986211d123f440ad8f7693a32fbc35f80a50d5e1b0440e88070ff2206c1848c1f172a27445cc859b1c2a23646aa81490406012429c8cb11a7a0aac62a84d106d200545734c1f8d5e307c0e98b40983f1b0440e88070c7228243ee893906462b9c1fe8ae497df1afc05286af06121b0440e88070ff22bfc57e8e1504063e8457c8b7315c2150c5048bed85de2ae25ecc3a3114127964da8beb1365274605286af0d8220743ca89d113ca2bb25c7c4b7117e05c2236cfa1027e11b404a4b879ad209d25b9caf907fa2bda20ac0a50d5e1b0441387a910461c5420a8a1716cf07245584adb95b62aa24eacc1107fa2fda430c63d0c6e2dfa3d3c6af014a2e1c4308bc903a627523b7c6370c76309211dc32306522d9a08acb73064a2f6200ad0fb103a1e5435786a520321e9c11d876f022a00524f2cbeb03a62e3a4e8c9d112c627925f4d2ab17cb0f547444a098c7228224a9ce730c9a254a441c2cd1b9a04a41c3888292a7173434f8952941334042cd894113db080c1c38aa092a7391c4a941619aee4a5c0b048e791ce2e246bb8161905a0582376c8950bce08f434f81908adb39cc32691590dda174c1da856c935726ac50489ed186d22b634c88ac87631a841d84bdf8d7e018a24bc0f9092d1c2e015870a96eb03dc5ba434181de0d02438cbc110e1226e44d89839fea260a1d5cff507552f6e3098c4c837306e48de41ad806206b25e6c6e320e92f062cf8bc082a302140a849778dc2465233ec6a112ed0c6633e83189793150c3614bbb856649d2456c69d11591c2e00e870a8f0f03d496b406f835201ba115c28b0455001e0d7800681e303c43c34b75835249922f3ce730bcd228e4518c5495430e547ab8d0c94d3259c31c89ab141227b461c49ab94d226ac0e98aa096db42c485c83d121812da602d8b9e94b32da4196832514b12da65b683271479267e4cf8b75064a2f6a4cfc32906462da24cec99f06560c8c4ce49e1864630340e989e6933f267c19389e091373fd444d4b7d97362df41928be297370ca41918b6c971b2e345be832d14d52e36194832b1479298652883fd121129465288bd9064e298259bcb3717c60c9c5354b8398020c8c6164b3786560c8c52c4a5186560c8c5284adb814a2a1c1fe8a9495b3007c057805b171519d632780af00b609ec22e82910ce92b3e86d90e507aa3aaa552d0c91d1a0f54862453f8d420afc29f472f8d3e1a542f944bf897e106c0708d9d0e5d2a3e0c88e628d1b1a8c40084e1234107de0fb809489a31a942cd894109a21a32546cbbb179129c65c88cd7179a08946074861985a2f246608b8d17d630021cdcff510c20e6c6ab4a478da63e942628a6293a732cc2a38a94882b029420a90f1147a07244e9491980ea23be18a84f690f712bc22a46818d4214fe67b83b1856a16ac1d888a0882b19dc73743fb87f62a7429f8a8687f715042a68c9286e738845c1854d193502965f6868106e602941fd864d0bea08542e685d30d3e0e1c1d48d89025221ec5528415173521ee28b85fd15b62cbc20ac6af11050fee1b9887b014b1a04052917b064a2bcc052868122f60c942fe8aee814b2fb427f851717da0dcc5f48a710d021b6c2fa80a511de0fec87d881d0f2610541088e2912320b2a20ac3730a2e17d45d643fb959e0c9455a438597de28741968ab6814b0f34671859d107a17d41d491bf151a1b9437482111092005c2d582c3070a029420a8a4725160fea538c3730a2e17d435f8309038e1a045cc8a7115c1295e2ad8d190232066a441c6db18e50dce60f8373154a0dcc56c419d870e06722c2c88314ae0cac5ef43738d7e1db42c290fb103a1a045f686b90a2e1abc2fa86a515e60c941938acb146213ec5998a8f06e62cf2547c4cd0d721e4c43384b502521dbc1658597041a38aa2c2c60316821a0457686b90c06145c1938a2b0b0a2cdc1b9c37318b12a1654786a291070c8c1938a688d03145c44186810bfa2b6c5f28a84814b167472580a50bd92b66301851715b12dae32a8a109107220c542c6810c0619545a6488398be2fb45428ce3183e1f745f686810bfa2dac4414bad845e3132542c6810bfa2fb45b58c1f16861abc41e8a8512720ea42a3898317592dae31b8b5319c62daa5d0c53d17412eee6608b8d044a3002340cbed09f61a024c1c13f10c2495410c8c3a8e9f15cc62c457188e615c239bc98d1aaa260a340cbbb0a2e20f42fa86bf0e9e2ccc3b68aa50d5e307c5a3854321f61cdc49c8b950d0202c468584b3096a332435c86d3217a13343518a630e12084c1654c1f89fe2fb239bcaa50d5e238c39b8b24976b09ac6d6474f8d562fb43a78ce3176a24e459285491665) (ReplayFast.packedGroup 6 0x2e1455dcb0915762c64510854d13f30cb4817425984b20f5487c49f393f227cc24489f68cdf19bc5184a0d87d205041fb466f8d4a2cf43378af285a739141698e6493ff485c4e249fb93fe283424389fa94fb2e3472d47759c7a29f43ba4ba1819647725cdd24f06cd1dd63ba8e3e8f7b22843de49ff890a122c4ff49af89d20e7c69185aa93470f7403145d98aba116a2ebc5d90bae41421f0d109236109661f083d5203609647934865935e26c44d1848710c92e661178d40971b41441ec9054970f032c0314b838c86100a5bcc3070df20d9a1c7c38f13652dce02d8bbc8f830afc02d87c107792dae02d83bc871f2b145648a19071e2afa21bc43722792da602c913b0d4626242cf821a86370c6c56e4aab814a2d6a52cca59205d0d7e555835e967f3a641de4afb88ba1cfa559c031003e050a227c23d0c9a113c6a64a8582520afc542444fa32a015c2278e1b170e305a555c16f06992a8e913834c812f129c04b8414953b0e14361412f94d604bc1ea89e0952700ec01c8002879339d41e88e768197032c1e44a7d87be0f547f34a6d80b601741664a6b9d4a18bc738475f86021d7a509c4e705952786870862f210114464748407215e14421f1c6670c5a0f4431843dd93c2284c1f183dd1d01284e74483df216128166138a1292e325c45028db51d0907de273839f03ed298647484070599294e3258ba2919f035c4674a139d1243041ec90b891c31a7c2d185a50f7b16ac1634401964e100459f45ff8bfe2d5a3d1c6fb0f790e3e2a5812d071e1e8c4704a09890a32aa502d0a907a23a024f6c2c5058e016489545af960616bc5ad49e580b61fbc01881428b5f2d6427e85ae93c3430474283e12159276637c87bc91a328bc1938af08b5f276459886f9060e16bc3bcc7bd0e43373410a85f596d20b322d7cb150a021be418391550bea1ef45a688c70c7e0e3c3bc8d250e4216ba3bcc4a7076e42b4245848719351c863bc832715461c8454e4779981a3024390c56911a116be35487210ef20e3c2d78687190d1ef61b387bd06c5276618391e123ce0acc35b8bbb22fa4524387811d022e033c17d86a313a7179411849d1894e002a4e6ccaf0a822a5a4dac6d30aaa4512334c6db0cd22a4c53e499d944e14f451249639b821dcc4ec4925a2420e520f8c7a5111e12dc0b881f11a3e294a18cc3190d85243e32a866317a5231e4e985430a962a8a448c08f011643fa419c7f90f2616bc34384d8833b219c41981290339220e047808b04f121860258e5a902f085432782cb102e1a7c9344817842a39cc16583f10d3e2f0a3f9c59b128227b470a47bf8c262eb2334c63b0cd11e9e8758511076a22423b7c04b1a0e09ea340c2151ce63734162839d075a2282314c20d07e110565e0885710e10ec632585dd24b107de1d882c682d718f431d89cc829308541d486ec802b005456e8015138a00540fb8149171a10543144149802a07dc0a481c9145d05260fb80a50d5e1b0440e8793002a1afc1848a6b166e2f8c0a48c2b0a9604b426d83871b9a30fc7a18c488293247c35f816b029230fa0b5c0a50d5e1b0440d881d14d61a94624863f0cde05ac61942998d020b1a0fbc0150c5207dc5cd80a50d5e1b0441387a915922d64578829522e107de31480a50d5e1b0441387a9103a1e4c3ca80150d7e0c240fb864d1ce6025410a87f31b9a228c6be8129070e0e845ff8bf70a92136a0fbc0150c5207dc14c4675969a18fc5ac429996b2196c14c8af083ef005431480a50d5e1b0440e87f90d7e0c2436c81f70cea2d3400a8b310162193c36d86d9103a02946c688c7070e2f7c14e89e08ceb1afc1848015014a1abc360881d0ff21b640fb8b4d014a005435786c10cea20720fbc0a503ee2d3233acb31121e2c8a314c01516050aae04a846c83ef07dc7d04015802a195456f4015a42e195400a41f983962de200acb05002a0724518415b8b3a4a720a4c2150fe6373436682c4802b19540fc80a50d5e1b0440e8795002a2b2c4b18af2802b07e40ad8149002a029435786c1104e1ea440e87930f2a1afc184864d1ce608543f98dcd11460b146be8129070e0e8434a8c0109b61d3c5d041f98292056c0fc86af160a2be455c82ab0d721d3c5708afb064a14f494842ab8ca62c020fcc6550d7e00540ad81490d5e0c246168925042a373445182c511060e8434a876f0e9e2ea20adc149055600540ad86290d7e142435f81f90ca6310a314cb6f0f4d0aae0a48015014a1abc0ad886105550eae20388e91f3d07e63098bdb175a07e416bc21119610aae57e8af915722b841928bc882b71afc1848e731b9a228c1ce85088293005435f8309012b02547fa83a31145005600a82ab14262bfc32a81c91555005615580a50d5e1b0440e87f90d7e0c2431c8e150406205c00a89b7133a052429c815b075619d44f2415b940a143c4d74015902e029435786c1103a1fe470a82030c720aac0ad86bf06120b5c00a87bf252214e43578b7b0cea072450e8beb1431005635786c1103a1fe470a82030c7229b40a4862900290b5e40b80a50d5e1b0440e863905560b5a33ac6bf0cea3e7a3dfc6bf0cba29847cf85590ceb19d45cf42d7943e2b843df8af885570aac5098655102e0aac4da815b0afe029435786c1103a201c39b8cb913a20b5c60949d18646304a40bc4f902b5)) (q (ReplayFast.packedGroup 6 0x122e01e830706360d9437d801705860444284825502460c048bb803d0ebe017400b839f041a00d41618107060e0d4405d8301069e0d642da89fe86b33a347228e7d1c663aa416980f502b227744ef848b1ba50956091831b06ca1bec1838509097a00f400b82c3022201741a880bb057a1d7c180840d02e6086c3f684c31fd644ec27a80631fe207ac7468e451cfa38cc7388e65071e03d40ac80871a5d048e18d83650df60c1c00b803d0586044402e86e70dca02ec1808b0b086a048c10685f083d716d43ba418d9d1a39147198e1905a607aa091c16f08fa14241a8840d04361fb40ab8feb0e862f2c6788d3101862a4c2da825502460634440431b8176005c01e82c3057a1d7c183830106b20c6c2ac825322060d44031840d232618242ca84f11fd6297c06546098b1610e44ff8cf90302030c2dac15f02ba3cfa061c0c31d550c6e180803d06b202ec00b82c3060e044428484e300ba12f45d191250fda086c223843f06a210347f585312326018c0c08ff101860c6c4ff89e107b22fb2061c0c31c6502ee01e83010cf6086410a80bb0dbe0d94676917901650f7e1a88416817700f433d821104320af43af83de802f00f400b84f90df60af43af830706ca16d410c8211042a02ec67683ff0c121e9c3179193229a113e065844e8c5f00f415e80170b6a085410c80bb19da1d7c10883ff0c121e9c183830122ee113c12384f9019617242e092a1182e353467c84f10a720e042278b891fe200144468a5914d6278431783d921051e9e00b86fb06ca0c0455145ff8bfe2d723bac9c70cb6270a381c00302b23b62304c75f007a0af42da82190422085405d8ced07bf0ffc1ef423384661dd22dac301002e13e418383b70cf6018c065867b060e005c01e835106020b0c27c8063076e080c61089ff0e061f1c71c86090b691c0e1db838b132516d61c58a2b144a28bc2da8a26802f0c1c00b850887ff16742634017897a005c01e82bd060e1c0c10c8215017633b40ad87a70b92170435183ff089d1e9e01e8703042a086405d82bd19da056c00b84a717411c0e00b803d05860af418383010e06256400484170fae08a49128a8f094e1e9c27a80f123b91e9e161830706021e9a3ebce9d04511c0e01e82bd0ebe0c0435c8703244a3a7441c805d09c6297c5238b8c8e0700f416184bd002e0c1c18084eb0dce0d94381801b0f4f464c3924703807a0b0c25e84eb0dc60c0437383650d7244ec10d8b850e051c961a884a700c627fc2438bec8e071ba42f8c24d04ed0b5633d8219042216f42f84017860e142401e867b0432171c2de821105860af43af8307002e1b8c94e861e846708cc0ac82d48cf70c1c3104609910238741ea8ee3000606247a345f18c3e131e65084c70069113e58c860916110ffe27a8301007a2564161830709c620ec25380f10c122d2451981cb13910f7e183861e871f11bc2328e9a86df0f7c1ec909685ab3e6c7174255935226c425889a68467057c0ae8f3707aa3ce2114c61d17c5030e7268ea50e06391201ec03d0452030c0b3816114e6093493640c3845200f4183830106de08cc27c82cb07d229cc34d86950d3e0adc2278885049613e437d8365065e464c12a8e3905aa030c7048725014a05744e4423384520dbc01e830109f229cc8d985d31c52173c31a864d04661a74348859f09f246cc37d836525f60c1c27b858b0ae647b40658abb07030c1c55586090802419c5ab436f84520c1c01e861f0b3a13e45398301045e16e216ac9b315822afc50c8ab5070a19ec55b4229807a1bec18383010c420d4420b82d504a6440c27c8a7300c6092c27c838f0186114411442d5860e18841a8803d0df615fc27c82d505960adc1db8365232609541c58e97207a3f941c085f085ab00f427c8a73060e18841a886fb060208d61db8365045e4bec1c58e9721363f94832815d0fae27044e482d506dd00f6183803d046a05842844235807a1d7c183823504b30b2c29f8508846b0c1c28483071a8a0ffc36f889502820afc3af84c3060e18841808063019608d4180830707fe018c44a83510c420d6401e834f02de055c6ce825901fe12bc552890500c60d4431091190de62b3a3a9c6390c6e2d3a12ccaa504b23a5c84d90650ea63f92219c03107790ffe1ff83071a890ffe1838509007a157418383010c420d4420b8ba3224a018c8ce80cb089a030c50c8ac3039626ca114c44d019503c62438ea92196427c7ca8ff3045241ba01ec301060e2fac3af85090486018c16586a1069e00f4373835909d6129c3108351070e121c7548e03208a432c84f8f95050224840af80f1086626ea121c2430f4d00f65f582cb060e0c04031836504aa0adc8c9834f17de187400484a7090e3aa48228ff31f2a407401e83fe97df0c045f582cb056a08bc39782ca87ff061c1ff4487890e12142458b24890f2d1c2438b1c97db3d947544beb97d61d7c18383010dca129c2848d45112a05042ee83f7170d2fae180836517d645e42944beb860e14240a08895097a351415f875f060233b4531861f141a2f8e2538b8693273a5c0ae8fe484b3096474f8e59132639925efd1e106991d1e0e0874697a7173c1f485a10b3e00925e4c16f094e00c420984bb21ad2f066418c57091231c25d6c55f0ac20eda5d4c1591c892e36670807523b62e168bc8d849613) (q (ReplayFast.packedGroup 6 0x2ac0b3862104a60c0405d8d19089a2e1a05dc00500be02ac12992330df61d1c18381670c420c0409b8b870b16113421c8fcb22d23b6a055c05f000a0c1c05589e301e102ae02f80050ac20c1c0558c07017611446a282208157001402f85610ebe0c1c05585091a8a087c26784bd027a14fc6d4840d02e605fc0fa8feb1f9a03e4228819e81f3001402f83070ac20d44310818506020d3c41d822100c611247f880f9035216d40778f8d007648ec0ea40bb802e142202fc0050ebe017c1ae80bb020e048c8a681330ab64514665906309da13c42bb857302f240e2099c00500be0d7405d81070266048e44d85c91845041e183875f000a017c05d83010246332c08390630ab63d7c27684f10aee05e468c81991b5e01540c64179826e04ec15f89ad0d45048e10a92bb12a5041e1838005017603c64c185088177017c00280bb175a0edc603813f182902ee02f800501563d7c05d8d1904de464205dc307000a017c05586211ebe0c0409d8daf01760a7c03180cb0ab612ac23a92270af223ea05dc6511ebd02ae00280170265017e00283010156017c078855b0df648cc7af91450e8e172405d818d033102ee27c8dbf246645342ad813b057e22fc60b8cf909e202ec83140f180be02ac002875f060e0c041a78123057a0b0c10c8211042a171c2e485c1098e256425385091f9a157c8ac883b006a041c0bc819f1bf6035c4ae80f1137221a42da835881e303c40528b5b16ae10047a440f1894e03c2091c0ab000a0c1c44d850880bf02ac0028301024606042ad86fb24663d7c0cc91451516063415e805f0b7e418c27684f10d45063616586950e9e371a0c0c0050156260c099c3070a11048e00280ab13061d7c183813702760b0c15f83f7135a179c2e8861f0dd2298c284812309da418a091c00524660afc09b813b060e187c52380ba815700140558bad076e13e409f819906021f1c1838621000a04fc39240c3899a256a055c307060202ac3108b868157001418380170a1248cc3af83750ca2030c68c80ab04e212ec1f882cb0d3e445a061c307000a005c28483752466194491383510c421bec18082350066357467c88fb01fe499c06340bb826e04ec5fd405f8586497c68c4017897a469a002c3070602005c1ae8357000a1a6434786d30dc601d4003805f01760c5421a83af0b2a142205dc6970d1e1b842e585d122ee102a02fc0750da61074031805f062a1d5a02fc6310c5a0f4c3108416800f3484018841e800b005c1838005000e048c0d8805f229e04ca02fc005002e0d7418380bb002e001400381b100be1d7c183818d057a0b0c02e840d04362cfc26181f51fd600247e68bcb030207ac061418d802e0014003812300be0d5c1ae875f060e0c0410f855904a613e42ca835108a21f0438584f3059608bc125894b0319087e6a28258836310fc21e4123888e19aa003c005002e0d74183800702ce294c2844007800a005c1ae8307000e02ee881864f17461422003c05f017606c2002c05f000e048c11580050173362410a869f24e10016091822b000e017c00b875f060e0c044428243057a45dc10c82110b9217041ff8c071f9a14e4271914d0a120ee43c583750a9e161c1b48005030221a41eb8a2d0c0228ca002cb091fe23114002821f136626ec4e480b91331087e5f687030b6a10a47198e65043e3912121c123110a08ac003805f002e0d5c1ae875f060e0c046658243059629cc28486950d3e092c117886f0b9a1ba42ca8d7509e648241c0818d831a1dd2115c4e72365048e003805f17c2005c02f8007024608443af82bd04320ffc1838ccb089d048e02f8007060e38a405d844e800f005c1ae8123076e138c375800704da3a72003c01702460edc27c84e3094e0d743758301107208bc273805f06ae0a44183806304aa0d441378265045606343e384f31ae63fc4670800702be3e3212ac123076e005c271835d1e7508ae43289fb1e5a063c7ca40079c663aa470c8e4d1c3a3a940858006831b1c0c2da8e59031a095c738412380be048c0d8c30706022e1a091c017020a11f402f8291060e0c041a780bb018e0d44253847509f20dd431a826500c604bc5f985af205e1aac49e8adb064e306a05dcccb002d017e3af830700be0af416a40b98c9227e202fc75f060e19ec05d824302661d7c33d80bb04860b2c00b835d060e142402f85c3180e02e407e870681730c1c00b867b01761d7c12182cb056a0d74284805f0b86301c2c39195056e1a7c34a86a1054a035416e84f680bf1a7c2e8823d00be1ba46d78ccb0b2a35d472a867c80bf08f405c805e817719ec18382bf017604cc183801706ba19ec15f80bb2366142430f85dd0d724afc2ce86e919961a8c27685948177056c30f403d8d72050c303811709ed005e183803d058602ec00b8515082e02940878421030e28ca07cce8d1cfa38cc7328ea91c8a0b4c755828101f206c40848465045649bc33188fe802f005c01e82c3060e048c69b813382ce1422091c0bb002e00f4161875f060e0c041a7831b06ca1b9437386fb06a20444284805d073e133c0918255041a00d4083848b0f8e13cc0318ff10be211646228d13200645dc7f8838f01de3e3401d815f202204cc8d28741030e1ed4803827f1ff517c62208d1f04ed0e3e7468e7d1c663aa4726838f010a061c3c3876116e9) (ReplayFast.packedGroup 6 0x9b4075409580be4784005800523e60254284917d23ce2de436986bd05660d2c07c82150c2207b440882f702ca0d0c94d885d0e7d03e637180f9049e083413588a70a262f3431886e30d2e18b488b83c31792199a07cc6d303da1ff4964816481e313bc17d409580be479c09491e104061af4005800523e60acc1a58095042a2ce4078809101a2036c68680c712e224a4497892b11ee24ca078c05f0566002c00291f323c2025410a816f1d22186c8be8508812b002c02f91e7026e00148f991e1012a20fc7928b790a11025602f834b23c20254015821a812b017c1a582b30d7a002c00291e7026e47845b481730d3a3f3417d405f8016001404a88771ae2017c1a6857720c603e40b2405f8016025427c80051ae21bec280855b1ebe1d1c0759103228a1884551805e81d7354c43b8d71054a041407e90631a32295c27684f117be0b045b44095800a025434d82c501d6085408340eb800a002c04a869b058e04fc284813d058a45dc30d86970b7102560058005020e03c404a82151ce6214c16682c50d2a03ac28440f1800a04cc00581070df2394425384fd076e056c0c080f102790606048808b180624a2078c3b701e1056e0058133020e001409e816f006600c400f861b0ee62e62099c063026618840ad416f98aa08341098c5082b700141af8a048267041c00580050a12157c09f878d1f41041e083800513b1041e0058005020e0254284410782660014083413d8d6a1f82099c00b000a11b2083c9d90a1103ae3ac881509ee0704099400b800a002c28080eb0d360b14083800501d61a6c162800b0df62e6c12385130c46043c2f1922d0afe18c41a780bb01d206240ec876108e21d42083c215007903ae00586fb000a0d9c075800b0df600141b1834309f21af4159834b23ce47845dd8bbd13da00a417d88110b3a21b40ad857512c103ae00586fb000a140409e810722060854310835109f20edc075413d820e0014166800b0df604f48a2872109d21bb209ec00b000a0b1434a86fb059a041c881869f0a0218841a884f916e603aa083c0050f46002e00280cf001502ae37186d30dc201d492e8afa807b18841ef400b800a02ac35a84fd0fc2002c8f3834b05661c3c5de89ed13a60bea005c00501561be400584fd0ef1002e00280ab00161ad443f400b800a02ac35a87e10df213f4005861113b2193c692816f058e0b14382870f042604f4263803d0b4644dc0838b7882df02ac35a86a10eb61cba055c0ab0a1104f6045816f1a4502ae05591e1030208541a88621041a002c32782030d7a0acc8f38005097a157447989af230623843e68d6b09e6176409e8bcb1a260cbc0d0812f198a06320d0cae3163228845878331161906364688b59169a47dc5ad418181560d2c8f391e100161af41598509097a04e489d8b69252e086a0bfc08b0122034406d887a82df024406880db035611520adc2b3189d048e2e3861c820f493c1308454815714240058005107a0a64002800b015620f430f8139082a001400580ab00c60d4409c861f020e05bc0ab81f70c3e1dd41f08e88820f07dc06540ab8aba12f435c80ab2276041c31084cd058e4a740a088e10436193c69141079a6e0b040ad40ab858a0584091400b800a002c8f091e706960acc35e80ab09fa45f45de89ed05f6179440840ab894e002c08391e70c3e02ac0bccb170caa2c5209ec81105ed041e00591e7000a142415984a711e6056c4708621015624cc32a893481e3129c1c584871ee5002e005800501e22de48bb86b50fc213f44ec872104da186c6d28563098a041c27b857b02670d343ac41078e5e27b2078c00500161ad43f086f909fa129c1668b9f0bea007c02980f10c363734467841b12e2293a078c2c50d3e13f45398b98815708ac065405f876e2e1a005c509000a002c078883d059a187c16382b7020e02ac031400b81e2187c0058005027204cc0e38f2500be0b043668a0c80bf187c0e38f2500be0b12099c0f1045608a2078c00524ee03c439782c681e300142538141027203c416084c302b61d8c31089a281e3001407841238c421332078c2c50d3e1ae493b85f28157129c502400b8a12129c00280ab059a03c410a8063090e002a078c005058e0adc166802101e2187c3eb810790ae456437490ea81e3001416384cd059a12f431085c709d61b9c1b340ab800a02ac0788020815702ac1608005020e187c09c84e7141a08a2083c69f0d2a12f426684e70bba0ba415040ab8272050400282c50156085407884c309ce08a2078c08f01a238c442240ab800a0b1409c81410042130c02fc61f094e1f5c42b83a31741001e4fa856913ed0016180800500be1b843698007015603c41ab8075083a18c407c90630cce070c27985770aea103c34584630a3633ac210851d0bbd03e6371868f0d32162c8cd84f70f8e066a078c0bb24661c0431540bb834606942108d510a3502ae003805f000a0c1c284813f1a6e29241ef400780be1b4c3478699000a0c04003807506ae45e4933862b015612ac3809063034a13cc28d40ab8da61a64347800700ea0d5c31592670e0206840d4918c80bf0014183830100be02ac37d84f904a6059c881862100c602ec665906309e2032c22880f1044102ee02f80ab02ce094c00284f90176111c2289063044213c4078c2bf0e0902ee183805f000a))))) (q (q (q (ReplayFast.packedGroup 6 0x2bb2183c87514550b4e27f8004859b0e442db42b9917e2eda146c1530f9909be1b98a8723ca2fda121c07506ae033a100c2b9040107ae834807482d70cf48c241678c2638a20b0c10104f50526146878080430084739809f12a60dfc11e814907da00120a4c021002a0acc5ee809f1c8e39cc1bf823d0d7e09044a9889b0292058430986bb1b7e305c45f807505be17ca0b0c021013e00545ee8e7306fe08f4906895282930acc7238e7306fe08f4120856101621e941c08bcd03362f4415485fb02e20354312409f8d7e008404f86ed0c9a08f434e86910b3a1a7c16585a10d2e05248ca80530bce0ee40b391e1022e05842b284f682c3103c1ae89a5121e2f520a4c64d04620b2c18383b902c20bfc08b814300a6465204fc021013e00140a48a730c9a0eb41d2824d0341027e35f80211f3e016c04f869f0d22167413785a106b2045c00a823107720bfc0b0ca43049a0aa4124409f8d7e00847cf8e7324e2027c30988e902d605840f583a309c212fc00a8ce10e2e01d40b28a430a5233b20b5cf9f11d20c1c53991b30d760e7c4bb8d95049a0594124409f804249c435f83ed0c3d00860b5889b014a00842ce82cd05662f7435d82cb013e1744370864b103e20743c9824306de2a12121cb310caa2cca04fc38702d60b3415982cb026e04a401091e10546391c44d80a50b52090c25987170dc21b4c2b388e9054e18ac2b7906901a622fc211851303be027a121c4d7133e090a166c02102d6226c0528015000a159c1a686e9059604a409b834d079a207c40e87950f260cc44338a4705a5008635f82cd02d6226c052802123c20f7c2b0864b0702460c1bf43df838e0dbc5c4902f07532df43ff865316dd0dbe2a48b230caa2c92010c16b0d7e00841bf838106dd0dfe34f859f0b42314a1b7c0a502d60054002889b09fe2e243ee830f111240bc1928ac70ca62b22169cad716762b041128ae8859b0dbc1d2838702d60b4c15982cb0252226c052881f103a1e4c27f82cc86df0b4c0b582b3059604dc35f861f075205ac44d86bf0c3e0b4c15982cb014a23a420b91a106fe394a198cad5157e2b9c1128b3085a705ac0108015000a0eb41ce88a10596226c05280050d561b0440e879302520e941c382cd000a0e741d283ad1b610b363ee84db165e0b4c573424389ae2be455f8b611666395c389416b848616741fb86bb06620acc0b584050acd05ae19883f723c2029435f82cd076205aa166c3f7066202941c383df07ee478412186bb066202941b7881f103a1e4c21c8129073e136c36982cc87bf47840b5c65d16f605ac817424386620fdc8f080a504850ea641e887084871974352881f103a102c121873486630fdc1598331087a1aec2ce85d10dc2137a198c3f7075242bc0b091e105661afc21e86bb0b3a0cc467082a7082905ae1ef8c5b039205aa21ec0a507ee478432e816111ce40bc5908663189510e61fb91e10d7e3e7a20ac68d1f3d0a9e03a82a71b71103e32a865b142a33540e58aac87ef1afc05283f702c200540028ce307021a5c0b3838517e240bc205ca790cb629da010c02100290fde00a835f07ed10161e686e1177a0b2a200c385014a2e2481743ff8a9e14ca1fbcb890d5602945bd8a9c87c32f44297817087bf2ae431e8b0287af200416b43c98ea619d20b5c16b13890ee6326870f076b09345df439f8c9616745b985d0871f023c04580d114cd0e0632583810b9909de189831104ed079e92581e6871728cc593809915990e0660c861e86df28944de81c915f10b5e89d8c30856b0ad416b43678c5200d2169cabf16360b4c599435f89f600121aecc0f14b6072c4f44359842a052430f856c869b184c26643319e8216740f5877a86372b245a2928f145d0c5605289d517fd0c3e1878af2860f0c2439042dd8c8a323a16ac191058a08343de42d3864a29320aecfb302ba3962166c99d0a82152c59441418282130a15ec6b918b109b61368a6f064e2f9a15bce7906de0f22150ca010c72299214fd0b921622fa45b64299803a02ca13ac0d100f1041e0838caa84df39cc4d6426d86560c8c52e4265857e1a32130c9fb13e5096612c86ad1041096635286c30d822fcc46d881d0d8a19a212bc0691e9d0956029814284a723c46b58cf8846b074c11a42478a2e40ba121c243038e152c32a865b155905d60ba84528487071c2a58ab10cc62aba11dc9cd0a9614f454f4235839228ea0adc15b046a074c553423593e2056c53742298a9236da110c15d1fb5087e27389e483ef3e040ac8fda827b04f44d841ed8b6a2ea471941d99d1a057c7c041d583b207520f5c3b517b1049620281250a650766192832917cd07565b883231701071e65f8cbc83633c84865842f2189045611d81148357007c019809103061cfa0d0d29304e906365d78335066e2e920c0d0ed1781056e0e581c9187904f650781cd13e1018603089ea826723342a5853d134d041e1c88cc281f31b9c372924317660fbc22e40eb8dce066a005ce8902ba3f42002c00500161bec530807d06020354080915080bf1a6c20388e90595002e02f800a812b4484139405f8602001403e80d50202454400283070dce1444284400b94c20016002800b00be47841a580951aa6156c37d88771ae20d0c07586e1216e03f45da80e3093615d483140eb9ae20d0c43b91e11ebe) (ReplayFast.packedGroup 6 0x3d6c830818f0cf210bc5444145878e1204184800507f233340288365062601cc1e7814503ee121c79a8ed11fae3efc33c818f1461121e0ac81a500063dfc7bd8f6701d2118c9234145828a1f1c7008a1b14662874156871880a30f1c240867106120c441658101225a01446b28005199a0fe41f484cd244205643b683f906263f6c79090cb09e604d40c784ff219a160c51443c786263c2c0748ccd12ca42948508045085e0f1c7b882d10e5a1ccc91787b10ed6121c03e8407020242742454487879e0fe485390a306d6121a1e3cccd214a0c4c7858965214210bc474804d079e0fe489690a721460404231836b210a19e421e87d5245e1ec41e3856b0baa4934408902a89170f0c85142279fa605647bc420583c2081411344818902140c1fec40707f9121e3aa83970bee10f2240c5010eb24ac223fcf5302b23eb223dd035204640cc7769031114a0f0a22cc08b01221162236c2031f3d115692f82710b111146217911d0ea9113e1ed860c889b118421287e4887f040c07d8454887b0f442494439a3e2475423792e503b910ce4a78d5c882b160c4fb43fd91d20c4c03e83fd059603542aa8f86881f006c219440b929e1062202c47b08fe2d52201c64b22010ff6189819e847b362410a869f04790fee7878e0f07aa3c321fbd05108de415a146d16700b20844146877087e3140c30d86d087bf184436843cd97a2223a1d9c9c713660a544db43ad842a2f721d3c4790af90e8e445803505da043c08e428d8d3a1a5c2cf86bd11160a3401a42ef8d7a0bba08ec2bb02390e3635b86f70da10dce2b0864b216d0dbe53c86430c6e2b22198c3a10766222a0a0c13902810c6e353874c80d3000c034825b1ec50bae27782ea85df0aec8bf42e9940e32dc0e58a9884df2e4c4eb81cb148106060c08cd91412320a0d0cdf7034105d62ae81750bb108763698522823b1324522407b8d760acc5dd89ed023a361c17c85e505d201ec10e422590220bea0a5cdd50bca052a016c019005a0ef48c1408f811e3662056c561015a0e9a0e8c01502d30294169800509f605a40b58203103e20743fc8e1503a105a605082ef0162158400283cf069e06146d4819b026e04ec04687c706361b7c112816f00662e3c250912d02d209ba18dc64f0ac2366c18d432b8162193c00286fb22062f3414e431b9ca2443c94d80750d1613da177c0a1000a0bbc24f90630aca237415ec2bd067a2b7c32a8adc814f128405342ef800a13ec40f881d0f2a0bbc5468a710a8617e2177c81f103a1e54198881d05b20c1c177865515e10c1e2a1865516890b6632a8ac884df3a240058fd11e2a0694240423b88221152112c64f0ac2301c16187a482d30fb41f984b68193038c4438e2681430054052800509f6032411280a10c9e19540b4881f103a18e4353823b15224794579423b864208ec8f2830682d3028432a8a30814303241128a2f0142001427d88c7103e207457884a516b10286002864f103e207435586fb22060c84050850504de05a44f38c7b17fd09be6678c09195a152c252422584de0894954426f9592089600282250b522e5440f881d0d4e0cb4947906d04de19545998505168d09be40f881d0b522e54353831b044a16a45ca80050a0a207c40e832d20da2cc2112c81f103a1e5450e826f145e089450d426f947a195451f40c981920eb40a3820306561b642d480c905b21a9c355881f220e20742cd826e865716a40a3820305b20dbc1958d4e86df16a4471432b828e080c53f83728193029400a800509f6051c1018645103e20743fc85b707221aac064859b152a21d45ff42d985b20eb400a80050a0a0b640a3820311c61aac88386870b363234543836f13f90b6600a80a505b21abc0028645028e080c06486c10b3620743fc85b707220cac6a78505152a0c9c5ff432b8a0a2fca16cc005028e080c32286ab103e032440e859b0ff216dc2828391178d051e010814706562c7a098c13105b10cae1e6832b0042051c0b583a3014a1614817432b828e00843f883cd014a0e34817832b14550f361c68147004218ec55481c914210e8e27c8c98871b05ac0108aff028f0e340a3816b14a10e360b583a30a2e051c1e68b370d5625041c684fb0fd10f360a383a30a2e05ac0328908877320c440f4285872213620a3c1471446051c0b58af7039226ea0a3c147050a0f7a0a3c3a3079a0ee4159814707f6195461441478a9a19140a38505071a28821e6c3cd07450f7e1dc83a2879b2dec1dcc645048d051e0a385171eba145c556881f0d76207448d877a875b180c59243a382d600521cfc129106504962aa8124840316941004381842a254a06ec08501b90dbe2a5890c86bb0c8c3b3434d81ee163a18ac19b033e046483b42bd95e21954579416b814a00140b582bd07360c5432a834c862b05ac15e82d3000a0e6c0e842bd804205ac00282d309f6238c15e865515021aac18a840315b507465a28b2303a22cc215ec81f103a1fe43528a83057a0d7443a8c1b251a30021aecab1251a2a5a1a6c6ab06990d66018813707e10d3659983fd16490c1e3558c0b1802296c63d89e8857b2a248f28bf882d702948f08021163e0b4c40f88250f66206c87e8021060e0d345a7896b0caa196c2b2816b057a336a1a6ccd10caa334a0b5ccd1179e30440b58cc6860f008447183070042)) (q (ReplayFast.packedGroup 6 0x3d640d2805b09ce0dec97c40fd810601dc82a8103020900368289057020601dc82a80fd209200348298089020b0a0c33b834c801b0034393876b0209003607e904900ee4154081800d092d0416081807720aa03f424b9048801b01dc82a846502061f543e8922f001a2554037400d81fa412406b827d208e003420d80330499003607d8e5b00ee4154220800d209d040e1e7807701ff415453e905107a242bc82740778206396c07f8ef10072039403b81af20ae21e4082806d029313cc3dd4105a0a211c40d79057020a412414180ff1de2020c072871d02921ed40d18ff6835f01dc0829049020603fc7788473035225449178879034b072c82841498e3e1cac38e8077209e041482482830206396c07f8ef10072020c07281490f0e1ed482681a51f6a047c0d7842d20a614b458841af813a06146f0414988e2414203bc0770352069482b84f31f6901de8288471020a412414181031cb603fc77880390106039406a80d11b4625448e487b524fe1cac3c191fb00d61eec09d80771eb213bc27a8153203e44ec1608a5e8277396c3dd815f07d63d62086c64f047d036e53d830714f6195459840bf8d6e0c0c1f840438d2e010c10a92708087036c021820f0499010e06d92f10156043c2f1869b0d2e1a3c34c84230c9a093c13783a507421dbc916856f0bbe043413d851302ca010c21a80bf0cce06bc0a4410d8da6093c22482630cce18ac33b8a351bae2cf206dc69717861b4c055864d042a09e46de824901a6341c0b240ab8162036c6d4816d0232043472889b506e641dc82080e1015609341e6410d848204ec36f8da902da046404680b1055e04341d088511a1a253c68e8dc6855f36a40b6811901b61e9415a87a502da04ec36f80db07c2448209dcda902da046404682af10e21b1c09d42b5a61a45a2157c2411b5205b408c808d016204341d088511a1a34748b442419b5205b408c808d01b602c41ca888f021a4c34428916881b70e0406d813b0c2a001206dc09101a2036c6a981711a1a0e94257413b8162193410a881704822d8c1ca837f0ba204ec1d283a1000a00d45e882a9056a21f44548cee852f157c09f84c08523475c8f0427f8a06001213ac0ef106909be2e886e10d45095e29691ec844f0db4216860b1d0e027210bc4dd077901a6034825683ef199420441cb96ee0f2c2f0904e8363001437e418b8d660f7a0abc215004105160c5888e8257029452a4019803209d2086c217041e00d207cc8a902ad01460028308806f0224234923480070c4c1e38051059e03e407a89650256053c0e583f90006056401b8eed1e3a3c5c76882e309e63bcc78f8f1904fe07dc0d4846f07a222748c74037800604ac1e3805101f2072c1fc9173006e053c4b282cf0902063c0d882e3021a40d48189033085e05144bd410d84b60434396928903ee417c82e83c320b507de13f8862836303e409581b103960fe48b9800302b200dc0a789650902089c23f8fd51fae04342178144800704ac18980f90362072c1fc9173006e053c4b2848100063d4c7bc8f7f04b610bc6798f7b028b0f440a241cba29204aa0d8c12b07f223a203bc0f504b601dc0e48296828b1cb43d8922f06d61d541cb85d5128d04ae02883c7060204ac02883c7199a432c28b8145107a25948618481160e0b0c0e49035146616b45e98b50828b0c4c6668f1d01f20a442408f7f02b2063c7eb8a3300e60d942798b0711aa074c5a4412b878e0144180812a81870c4c06183648257120407c896508fa01440958deb062606c40a280f903ee072c33b8b0483970c4c23e8965018603e40e981cb0cee2d1a0fbc6771649072e2ac8e610b2905161488313164e030c1b28b0703a62d24881880e825719e428b8b5c820f20044c440f9862633344b28107079e0fe407c831105b6424c782908d212a423c82580f708c6176c22887550396421c3db40f9820e0fe44b283c7199a014418980f9206e40d47769027206640c4338842f08fe3d4c16882e30e5a408491785db0ea9041e4b28ccd06264a8c47490931e0a42347b3842f05a21cb49178829211d03e64b283c7199a014424083f901f2432c86190c72126145c2d686711efe05647eb82e320be176c5a88e2916ad03e61fc83cf12ca0f1c6668051062603dc08380f9025619c4782908d211e010c2d6842f06d60abc1cb85d50bb61ec4825872d1bfe0514679412b89023e7a083d0c52192425479081b100920dac33880831f0207dc0c782d105c61da43949061025637ca07cc05106020f1a061c6e506f101461e3848106260c24002805106ca1b9437380c305861fec08180f9204e424c782896507f211742e9908d212a05ac2d6842f194503e61e3848101860b0c184800501f20e6c3fd810301ca01441b286e5062609ec90186e7079e25941fc845d02d62b340a2921d020e11ec7908f191e3a3b4413f848a820f096c81b9035206640c481086790bb6041c15740f9878e030c3fd810301ca1204184805106ca1b9418982c304f6480c37d8005079e25941fc80f9028e09bc0a2921d08f6121c1c58f04890f09fc2438f211e323c74768848b8bb6118c0d2920e890f051c1c5447ba0423bcc12d904a828b22945d3847a81870f1c240830900a20d9437386e5000a0c4c0398ccd12ca0fe422e8145090e0b6c06182ca890f416c779904b20be) (q (ReplayFast.packedGroup 6 0x49fc030901f252a412432b837480c3200c2248da32582099c22a9049208e0fdc4ed404580223bc40c98ff703460614003857f001e415407b81d70eca49fc0668e5b14fa4cba011c423088201dc2484011800e06142bf8011209e008c72d804520aa29f401cc0e7001e33a401c872320ae1d2c3a240458046396c0738011209e001c0c2857f001e368c27383e70b160dd482b844703520edc0eb90510b52170c3b29059014a1ee42eb844e80470044066904e802303a40c280070afe00340118fb500222ecc8d7905520a20f3c23180e480230e1c0c2857f001e396c008875c80470e1c00381850afe003c00684f320ae1f0c72d81a903ae00463b2927f10f233a2003c00f00460f3c03080fb209e01c400381850022108c21d8ef1008a004c5d98e5a802733a40738baa802301840338070800f01c4030800d000e10ec2944007801a0044003802307e60182003cef1000e04647fb8023079e003c674871f0e56039c07d904f008a01840388475001a12b421181890139001e82c8ef100460f3c0078ce90e3e1ce407380fb209e0114003814300b2407c4cc85ad0416082404c801321b901c682980fb209e01840078bb31cb64144234807081f701841f38022807303dc007803919d21c7c391872b0e9602746e88987084603ea037c0f7001e20143ea40639cb6003c4024061a0aa00340088061209e03dc01183cf001e1f64393876b00c6026c03790570b061a0a04dc00d084610bc2948ef080c7003c030904f0fb21c8c3a580f7030a25bc77881931fee068c0eb858300de415a030c00f00c23ed427990570b0626fa030c02320a20fbc1a08e5a804700348d78063001e008c00280611341008e00691af1cb6008c827800f030a03f482a809b12de3bc204dc09b030a003402981931fee02140d18b1700f203dc007800d1cb600fc3ec91c50e3a1c8c1a7874b03ae120c3da82930552412207ec00d1766396c07781031fee03f4082871d0f56448c2538cdd20ae414c828842322e90416011904f1766396c01f800f00c601b207ec023209e2ecc72d803f030a003c07e41038046413c5d98e5b007e0614007819301fb3bc407e809d0e5a49fc0318ce881fb0034211842d1cbe28e4829406390f2008e0668023001e129c13090548047008c8288007001e368c72d80fd20aa112421a84471de2414c03183db20b2142402d86cb022503f6828800f07b201bc20a90568047001c20790510a12003c0068da30d6a46bc08d8e5b0b7641641ed89b8800f13ec00340118ff6396a003c00720aa004421180228023001c82a84e7209e026c267800f001a46bc72d803f00221f6204dc3d120a1008e273904f001a10bc778813f0a51001e007800d0046139c04d84fb1f72415c5e58bb310f2001a04dc02300cf003423a84ac80c71cf467440238846133c273904f1766396c43c80ef007e003c0368011a0a21c7c39d8022801f00340078e5b00223ed40ac87fb1eb1009e006912c8023003c72d801120b2009c82a800d1a06413c1fc914904464144025901f20923bc412d83c2804f004482c800f029e396a008c00f1cb600446669054802325942799051209e415c1e98829245e1f5433987e2801f0044033814920ae057c7ac87bb07ee026c013800f13da139c8278879007e06f48268ff7010a06a407782c500c6493c99c92fd1de2093c143818923c5018e01f8085035203bc6af9048801f06f406c90570352045c0778da3030a0b1427784f5020e019c43c904f209a3fdc1fb90511b4613bc27a80631de2448400740278136019c0a483f70022415c0d4815f1eb21eec08b80ef1b4604ec35e84ef1f9a03f4778808b00a626b404590511b460b1489d8d13106e09ac52f90472092413c43c80271b4103f66d181171f9a13bc35e8ff720ae03bc01c81891fee0b1441e8da32276262452f8383209e089c829409b80ce05241fb801102be3d643dd811701de06dc49f8ef125ba13bc3e3811700ce00e435e808d20a2368c162913b00b220fc52f8837209e21e4127848f16ed00461598010804f48bc5bb401180223bc4033815f1eb21eec07788150f8e3fdc0c48ff7209a0b0480f80271ad2411a031d04d0072020c0068b770f6e48bc395923501360a0412782a52091004634f869500ce052482b81a902be3d643dd811701de00346d1805301fa06f40db8ff70566004405a82c1177a35dc27384fb09fa21e4031401187ee4144042904d00a6022c0c2800f03fa00d41b48011078a48bc91a82812092098c1254011879e29f443c8449244d003e8288085208e0a1c4cb92d30a4a0044007922f0efa1fac1e2824f14fa200c43c40fd856604ea072c42f1d1625ea066c3ef11d101be037905080ef1184829400d80ee41540729051019a3bc40068101209203f4827842f02060fe482c8679020a10f2081c07720aa040482481030cee2c5a0d2c491020b446c41440fd92ca0036828800d1cb601dc037905481f73fdc91e9052819b01dc82a800d20a203ec72d806f89e60d047da400d80ee415482b858320ae41440068ef100ee4154232810301ca01bc82983710852124406687d50fa6041445981f680df03f48248101020601dc82a806f0cc21f8c3ea866d020b040c917877680df396c0d4808300ee4154232810301ca0d3403792350ce61c743e8922f20b233a4248815f0846) (ReplayFast.packedGroup 6 0xc4406a88fd002a2232006c03105b62f6c027850309f613fc189912d01b6035c00684f3022e047c0908d89032e37a421f800e801b13fc27d82db17b6140c027912d001a036c1888313199a0854161830122f20d940618073001f1004446400d809e1324018802905b60c2416186bd1116049c97082fe800f003c0068027035200dc82a804101ee160c7788011209e001c2118d39030a075c0118764800f009c01b90550b0603dc009905308d606a404480071eb2003c01c8835030a061c7fb803720aa03dc0099053004e11ac0d48089000e3d640078d0f007e3ed201cc0391f6a00ec011c023006e01047789051008a012c53e40458026414c1b8922f006e1eb482a403b806e01047788011209e015c045802720aa160c07b81a90aca004c82980071eb2003c00687650faa075c0ed912f030a061c14980b30e0e3fdc824826304d6047c0be82b9130a14c201cc037004e41542c180f70352003c0068039209200ec90a87652452076a01dc007132a3d6201cc0071eb2009c01b90550b0603dc009905308d600e424a87d5242a265201cc0071eb20424013803720aa160c07b81a9001e0a4c0ed8765242a0772008c023006e0104778802720aa160c0099053001e00444304023a0a20f3c01c8023209d00e6009905306e2009c01b90550b0603dc2358425223d008e1e7803700823bc401390550b0603dc0d4800f001a0fbc03187650faa008c0eb4037804e06a40099053000e3d640078039209e011c01d8045079e0fd472d905101de01b493f8036808b00e4827801320a6001c7ac80451de210b4168872b00a5011601c9051008a20bc43c40458076009c0d4801320a60114961803680a700ec0099053004e11ac0d48089008a472201fc109237100ee06080071eb200e482780470026414c007803b1cb6414443c803e80770a0c8248039209e004c82980071eb241444178ef1044610b482c82d11a5a249a01cc0071eb200e47da899522821c8c8b6806b1cb500e68b680531fee00e42858b10807341448b680531fee01840099053007645b472d80ef079e00e4013846b035202240078275239215fc4598d270846129a030c11f000e0a0c1478289209241348238de125ea04d2029ce5b000e3d640099053004e146437f403b80ce004c82980071eb2003c01d80ef00da1c748ea91cb20a100e60038f59030a063c5858ef0804706140118d38804f415c01c802701fe415c01c800d08ee3a82013c02720ad010600380411eb1011607480ef10c23bc2013d0510026414c00380271eb100e6828801320a6001c7ac83cf004f13cc8e580711f69004e0228ef1000e3d640c7803900a6413c023800f004e108c6668e5b10f2004a022d051008a10ec82a80071eb2014c827800f00ee3fdc042810b0346061c03f809900de0184048800d01c607048268287050241241318299049502660038077008a110c0cc407f88c603dc023850c80ef01bc0308091001a06ec071406f808a10ec82a8053209e0f4423180f70846415c2c181a480c3011421d905500a6413c1e8846301ee108c0038f59001e11e4208905700c206a42c181d7092206140c387d11fee10e40be8fb4808b014c827800f004e415407b804508be11e4828905700c20f440d4858303ae06144068e5b1a2e01bc3fa4045804e4154029904f000e3d6402284f320a23ed423183d116ee01c68a18994808b009c82a80f7001e003482b81a90b0601840eb8185008901863b08053209e47540384053800e3d640308ef100a601060c78038807f1cf4036403980fe29f403f8e5b00ee001c7ac803f02163fdc82a8041001e004c211842920a60dec12b8038807f415407680071eb20104007807f1cb600fc829880b1ba100fe01f807680ff259403bd055209e25ec396922f00e320a48284061801a110469c809106f605bc6fd403f807e0f3c1f783e720a2396c0309054807f00fc82a8053886a009a01fc03f00a6396a01fc03f20a201861a08fb509e600e682b80071eb2063c2c1803880a7003403f403f88fa259453e402788ea00340138e5b07ea12aa013c475000e3d6400680ef004e1c8c3a5803f030a063c7788045816a007c20d403f88ea0034256800f0afe162c0eb81a920ad009e07780071eb200ec23a800f001a01b41e784aa80231f648f7844c800f003400387fb1cb615fc8288045007e415453e846301e6009c82784e70022108c24880630fa90046013904f01e60044003857f001e003469c91a11de20dec67490530e4e10a40a6403f808a00fc827801116163bc4273805b000e162c82b8591001e08ac25c8143086a3fdc92b9053031214644d3403f800e162c00687fb1cb603bc1fb9051001e0f5401f806d0e3a47545bb4045a0a2003400387fb1cb6003c022905507ce162c1f9904f07ee416407785d71a2d0116003850500222acc1e7800d0ff6396c2bf846301e6009c827805b07da416403187d50922262c2119049077e1a0415240278022001c2bf800f01361f648f787e48023001c2bf800f030a0044778805303263fdc0d18045209e018482a80f703ae1d9493f87d9004e396a030c045209e004477881931fee068c00381850afe003c5d98e5b007e03bc0eb876524fe21e4036404580223bc40c98ff70346014c0c28007008a0184033d16d1cb501862bf800f1b4603bc0eb87650e96)))) (q (q (ReplayFast.packedGroup 6 0x193c2ae82ef1076013200cc0790026193c2ae84bd0566370435e801d2276130c89f80d108b2031c4484013897a0acc03c8dc10d7a007489d80e309fa13e41dd80d909d604e44c4913f01a212a44c480190586188400940df818626ac534812a81b312f415980791b82033400e86bd01be04e44c482c301b200141a482f681bf01e415985510abe033406f883d0985037e35e8153023a06e417f40cd897a1af4071801d00f20acc6e088f3019a13f42f282db058e0b8c1a880d783da27fa066d13b00b20b0c41e87bc809b13f40264079803a038c27e84bd0dc6101c06780cd00f20b0c27540cd803a12f43718407019e033416182df24ba13aa066c6970d7a17ca03cc6d30d2e1af406b830d019e01e416f82e3123101e631085ee803b13ec15982cb01c613f415986bd097a0074370864f11e601e40fd80cd0c2e169c40084f9094e23a406f40cd800a007415986e1071e050203cc079019a17b206fc0cb02f1033607184fd0c4101e600e84fd0c9e04fc0a3888c803b0acc0c888830d7a12f403c80cd003a07ec2d5401d803a1af415982ff00f223cc8e087df09ca070441d8348819b0acc03c88f3003a139c27c84fd0d7a1f7c272856501be470417f832f1076027c06640df80f20acc47985a3006608c203cc07901c613f401e401d89ce038c27e80e7013e037c36986e301da007456c83b481db1a5c03c80cf082e0b8c89a800881bf027c27c84fd0d7a12f406f81b11869037e06f83b481d3033c8c9807481cf13f42ee40e38566362415980e311e6193410a88831059038e34b8a9b09f644cc27d86971536038c03a917302ca039631580bb0e01038e02186d30c9a085483440df803a068203cc04b02c201e2009c3dd02f1003600d80df0026003408e86bd0992043c15d88370595037e0a9800d023a1af426484f701c613fc00984fb03d2140c087864f0a4e0d4a009c013001a00c400d8029005e037a071c00d23cd037e2e083a2819b1c6c061c15b0279003606184fb09fe0034009850323c204a41c380db135629a4066826d1212145c6bc40cd81b637c41e082e8801b030c27d84ff0a060f9c1f782c302a60fb41c38129001a03348608e891fa20d0485c40cd81b6145c1508af5166a0f041938a328187006c014802f019a087c11580c305863102066c031019a04e45b540cd803645cc26482bb0d7a033417780cf0f9e112a066c029006200bc2d5914d23c20c0c00d9173023213240a986bd1a8a38e447780cd00860a9a066c4030b1a327a061c3310b820bb2060cfcd1b0101c61f2868700e102fe2e3892c816b111c25340b38166266c4e581cd139d02ce11a81f9146d027e7fa8296813b1a9c409409b8c56010c15140998c8a1fe42a48391073e25b203fc20d04f501ee31f8037806e2d7413f807b16090196146859d0ee100de35f806500f62c1403f8adf02d22d3c6b3881b21fa00dc59e84c5013100de01b8b47230a0cf45794099804208546b3881d0f2a2b2c2aa820715e501fe03d8b05000a13ec59986bf117a0acc18086bd23c2479c28b834b025204dc1dc8b3d0da61314478883f14c644ec30c8d6b16b20934480407b806e1a145a3407786fa085a039c3cf080901c62a4828480df00a41ac40538652014a036c5a5061501ae1e7829e80a7190c12e4037938e014c280803680cb00dc4e3405380a614045ae405380a6019459989c705a62c140358adf01be15fc45d8063103a1e543f38b3d1c72058c5798d8b1af60a240e781c50ae1019602982d3160a271c03591f315bd014e0298adf05a62c1403589c680a7014c56584f91666156c1698b0506062d74031881d0f2a201c03286d70a7a2cf45ac8af3065235ec19a82391e66159485981630d1214d2032c51705a62c14565832906de40ba029c30316ba055c1818b5d0a2e13e45998b4f00a601945924053969e0c0c5ae85170d56359c40e87f9100e2d641e487f2806f2d745188037166604b46b3881d0ff201b45a780a10a2e2d641e48e150a1e080c8f08b04806f2d7401b8b4f0142018c40e87f90a2e1aac5188b590792385410191e109f22c143138b46806f2d746b381571596027c10882190d4a28c445e881d0d8a00dc592864b075e014c0ba841321e619ba036ca310a96055c0528c1d06de0c62035c1d3168e0d3c1678501002a2d72033c655162d018e28b881e80c303c441b405780f602fa013c7930daa009a029c3af0aba212445c404f83da0b840ec404d89f21bf2023c64f0f4a095413d4037865a00da022c61124e5010618186b7056642bc0678a6d167100fe28b81d080771b6c36b8258807300147cf40378a9a19243864027896a0672007c00f084d008e7d2821c80230884746400d80462f6c009800d019e0a340118bdb002222c2011c83d0046167400981ef0f7e0034067877080472044009c50300422d6c32a8b5c801b20f41f78013001a140c2e781670d3a1a5c34f86910b42008c7cf8309009a1fec5dc815305ca290c17f4023801a174c37280230ff60fa2011c0d502022f7c1b24013801a004c1f785cf02ce29d2009c00d0042140c5ed801116ad0036006804f225a03444d6801305b62f6c06a83110a0622342e586e50dc220fc8a8801480270034027912d01a20e7442b400d87de0032008d1d9000d003e32d865516a5003616d800d05de2f6c0278503225a) (q (ReplayFast.packedGroup 6 0xc0c85782b30e161af40408417011202f611882fe81131c2c15980051baa0b2c18186bd0a120acc02d860709ee163438284031f21021642680098d7a020c18190af0566021409180090b8202f416f80890012001405e8dd5115902f604282b310220bfa044c02f0d450026042808306060b0c004407780ee20da004c009024642bc06b408580ba020c18190af05660214044803d16710226042808300260174181821b0c4201b2043c05d000a00ac3b1821b0c9e2242042c5c10b8e17a2041c2b3000a020c35d8d8705f23754162822d0d7642bc06782b3036a0214032840e810b0acc349802881070acc16282b310221af417d40818a2e17fa027c32f009d019e099902e809f013c4ff40438c9a010c0f5405383161b9490f403183222122017c68f0d2e105c05285eb11190006018800100ce0d3c00a80530002019c1a78015010a021c031881d0f2a00ba018c00100ce0d3c00a803112fe018c40e877f01de055c46f40318caa0004033834f002a018c40e87950061019e000806722ba1aac00040679132207440380670e6e2444000881d01021dfc041808702ae478410188e5064a097c31e898c810300040ab87951222022404088c4811302140438325063e0ab44814081810a021c6a540678caa22d2029c06310123552000c0c7113200040e48858800300044394031810a021c4888d8b124500be6c5890a80032304063850100020c0c0008031010a02240418f1101e2402a000c031005e0224041834700ce000446488eb066e3c6c488829525de4242000c02f0062019c1a380850112020c0438d8b066a1e643ce900f1e36378c19d884303263df40008d59019a0202000c085010e362c3cd87af0112159400088f90a423f2c47a40018aca02140438d8b0f361ebc3cc833b0f2e1e3c19a818501121ac400088d70a423f2c4694001855a02f40008083010e014c06c80db0b02133c09840d99bf22632033c0850112232c483891711da0c9419e92af0f361e743d788430a42458448a85651f9500c601780850062159403380d91196241c4768325255e4b646ac40d980ce00c42b2802f010a020c04380811126362c37a87990d620cec066c053120502060428087019a2322033c0670062123435b85e3010202140418e49026e0c0c15987891dbe253c42b8d1280cf00c42468066806300bc01880d9120e074c42f40d9810e039c07180d901063c040c980ed1c920d1c476833d20f903b601780ed066a03ea073c02f01ce03b646b88cb03a6216a073c0e71222195448540e7805e00c40738085010e0c9418e87990f3e0cec3ce858101da03ba07dc085010e0c9418e87990676020c029803681df020c043898d00a62472076c089010e18f4319867f0db9039e07180d901de039c07680f183263922073c0ef01ce03b2077c337261503b6476833511d5039e041808706063bea071c0d9005e4ae2070c65b006d0366017919d00cf021c0428b13005e3374151900101c63ff2018c0850106021c48b8aeb11ae362c3cc833b00a625e2017c0d900ce039c0188151162200bc04480831e561ad427e84f70a0613248b48e5f1e52160c07840d981ce022404180310ac2449c78d802f01f500c6033803101c20d2406c80fc806300bc03380e701da2c4c077888f261a00c2077c08701062c4c69980ee806345a401881191b52106207ec0e716264b84073802f01f903b603380ed0692036606c802f01ce021404180ff1dd503b60338d1c805f039c0428083005e03540dd81bf02a2065c0cd8ec91dca140c8d784371c0e0d04774402f80ce039c1d386b50112020c69f815122d2371c295802f0d46020c04480871dfe1fdc07688ae81ff1bcc77040fd8106021c78086f31df903ee3798f2a81db34541188ef480cf019c073816d01021b4c85e8e5102ee0d24076852f082605bc364892522760d6a076c08901063c6c37986ef01f61954076892281f70214043890b0dea2472078c0850112021c48b895f15d62cac6828d8a81db0cd448840e78162019e07680e70a06019a077cb110d6a24dc27b840b01c21892076c9730caa25e2073c0e7090a151404280890106021c0768923131a244431d8d8b08621e843cd40ed810a0224041808713221f2c93586551216362c48e40e7929219544a1406780ce24c2071c677006d037e7258d5d09960ffa06ccd1d06ed03461ea8178819b231435886f4818f09fc4604029805200c416a840c81830acc06082eb044902de1918ae6809b01341af80c6809b031c32386bf009a033428b8063103a1fe42af813f1f3e080c2db8387016d033602680c7049e1afc18482aa809b013450f804d0c8e28a41ae8a1c818f036c323824f0b52074428b86bd019a47848f3834b0406486c094821b03ea031c2cc8325103e295440e86870f2613542f98bfc819b074456980c78a2e036c04fc647205d01360c280a1009a080c0c291e1255901360c280a10a2e0cb43238d4f0a8e207c40e87f91c2a2d1200cc55f00322e5a00ec96100fd006609f84fb000a004c27d855f09fa0c243e3819f009638944ff401389f6004c00e80e309fa0acc35e84bd009a00641eb404d813e013203cc94f070605140d5404d800a0acc071801d002613f400c84f911e6165c10180de8033002430e8407082d004e00e8213056601e435e8013186a0064066815305fe) (ReplayFast.packedGroup 6 0x1b4c02084210f921cfc12880d3083e117c33381c30c5a0da42c1804905120374575405b8dc61b848ca90410335003e00783110dc61b4c36f836506260c52007c0cf069e016c20e8075001e1b8c1358e6a801f1b4c127862b050247fc02e8e4b0e7e3954333845f062e19dc007405d8dc602c4735405b86ae039202cc6d31caa090a02bc6a7116d00be1068a72803b02c4002864f005e14dc48290bd0039015624c823a803b007401a404f8c7e0b72023c5030011010e094846c808300dc32a8b3a807b141400a400ba3c208544c091e70696002c00484fb0285002e8f0821504fe083418091e7069618d41598117052209dc06782a11416145c176915323821794005403b89f6002201cc1e1180a311a018c32b0162193c24f81711a6a4c9c0f8402f8aaa193c05884130732116a00ac00500120052016c559005a127c22c402983ce244a012c6411271000600091ce802f00043da400f80020a6a004c179001e00a401c80170062162c16183030012009401e860f008217b2012c6bb005e00a401c801700620dd431a8005058604a418182b300761a8c26f84b31d2623c40218621004219348ce89ff1186128c0ea8201004a24ec54c81c9185d010e018802f00721aec01482c3002e0dd42f4803b800a2f442d285a30b3a1944047824d004a155c1394031805200e416180310606002406580050c421774010864d101e0a8c15b4039806200bc00b802900120acc002803b00720dd40658a49047a167415182b707663f341194039807600a401c8303008e18840048017006200ec01486bd0196162c02140478b8a227a01dc00900520c0c00b86bd007200c401782b3000a00ec108861f0196162c1ba8c9f0b7e20fc7e68dd5017900ee014830301021af401c8031005e0acc30e803b03de07d47e6804f05fd00ee0148039002e00c400483030c3a032c2c8803b043601543fe8005005e0dd45e8863509f2020435e82b3008e094c16b84ef0cba07b40334047808e27fa01dc02f005200e400b803100120c0c30e80cb06ea18d427c80810d7a0acc002820d0c9e09a4138843304a63464446812f00762cdc8174047800a203c1a88f6f02be39f2021c5ed0bd20106171886c807300a41818038806300a41818005075500be02f8017005200241f1862d0b1618c4378846f0d1e1a640aa8c9f09ee45ac07482e105c610848cd80df083a144c2118457236d005e01483030012001401786990dc6142400b801309d60b0c018402f80520c0c00482b3000a142400b801311e600bc018403d87621882018c0c3004202ca017c0050a12005c20382c30222129c06585bd016500a65ee916700b2002401780cf00520fec045803100ca010a018cbdd005e033c004897122ce00a41fd8031016200f2018c059032a129c2c9837512d23722014c04100620104004802f0a0200a2020d167007a024c5ee8059001200bc4b880cf05661af40208043000a2f44253817f1a1a05bc23a807880871af4159817300c10106032817f094d00f600292ad00620024017897122ce164c0028029071a141c02b4031805e033c004897117ba459c1ba85c500d60e3444f8080805318841a88028805f101c5ee4029a1622f9485c400980120acc857802f0d7600a42ce803106060b8c6b780410b8e1c5c4008021007a1a342708b730156230c012919d040100f6014802f0d760024857803105c6213c6b740318b3a1aec15980cf0e2e459c159880109c22dcc41e88a2805300bc35d90af00120acc0028031005200f406782c900b6045c38284e10d46052c4b1403d807a00c2020c6970be500a6014803d86061882014c05d0d7642bc15980cf100202fc0148dcb010e00d2018c02f00120acc857806d00621aec01e880100820b8c89a87ef0086031c009892c80871a74159804280831fbc163403189fa0102017c2b3008e0b2c159802f0c3642bc03984170012020c173892d010e01dc106803107ad01de02e861b215e01cc20b80768107459c023c02f0c3642bc039841700120acc04182f3008d020e017861b215e01cc20b80090566001404182e114861e441788a05095e13e4382408385660bf4004802f0c3642bc039841705660b9c023c8010fdd00be85780470012020c04282e3005e0acc7e685c100422232042c005075a0a8c8578047019e002404180812116203c01085c10d7a0302041c303071a281404b81171c91011e30f85c70f11010e74a82ca8013020c18180470c3e011c004808306060acc00286bb010a3e7c04d9283045a179402d82b3000a18841c781830086046c5dc409b86061aec16f86210b3a17ca042c005054602140418009008e026c1598d570d760c0c8578db910021c1401088c31b96009204dc05b0d760c0c8578005019a035c4f291b3028600842ce811b101e026a06bc05b0d760acc09c84e101ae0bfc6ea8db912c5035e35d82b3048a179493686a2819b001415140b381860226059804d1355011e00490af0566022435d8047082e2004165805b09ce0d12063c801000a49cc7cf87051c2216ac3278882808f022400480830606001441e80c724e63e7c10f8303000a3e7c02d927300da1aec1598d5700de1c2459c83b7117e44d403a91e9008d031e28b80890d7600240418303215e001404283510546203c423859d0c56192c132408980120acc50980090106))) (q (ReplayFast.packedGroup 6 0x37c4320801319c60052007c00d0afe036c000800f169601243558b82801f003435685fd001e2f5a009c001163e055c5c4400f8792055c1b7400d802a000401b80671682055c561864309f6036c6f8832515d5002e10c8020800307440008013002d00060e8800b0002433c00b800b0a2e16a44718063103a1fe40068001001e00a42d88203028e1afc00f879305660cfc7cf838f00de04a426a88670966010436985fb17e900a600f800b0b362c8a000c00d00c61b1400585a90d4a238c007801f1646000438683230051000628b8063103a1fe446c838907263854355881b001613440f282b1000200a632a8c248003018c41387a9103643f48d692db08e603d40d482830001007e031881d0f261fe428b86bf00e2010c02c400f80160034031881d0ff2145c01491e1040601648f38129002e08341a582b30a2e16a44718063103a1fe410185b10b2e1e4c65489450cb6329435d818310ce0102006c00d00162c6a006c00d0016007c1598017067e013c031881d0ff2145c015800f23c2080c1068e150b62165c4ab82ec805702dc57c401f8566003400b833f0016013c031881d100e1fe436285170d4a225c18d873500822cac16981ad1662236470a842b040634441c78237038e080410e400d8016013c031881d0ff2145c3528147040638540068bf30e69003600581470a2e018c40e87f90406385436d802a80170744005801509f6005c28b802d006a007c55991e700c620743fc880705660e6401886c50c9e003424f81f3008200bc517400d802e074428b8063103a1fe440382b3002a13ec0058399006200b401a801f1566479c35280db0019007e1cc864f0ac202c468680a7105639ac1c1801f00660acc06782ec806b00cc27d82b30c9e0b2c55980b1232900c631c859b1c2a080c1658aa11565002e0e8801509f6005c031881d100e1fe428b800b0c72166c46c8e15070e080c5508a73049a193c8ca91e1178a0922017c5410d5600bc63d8b30805f27bc02b8a1680171afc00b81d10a2e018c40e87f9002a00b401884fb0c9e1a9401e800b06422cdc00686d7145e41b401c400d966e1b1440e85a90e1a02746c78b671415002e00a803d093e156400b84fb0d7e074428b8063103a1fe40168031005e002c05780350c9e00342299137193d003600a800d002d00f600b801509f61afc0e8851700c620743fc802d0062002c057800d0d7e005c00a81d10a2e018c40e87f9005a00c400580170152005427d864f0d7e00f469285530dfa4784180924f23d60322005c017002a13ec35f81d10a2e018c40e87f9005a00c4017864f232a002c14e803f0aa600f64b3804101b6018c40e803d23cd00fe327829d17161174692805509421bf4180851f0665002e00b820300c620743c987f90a2e0e1c2d985b70d0e1b5c00584d3152a00e650181c9185500c61e782b3059e193c211824f0b5206142b080b102de0cfc180803f093e44c44be838700621b4c85e8367006a0b0c0ef807f072a452c986912725e207fc0cd862501f2263c30c80390b6e05745054039809a00e491f8a4b014500fe18082b3067e02c401f805b021901367968ea9247e253201ccf211c323bdc14580f3007100fe0588561041a229a016c01509f6005c031881d0ff2145c32785a9011a022c0488883005a215410187311c2a21ac4ba81d3123e479c88580eb221900f6094879310ce00ae5ff8a95094a3302006c00d02860d9a013c53b004d00a6031881d0ff2145c0154017802e05a4031881d0ff2145c014802b807a3852014c03f0056005c0b48063103a1fe428b82cf0b521afc8f0834b0602080c90d821b0fda206400381f5005241ec2dc8618807f00ac00b816900c620743fc8517007a38545ce403d84064782015c04d002e05a4031881b21fa16a400a91e1069600f4206821b065e0d0c015849d1afe0c048318505177500f637d91e106020acc1b0921b081a0bd499c884a802f074403188230e2a0184026857f007a108c00a83cf007e48644ff803721e2198432f81cf0922071400b406180c216a4352801500ca15fc0e88063103a13ec06d807280cb2ae40358ab7007e018440f8335104e1ea41aa806d00ca00f2036ce41172101960308ab7066a00fc40f88270f520d5400a84fb157e16a40e8828301ea237423981a90aca206c40e87f90d5601ec24f88d5205e01943728041015a00b40f98f6d006a077c16c8b9d11b213441c483930562000201ec1d1007a018c41387a910461c5440e803f056601b457c809915ed01b601f8037002a0f3c0368abd21e20c1423380f709220a3c0d38017802e1f42036c099157e2d84182406b80d600f40368a1f00da28640508077143901b60508063103a01b403a81b30a962b9c03bc063104e1ea419a8305006d01d605080750a962afa03ac063103a01842d486a500e72e5439a406d80c6207457c854b00da2d942528b7e80db145c030809e80d716a4044406789fe0052032c53d048d01861d4805d133e19740e88063103a0acc28b8099022a158435587930ff21b6c03082cb067204a409b87db09aa010425986d3230217ea030c2031c2a2df202ec4fb0029016632282cc8093055c563400f801e1b84024827b0626012436f862b019e02ec38083648093003c02d800f05a602c418982630c460c4c02c856f0d1e1a643e286f103c6) (q (ReplayFast.packedGroup 5 0x1400480190005002600a82bc800705640af800280030004018801303a62caa002c03700360054016800f0012004c010800d057a001400e8b4103a600ca002c41d002a3e040088005000e3d143848fcc8043004c070802503a62d0a00dc001006e0054014800f0036004c06d82bd004200ac0e98ac280570a546e28ddc80430004018800b003e008401386590055001615f80048047008c002400d808a0032003c007256100ce0038afe8063001c57c402f800e287a016c007068d00ae0038b028053001c1514027800e2bf2012c0071601008e367800c8043001c55c401f800e2b8200cc00d002a140c00d400b800e2b42001c0031c75001600680470009001e13f800c800b0034281801b0032002473f8005214a007c8514005801a002c0008019003600848508023000e1acc00280e100262f442538449004a009c3088d6e804f003400984a7016a11140008009019e36ac3c28ce4804b00647859085040a40aa011c00d22ee08bc029929e8043006c00c80091cfe0344851400b800a03840098b0100162d0a00dc005068d0066006832f00321be41b1401997620056023800c802714040064009801a012c0048005068e101c1fe88e922e601f402f92a300021ad400d80d502f60b2c35080952472004c70090711431004e062818d0e922d7c0968068801f140c006c0370caa0032000c4fd0026000427d800f003a00da007c35f09fa13e400780190029003e00984fb09fa00ec0028621001e0a8c028908a802713f427d803b00a213ec27e802109f234dc00989d0804313f41af813f09f2005200fc3d902f100763028178802f1554020400180022d4200ac0010185004e0008180801f0004407400d80022d6a005c1d313fd000602e800d0afe000406d800f001622ac5158aed165a1aac8ae881d002a004c191832515fe2b1401380411cda0072009c00d0afe036c009401580022c7c00686ab22ba20943d9803711c60094244896b06ba0c9432d84b10aca2bfc5628b4b008205ac10686b90aaa3db42628213024a13dc01187c68017007c0078017002a002c671830e801700346b388250f660084108800b002a2b9401b848912d6196c258856500562bba00fc00f002e055c00f832500522af401b8d67104a1ecc010821100160054006848912d6196c2588565009200ae0208f6d0f7e1554011402982ae00546718710803f1aac0ab800d0afe036c052836f0d85005e0ab800d0afe036c1c28a19002e37c2007c001030a003c1c2832702ae2bb2007c00d0afe036c000800f15da055c6f88ab7002f190c01b400f806e00342bf80db001e004e1e48df0801f0034007857f01b6) (ReplayFast.packedGroup 2 0x2313fe00640038005002a007c15e80010f8e000a000c007002a002c0028001002604b40178129004e002400b819880130ab42b481591081001e00a82bd000a000401b801500121f1c3548129000e066429c855b002e15846ee84b50252074c5758ac3163a0c8c05c82291681001e00980068013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37329 : (runProg 6 (evenMask 217) (s37329,get4 s37329 0) p37329).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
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
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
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
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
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
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h3 h16 h20 h28 h55 h63 h64 h76 h80 h84 h87 h90 h93 h94 h99 h107 h108 h117 h120 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u119 := (R u55 Z2825 55)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s37329 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3795,Z7338,(R u1 Z4 1)⟩,⟨Z859,(R Z4860 u76 76),Z859,Z859⟩,⟨Z1879,(R (R Z5548 u93 93) u120 120),Z1879,Z1879⟩,⟨Z2674,Z6680,Z2674,Z2674⟩⟩,⟨⟨Z194,(R Z4110 u120 120),(R Z7671 u99 99),Z194⟩,⟨(R u7 Z1137 7),Z5005,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2036,(R Z5703 u117 117),Z2036,Z2036⟩,⟨(R u57 Z2939 57),(R Z6840 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4356 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u90 Z1421 90),(R (R Z5122 u20 20) u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z5942,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3318,Z6979,Z3318,Z3318⟩⟩,⟨⟨(R Z650 u93 93),(R Z4680 u117 117),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u65 Z1703 65),Z5245,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u16 Z2458 16),(R Z6256 u28 28),(R u16 Z2458 16),(R u16 Z2458 16)⟩,⟨Z3531,Z7143,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3861,Z7492,(R u65 Z24 65)⟩,⟨Z932,(R (R Z4909 u20 20) u84 84),Z932,Z932⟩,⟨(R Z1923 u117 117),(R Z5595 u120 120),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6735,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨Z271,(R (R Z4150 u20 20) u84 84),(R Z7733 u28 28),Z271⟩,⟨(R (R Z1229 u84 84) u87 87),Z5036,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2069,(R Z5740 u120 120),Z2069,Z2069⟩,⟨(R u121 Z2963 121),Z6869,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4458 u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1473 u61 61),(R (R Z5143 u20 20) u84 84),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2319 u61 61),Z6012,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3353,Z7007,Z3353,Z3353⟩⟩,⟨⟨Z705,(R Z4739 u76 76),Z705,Z705⟩,⟨Z1744,(R Z5419 u93 93),Z1744,Z1744⟩,⟨(R u121 Z2542 121),Z6408,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3610,(R Z7181 u99 99),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3883,(R Z7549 u99 99),(R u1 Z40 1)⟩,⟨Z1047,Z4935,Z1047,Z1047⟩,⟨Z1957,(R Z5640 u120 120),Z1957,Z1957⟩,⟨(R u62 Z2786 62),Z6759,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4183 u20 20) u84 84),(R Z7761 u28 28),(R u7 Z305 7)⟩,⟨(R u90 Z1322 90),(R (R Z5065 u20 20) u84 84),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u121 Z2117 121),(R (R Z5783 u117 117) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3092 u44 44) u64 64),Z6895,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u90 Z486 90),Z4530,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1574,(R (R Z5172 u20 20) u84 84),Z1574,Z1574⟩,⟨(R u62 Z2358 62),Z6084,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3412,Z7055,Z3412,Z3412⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1764,Z5452,Z1764,Z1764⟩,⟨Z2596,Z6484,Z2596,Z2596⟩,⟨Z3656,Z7240,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4010 u76 76),Z7603,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1103,Z4980,Z1103,Z1103⟩,⟨(R u7 Z1981 7),Z5670,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u63 (R u55 Z2834 55) 63),Z6813,(R u63 (R u55 Z2834 55) 63),(R u63 (R u55 Z2834 55) 63)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4240 u117 117),(R Z7821 u99 99),(R u71 Z331 71)⟩,⟨Z1373,(R (R (R Z5102 u20 20) u84 84) u93 93),Z1373,Z1373⟩,⟨Z2171,(R (R Z5857 u117 117) u120 120),Z2171,Z2171⟩,⟨(R u126 Z3197 126),Z6923,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4624,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R Z1654 u94 94),Z5209,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u126 Z2394 126),Z6180,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3469,Z7104,Z3469,Z3469⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4813 u76 76) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1834,(R Z5516 u93 93),Z1834,Z1834⟩,⟨(R u55 Z2632 55),(R Z6576 u99 99),(R u55 Z2632 55),(R u55 Z2632 55)⟩,⟨Z3733,Z7267,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3805,(R (R Z7355 u28 28) u99 99),(R u1 Z12 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z4883 u76 76),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1894,(R (R Z5562 u93 93) u117 117),Z1894,Z1894⟩,⟨Z2683,Z6717,Z2683,Z2683⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4124 u20 20) u84 84),(R Z7692 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u55 (R u7 Z1145 7) 55),(R Z5009 u120 120),(R u55 (R u7 Z1145 7) 55),(R u55 (R u7 Z1145 7) 55)⟩,⟨Z2044,Z5711,Z2044,Z2044⟩,⟨(R u57 Z2946 57),(R Z6846 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4402 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5127 u20 20) u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u108 (R Z2294 u76 76) 108),Z5964,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3322,Z6990,Z3322,Z3322⟩⟩,⟨⟨(R u16 Z654 16),Z4702,(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1720,(R Z5264 u117 117),Z1720,Z1720⟩,⟨Z2482,Z6272,Z2482,Z2482⟩,⟨Z3550,Z7150,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3866,Z7520,(R u65 Z28 65)⟩,⟨(R (R Z942 u3 3) u20 20),(R (R Z4914 u20 20) u84 84),(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,⟨Z1928,Z5610,Z1928,Z1928⟩,⟨Z2726,Z6740,Z2726,Z2726⟩⟩,⟨⟨Z289,(R (R Z4166 u20 20) u84 84),(R (R Z7741 u28 28) u99 99),Z289⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z5043 u117 117),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨Z2078,(R (R Z5747 u117 117) u120 120),Z2078,Z2078⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6876,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z440,Z4472,Z440,Z440⟩,⟨(R u62 Z1515 62),(R (R Z5149 u20 20) u84 84),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2332,Z6032,Z2332,Z2332⟩,⟨Z3372,Z7022,Z3372,Z3372⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R Z4744 u76 76),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1752,(R Z5426 u93 93),Z1752,Z1752⟩,⟨Z2560,(R Z6424 u99 99),Z2560,Z2560⟩,⟨Z3619,Z7203,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3903 u20 20) u84 84),(R Z7578 u28 28),(R u1 Z45 1)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),Z4955,(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z1963,(R (R Z5647 u117 117) u120 120),Z1963,Z1963⟩,⟨(R u62 Z2792 62),(R Z6772 u99 99),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4199 u93 93),(R Z7780 u99 99),(R u7 Z314 7)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R (R Z5069 u20 20) u84 84) u117 117),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5825 u120 120),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3104,Z6901,Z3104,Z3104⟩⟩,⟨⟨Z499,(R Z4543 u120 120),Z499,Z499⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R Z5176 u20 20) u84 84),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R u62 Z2365 62),Z6116,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3422,(R Z7061 u99 99),Z3422,Z3422⟩⟩,⟨⟨(R u16 Z770 16),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u16 Z770 16),(R u16 Z770 16)⟩,⟨(R (R Z1789 u3 3) u43 43),(R Z5470 u120 120),(R (R Z1789 u3 3) u43 43),(R (R Z1789 u3 3) u43 43)⟩,⟨Z2605,Z6504,Z2605,Z2605⟩,⟨Z3670,(R Z7248 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z156,(R Z4030 u76 76),(R Z7613 u99 99),Z156⟩,⟨Z1109,Z4985,Z1109,Z1109⟩,⟨(R u7 Z1990 7),Z5685,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 (R u55 Z2840 55) 63),Z6820,(R u63 (R u55 Z2840 55) 63),(R u63 (R u55 Z2840 55) 63)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z4248,Z7835,(R u16 (R u7 Z336 7) 16)⟩,⟨Z1378,(R (R (R Z5107 u20 20) u84 84) u93 93),Z1378,Z1378⟩,⟨Z2180,(R Z5864 u117 117),Z2180,Z2180⟩,⟨(R u126 Z3207 126),Z6927,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z609,(R Z4640 u120 120),Z609,Z609⟩,⟨Z1659,(R Z5225 u93 93),Z1659,Z1659⟩,⟨(R u63 Z2404 63),(R Z6196 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3488,Z7120,Z3488,Z3488⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z4823 u76 76) u93 93) u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1856,(R Z5522 u93 93),Z1856,Z1856⟩,⟨(R (R Z2660 u99 99) u119 119),Z6592,(R (R Z2660 u99 99) u119 119),(R (R Z2660 u99 99) u119 119)⟩,⟨Z3750,(R Z7275 u99 99),Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3829,Z7367,(R u1 Z16 1)⟩,⟨(R u90 Z899 90),(R (R Z4890 u76 76) u117 117),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1899,(R (R Z5573 u93 93) u117 117),Z1899,Z1899⟩,⟨Z2694,Z6723,Z2694,Z2694⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4134 u20 20) u84 84) u93 93),Z7699,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1182,Z5015,Z1182,Z1182⟩,⟨Z2052,Z5715,Z2052,Z2052⟩,⟨(R u121 Z2955 121),Z6857,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4411 u93 93) u120 120),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1458,(R (R Z5132 u20 20) u84 84),Z1458,Z1458⟩,⟨Z2302,Z5984,Z2302,Z2302⟩,⟨Z3331,(R Z6995 u28 28),Z3331,Z3331⟩⟩,⟨⟨Z677,(R Z4714 u117 117),Z677,Z677⟩,⟨Z1729,(R Z5295 u120 120),Z1729,Z1729⟩,⟨(R u108 Z2491 108),Z6356,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3579,Z7160,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3875,Z7531,(R u65 Z32 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R (R Z4918 u20 20) u84 84) u120 120),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1948,Z5625,Z1948,Z1948⟩,⟨Z2738,Z6745,Z2738,Z2738⟩⟩,⟨⟨Z293,(R (R Z4172 u20 20) u84 84),(R Z7746 u28 28),Z293⟩,⟨(R u57 Z1254 57),(R (R Z5051 u117 117) u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2082 u120 120),Z5766,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6887,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z462,(R Z4499 u117 117),Z462,Z462⟩,⟨Z1554,(R (R (R Z5153 u20 20) u84 84) u117 117),Z1554,Z1554⟩,⟨Z2342,Z6052,Z2342,Z2342⟩,⟨Z3378,Z7042,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z722 7),(R Z4749 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1756,Z5435,Z1756,Z1756⟩,⟨Z2582,Z6444,Z2582,Z2582⟩,⟨Z3635,Z7210,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3963 u120 120),(R (R Z7590 u28 28) u99 99),(R u65 Z65 65)⟩,⟨Z1077,(R Z4968 u93 93),Z1077,Z1077⟩,⟨Z1969,Z5657,Z1969,Z1969⟩,⟨(R (R Z2821 u117 117) u120 120),Z6795,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z318 71),Z4216,(R Z7800 u99 99),(R u71 Z318 71)⟩,⟨Z1355,(R (R Z5089 u20 20) u84 84),Z1355,Z1355⟩,⟨Z2141,(R Z5839 u117 117),Z2141,Z2141⟩,⟨(R Z3119 u122 122),Z6908,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R (R Z519 u3 3) u43 43),Z4564,(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,⟨(R u16 Z1614 16),(R (R Z5181 u20 20) u84 84),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u126 Z2380 126),(R Z6132 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3430,Z7084,Z3430,Z3430⟩⟩,⟨⟨(R u16 Z776 16),(R Z4778 u76 76),(R u16 Z776 16),(R u16 Z776 16)⟩,⟨Z1819,(R Z5499 u117 117),Z1819,Z1819⟩,⟨(R Z2611 u122 122),Z6524,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3689,(R Z7255 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u20 20),(R (R Z4050 u20 20) u84 84),Z7634,(R (R Z165 u3 3) u20 20)⟩,⟨Z1121,Z4992,Z1121,Z1121⟩,⟨(R u55 (R u7 Z1996 7) 55),Z5691,(R u55 (R u7 Z1996 7) 55),(R u55 (R u7 Z1996 7) 55)⟩,⟨(R u55 Z2882 55),Z6827,(R u55 Z2882 55),(R u55 Z2882 55)⟩⟩,⟨⟨(R u7 Z340 7),Z4328,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1386,(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),Z1386,Z1386⟩,⟨(R u108 (R u107 Z2221 107) 108),Z5878,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R u63 Z3230 63),(R Z6961 u28 28),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z621,Z4654,Z621,Z621⟩,⟨(R u1 Z1672 1),(R Z5233 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2423 u43 43),Z6212,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3500,(R Z7128 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z843 65),(R Z4836 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1860,(R (R Z5529 u93 93) u120 120),Z1860,Z1860⟩,⟨(R (R Z2664 u99 99) u119 119),Z6612,(R (R Z2664 u99 99) u119 119),(R (R Z2664 u99 99) u119 119)⟩,⟨Z3759,Z7284,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3854,(R Z7378 u99 99),(R u65 Z20 65)⟩,⟨(R u90 Z910 90),(R (R Z4904 u20 20) u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1919,(R (R Z5578 u93 93) u120 120),Z1919,Z1919⟩,⟨(R (R Z2714 u84 84) u120 120),Z6729,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z267,(R (R Z4139 u20 20) u84 84),Z7707,Z267⟩,⟨(R Z1205 u20 20),Z5019,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2057,Z5732,Z2057,Z2057⟩,⟨(R u121 Z2959 121),(R Z6863 u99 99),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4450,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1469 u61 61),(R (R Z5136 u20 20) u84 84),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2310,Z6000,Z2310,Z2310⟩,⟨Z3339,(R Z7002 u99 99),Z3339,Z3339⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R (R Z4733 u20 20) u76 76) u84 84),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1739,(R Z5303 u117 117),Z1739,Z1739⟩,⟨(R u57 Z2509 57),(R Z6376 u99 99),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3594,Z7176,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3879,(R Z7539 u99 99),(R u1 Z36 1)⟩,⟨Z1032,Z4929,Z1032,Z1032⟩,⟨Z1953,(R Z5634 u117 117),Z1953,Z1953⟩,⟨(R u62 Z2777 62),(R Z6754 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z297,(R (R (R Z4178 u20 20) u84 84) u120 120),(R (R Z7752 u28 28) u99 99),Z297⟩,⟨(R u121 Z1276 121),(R (R Z5060 u20 20) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2093 57),(R Z5776 u120 120),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6891 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u90 Z476 90),Z4516,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u63 Z1563 63),(R (R Z5167 u20 20) u84 84),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2348,Z6068,Z2348,Z2348⟩,⟨Z3385,(R Z7046 u99 99),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4756 u20 20) u76 76) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1760,Z5446,Z1760,Z1760⟩,⟨Z2587,Z6464,Z2587,Z2587⟩,⟨Z3645,(R Z7220 u99 99),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z3979 u20 20) u76 76) u84 84),(R Z7595 u28 28),(R u65 Z69 65)⟩,⟨Z1086,(R (R Z4975 u93 93) u117 117),Z1086,Z1086⟩,⟨Z1974,Z5664,Z1974,Z1974⟩,⟨(R u55 Z2829 55),Z6804,(R u55 Z2829 55),(R u55 Z2829 55)⟩⟩,⟨⟨(R u71 Z324 71),Z4228,Z7810,(R u71 Z324 71)⟩,⟨(R Z1364 u28 28),(R (R Z5096 u20 20) u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2161,(R Z5850 u120 120),Z2161,Z2161⟩,⟨(R u62 Z3192 62),Z6915,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u16 Z547 16),(R Z4578 u120 120),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨Z1639,(R (R (R (R Z5187 u20 20) u84 84) u117 117) u120 120),Z1639,Z1639⟩,⟨(R u126 Z2388 126),Z6148,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3446,(R Z7097 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u16 Z782 16),(R (R Z4799 u76 76) u93 93),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1825,(R Z5510 u93 93),Z1825,Z1825⟩,⟨(R u55 Z2620 55),(R Z6549 u28 28),(R u55 Z2620 55),(R u55 Z2620 55)⟩,⟨Z3706,Z7262,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4064,(R Z7647 u28 28),(R Z190 u84 84)⟩,⟨(R Z1127 u94 94),(R Z4999 u120 120),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2018 71),Z5696,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2897,Z6834,Z2897,Z2897⟩⟩,⟨⟨(R u7 Z344 7),Z4343,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1390,(R (R Z5117 u20 20) u84 84),Z1390,Z1390⟩,⟨(R u108 (R u107 Z2269 107) 108),Z5906,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R u126 Z3303 126),Z6971,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z632,(R Z4663 u120 120),Z632,Z632⟩,⟨(R u1 Z1678 1),Z5240,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u107 Z2438 107),Z6244,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3519,Z7137,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4846 u76 76) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u108 Z1864 108),(R (R Z5539 u93 93) u120 120),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2668,(R Z6644 u99 99),Z2668,Z2668⟩,⟨Z3776,(R Z7325 u99 99),Z3776,Z3776⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3799,Z7341,(R u1 Z5 1)⟩,⟨Z864,(R (R Z4864 u76 76) u117 117),Z864,Z864⟩,⟨Z1885,(R Z5549 u93 93),Z1885,Z1885⟩,⟨Z2677,Z6681,Z2677,Z2677⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4112 u120 120),Z7680,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u55 (R u7 Z1139 7) 55),Z5006,(R u55 (R u7 Z1139 7) 55),(R u55 (R u7 Z1139 7) 55)⟩,⟨Z2038,(R Z5705 u120 120),Z2038,Z2038⟩,⟨(R u57 Z2940 57),(R (R Z6841 u28 28) u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4359 u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u90 Z1424 90),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z5956,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3319,Z6980,Z3319,Z3319⟩⟩,⟨⟨(R Z651 u93 93),(R Z4683 u120 120),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1704 65),Z5252,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u16 Z2463 16),Z6260,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3545,(R Z7145 u99 99),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3862,Z7503,(R u65 Z25 65)⟩,⟨Z935,(R (R Z4910 u20 20) u84 84),Z935,Z935⟩,⟨Z1924,Z5601,Z1924,Z1924⟩,⟨(R u55 Z2722 55),Z6737,(R u55 Z2722 55),(R u55 Z2722 55)⟩⟩,⟨⟨Z272,(R (R Z4158 u20 20) u84 84),(R (R Z7734 u28 28) u99 99),Z272⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z5038 u117 117),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨Z2071,Z5741,Z2071,Z2071⟩,⟨(R (R u121 Z2964 121) u122 122),Z6871,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4459 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u62 Z1504 62),(R (R (R Z5144 u20 20) u84 84) u117 117),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2320 u61 61),Z6020,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3355,(R Z7009 u99 99),Z3355,Z3355⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R Z4740 u76 76),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1746,(R Z5420 u93 93),Z1746,Z1746⟩,⟨(R u121 Z2547 121),(R Z6412 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3613,Z7183,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3886,Z7558,(R u1 Z41 1)⟩,⟨Z1049,(R Z4952 u93 93),Z1049,Z1049⟩,⟨Z1959,Z5641,Z1959,Z1959⟩,⟨(R u62 Z2787 62),Z6761,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4184 u20 20) u84 84),Z7771,(R u7 Z306 7)⟩,⟨(R u90 Z1328 90),(R (R Z5066 u20 20) u84 84),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u121 Z2119 121),(R Z5786 u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6896,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4539 u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1585,(R (R Z5173 u20 20) u84 84),Z1585,Z1585⟩,⟨(R u62 Z2360 62),Z6092,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3413,Z7056,Z3413,Z3413⟩⟩,⟨⟨(R Z754 u80 80),(R (R (R Z4763 u20 20) u76 76) u84 84),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1771,Z5459,Z1771,Z1771⟩,⟨Z2598,(R Z6496 u28 28),Z2598,Z2598⟩,⟨Z3661,(R Z7241 u99 99),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4018 u76 76),Z7607,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1105,Z4981,Z1105,Z1105⟩,⟨(R u7 Z1984 7),Z5681,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u63 (R u55 Z2836 55) 63),Z6815,(R u63 (R u55 Z2836 55) 63),(R u63 (R u55 Z2836 55) 63)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4242 u120 120),(R Z7825 u99 99),(R (R u71 Z333 71) u87 87)⟩,⟨Z1375,(R (R (R Z5103 u20 20) u84 84) u93 93),Z1375,Z1375⟩,⟨(R u108 Z2173 108),(R Z5858 u117 117),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u126 Z3198 126),Z6924,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z599,Z4630,Z599,Z599⟩,⟨(R (R Z1655 u80 80) u94 94),Z5210,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2396,Z6184,Z2396,Z2396⟩,⟨Z3470,Z7107,Z3470,Z3470⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4814 u76 76) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1837,(R (R Z5517 u93 93) u117 117),Z1837,Z1837⟩,⟨Z2633,Z6577,Z2633,Z2633⟩,⟨Z3735,Z7269,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3806,(R Z7356 u28 28),(R u1 Z13 1)⟩,⟨(R (R Z890 u20 20) u26 26),(R (R Z4885 u76 76) u117 117),(R (R Z890 u20 20) u26 26),(R (R Z890 u20 20) u26 26)⟩,⟨Z1895,(R (R Z5563 u93 93) u120 120),Z1895,Z1895⟩,⟨(R Z2689 u20 20),Z6719,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4130 u20 20) u84 84),(R Z7695 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1146 7),Z5010,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2047,Z5712,Z2047,Z2047⟩,⟨(R u57 Z2947 57),Z6853,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4407 u93 93) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1449,(R (R Z5128 u20 20) u84 84),Z1449,Z1449⟩,⟨Z2295,Z5968,Z2295,Z2295⟩,⟨Z3326,(R Z6992 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u16 Z656 16),(R (R Z4710 u117 117) u120 120),(R u16 Z656 16),(R u16 Z656 16)⟩,⟨Z1723,(R Z5265 u120 120),Z1723,Z1723⟩,⟨(R u108 Z2485 108),Z6276,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3572,(R Z7153 u99 99),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3868,(R Z7522 u28 28),(R u65 Z29 65)⟩,⟨(R Z943 u3 3),(R (R Z4915 u20 20) u84 84),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1929,(R Z5613 u117 117),Z1929,Z1929⟩,⟨Z2729,(R Z6741 u99 99),Z2729,Z2729⟩⟩,⟨⟨Z290,(R (R Z4168 u20 20) u84 84),(R Z7742 u28 28),Z290⟩,⟨Z1235,(R Z5044 u120 120),Z1235,Z1235⟩,⟨(R Z2079 u120 120),(R Z5750 u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6881,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z444,Z4476,Z444,Z444⟩,⟨(R u62 Z1516 62),(R (R Z5150 u20 20) u84 84),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2334,Z6036,Z2334,Z2334⟩,⟨Z3373,Z7024,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z716 7),(R Z4745 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1753,(R (R Z5427 u93 93) u117 117),Z1753,Z1753⟩,⟨Z2566,Z6428,Z2566,Z2566⟩,⟨Z3620,Z7204,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3947,Z7579,(R u65 Z62 65)⟩,⟨(R (R Z1074 u93 93) u117 117),Z4961,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1965,(R Z5648 u117 117),Z1965,Z1965⟩,⟨(R u126 Z2815 126),Z6774,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z315 7),Z4203,Z7789,(R u7 Z315 7)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R Z5070 u20 20) u84 84) u120 120),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u121 Z2126 121),(R Z5828 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u108 Z3114 108),Z6903,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R Z514 u3 3),Z4548,(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R Z5178 u20 20) u84 84),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u62 Z2367 62),Z6120,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3425,Z7063,Z3425,Z3425⟩⟩,⟨⟨(R u16 Z771 16),(R Z4771 u76 76),(R u16 Z771 16),(R u16 Z771 16)⟩,⟨(R (R Z1790 u3 3) u43 43),Z5483,(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,⟨(R Z2607 u122 122),(R Z6508 u99 99),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3671,(R Z7249 u28 28),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),(R (R Z4036 u76 76) u117 117),(R Z7616 u99 99),(R (R Z162 u3 3) u20 20)⟩,⟨Z1114,(R Z4987 u117 117),Z1114,Z1114⟩,⟨(R u7 Z1992 7),Z5687,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 (R u55 Z2842 55) 63),Z6821,(R u63 (R u55 Z2842 55) 63),(R u63 (R u55 Z2842 55) 63)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4315 u93 93),Z7846,(R u7 Z337 7)⟩,⟨Z1379,(R (R (R Z5108 u20 20) u84 84) u93 93),Z1379,Z1379⟩,⟨(R Z2187 u122 122),(R Z5866 u120 120),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z6929,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z615,Z4642,Z615,Z615⟩,⟨(R u1 Z1663 1),(R Z5230 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u63 Z2409 63),Z6200,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3489,(R Z7121 u99 99),Z3489,Z3489⟩⟩,⟨⟨(R u1 Z828 1),(R Z4826 u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1857,(R Z5524 u93 93),Z1857,Z1857⟩,⟨(R Z2661 u119 119),Z6596,(R Z2661 u119 119),(R Z2661 u119 119)⟩,⟨Z3754,(R Z7276 u99 99),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3830,(R Z7370 u99 99),(R u1 Z17 1)⟩,⟨(R u90 Z907 90),(R (R Z4891 u76 76) u120 120),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1902,(R (R Z5574 u93 93) u120 120),Z1902,Z1902⟩,⟨Z2695,(R Z6724 u99 99),Z2695,Z2695⟩⟩,⟨⟨Z247,(R (R (R Z4135 u20 20) u84 84) u93 93),Z7700,Z247⟩,⟨Z1191,Z5016,Z1191,Z1191⟩,⟨Z2053,(R Z5728 u117 117),Z2053,Z2053⟩,⟨(R u121 Z2956 121),Z6858,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4426,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1459,(R (R Z5133 u20 20) u84 84),Z1459,Z1459⟩,⟨Z2304,Z5988,Z2304,Z2304⟩,⟨Z3333,(R Z6996 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z683,(R Z4716 u117 117),Z683,Z683⟩,⟨Z1732,Z5296,Z1732,Z1732⟩,⟨(R u108 Z2497 108),Z6360,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3589,Z7164,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3876,(R Z7532 u99 99),(R u65 Z33 65)⟩,⟨(R Z967 u84 84),(R (R Z4919 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1950,(R Z5628 u117 117),Z1950,Z1950⟩,⟨(R Z2744 u61 61),Z6746,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z294,(R (R (R Z4174 u20 20) u84 84) u117 117),(R (R Z7748 u28 28) u99 99),Z294⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5054 u120 120),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2083,(R Z5770 u117 117),Z2083,Z2083⟩,⟨(R u121 Z3046 121),Z6888,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z464 u26 26),(R Z4500 u117 117),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1555,(R (R (R Z5154 u20 20) u84 84) u120 120),Z1555,Z1555⟩,⟨Z2344,Z6056,Z2344,Z2344⟩,⟨Z3380,(R Z7043 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4751 u20 20) u76 76) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1757,(R Z5439 u117 117),Z1757,Z1757⟩,⟨Z2584,Z6452,Z2584,Z2584⟩,⟨Z3641,Z7213,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3974 u76 76),(R Z7591 u28 28),(R u65 Z66 65)⟩,⟨Z1078,(R Z4969 u93 93),Z1078,Z1078⟩,⟨Z1971,(R Z5659 u117 117),Z1971,Z1971⟩,⟨(R u55 Z2826 55),Z6798,(R u55 Z2826 55),(R u55 Z2826 55)⟩⟩,⟨⟨(R u71 Z319 71),Z4223,(R Z7801 u99 99),(R u71 Z319 71)⟩,⟨Z1358,(R (R Z5090 u20 20) u84 84),Z1358,Z1358⟩,⟨(R Z2157 u44 44),(R Z5840 u120 120),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6909,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u107 Z535 107),Z4566,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u16 Z1620 16),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u126 Z2382 126),Z6136,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3437,Z7086,Z3437,Z3437⟩⟩,⟨⟨(R u16 Z777 16),(R (R Z4780 u76 76) u117 117),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1821,(R Z5500 u120 120),Z1821,Z1821⟩,⟨(R Z2612 u122 122),(R Z6536 u28 28),(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3690,Z7257,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u20 20),(R (R Z4051 u20 20) u84 84),Z7641,(R (R Z166 u3 3) u20 20)⟩,⟨(R Z1123 u94 94),Z4994,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u55 (R u7 Z1997 7) 55),Z5693,(R u55 (R u7 Z1997 7) 55),(R u55 (R u7 Z1997 7) 55)⟩,⟨(R u55 Z2884 55),Z6830,(R u55 Z2884 55),(R u55 Z2884 55)⟩⟩,⟨⟨(R u7 Z341 7),Z4332,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1387,(R (R (R (R Z5112 u20 20) u84 84) u93 93) u120 120),Z1387,Z1387⟩,⟨(R u108 (R u107 Z2222 107) 108),Z5886,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R u63 (R u55 Z3231 55) 63),Z6962,(R u63 (R u55 Z3231 55) 63),(R u63 (R u55 Z3231 55) 63)⟩⟩,⟨⟨Z623,(R Z4659 u117 117),Z623,Z623⟩,⟨(R u1 Z1674 1),Z5236,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u107 Z2428 107),Z6216,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3501,(R (R Z7130 u28 28) u99 99),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z845 65),(R Z4838 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u108 Z1861 108),(R Z5530 u93 93),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R (R Z2665 u99 99) u119 119),Z6620,(R (R Z2665 u99 99) u119 119),(R (R Z2665 u99 99) u119 119)⟩,⟨Z3760,Z7285,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3858,(R Z7381 u99 99),(R u65 Z21 65)⟩,⟨(R Z913 u84 84),(R (R Z4906 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1920 u117 117),(R (R (R Z5581 u93 93) u117 117) u120 120),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6731,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨Z268,(R (R Z4142 u20 20) u84 84),Z7710,Z268⟩,⟨Z1206,Z5031,Z1206,Z1206⟩,⟨Z2058,(R Z5734 u117 117),Z2058,Z2058⟩,⟨(R u121 Z2960 121),(R Z6864 u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4454 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1470 u61 61),(R (R Z5138 u20 20) u84 84),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2313,(R Z6004 u99 99),Z2313,Z2313⟩,⟨Z3341,Z7003,Z3341,Z3341⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z4734 u76 76),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1740,(R Z5304 u120 120),Z1740,Z1740⟩,⟨(R u57 Z2512 57),Z6380,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3595,(R Z7178 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3880,Z7541,(R u1 Z37 1)⟩,⟨Z1041,Z4930,Z1041,Z1041⟩,⟨Z1954,(R Z5635 u120 120),Z1954,Z1954⟩,⟨(R u62 Z2780 62),Z6755,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z298,(R (R (R Z4179 u20 20) u84 84) u120 120),(R Z7754 u28 28),Z298⟩,⟨(R u121 Z1277 121),(R (R Z5061 u20 20) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2105 u43 43),Z5777,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u121 Z3059 121),Z6892,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u90 Z483 90),Z4524,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1564,(R (R (R Z5168 u20 20) u84 84) u117 117),Z1564,Z1564⟩,⟨(R u62 Z2351 62),Z6072,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3386,Z7048,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4757 u20 20) u76 76) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1761,Z5448,Z1761,Z1761⟩,⟨Z2589,(R Z6468 u99 99),Z2589,Z2589⟩,⟨Z3647,Z7222,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3983 u76 76),Z7597,(R u65 Z70 65)⟩,⟨Z1088,(R (R Z4976 u93 93) u120 120),Z1088,Z1088⟩,⟨Z1975,Z5666,Z1975,Z1975⟩,⟨(R u63 (R u55 Z2830 55) 63),(R Z6808 u28 28),(R u63 (R u55 Z2830 55) 63),(R u63 (R u55 Z2830 55) 63)⟩⟩,⟨⟨(R u71 Z326 71),Z4234,Z7815,(R u71 Z326 71)⟩,⟨Z1369,(R (R Z5097 u20 20) u84 84),Z1369,Z1369⟩,⟨(R Z2162 u44 44),(R Z5853 u117 117),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u62 Z3193 62),Z6919,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z548,(R Z4580 u120 120),Z548,Z548⟩,⟨Z1641,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1641,Z1641⟩,⟨(R u126 Z2390 126),Z6149,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3447,Z7098,Z3447,Z3447⟩⟩,⟨⟨(R u16 Z783 16),(R Z4800 u76 76),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1828,(R Z5511 u93 93),Z1828,Z1828⟩,⟨Z2623,(R Z6552 u28 28),Z2623,Z2623⟩,⟨Z3708,Z7263,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4092,(R Z7650 u28 28),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1128 u94 94),Z5000,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z2024 u99 99) u119 119),(R Z5699 u120 120),(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,⟨(R Z2904 u64 64),Z6836,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z4344,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1391,(R (R Z5119 u20 20) u84 84),Z1391,Z1391⟩,⟨(R u108 (R u107 Z2270 107) 108),Z5910,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨(R u126 Z3306 126),(R Z6972 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z646 u93 93),Z4666,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1692 65),Z5242,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u107 Z2440 107),Z6245,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3521,(R Z7138 u99 99),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z853 65),(R Z4852 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1867 u99 99),(R Z5540 u93 93),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2669,(R Z6648 u99 99),Z2669,Z2669⟩,⟨Z3778,Z7330,Z3778,Z3778⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3801,(R Z7346 u99 99),(R u1 Z6 1)⟩,⟨(R (R Z885 u20 20) u26 26),(R (R Z4865 u76 76) u120 120),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1888,(R Z5559 u93 93),Z1888,Z1888⟩,⟨Z2678,Z6713,Z2678,Z2678⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4116,(R Z7688 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1141 7),Z5007,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2041,Z5709,Z2041,Z2041⟩,⟨(R u57 Z2941 57),(R Z6843 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4360 u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1427,(R (R (R Z5124 u20 20) u84 84) u120 120),Z1427,Z1427⟩,⟨(R u108 Z2279 108),Z5957,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3320,Z6983,Z3320,Z3320⟩⟩,⟨⟨Z652,(R Z4684 u120 120),Z652,Z652⟩,⟨(R Z1706 u99 99),(R Z5254 u117 117),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R Z2475 u44 44) u64 64),Z6264,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3547,Z7147,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3863,Z7510,(R u65 Z26 65)⟩,⟨(R (R Z938 u3 3) u20 20),(R (R Z4911 u20 20) u84 84),(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨Z1925,(R Z5605 u120 120),Z1925,Z1925⟩,⟨(R u55 Z2723 55),(R Z6738 u28 28),(R u55 Z2723 55),(R u55 Z2723 55)⟩⟩,⟨⟨Z287,(R (R Z4160 u20 20) u84 84),(R Z7736 u28 28),Z287⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R Z5039 u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨Z2074,(R Z5743 u117 117),Z2074,Z2074⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6872,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4460 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 Z1509 62),(R (R (R Z5145 u20 20) u84 84) u120 120),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2321 u61 61),Z6024,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3357,(R Z7016 u99 99),Z3357,Z3357⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R Z4741 u76 76),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1750,(R Z5421 u93 93),Z1750,Z1750⟩,⟨(R u121 Z2548 121),Z6416,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3615,Z7185,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3895 u76 76),Z7559,(R u1 Z42 1)⟩,⟨(R (R Z1070 u87 87) u93 93),Z4953,(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨Z1961,(R Z5643 u117 117),Z1961,Z1961⟩,⟨(R u62 Z2789 62),Z6762,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z308 7),Z4195,Z7774,(R u7 Z308 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5067 u20 20) u84 84),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5819 u117 117),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6898,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z493,(R Z4540 u117 117),Z493,Z493⟩,⟨(R (R Z1600 u87 87) u93 93),(R (R (R Z5174 u20 20) u84 84) u117 117),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R u62 Z2362 62),Z6104,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3415,Z7059,Z3415,Z3415⟩⟩,⟨⟨(R u16 Z764 16),(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),(R u16 Z764 16),(R u16 Z764 16)⟩,⟨(R (R Z1787 u3 3) u43 43),(R Z5460 u117 117),(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,⟨Z2599,Z6497,Z2599,Z2599⟩,⟨Z3663,Z7243,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4022 u76 76),Z7610,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1106,Z4983,Z1106,Z1106⟩,⟨(R u7 Z1986 7),(R Z5683 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u55 Z2838 55),Z6816,(R u55 Z2838 55),(R u55 Z2838 55)⟩⟩,⟨⟨Z334,(R Z4243 u120 120),(R Z7830 u99 99),Z334⟩,⟨Z1376,(R (R (R Z5104 u20 20) u84 84) u93 93),Z1376,Z1376⟩,⟨(R u108 Z2175 108),(R Z5860 u120 120),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u126 Z3201 126),(R Z6925 u99 99),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z605,(R Z4636 u117 117),Z605,Z605⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z5222 u93 93),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2401,Z6188,Z2401,Z2401⟩,⟨Z3471,(R Z7108 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4820 u76 76) u93 93),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1844 u44 44),(R (R Z5518 u93 93) u120 120),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2643,Z6580,Z2643,Z2643⟩,⟨Z3739,Z7270,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3823,(R Z7357 u28 28),(R u1 Z14 1)⟩,⟨(R u90 Z895 90),(R (R Z4886 u76 76) u120 120),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1897,(R (R Z5568 u93 93) u117 117),Z1897,Z1897⟩,⟨(R Z2690 u20 20),Z6720,(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4131 u20 20) u84 84),Z7697,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u55 (R u7 Z1148 7) 55),Z5013,(R u55 (R u7 Z1148 7) 55),(R u55 (R u7 Z1148 7) 55)⟩,⟨Z2048,(R Z5713 u117 117),Z2048,Z2048⟩,⟨(R (R u57 Z2948 57) u61 61),Z6854,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4408 u93 93) u117 117),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1450,(R (R Z5130 u20 20) u84 84),Z1450,Z1450⟩,⟨Z2297,Z5976,Z2297,Z2297⟩,⟨Z3327,(R Z6993 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z657,(R (R Z4711 u117 117) u120 120),Z657,Z657⟩,⟨Z1724,(R Z5274 u120 120),Z1724,Z1724⟩,⟨(R u108 Z2486 108),Z6284,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3574,(R Z7156 u99 99),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3873,(R (R Z7524 u28 28) u99 99),(R u65 Z30 65)⟩,⟨Z958,(R (R Z4916 u20 20) u84 84),Z958,Z958⟩,⟨Z1931,(R Z5614 u120 120),Z1931,Z1931⟩,⟨(R u55 Z2731 55),Z6742,(R u55 Z2731 55),(R u55 Z2731 55)⟩⟩,⟨⟨Z291,(R (R Z4170 u20 20) u84 84),(R Z7743 u28 28),Z291⟩,⟨(R u57 Z1248 57),(R Z5047 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2080 u120 120),(R Z5764 u117 117),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z3020 57),Z6884,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z453,Z4490,Z453,Z453⟩,⟨(R u62 Z1520 62),(R (R Z5151 u20 20) u84 84),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2336,Z6040,Z2336,Z2336⟩,⟨Z3375,Z7029,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4747 u76 76) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1754,Z5431,Z1754,Z1754⟩,⟨Z2576,Z6432,Z2576,Z2576⟩,⟨Z3632,Z7206,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3955,(R Z7588 u28 28),(R u65 Z63 65)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z4966 u93 93),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z1966,Z5653,Z1966,Z1966⟩,⟨(R u126 Z2816 126),Z6777,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4210,Z7794,(R u7 Z316 7)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R Z5071 u20 20) u84 84),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u121 Z2128 121),(R Z5829 u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u108 Z3116 108),Z6905,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R (R Z515 u3 3) u43 43),Z4558,(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z5179 u20 20) u84 84) u117 117),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R u62 Z2368 62),Z6124,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3427,Z7065,Z3427,Z3427⟩⟩,⟨⟨(R u16 Z774 16),(R Z4773 u76 76),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨(R (R Z1791 u3 3) u43 43),(R Z5491 u120 120),(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,⟨(R Z2608 u122 122),Z6512,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3675,(R (R Z7250 u28 28) u99 99),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),(R (R Z4038 u76 76) u120 120),Z7621,(R Z163 u3 3)⟩,⟨Z1115,(R Z4988 u120 120),Z1115,Z1115⟩,⟨(R u55 (R u7 Z1993 7) 55),(R Z5689 u117 117),(R u55 (R u7 Z1993 7) 55),(R u55 (R u7 Z1993 7) 55)⟩,⟨(R u63 (R u55 Z2843 55) 63),(R Z6822 u99 99),(R u63 (R u55 Z2843 55) 63),(R u63 (R u55 Z2843 55) 63)⟩⟩,⟨⟨(R u7 Z338 7),Z4319,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1381,(R (R (R Z5109 u20 20) u84 84) u93 93),Z1381,Z1381⟩,⟨(R u108 (R u107 Z2216 107) 108),(R (R Z5869 u117 117) u120 120),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u63 (R u55 Z3228 55) 63),Z6950,(R u63 (R u55 Z3228 55) 63),(R u63 (R u55 Z3228 55) 63)⟩⟩,⟨⟨Z618,Z4644,Z618,Z618⟩,⟨(R u1 Z1666 1),(R (R Z5231 u93 93) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u63 Z2411 63),Z6204,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3491,Z7123,Z3491,Z3491⟩⟩,⟨⟨(R u1 Z830 1),(R Z4832 u76 76),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u108 Z1858 108),(R Z5526 u93 93),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R (R Z2662 u99 99) u119 119),(R Z6604 u99 99),(R (R Z2662 u99 99) u119 119),(R (R Z2662 u99 99) u119 119)⟩,⟨Z3756,Z7278,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3833,Z7375,(R (R u1 Z18 1) u3 3)⟩,⟨(R u90 Z908 90),(R (R Z4894 u76 76) u117 117),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1908,(R Z5575 u93 93),Z1908,Z1908⟩,⟨Z2706,Z6726,Z2706,Z2706⟩⟩,⟨⟨Z261,(R (R (R Z4136 u20 20) u84 84) u93 93),Z7703,Z261⟩,⟨Z1197,(R Z5017 u117 117),Z1197,Z1197⟩,⟨Z2054,(R Z5729 u120 120),Z2054,Z2054⟩,⟨(R u121 Z2957 121),Z6860,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z405 1),Z4439,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1461,(R (R (R Z5134 u20 20) u84 84) u117 117),Z1461,Z1461⟩,⟨Z2306,(R Z5992 u28 28),Z2306,Z2306⟩,⟨Z3335,(R Z6999 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z696,(R Z4722 u120 120),Z696,Z696⟩,⟨Z1734,(R Z5299 u117 117),Z1734,Z1734⟩,⟨(R Z2504 u80 80),(R Z6364 u28 28),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3591,Z7165,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3877,Z7534,(R u65 Z34 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R Z4923 u93 93),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1951,(R Z5629 u120 120),Z1951,Z1951⟩,⟨Z2772,Z6751,Z2772,Z2772⟩⟩,⟨⟨Z295,(R (R (R Z4175 u20 20) u84 84) u117 117),(R (R Z7749 u28 28) u99 99),Z295⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5058 u20 20) u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u57 Z2089 57),(R Z5771 u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6889,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R Z466 u26 26),(R Z4504 u120 120),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨(R u63 Z1557 63),(R (R Z5155 u20 20) u84 84),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2345,Z6060,Z2345,Z2345⟩,⟨Z3382,Z7044,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R (R Z4754 u20 20) u76 76) u84 84) u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1758,Z5443,Z1758,Z1758⟩,⟨Z2585,(R Z6456 u28 28),Z2585,Z2585⟩,⟨Z3642,(R Z7217 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3976 u76 76),(R Z7592 u28 28),(R u65 Z67 65)⟩,⟨Z1079,(R Z4971 u93 93),Z1079,Z1079⟩,⟨Z1972,(R Z5660 u120 120),Z1972,Z1972⟩,⟨(R u63 (R u55 Z2827 55) 63),Z6801,(R u63 (R u55 Z2827 55) 63),(R u63 (R u55 Z2827 55) 63)⟩⟩,⟨⟨(R u71 Z320 71),Z4224,Z7806,(R u71 Z320 71)⟩,⟨Z1361,(R (R Z5092 u20 20) u84 84),Z1361,Z1361⟩,⟨(R Z2159 u44 44),(R Z5843 u117 117),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u62 Z3190 62),Z6911,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R u107 Z538 107),Z4570,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R (R Z5184 u20 20) u84 84) u120 120),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u126 Z2384 126),Z6140,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3443,Z7090,Z3443,Z3443⟩⟩,⟨⟨(R u16 Z779 16),(R (R Z4781 u76 76) u120 120),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1822,(R (R Z5503 u117 117) u120 120),Z1822,Z1822⟩,⟨Z2613,(R (R Z6544 u28 28) u99 99),Z2613,Z2613⟩,⟨Z3691,(R Z7258 u99 99),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4052 u20 20) u84 84),(R (R Z7645 u28 28) u99 99),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1124 u94 94),Z4996,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2007 71),(R Z5694 u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u55 Z2885 55),Z6831,(R u55 Z2885 55),(R u55 Z2885 55)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z4339,(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨Z1388,(R (R (R Z5113 u20 20) u84 84) u93 93),Z1388,Z1388⟩,⟨(R u108 (R u107 Z2225 107) 108),Z5898,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6965,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z625,(R Z4660 u117 117),Z625,Z625⟩,⟨(R u1 Z1675 1),Z5237,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u107 Z2432 107),Z6224,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3503,(R Z7132 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z847 65),(R Z4841 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u108 Z1862 108),(R Z5537 u93 93),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2666,(R Z6632 u99 99),Z2666,Z2666⟩,⟨Z3762,Z7308,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3859,Z7390,(R u65 Z22 65)⟩,⟨Z917,(R (R (R Z4907 u20 20) u84 84) u93 93),Z917,Z917⟩,⟨(R Z1921 u117 117),(R (R Z5582 u93 93) u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R Z2716 u84 84),Z6732,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨Z269,(R (R Z4143 u20 20) u84 84),(R Z7713 u99 99),Z269⟩,⟨(R Z1207 u20 20),(R Z5032 u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2061,Z5736,Z2061,Z2061⟩,⟨(R u121 Z2961 121),(R Z6866 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4455 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1471 u61 61),(R (R Z5141 u20 20) u84 84),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R Z2316 u61 61),Z6008,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3351,Z7004,Z3351,Z3351⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4737 u76 76) u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1741,(R (R Z5307 u117 117) u120 120),Z1741,Z1741⟩,⟨(R u121 Z2535 121),Z6392,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3596,Z7179,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3881,Z7544,(R u1 Z38 1)⟩,⟨Z1044,(R Z4933 u117 117),Z1044,Z1044⟩,⟨Z1955,Z5636,Z1955,Z1955⟩,⟨(R u62 Z2781 62),Z6756,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z302 7),(R (R (R Z4180 u20 20) u84 84) u120 120),(R Z7757 u28 28),(R u7 Z302 7)⟩,⟨(R u90 Z1316 90),(R (R Z5062 u20 20) u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5779 u117 117),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6893,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z484,Z4526,Z484,Z484⟩,⟨(R u63 Z1566 63),(R (R (R Z5169 u20 20) u84 84) u120 120),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u62 Z2354 62),(R Z6076 u99 99),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3388,Z7050,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4758 u20 20) u76 76) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1762,(R Z5450 u117 117),Z1762,Z1762⟩,⟨Z2590,Z6472,Z2590,Z2590⟩,⟨Z3649,Z7227,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3984 u76 76),(R Z7598 u99 99),(R u65 Z71 65)⟩,⟨Z1100,(R Z4977 u93 93),Z1100,Z1100⟩,⟨Z1976,(R Z5668 u117 117),Z1976,Z1976⟩,⟨(R u55 Z2831 55),Z6810,(R u55 Z2831 55),(R u55 Z2831 55)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4238 u117 117),(R Z7818 u99 99),(R u71 Z327 71)⟩,⟨Z1370,(R (R (R Z5098 u20 20) u84 84) u117 117),Z1370,Z1370⟩,⟨(R u108 Z2164 108),(R Z5854 u120 120),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z6920,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u16 Z551 16),Z4584,(R u16 Z551 16),(R u16 Z551 16)⟩,⟨Z1650,(R (R (R Z5190 u20 20) u84 84) u120 120),Z1650,Z1650⟩,⟨(R u126 Z2391 126),Z6160,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3449,(R Z7100 u99 99),Z3449,Z3449⟩⟩,⟨⟨(R u16 Z784 16),(R Z4801 u76 76),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1830,(R Z5513 u93 93),Z1830,Z1830⟩,⟨Z2629,(R Z6560 u28 28),Z2629,Z2629⟩,⟨Z3710,(R Z7265 u99 99),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4100,Z7657,(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1132 7),Z5002,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2030,Z5700,Z2030,Z2030⟩,⟨(R u57 Z2933 57),Z6837,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4350,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1392,(R (R Z5120 u20 20) u84 84),Z1392,Z1392⟩,⟨(R u108 (R u107 Z2271 107) 108),Z5918,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6973,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z647,Z4668,Z647,Z647⟩,⟨(R u65 Z1694 65),(R Z5243 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2451 u127 127),Z6248,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3524,Z7139,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4855 u76 76) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,(R Z5546 u93 93),Z1871,Z1871⟩,⟨Z2671,Z6656,Z2671,Z2671⟩,⟨Z3780,Z7332,Z3780,Z3780⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3803,Z7351,(R u1 Z7 1)⟩,⟨(R Z887 u20 20),(R Z4866 u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1893,(R Z5561 u93 93),Z1893,Z1893⟩,⟨Z2680,Z6715,Z2680,Z2680⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4122 u20 20) u84 84),(R (R Z7690 u28 28) u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5008 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2042,Z5710,Z2042,Z2042⟩,⟨(R u57 Z2945 57),(R Z6845 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z387,(R Z4371 u93 93),Z387,Z387⟩,⟨(R u90 Z1433 90),(R (R Z5125 u20 20) u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u108 Z2280 108),Z5960,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3321,Z6987,Z3321,Z3321⟩⟩,⟨⟨(R u16 Z653 16),(R Z4694 u117 117),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1712,(R Z5255 u120 120),Z1712,Z1712⟩,⟨(R u108 Z2481 108),(R Z6268 u99 99),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3548,Z7149,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3864,Z7513,(R u65 Z27 65)⟩,⟨(R (R Z940 u3 3) u20 20),(R (R Z4913 u20 20) u84 84),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨Z1927,Z5606,Z1927,Z1927⟩,⟨Z2725,Z6739,Z2725,Z2725⟩⟩,⟨⟨Z288,(R (R Z4162 u20 20) u84 84),(R Z7739 u28 28),Z288⟩,⟨(R (R Z1232 u87 87) u120 120),Z5040,(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨(R Z2077 u120 120),(R Z5744 u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6875,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z436,Z4470,Z436,Z436⟩,⟨(R u62 Z1510 62),(R (R Z5146 u20 20) u84 84),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2325,Z6029,Z2325,Z2325⟩,⟨Z3359,(R Z7020 u99 99),Z3359,Z3359⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R Z4743 u76 76),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1751,(R Z5423 u93 93),Z1751,Z1751⟩,⟨(R Z2556 u117 117),Z6420,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3616,Z7186,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3899,(R Z7568 u28 28),(R u1 Z44 1)⟩,⟨(R (R Z1072 u87 87) u117 117),Z4954,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z1962,(R Z5644 u120 120),Z1962,Z1962⟩,⟨(R u62 Z2790 62),(R Z6769 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z310 7),Z4196,(R Z7777 u99 99),(R u7 Z310 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z5068 u20 20) u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5824 u117 117),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3102,Z6899,Z3102,Z3102⟩⟩,⟨⟨Z496,(R Z4542 u120 120),Z496,Z496⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z5175 u20 20) u84 84) u120 120),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R u62 Z2364 62),Z6108,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3417,Z7060,Z3417,Z3417⟩⟩,⟨⟨(R u16 Z765 16),(R (R (R (R Z4765 u20 20) u76 76) u84 84) u120 120),(R u16 Z765 16),(R u16 Z765 16)⟩,⟨(R Z1788 u3 3),(R Z5469 u117 117),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2602,Z6500,Z2602,Z2602⟩,⟨Z3665,Z7246,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z141,(R Z4026 u76 76),(R Z7612 u99 99),Z141⟩,⟨Z1108,Z4984,Z1108,Z1108⟩,⟨(R u55 (R u7 Z1987 7) 55),(R Z5684 u120 120),(R u55 (R u7 Z1987 7) 55),(R u55 (R u7 Z1987 7) 55)⟩,⟨(R u63 (R u55 Z2839 55) 63),Z6818,(R u63 (R u55 Z2839 55) 63),(R u63 (R u55 Z2839 55) 63)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4244 u120 120),Z7834,(R u7 Z335 7)⟩,⟨Z1377,(R (R (R Z5105 u20 20) u84 84) u93 93),Z1377,Z1377⟩,⟨(R u108 Z2177 108),(R (R Z5863 u117 117) u120 120),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 Z3202 126),Z6926,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z606,(R Z4638 u120 120),Z606,Z606⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z5224 u93 93),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2403,Z6192,Z2403,Z2403⟩,⟨Z3472,Z7119,Z3472,Z3472⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4822 u76 76) u93 93) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u108 Z1855 108),(R Z5519 u93 93),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2648,Z6584,Z2648,Z2648⟩,⟨Z3741,(R Z7273 u99 99),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3824,Z7364,(R u1 Z15 1)⟩,⟨Z897,(R Z4887 u76 76),Z897,Z897⟩,⟨Z1898,(R (R Z5569 u93 93) u120 120),Z1898,Z1898⟩,⟨(R Z2691 u20 20),(R Z6721 u28 28),(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4132 u20 20) u84 84),(R Z7698 u99 99),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u55 (R u7 Z1149 7) 55),Z5014,(R u55 (R u7 Z1149 7) 55),(R u55 (R u7 Z1149 7) 55)⟩,⟨Z2049,(R Z5714 u120 120),Z2049,Z2049⟩,⟨(R u121 Z2954 121),(R Z6856 u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4410 u93 93) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1455,(R (R Z5131 u20 20) u84 84),Z1455,Z1455⟩,⟨Z2299,Z5980,Z2299,Z2299⟩,⟨Z3328,(R (R Z6994 u28 28) u99 99),Z3328,Z3328⟩⟩,⟨⟨(R u16 Z663 16),(R (R Z4712 u117 117) u120 120),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨Z1726,Z5292,Z1726,Z1726⟩,⟨Z2488,Z6352,Z2488,Z2488⟩,⟨Z3575,Z7158,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3874,(R Z7526 u28 28),(R u65 Z31 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R (R (R Z4917 u20 20) u84 84) u117 117),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1937,Z5615,Z1937,Z1937⟩,⟨(R u55 Z2735 55),Z6743,(R u55 Z2735 55),(R u55 Z2735 55)⟩⟩,⟨⟨Z292,(R (R Z4171 u20 20) u84 84),(R Z7745 u28 28),Z292⟩,⟨(R u57 Z1253 57),(R Z5048 u120 120),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2081 u120 120),(R Z5765 u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z3022 57),Z6885,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z461 u26 26),Z4492,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1553,(R (R Z5152 u20 20) u84 84),Z1553,Z1553⟩,⟨Z2339,Z6048,Z2339,Z2339⟩,⟨Z3376,Z7037,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4748 u76 76) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1755,Z5433,Z1755,Z1755⟩,⟨Z2581,Z6440,Z2581,Z2581⟩,⟨Z3633,(R Z7208 u99 99),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3959 u117 117),(R Z7589 u28 28),(R u65 Z64 65)⟩,⟨Z1076,(R Z4967 u93 93),Z1076,Z1076⟩,⟨Z1968,Z5655,Z1968,Z1968⟩,⟨(R u126 Z2818 126),Z6794,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z4212,(R Z7798 u99 99),(R u7 (R Z317 u3 3) 7)⟩,⟨Z1341,(R (R (R Z5088 u20 20) u84 84) u93 93),Z1341,Z1341⟩,⟨Z2136,(R (R Z5832 u117 117) u120 120),Z2136,Z2136⟩,⟨(R u108 Z3117 108),Z6906,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R (R Z518 u3 3) u43 43),Z4560,(R (R Z518 u3 3) u43 43),(R (R Z518 u3 3) u43 43)⟩,⟨Z1606,(R (R (R Z5180 u20 20) u84 84) u120 120),Z1606,Z1606⟩,⟨(R u126 Z2377 126),Z6128,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3428,Z7083,Z3428,Z3428⟩⟩,⟨⟨(R u16 Z775 16),(R Z4777 u76 76),(R u16 Z775 16),(R u16 Z775 16)⟩,⟨Z1818,(R Z5495 u117 117),Z1818,Z1818⟩,⟨(R Z2610 u122 122),Z6516,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3677,(R Z7252 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),(R Z4042 u76 76),Z7625,(R (R Z164 u3 3) u20 20)⟩,⟨Z1118,Z4989,Z1118,Z1118⟩,⟨(R u7 Z1995 7),(R Z5690 u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u55 Z2848 55),Z6826,(R u55 Z2848 55),(R u55 Z2848 55)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z4324,(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨Z1384,(R (R (R Z5110 u20 20) u84 84) u93 93),Z1384,Z1384⟩,⟨(R u108 (R u107 Z2219 107) 108),Z5874,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u63 (R u55 Z3229 55) 63),Z6957,(R u63 (R u55 Z3229 55) 63),(R u63 (R u55 Z3229 55) 63)⟩⟩,⟨⟨Z620,Z4650,Z620,Z620⟩,⟨(R u1 Z1668 1),(R (R Z5232 u93 93) u120 120),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u63 Z2417 63),(R Z6208 u99 99),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3498,Z7126,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4834 u76 76) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u108 Z1859 108),(R (R Z5528 u93 93) u117 117),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2663 u99 99),Z6609,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3757,Z7281,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3835,(R Z7377 u99 99),(R u65 Z19 65)⟩,⟨Z909,(R (R (R Z4898 u76 76) u117 117) u120 120),Z909,Z909⟩,⟨(R Z1918 u117 117),(R (R Z5577 u93 93) u117 117),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R Z2713 u120 120),Z6728,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨Z264,(R (R Z4138 u20 20) u84 84),(R Z7705 u99 99),Z264⟩,⟨(R Z1203 u20 20),(R Z5018 u120 120),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2055,Z5730,Z2055,Z2055⟩,⟨(R u121 Z2958 121),Z6861,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4443,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1464,(R (R (R Z5135 u20 20) u84 84) u120 120),Z1464,Z1464⟩,⟨Z2308,Z5996,Z2308,Z2308⟩,⟨Z3337,Z7001,Z3337,Z3337⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z4724 u120 120),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1735,(R Z5300 u120 120),Z1735,Z1735⟩,⟨Z2507,Z6368,Z2507,Z2507⟩,⟨Z3593,Z7170,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z35,Z3878,Z7537,Z35⟩,⟨Z1023,Z4924,Z1023,Z1023⟩,⟨Z1952,Z5632,Z1952,Z1952⟩,⟨(R u62 Z2774 62),Z6753,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z296,(R (R (R Z4176 u20 20) u84 84) u117 117),(R (R Z7751 u28 28) u99 99),Z296⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R (R Z5059 u20 20) u84 84) u93 93),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u57 Z2091 57),Z5772,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3048 121),Z6890,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u90 Z472 90),Z4514,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u63 Z1560 63),(R (R Z5166 u20 20) u84 84),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2346,(R Z6064 u28 28),Z2346,Z2346⟩,⟨Z3384,Z7045,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4755 u20 20) u76 76) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1759,Z5444,Z1759,Z1759⟩,⟨Z2586,Z6460,Z2586,Z2586⟩,⟨Z3644,Z7219,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z3978 u20 20) u76 76) u84 84),(R Z7594 u28 28),(R u65 Z68 65)⟩,⟨Z1082,(R Z4973 u93 93),Z1082,Z1082⟩,⟨Z1973,Z5661,Z1973,Z1973⟩,⟨(R u55 Z2828 55),Z6803,(R u55 Z2828 55),(R u55 Z2828 55)⟩⟩,⟨⟨(R u71 Z322 71),Z4227,Z7809,(R u71 Z322 71)⟩,⟨(R Z1363 u28 28),(R (R Z5094 u20 20) u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2160 u44 44),(R (R Z5847 u117 117) u120 120),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u62 Z3191 62),Z6912,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4576 u117 117),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1637,(R (R Z5185 u20 20) u84 84),Z1637,Z1637⟩,⟨(R u126 Z2386 126),(R Z6144 u99 99),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3445,Z7092,Z3445,Z3445⟩⟩,⟨⟨(R u16 Z780 16),(R Z4782 u76 76),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1824,(R Z5509 u93 93),Z1824,Z1824⟩,⟨(R u55 Z2619 55),(R Z6548 u28 28),(R u55 Z2619 55),(R u55 Z2619 55)⟩,⟨Z3696,Z7260,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4056,(R Z7646 u28 28),(R Z189 u76 76)⟩,⟨(R Z1126 u94 94),(R Z4998 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2012 71),(R Z5695 u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u55 Z2888 55),(R Z6832 u99 99),(R u55 Z2888 55),(R u55 Z2888 55)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z4340,(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨Z1389,(R (R Z5116 u20 20) u84 84),Z1389,Z1389⟩,⟨(R u107 (R Z2241 u99 99) 107),Z5902,(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨(R u126 Z3302 126),Z6969,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z629,(R Z4662 u120 120),Z629,Z629⟩,⟨(R u1 Z1677 1),Z5239,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u107 Z2434 107),Z6240,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3505,(R Z7135 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z849 65),(R Z4842 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1863,(R (R Z5538 u93 93) u117 117),Z1863,Z1863⟩,⟨Z2667,(R Z6636 u99 99),Z2667,Z2667⟩,⟨Z3763,(R Z7322 u28 28),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3860,(R Z7491 u28 28),(R u65 Z23 65)⟩,⟨Z928,(R (R Z4908 u20 20) u84 84),Z928,Z928⟩,⟨(R Z1922 u117 117),(R Z5594 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6734,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z270,(R (R Z4146 u20 20) u84 84),Z7725,Z270⟩,⟨Z1222,(R Z5033 u120 120),Z1222,Z1222⟩,⟨Z2067,(R Z5739 u117 117),Z2067,Z2067⟩,⟨(R u121 Z2962 121),(R Z6867 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4456 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1472 u61 61),(R (R Z5142 u20 20) u84 84),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2318 u61 61),Z6009,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3352,Z7006,Z3352,Z3352⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z4738 u76 76),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1743,(R Z5418 u93 93),Z1743,Z1743⟩,⟨(R u121 Z2541 121),Z6404,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3609,Z7180,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3882,(R Z7547 u99 99),(R u1 Z39 1)⟩,⟨Z1046,(R Z4934 u120 120),Z1046,Z1046⟩,⟨Z1956,(R Z5639 u117 117),Z1956,Z1956⟩,⟨(R u62 Z2783 62),(R Z6757 u99 99),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4182 u20 20) u84 84),(R Z7760 u28 28),(R u7 Z304 7)⟩,⟨(R u90 Z1317 90),(R (R Z5063 u20 20) u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u121 Z2115 121),(R Z5780 u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3071,(R Z6894 u99 99),Z3071,Z3071⟩⟩,⟨⟨(R u90 Z485 90),Z4528,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u63 Z1569 63),(R (R Z5170 u20 20) u84 84),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u62 Z2356 62),Z6080,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3390,Z7051,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4761 u20 20) u76 76) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1763,(R Z5451 u120 120),Z1763,Z1763⟩,⟨Z2593,Z6476,Z2593,Z2593⟩,⟨Z3651,Z7239,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z87,(R (R Z3995 u76 76) u93 93),Z7600,Z87⟩,⟨Z1101,Z4979,Z1101,Z1101⟩,⟨Z1977,(R Z5669 u120 120),Z1977,Z1977⟩,⟨(R u63 (R u55 Z2833 55) 63),(R Z6811 u99 99),(R u63 (R u55 Z2833 55) 63),(R u63 (R u55 Z2833 55) 63)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4239 u117 117),(R Z7820 u99 99),(R u71 Z329 71)⟩,⟨Z1372,(R (R (R Z5099 u20 20) u84 84) u120 120),Z1372,Z1372⟩,⟨(R u108 Z2166 108),Z5855,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u126 Z3195 126),(R Z6922 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u16 Z557 16),Z4623,(R u16 Z557 16),(R u16 Z557 16)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5208 u93 93),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u126 Z2393 126),Z6172,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3458,Z7102,Z3458,Z3458⟩⟩,⟨⟨Z811,(R (R Z4810 u76 76) u120 120),Z811,Z811⟩,⟨Z1831,(R Z5515 u93 93),Z1831,Z1831⟩,⟨(R u55 Z2630 55),Z6572,(R u55 Z2630 55),(R u55 Z2630 55)⟩,⟨Z3713,Z7266,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4108 u117 117),Z7665,(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1135 7),Z5004,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2035,(R (R Z5702 u117 117) u120 120),Z2035,Z2035⟩,⟨(R u57 Z2935 57),(R Z6839 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4355 u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1393,(R (R Z5121 u20 20) u84 84),Z1393,Z1393⟩,⟨(R u108 (R u107 Z2273 107) 108),Z5930,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3317,Z6976,Z3317,Z3317⟩⟩,⟨⟨(R Z649 u93 93),(R Z4679 u117 117),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u65 Z1695 65),(R Z5244 u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2454,Z6252,Z2454,Z2454⟩,⟨Z3528,Z7140,Z3528,Z3528⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4856 u76 76) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1876,(R (R Z5547 u93 93) u117 117),Z1876,Z1876⟩,⟨Z2672,Z6664,Z2672,Z2672⟩,⟨Z3782,(R Z7333 u28 28),Z3782,Z3782⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37329 ok37329)
