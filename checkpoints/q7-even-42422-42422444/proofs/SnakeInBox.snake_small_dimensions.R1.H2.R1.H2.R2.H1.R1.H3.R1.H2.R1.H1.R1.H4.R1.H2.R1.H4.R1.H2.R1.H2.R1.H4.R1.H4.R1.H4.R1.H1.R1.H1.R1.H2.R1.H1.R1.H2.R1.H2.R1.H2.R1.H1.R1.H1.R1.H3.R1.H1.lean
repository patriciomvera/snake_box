import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s31485 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008906381149601846) (lf 57349) (lf 57349)) (node (lf 90068884532267570048622602) (lf 918844282260521032) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14027448523) (lf 936831191234035720) (lf 14027448523) (lf 14027448523)) (node (lf 893035) (lf 1071953475719790628) (lf 893035) (lf 893035))) (node (node (lf 112711552868493) (lf 136348770959466) (lf 112711552868493) (lf 112711552868493)) (node (lf 1499191) (lf 1035947767908483158) (lf 1499191) (lf 1499191)) (node (lf 103367511405016791359471638) (lf 936856480001851400) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16712130743) (lf 8781587024572645507120) (lf 16712130743) (lf 16712130743))) (node (node (lf 116558702723204) (lf 837764094462738476) (lf 116558702723204) (lf 116558702723204)) (node (lf 15235375299) (lf 1130491477466808342) (lf 15235375299) (lf 15235375299)) (node (lf 6241755165) (lf 7453340366678639755276) (lf 6241755165) (lf 6241755165)) (lf 3227927)) (node (node (lf 4228112407) (lf 125356808634426) (lf 4228112407) (lf 4228112407)) (node (lf 972891882211819716) (lf 1130507971886301232) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 7181492323) (lf 8191291199919214952470) (lf 7181492323) (lf 7181492323)) (lf 3440993))) (node (node (node (lf 1597575) (lf 704523) (lf 1597575) (lf 1597575)) (node (lf 24741897609229) (lf 9150593976835685220424) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436448785) (lf 936836688792256520) (lf 5436448785) (lf 5436448785)) (node (lf 909419) (lf 130857453862948) (lf 909419) (lf 909419))) (node (node (lf 1433745) (lf 112160655638556) (lf 1433745) (lf 1433745)) (node (lf 1531963) (lf 1117012562409242714) (lf 1531963) (lf 1531963)) (node (lf 66526426865737) (lf 1071971067906097160) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056411) (lf 8191327250706466537534) (lf 2056411) (lf 2056411))) (node (node (lf 153937533730838) (lf 8265060173910305767468) (lf 153937533730838) (lf 153937533730838)) (node (lf 125907840344261) (lf 1130511268944838682) (lf 125907840344261) (lf 125907840344261)) (node (lf 6376087639) (lf 8781623033578455236620) (lf 6376087639) (lf 6376087639)) (lf 3309867)) (node (node (lf 6509830173) (lf 116561655005256) (lf 6509830173) (lf 6509830173)) (node (lf 120410416439491) (lf 138004280098878) (lf 120410416439491) (lf 120410416439491)) (node (lf 1062977070778040516) (lf 8781623041275036631066) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3391851))) (node (node (node (lf 13221601413) (lf 918844280247222283) (lf 13221601413) (lf 13221601413)) (node (lf 1433647) (lf 8265123241897275113548) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 891803990382395400) (lf 5839167571) (lf 5839167571)) (node (lf 1657385143260282928) (lf 8191246172719034187814) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 5435957261) (lf 7822338307344378200092) (lf 5435957261) (lf 5435957261)) (node (lf 4094124077) (lf 137999044263944) (lf 4094124077) (lf 4094124077)) (node (lf 1117015867454554312) (lf 693631310845132812) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 7449862207) (lf 1044953873959813188) (lf 7449862207) (lf 7449862207))) (node (node (lf 120409073901723) (lf 8486511174787770613804) (lf 120409073901723) (lf 120409073901723)) (node (lf 56630687883331) (lf 1130517866417356832) (lf 56630687883331) (lf 56630687883331)) (node (lf 53332690018337) (lf 127553415446550) (lf 53332690018337) (lf 53332690018337)) (lf 3211591)) (node (node (lf 11476983971) (lf 14227783764) (lf 11476983971) (lf 11476983971)) (node (lf 100344827939109294114947084) (lf 999913474338046032) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131407277777063) (lf 8191210140623480274976) (lf 131407277777063) (lf 131407277777063)) (lf 3408249))) (node (node (node (lf 221195) (lf 119852807929863) (lf 221195) (lf 221195)) (node (lf 12819226795) (lf 116555346788436) (lf 12819226795) (lf 12819226795)) (node (lf 12544308436063486623812) (lf 891809487940616200) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1859795) (lf 1044943976610185258) (lf 1859795) (lf 1859795))) (node (node (lf 5570224147) (lf 85769021210652) (lf 5570224147) (lf 5570224147)) (node (lf 1597507) (lf 138004682096648) (lf 1597507) (lf 1597507)) (node (lf 120410684874907) (lf 127552744357900) (lf 120410684874907) (lf 120410684874907)) (node (lf 3350935) (lf 8781623070961850581072) (lf 3350935) (lf 3350935))) (node (node (lf 88521223397517) (lf 125356540198966) (lf 88521223397517) (lf 88521223397517)) (node (lf 48933703852103) (lf 1130511269750145062) (lf 48933703852103) (lf 48933703852103)) (node (lf 123709890896033) (lf 7305766419586253045782) (lf 123709890896033) (lf 123709890896033)) (lf 3473749)) (node (node (lf 1035927981061849222) (lf 14630600794) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8117504253868195217548) (lf 891789696731021320) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 128108608659657) (lf 1044953871543894048) (lf 128108608659657) (lf 128108608659657)) (lf 3408255)))) (node (node (node (node (lf 286739) (lf 981886982677020730) (lf 286739) (lf 286739)) (node (lf 102816082649251) (lf 8412670170690432434248) (lf 102816082649251) (lf 102816082649251)) (node (lf 13893198023) (lf 1071939182068416520) (lf 13893198023) (lf 13893198023)) (node (lf 893029) (lf 1071961172301299748) (lf 893029) (lf 893029))) (node (node (lf 112711552966797) (lf 774704903586414620) (lf 112711552966797) (lf 112711552966797)) (node (lf 11437512784544503578662) (lf 1035951066443415638) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 48934106603593) (lf 909835981346619400) (lf 48934106603593) (lf 48934106603593)) (node (lf 1693419988264583256) (lf 1071984266475061296) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 5838921751) (lf 116559775957036) (lf 5838921751) (lf 5838921751)) (node (lf 46734412161093) (lf 1130500273559961622) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832853149) (lf 8781505939988143390732) (lf 14832853149) (lf 14832853149)) (lf 3195163)) (node (node (lf 10805829783) (lf 8043681238323460374586) (lf 10805829783) (lf 10805829783)) (node (lf 1044953874766045380) (lf 1130517867491098672) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 15504007363) (lf 8781623039076013375510) (lf 15504007363) (lf 15504007363)) (lf 3539297))) (node (node (node (lf 1335443) (lf 15033171979) (lf 1335443) (lf 1335443)) (node (lf 90673421238059478307651620) (lf 954875276960628812) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 123709085573325) (lf 93461307228168) (lf 123709085573325) (lf 123709085573325)) (node (lf 7449960551) (lf 7969786164642314584102) (lf 7449960551) (lf 7449960551))) (node (node (lf 1695883) (lf 123155772080156) (lf 1695883) (lf 1695883)) (node (lf 34638576115755) (lf 1117018059967381604) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510288969) (lf 127558247759880) (lf 6510288969) (lf 6510288969)) (node (lf 761917) (lf 8781650082664010203198) (lf 761917) (lf 761917))) (node (node (lf 50029725442067) (lf 954857684774584364) (lf 50029725442067) (lf 50029725442067)) (node (lf 125907571875973) (lf 1130525562596212762) (lf 125907571875973) (lf 125907571875973)) (node (lf 105784551419033653416149022) (lf 8191048005539336503318) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3522861)) (node (node (lf 123705863938193) (lf 125357748158536) (lf 123705863938193) (lf 123705863938193)) (node (lf 981896882577490058) (lf 1130525565414785092) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 129757943210180) (lf 972865486348124192) (lf 129757943210180) (lf 129757943210180)) (lf 3285391))) (node (node (node (lf 188423) (lf 981894679258415176) (lf 188423) (lf 188423)) (node (lf 7449485359) (lf 9150566957436944203852) (lf 7449485359) (lf 7449485359)) (node (lf 5839151171) (lf 999890383049900040) (lf 5839151171) (lf 5839151171)) (node (lf 974947) (lf 8191327237512327004198) (lf 974947) (lf 974947))) (node (node (lf 3288604689) (lf 8486421093999130017820) (lf 3288604689) (lf 3288604689)) (node (lf 1564735) (lf 138000118136840) (lf 1564735) (lf 1564735)) (node (lf 52232909905995) (lf 7010456379322219577356) (lf 52232909905995) (lf 52232909905995)) (node (lf 210014103650366) (lf 7969930297422576746566) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 8043618172539944263818) (lf 1035922479409578028) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 98531217821735768159698950) (lf 137999849668644) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 12986944728738600517664) (lf 7969741119849947774998) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3195211)) (node (node (lf 6778363941) (lf 126458065109076) (lf 6778363941) (lf 6778363941)) (node (lf 130306155323595) (lf 1130525566756962392) (lf 130306155323595) (lf 130306155323595)) (node (lf 131407143526567) (lf 7969876233336327274528) (lf 131407143526567) (lf 131407143526567)) (lf 3506553))) (node (node (node (lf 1269899) (lf 125353386082390) (lf 1269899) (lf 1269899)) (node (lf 16040583343) (lf 8486484175180238897236) (lf 16040583343) (lf 16040583343)) (node (lf 14832804051) (lf 999895880608120840) (lf 14832804051) (lf 14832804051)) (node (lf 958549) (lf 1044939578966261808) (lf 958549) (lf 958549))) (node (node (lf 1269907) (lf 8486484144393913319452) (lf 1269907) (lf 1269907)) (node (lf 5570617411) (lf 137998104821772) (lf 5570617411) (lf 5570617411)) (node (lf 9224362949183415074970) (lf 7305676342096147333132) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3383707) (lf 8781650096957661364312) (lf 3383707) (lf 3383707))) (node (node (lf 10805813389) (lf 7822338321638029361206) (lf 10805813389) (lf 10805813389)) (node (lf 44535120437257) (lf 1130522264866586662) (lf 44535120437257) (lf 44535120437257)) (node (lf 141302345375905) (lf 1044939577221431318) (lf 141302345375905) (lf 141302345375905)) (lf 3424599)) (node (node (lf 2617548809) (lf 15033253984) (lf 2617548809) (lf 2617548809)) (node (lf 8707854109071898083468) (lf 999876089398525960) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 128108541542600) (lf 891803990382395428) (lf 128108541542600) (lf 128108541542600)) (lf 3539327)))) (node (node (node (node (lf 1106053) (lf 13422878792) (lf 1106053) (lf 1106053)) (node (lf 837764100167843978) (lf 981894675970048072) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 16040714439) (lf 972862187813158920) (lf 16040714439) (lf 16040714439)) (node (lf 7315693613) (lf 972886377069330468) (lf 7315693613) (lf 7315693613))) (node (node (lf 7527046286980976582794) (lf 774704904928591900) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16577454263) (lf 126450951569494) (lf 16577454263) (lf 16577454263)) (node (lf 66526963769431) (lf 127556636950536) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303956300009) (lf 7674737351848366751806) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 86871553228934) (lf 125355869110316) (lf 86871553228934) (lf 86871553228934)) (node (lf 55531042021381) (lf 1130525562327777302) (lf 55531042021381) (lf 55531042021381)) (node (lf 14832804045) (lf 7969885229540465754124) (lf 14832804045) (lf 14832804045)) (lf 3178785)) (node (node (lf 12819095707) (lf 918836585679126586) (lf 12819095707) (lf 12819095707)) (node (lf 58829979623499) (lf 1130534360165761072) (lf 58829979623499) (lf 58829979623499)) (node (lf 59930162274341) (lf 7231889373497756303386) (lf 59930162274341) (lf 59930162274341)) (lf 3457381))) (node (node (node (lf 1089541) (lf 15436144742) (lf 1089541) (lf 1089541)) (node (lf 130304007577771) (lf 8486457149184428113996) (lf 130304007577771) (lf 130304007577771)) (node (lf 123709085556881) (lf 111055640756232) (lf 123709085556881) (lf 123709085556881)) (node (lf 16040902830) (lf 7969849215037097885734) (lf 16040902830) (lf 16040902830))) (node (node (lf 1433759) (lf 136349911810076) (lf 1433759) (lf 1433759)) (node (lf 11584834534455804051482) (lf 137999850315814) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 123709622493385) (lf 6124994649384040972300) (lf 123709622493385) (lf 123709622493385)) (node (lf 2056413) (lf 8191246189211708604484) (lf 2056413) (lf 2056413))) (node (node (lf 85232590831888008332066826) (lf 954857686116761644) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8412670172896167502018) (lf 1130494776672829472) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1008928926708908190) (lf 7010483406417541988374) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3473723)) (node (node (lf 123156108132496) (lf 116561923440716) (lf 123156108132496) (lf 123156108132496)) (node (lf 51132727140427) (lf 1130522267014070342) (lf 51132727140427) (lf 51132727140427)) (node (lf 65428391780423) (lf 7969741125347505913888) (lf 65428391780423) (lf 65428391780423)) (lf 3457393))) (node (node (node (lf 1368199) (lf 112155958018059) (lf 1368199) (lf 1368199)) (node (lf 4228243495) (lf 9150593979034708475980) (lf 4228243495) (lf 4228243495)) (node (lf 14698569923) (lf 882798990016725000) (lf 14698569923) (lf 14698569923)) (node (lf 811059) (lf 1071984265803972646) (lf 811059) (lf 811059))) (node (node (lf 11879456909) (lf 8043735265026314502172) (lf 11879456909) (lf 11879456909)) (node (lf 11732412989545260630046) (lf 108859503460360) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 12765570287955625000986) (lf 8781343810401557757964) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3195139) (lf 1044953874094030918) (lf 3195139) (lf 3195139))) (node (node (lf 18143888236557) (lf 8043618185729653817398) (lf 18143888236557) (lf 18143888236557)) (node (lf 8486430125394151096454) (lf 138001997414436) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 123710025212113) (lf 6494019608349008805910) (lf 123710025212113) (lf 123710025212113)) (lf 3457357)) (node (node (lf 6912663591) (lf 15033172054) (lf 6912663591) (lf 6912663591)) (node (lf 130305886871693) (lf 1130534363252768862) (lf 130305886871693) (lf 130305886871693)) (node (lf 135805189808295) (lf 8191246169420499304480) (lf 135805189808295) (lf 135805189808295)) (lf 3391869))) (node (node (node (lf 42334217805837) (lf 1008926169741606923) (lf 42334217805837) (lf 42334217805837)) (node (lf 401425) (lf 8486511196778003169364) (lf 401425) (lf 401425)) (node (lf 14832804037) (lf 891817184522125320) (lf 14832804037) (lf 14832804037)) (node (lf 8121147479) (lf 7969876242132420296752) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161240211) (lf 8486511165991677591580) (lf 14161240211) (lf 14161240211)) (node (lf 13356277955) (lf 1130507969470382092) (lf 13356277955) (lf 13356277955)) (node (lf 6241869909) (lf 8191120057635816423436) (lf 6241869909) (lf 6241869909)) (lf 3293453)) (node (node (lf 1302559) (lf 8486457137089800208438) (lf 1302559) (lf 1302559)) (node (lf 119310502125765) (lf 1130507971483648042) (lf 119310502125765) (lf 119310502125765)) (node (lf 9445746397716005126304) (lf 8191237156723686408214) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3391835)) (node (node (lf 162730271342600) (lf 136354743648356) (lf 162730271342600) (lf 162730271342600)) (node (lf 6376005711) (lf 720658405899026440) (lf 6376005711) (lf 6376005711)) (node (lf 59930564976683) (lf 972870983906312228) (lf 59930564976683) (lf 59930564976683)) (lf 11543085063)))) (node (node (node (node (lf 1597573) (lf 14227767303) (lf 1597573) (lf 1597573)) (node (lf 33538393350187) (lf 1117002666804428872) (lf 33538393350187) (lf 33538393350187)) (node (lf 6510223439) (lf 855771894291628040) (lf 6510223439) (lf 6510223439)) (node (lf 15906480301) (lf 127557845057572) (lf 15906480301) (lf 15906480301))) (node (node (lf 81605370723245044590002182) (lf 819740901202378780) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105015642742935) (lf 1008926170412744794) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120901719) (lf 999910174259494920) (lf 8120901719) (lf 8120901719)) (node (lf 17249018089) (lf 7969903271426765963326) (lf 17249018089) (lf 17249018089))) (node (node (lf 2214780937) (lf 7822320301741961707564) (lf 2214780937) (lf 2214780937)) (node (lf 117111747289283) (lf 1130494776270176282) (lf 117111747289283) (lf 117111747289283)) (node (lf 1826911) (lf 8191264172823892541452) (lf 1826911) (lf 1826911)) (lf 3309863)) (node (node (lf 14966841503) (lf 8486484160886587736122) (lf 14966841503) (lf 14966841503)) (node (lf 99740291233317385855918090) (lf 936853183950094398) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13134604257418382180388) (lf 7969759136447480545306) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3408231))) (node (node (node (lf 2483134469) (lf 1138794) (lf 2483134469) (lf 2483134469)) (node (lf 129754184655018) (lf 1008918473160179788) (lf 129754184655018) (lf 129754184655018)) (node (lf 1008921229322190992) (lf 15569551368) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7449976913) (lf 7674728331454972461094) (lf 7449976913) (lf 7449976913))) (node (node (lf 1187857) (lf 8043681221830785957916) (lf 1187857) (lf 1187857)) (node (lf 137451705688234) (lf 138003608412254) (lf 137451705688234) (lf 137451705688234)) (node (lf 123159866671304) (lf 7453160222693544607756) (lf 123159866671304) (lf 123159866671304)) (node (lf 140754267504860) (lf 7969930296323065118788) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 120407194837147) (lf 8265123224305089069100) (lf 120407194837147) (lf 120407194837147)) (node (lf 8412670172895966150788) (lf 1130511269347491872) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 122610177917086) (lf 765694402843934742) (lf 122610177917086) (lf 122610177917086)) (lf 3277119)) (node (node (lf 2885984291) (lf 125358016593996) (lf 2885984291) (lf 2885984291)) (node (lf 42336231399437) (lf 1130517869235929162) (lf 42336231399437) (lf 42336231399437)) (node (lf 13208400238163494748198) (lf 1044931881311010848) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3424627))) (node (node (node (lf 4899086345) (lf 1008918476045942860) (lf 4899086345) (lf 4899086345)) (node (lf 11879702695) (lf 1117004865827848268) (lf 11879702695) (lf 11879702695)) (node (lf 48933972369477) (lf 127554757672968) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023651) (lf 1044939578563608618) (lf 2023651) (lf 2023651))) (node (node (lf 14027202705) (lf 9150539909450900865052) (lf 14027202705) (lf 14027202705)) (node (lf 105015844192414) (lf 138003205521416) (lf 105015844192414) (lf 105015844192414)) (node (lf 122610379350171) (lf 1044923083875680268) (lf 122610379350171) (lf 122610379350171)) (node (lf 3285391) (lf 8781623067663315697738) (lf 3285391) (lf 3285391))) (node (node (lf 10478164982626875817996) (lf 116560447045686) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1646665) (lf 138004682096676) (lf 1646665) (lf 1646665)) (node (lf 141302345490641) (lf 7969786155846221561878) (lf 141302345490641) (lf 141302345490641)) (lf 3342673)) (node (node (lf 127005875298467) (lf 16643981398) (lf 127005875298467) (lf 127005875298467)) (node (lf 121510062301325) (lf 76968229961736) (lf 121510062301325) (lf 121510062301325)) (node (lf 9076843046387410583718) (lf 7969930276531855818784) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3506557))) (node (node (node (lf 81000834017453136398098442) (lf 1117012563684425818) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 97318457409680) (lf 9150611997831264501844) (lf 97318457409680) (lf 97318457409680)) (node (lf 48934106488855) (lf 127556100014088) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798679) (lf 8191246178216592326704) (lf 7986798679) (lf 7986798679))) (node (node (lf 1286277) (lf 1035913683316555804) (lf 1286277) (lf 1286277)) (node (lf 13624729795) (lf 1130517865075179532) (lf 13624729795) (lf 13624729795)) (node (lf 6510321741) (lf 7969786150348663422988) (lf 6510321741) (lf 6510321741)) (lf 3244303)) (node (node (lf 6375612447) (lf 116560715481146) (lf 6375612447) (lf 6375612447)) (node (lf 119311039013061) (lf 1130517867088445482) (lf 119311039013061) (lf 119311039013061)) (node (lf 6913040483) (lf 1044943975268007958) (lf 6913040483) (lf 6913040483)) (lf 3277151)) (node (node (lf 58827831877675) (lf 7822338331533634011208) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731147) (lf 855766396733407240) (lf 7449731147) (lf 7449731147)) (node (lf 13355938164705535475754) (lf 891809487940616228) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 94567328989228))))) (node (node (node (node (node (lf 548869) (lf 12482723851) (lf 548869) (lf 548869)) (node (lf 90068884532267569981440010) (lf 9150503904843137646664) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027448519) (lf 972859988789870600) (lf 14027448519) (lf 14027448519)) (node (lf 7315742821) (lf 936853181466918948) (lf 7315742821) (lf 7315742821))) (node (node (lf 95118293049477) (lf 94568469331996) (lf 95118293049477) (lf 95118293049477)) (node (lf 30239992635415) (lf 119853881704534) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038389123694614) (lf 972885277557686280) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577781943) (lf 8191327243009885143088) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237015) (lf 9150422824656682041388) (lf 1237015) (lf 1237015)) (node (lf 8338874188302428700867) (lf 137998775910422) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101305051) (lf 7674701295563557027852) (lf 15101305051) (lf 15101305051)) (lf 3424537)) (node (node (lf 6375596055) (lf 126456320278586) (lf 6375596055) (lf 6375596055)) (node (lf 1044949476249747652) (lf 1130511270421233712) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15504023779) (lf 1044949472826228758) (lf 15504023779) (lf 15504023779)) (lf 3473761))) (node (node (node (lf 1204363) (lf 14630469639) (lf 1204363) (lf 1204363)) (node (lf 33538393350181) (lf 9150611991234194735176) (lf 33538393350181) (lf 33538393350181)) (node (lf 6510223433) (lf 972865486348091400) (lf 6510223433) (lf 6510223433)) (node (lf 909415) (lf 8781415882289246978086) (lf 909415) (lf 909415))) (node (node (lf 1695889) (lf 116558702215196) (lf 1695889) (lf 1695889)) (node (lf 34638710399027) (lf 1035951066711900256) (lf 34638710399027) (lf 34638710399027)) (node (lf 5973385289) (lf 999917870841004040) (lf 5973385289) (lf 5973385289)) (node (lf 2056379) (lf 1044953873557159998) (lf 2056379) (lf 2056379))) (node (node (lf 153937533648904) (lf 8412634126500250615852) (lf 153937533648904) (lf 153937533648904)) (node (lf 112713432342661) (lf 1130512368456482842) (lf 112713432342661) (lf 112713432342661)) (node (lf 6376087583) (lf 8781650055176219508748) (lf 6376087583) (lf 6376087583)) (lf 3375405)) (node (node (lf 6509830161) (lf 13422477384) (lf 6509830161) (lf 6509830161)) (node (lf 8043708269824413548682) (lf 1130534361105285182) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 129757943210210) (lf 747685501624156192) (lf 129757943210210) (lf 129757943210210)) (lf 3441003))) (node (node (node (lf 1613957) (lf 918844284475113544) (lf 1613957) (lf 1613957)) (node (lf 3288719403) (lf 8412697194487219961932) (lf 3288719403) (lf 3288719403)) (node (lf 6107603027) (lf 909818389160312840) (lf 6107603027) (lf 6107603027)) (node (lf 202317387923504) (lf 8781541983078813581350) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 2214731785) (lf 918820091662532636) (lf 2214731785) (lf 2214731785)) (node (lf 4094124061) (lf 137999446966280) (lf 4094124061) (lf 4094124061)) (node (lf 1794139) (lf 6125012663782550487052) (lf 1794139) (lf 1794139)) (node (lf 210014640652382) (lf 1071984267817238596) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 120409073868947) (lf 1008900881645305900) (lf 120409073868947) (lf 120409073868947)) (node (lf 98530627489893313900199942) (lf 999887086058979360) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 53332689952801) (lf 6494001593950499291158) (lf 53332689952801) (lf 53332689952801)) (lf 3227975)) (node (node (lf 15235080355) (lf 119860995244116) (lf 15235080355) (lf 15235080355)) (node (lf 100344827939107644646129676) (lf 1130525566220091472) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 135805324288199) (lf 1044939577892519968) (lf 135805324288199) (lf 135805324288199)) (lf 3424633))) (node (node (node (lf 352267) (lf 119855827861590) (lf 352267) (lf 352267)) (node (lf 16040452267) (lf 1117009263874195540) (lf 16040452267) (lf 16040452267)) (node (lf 12544308438262509879364) (lf 909823886718533640) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 137455464104146) (lf 7453340386469849055280) (lf 137455464104146) (lf 137455464104146))) (node (node (lf 3422773267) (lf 1116978477548617756) (lf 3422773267) (lf 3422773267)) (node (lf 4765294659) (lf 1130485979237498892) (lf 4765294659) (lf 4765294659)) (node (lf 9224371956933029675210) (lf 8191102043237306908684) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3449251) (lf 8781650092559614853200) (lf 3449251) (lf 3449251))) (node (node (lf 121506840682651) (lf 126456051843126) (lf 121506840682651) (lf 121506840682651)) (node (lf 44535120453641) (lf 1130512369261789222) (lf 44535120453641) (lf 44535120453641)) (node (lf 141302345441489) (lf 7674701301061115166742) (lf 141302345441489) (lf 141302345441489)) (lf 3490133)) (node (node (lf 1035927981531652230) (lf 136354072559706) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8707800064226900869260) (lf 909804095508938760) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136904835915977) (lf 1044957170078826528) (lf 136904835915977) (lf 136904835915977)) (lf 3441023)))) (node (node (node (node (lf 548883) (lf 1035930177937129530) (lf 548883) (lf 548883)) (node (lf 6862972516324592599178) (lf 8486457146985404858440) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14966972619) (lf 720660604922314760) (lf 14966972619) (lf 14966972619)) (node (lf 893005) (lf 936856480001851428) (lf 893005) (lf 893005))) (node (node (lf 6346382602072256233604) (lf 8043555121041219354652) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11437512784544503578646) (lf 123152416637014) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526426882133) (lf 936857579513495560) (lf 66526426882133) (lf 66526426882133)) (node (lf 206716307161204) (lf 7305793463174249873470) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 47830836371475) (lf 11543429164) (lf 47830836371475) (lf 47830836371475)) (node (lf 55530505183301) (lf 1130507970141470742) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101305045) (lf 7969876222341210996748) (lf 15101305045) (lf 15101305045)) (lf 3277083)) (node (node (lf 12819112095) (lf 8486403096093294919738) (lf 12819112095) (lf 12819112095)) (node (lf 1663051) (lf 1130525564072607792) (lf 1663051) (lf 1663051)) (node (lf 15504007331) (lf 1044957169407737878) (lf 15504007331) (lf 15504007331)) (lf 3375461))) (node (node (node (lf 1597587) (lf 15301640199) (lf 1597587) (lf 1597587)) (node (lf 90673421238059478307651596) (lf 8043735291414593568844) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 123709085573321) (lf 96760244764680) (lf 123709085573321) (lf 123709085573321)) (node (lf 7449960527) (lf 1044931881713664038) (lf 7449960527) (lf 7449960527))) (node (node (lf 1302663) (lf 125354795368476) (lf 1302663) (lf 1302663)) (node (lf 34638576050203) (lf 1117019159479009382) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120967257) (lf 130857453862920) (lf 8120967257) (lf 8120967257)) (node (lf 1711431637323710524) (lf 1071984267414585406) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 50031738724379) (lf 8043735273822407524396) (lf 50031738724379) (lf 50031738724379)) (node (lf 125908377247941) (lf 138004279803930) (lf 125908377247941) (lf 125908377247941)) (node (lf 123710025195727) (lf 720658406167543830) (lf 123710025195727) (lf 123710025195727)) (lf 3359031)) (node (node (lf 88521290514576) (lf 126457259802696) (lf 88521290514576) (lf 88521290514576)) (node (lf 981897982089117834) (lf 1130534361507938372) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1892455) (lf 127554086535200) (lf 1892455) (lf 1892455)) (lf 3375473))) (node (node (node (lf 319495) (lf 1026930672914726923) (lf 319495) (lf 319495)) (node (lf 3154468903) (lf 8412724216084984234060) (lf 3154468903) (lf 3154468903)) (node (lf 14698586323) (lf 127554489204744) (lf 14698586323) (lf 14698586323)) (node (lf 974931) (lf 1044953871946547238) (lf 974931) (lf 974931))) (node (node (lf 5436088337) (lf 918820093004709916) (lf 5436088337) (lf 5436088337)) (node (lf 4228341815) (lf 138000520839176) (lf 4228341815) (lf 4228341815)) (node (lf 52232909840411) (lf 7453178237092054122508) (lf 52232909840411) (lf 52232909840411)) (node (lf 17249018081) (lf 8191291226307494019142) (lf 17249018081) (lf 17249018081))) (node (node (lf 8043618171440365453450) (lf 1116987273641803820) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 127007083520195) (lf 138000118136868) (lf 127007083520195) (lf 127007083520195)) (node (lf 12986944728738600452128) (lf 8191102048734865047574) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3260747)) (node (node (lf 10773348923200854310916) (lf 14227947604) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 114912724082829) (lf 1130534362850115672) (lf 114912724082829) (lf 114912724082829)) (node (lf 127008828350631) (lf 8191237162221244547104) (lf 127008828350631) (lf 127008828350631)) (lf 3187075))) (node (node (node (lf 1400971) (lf 125351037157387) (lf 1400971) (lf 1400971)) (node (lf 1450033) (lf 981901274113589332) (lf 1450033) (lf 1450033)) (node (lf 14295916741) (lf 127555160375304) (lf 14295916741) (lf 14295916741)) (node (lf 2023543) (lf 8781505959779352690736) (lf 2023543) (lf 2023543))) (node (node (lf 1728659) (lf 981870487788011548) (lf 1728659) (lf 1728659)) (node (lf 6644359235) (lf 1130494775330652172) (lf 6644359235) (lf 6644359235)) (node (lf 9224371956382669815962) (lf 7453250294686092181516) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178765) (lf 1071984269159415896) (lf 3178765) (lf 3178765))) (node (node (lf 14832378013) (lf 8265060179407863906358) (lf 14832378013) (lf 14832378013)) (node (lf 48933166948361) (lf 1130525563401519142) (lf 48933166948361) (lf 48933166948361)) (node (lf 9445746397716005191888) (lf 7305793441184017317910) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3490135)) (node (node (lf 3288653833) (lf 136354475212896) (lf 3288653833) (lf 3288653833)) (node (lf 1695823) (lf 127552744161288) (lf 1695823) (lf 1695823)) (node (lf 1117020816129425608) (lf 909818389160312868) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 10469212171)))) (node (node (node (node (lf 1138821) (lf 13691314252) (lf 1138821) (lf 1138821)) (node (lf 837765199679471754) (lf 1008916274136924232) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16040845519) (lf 87963346403336) (lf 16040845519) (lf 16040845519)) (node (lf 7315497005) (lf 972891874627551268) (lf 7315497005) (lf 7315497005))) (node (node (lf 7527046286980775231620) (lf 9150359765465805717532) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12282290327) (lf 136347495776342) (lf 12282290327) (lf 12282290327)) (node (lf 6510288983) (lf 1071965570347876360) (lf 6510288983) (lf 6510288983)) (node (lf 17249018103) (lf 7969885257028256448574) (lf 17249018103) (lf 17249018103))) (node (node (lf 100065692762246) (lf 126455380754476) (lf 100065692762246) (lf 100065692762246)) (node (lf 112713432342723) (lf 1130534358420930582) (lf 112713432342723) (lf 112713432342723)) (node (lf 14832803997) (lf 8191246158425383026700) (lf 14832803997) (lf 14832803997)) (lf 3227941)) (node (node (lf 14966579355) (lf 981886979388653626) (lf 14966579355) (lf 14966579355)) (node (lf 58829979607107) (lf 1130511271360757822) (lf 58829979607107) (lf 58829979607107)) (node (lf 13134604257418382426180) (lf 7305676349792728727578) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3506533))) (node (node (node (lf 872488965) (lf 15435874315) (lf 872488965) (lf 872488965)) (node (lf 130303739125901) (lf 954875278302806092) (lf 130303739125901) (lf 130303739125901)) (node (lf 123709085524113) (lf 114354578292744) (lf 123709085524113) (lf 123709085524113)) (node (lf 16040706222) (lf 1044939578295173158) (lf 16040706222) (lf 16040706222))) (node (node (lf 1695903) (lf 7527172387765978988572) (lf 1695903) (lf 1695903)) (node (lf 11584825526706189451290) (lf 138001460928574) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 136904298930389) (lf 6272568601973985820684) (lf 136904298930389) (lf 136904298930389)) (node (lf 2105581) (lf 1044943978355015748) (lf 2105581) (lf 2105581))) (node (node (lf 85232590957989897477251082) (lf 981879282807259180) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 7822338331541218279556) (lf 1130496975696117792) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 123160269373598) (lf 7674566193072293806102) (lf 123160269373598) (lf 123160269373598)) (lf 3522875)) (node (node (lf 123156108116112) (lf 13690912844) (lf 123156108116112) (lf 123156108116112)) (node (lf 59928820162635) (lf 999907976779907142) (lf 59928820162635) (lf 59928820162635)) (node (lf 61029808136231) (lf 1044926383752790048) (lf 61029808136231) (lf 61029808136231)) (lf 3482023))) (node (node (node (lf 1630343) (lf 981896878281670732) (lf 1630343) (lf 1630343)) (node (lf 7449468967) (lf 1026932872340865100) (lf 7449468967) (lf 7449468967)) (node (lf 14698569875) (lf 891806189405683720) (lf 14698569875) (lf 14698569875)) (node (lf 679987) (lf 7969786166841337839658) (lf 679987) (lf 679987))) (node (node (lf 14026940557) (lf 8412670146501176623132) (lf 14026940557) (lf 14026940557)) (node (lf 105015911309487) (lf 138001997414408) (lf 105015911309487) (lf 105015911309487)) (node (lf 12765570287955624935450) (lf 6272613637970259607564) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3219847) (lf 8781623065464292442182) (lf 3219847) (lf 3219847))) (node (node (lf 33537319477275) (lf 837769593363054646) (lf 33537319477275) (lf 33537319477275)) (node (lf 1035937878814244998) (lf 138002265882660) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 123710025179345) (lf 7010555464011580047382) (lf 123710025179345) (lf 123710025179345)) (lf 3490125)) (node (node (lf 88859811120685952352403462) (lf 15301640278) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 121510062301381) (lf 138004683096174) (lf 121510062301381) (lf 121510062301381)) (node (lf 9076870068535266394310) (lf 1044943975939096608) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3416479))) (node (node (node (lf 80999653353768227677749252) (lf 1008926172627337306) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318457409680) (lf 1008922871877861460) (lf 97318457409680) (lf 97318457409680)) (node (lf 990910679573217476) (lf 936853181466918920) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 974951) (lf 1044942877501194288) (lf 974951) (lf 974951))) (node (node (lf 1286291) (lf 1008892085552283676) (lf 1286291) (lf 1286291)) (node (lf 13624713411) (lf 1130511268005314572) (lf 13624713411) (lf 13624713411)) (node (lf 6241869901) (lf 1044928581433901068) (lf 6241869901) (lf 6241869901)) (lf 3326221)) (node (node (lf 2214846491) (lf 1116992771199778870) (lf 2214846491) (lf 2214846491)) (node (lf 128106595147973) (lf 1130511270018580522) (lf 128106595147973) (lf 128106595147973)) (node (lf 9445746397715736690848) (lf 1044942875756363798) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3440987)) (node (node (lf 162730942431240) (lf 15435907174) (lf 162730942431240) (lf 162730942431240)) (node (lf 7449747535) (lf 82465788182536) (lf 7449747535) (lf 7449747535)) (node (lf 61030076604459) (lf 127554757672996) (lf 61030076604459) (lf 61030076604459)) (lf 11543085067)))) (node (node (node (node (lf 1138823) (lf 14228217940) (lf 1138823) (lf 1138823)) (node (lf 26941055131661) (lf 8265123239698251857992) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750395977) (lf 882793492458504200) (lf 53331750395977) (lf 53331750395977)) (node (lf 130307430383788) (lf 1071975465952673828) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1187979) (lf 102265050841116) (lf 1187979) (lf 1187979)) (node (lf 1107989974220062870) (lf 9150593986731289870426) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 53332287332425) (lf 127556905418760) (lf 53332287332425) (lf 53332287332425)) (node (lf 17249018073) (lf 7969930293024530235454) (lf 17249018073) (lf 17249018073))) (node (node (lf 5972959255) (lf 900814489246040108) (lf 5972959255) (lf 5972959255)) (node (lf 125907840311491) (lf 1130496975293464602) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332690034775) (lf 1044946173620207628) (lf 53332690034775) (lf 53332690034775)) (lf 3457321)) (node (node (lf 8191210140627843104918) (lf 981886980462428218) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 99740291233317385788735498) (lf 1130517868430622782) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 130307766132963) (lf 8781415875692177211418) (lf 130307766132963) (lf 130307766132963)) (lf 3424615))) (node (node (node (lf 4630618117) (lf 16644104312) (lf 4630618117) (lf 4630618117)) (node (lf 1062946280693907596) (lf 1035940071327055948) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1008921229322158224) (lf 130849265975304) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7449747505) (lf 7969876236634862157862) (lf 7449747505) (lf 7449747505))) (node (node (lf 1140957193) (lf 8412616103305648078876) (lf 1140957193) (lf 1140957193)) (node (lf 137451705688218) (lf 138004682154094) (lf 137451705688218) (lf 137451705688218)) (node (lf 136354476007636) (lf 7969669056758351577100) (lf 136354476007636) (lf 136354476007636)) (node (lf 7986864223) (lf 8191291225207982391364) (lf 7986864223) (lf 7986864223))) (node (node (lf 102814874558611) (lf 8486484153190006341676) (lf 102814874558611) (lf 102814874558611)) (node (lf 8412670172896167501956) (lf 1130512368859136032) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1843297) (lf 792716001010810902) (lf 1843297) (lf 1843297)) (lf 3350935)) (node (node (lf 2886000675) (lf 126457528238156) (lf 2886000675) (lf 2886000675)) (node (lf 51132727140421) (lf 999910175803162698) (lf 51132727140421) (lf 51132727140421)) (node (lf 128108608643271) (lf 8781442900588476366880) (lf 128108608643271) (lf 128108608643271)) (lf 3506547))) (node (node (node (lf 598025) (lf 1117004867103031372) (lf 598025) (lf 598025)) (node (lf 12819243183) (lf 981901273039814740) (lf 12819243183) (lf 12819243183)) (node (lf 51132995625029) (lf 1071950177184858120) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023635) (lf 8781505956480817807402) (lf 2023635) (lf 2023635))) (node (node (lf 1204243) (lf 981870486714236956) (lf 1204243) (lf 1204243)) (node (lf 105015844126878) (lf 138003608223752) (lf 105015844126878) (lf 105015844126878)) (node (lf 122610245066955) (lf 855760899175383052) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293443) (lf 8781650089261079969866) (lf 3293443) (lf 3293443))) (node (node (lf 10478164998020239958042) (lf 12214517814) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 44535120453701) (lf 1130496976098770982) (lf 44535120453701) (lf 44535120453701)) (node (lf 123710025113761) (lf 8191147084731138834454) (lf 123710025113761) (lf 123710025113761)) (lf 3375445)) (node (node (lf 127005875364007) (lf 123159932829786) (lf 127005875364007) (lf 127005875364007)) (node (lf 130306155323533) (lf 765688905285599240) (lf 130306155323533) (lf 130306155323533)) (node (lf 9076870068535266164902) (lf 8191291205416773091360) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3539325))) (node (node (node (lf 81000834017453136196747268) (lf 1035951068658057312) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11879694480) (lf 1035944469642133588) (lf 11879694480) (lf 11879694480)) (node (lf 52232641372183) (lf 1071961172301299720) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986798647) (lf 8781541988576371720240) (lf 7986798647) (lf 7986798647))) (node (node (lf 14295474309) (lf 1116978477548781596) (lf 14295474309) (lf 14295474309)) (node (lf 14161600707) (lf 1130525561656688652) (lf 14161600707) (lf 14161600707)) (node (lf 6510321693) (lf 1044931879968833548) (lf 6510321693) (lf 6510321693)) (lf 3260687)) (node (node (lf 2080595991) (lf 12482953274) (lf 2080595991) (lf 2080595991)) (node (lf 128107132035269) (lf 1130525563669954602) (lf 128107132035269) (lf 128107132035269)) (node (lf 7181475939) (lf 8781541974282720559126) (lf 7181475939) (lf 7181475939)) (lf 3318163)) (node (node (lf 58827831894059) (lf 918844280918343752) (lf 58827831894059) (lf 58827831894059)) (node (lf 6375989319) (lf 882787994900283400) (lf 6375989319) (lf 6375989319)) (node (lf 13355938164705535279146) (lf 909823886718533668) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 1116987274916986924))))) (node (node (node (node (node (lf 286727) (lf 900822189384204346) (lf 286727) (lf 286727)) (node (lf 102816082665643) (lf 954873077937373256) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966989007) (lf 999881586956746760) (lf 14966989007) (lf 14966989007)) (node (lf 7315742797) (lf 972881979022753828) (lf 7315742797) (lf 7315742797))) (node (node (lf 112710479093893) (lf 7527046286976412385308) (lf 112710479093893) (lf 112710479093893)) (node (lf 34638307581975) (lf 1117012562409111638) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777753) (lf 999906875724562440) (lf 1777753) (lf 1777753)) (node (lf 136356019617974) (lf 1044953872617635888) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 5838659603) (lf 109962706092076) (lf 5838659603) (lf 5838659603)) (node (lf 1613893) (lf 1130494776001740822) (lf 1613893) (lf 1613893)) (node (lf 14832853205) (lf 7969849200743446724620) (lf 14832853205) (lf 14832853205)) (lf 3522841)) (node (node (lf 6375858207) (lf 12483117114) (lf 6375858207) (lf 6375858207)) (node (lf 1044953874296258756) (lf 1130512369932877872) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15369789635) (lf 8191327228716233981974) (lf 15369789635) (lf 15369789635)) (lf 3490145))) (node (node (node (lf 1335435) (lf 14630469643) (lf 1335435) (lf 1335435)) (node (lf 26941055082509) (lf 1035937872572366920) (lf 26941055082509) (lf 26941055082509)) (node (lf 101553310987325458780586000) (lf 999887084514967560) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 909391) (lf 7305703377987562766374) (lf 909391) (lf 909391))) (node (node (lf 1302667) (lf 10469687324) (lf 1302667) (lf 1302667)) (node (lf 34638710399019) (lf 9150621011627589025888) (lf 34638710399019) (lf 34638710399019)) (node (lf 8120901717) (lf 127557845057544) (lf 8120901717) (lf 8120901717)) (node (lf 893021) (lf 8781623061066245931070) (lf 893021) (lf 893021))) (node (node (lf 153937533730824) (lf 918828889097732140) (lf 153937533730824) (lf 153937533730824)) (node (lf 125908377215173) (lf 1130514567479771162) (lf 125908377215173) (lf 125908377215173)) (node (lf 6376054863) (lf 6272586621870053474326) (lf 6376054863) (lf 6376054863)) (lf 3391789)) (node (node (lf 10625756950164884652048) (lf 119860189937736) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 927853687049044106) (lf 1130512371275055172) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 127558718603460) (lf 792721498568949792) (lf 127558718603460) (lf 127558718603460)) (lf 3457387))) (node (node (node (lf 1105927) (lf 954873077803057163) (lf 1105927) (lf 1105927)) (node (lf 3288719399) (lf 8486484170782192386124) (lf 3288719399) (lf 3288719399)) (node (lf 5704933395) (lf 936839987327189000) (lf 5704933395) (lf 5704933395)) (node (lf 974965) (lf 7969930279830390702118) (lf 974965) (lf 974965))) (node (node (lf 3288473609) (lf 8043699236229295472668) (lf 3288473609) (lf 3288473609)) (node (lf 4094009373) (lf 16844619784) (lf 4094009373) (lf 4094009373)) (node (lf 52233044189259) (lf 6272586616372495335436) (lf 52233044189259) (lf 52233044189259)) (node (lf 210014640652350) (lf 7969903275824812474438) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 6862900449933387776138) (lf 9150593961442522431532) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 98531217785703672605851654) (lf 1130525562998865952) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 53332287299617) (lf 7305658333195195957270) (lf 53332287299617) (lf 53332287299617)) (lf 3293511)) (node (node (lf 15235113123) (lf 123159530176596) (lf 15235113123) (lf 15235113123)) (node (lf 100344827939109294114897932) (lf 1071971068376105040) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 128108608413863) (lf 7305793446681575456800) (lf 128108608413863) (lf 128108608413863)) (lf 3449251))) (node (node (node (lf 614411) (lf 119852807929867) (lf 614411) (lf 614411)) (node (lf 12819226791) (lf 8265123246295321624660) (lf 12819226791) (lf 12819226791)) (node (lf 12544308438262711230532) (lf 936845484885409800) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 991349) (lf 7674701315354766327856) (lf 991349) (lf 991349))) (node (node (lf 5570256915) (lf 8265123215508996046876) (lf 5570256915) (lf 5570256915)) (node (lf 5033730115) (lf 1130488178260787212) (lf 5033730115) (lf 5033730115)) (node (lf 9224371956933029675162) (lf 1044926382410612748) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3482023) (lf 1071984268622544976) (lf 3482023) (lf 3482023))) (node (node (lf 10537361549) (lf 12214681654) (lf 10537361549) (lf 10537361549)) (node (lf 48933166964745) (lf 1130514568285077542) (lf 48933166964745) (lf 48933166964745)) (node (lf 123709622460577) (lf 7969849206241004863510) (lf 123709622460577) (lf 123709622460577)) (lf 3539285)) (node (node (lf 8486322024707295297670) (lf 125359358771296) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8707854109071898132620) (lf 936825693675814920) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136904835899593) (lf 8781650066171335786528) (lf 136904835899593) (lf 136904835899593)) (lf 3473791)))) (node (node (node (node (lf 548899) (lf 102263910383674) (lf 548899) (lf 548899)) (node (lf 783720904639398026) (lf 954873079279550536) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040714443) (lf 765696601867108360) (lf 16040714443) (lf 16040714443)) (node (lf 892973) (lf 127556502716452) (lf 892973) (lf 892973))) (node (node (lf 7526974222789667537028) (lf 8264916049926136627228) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12819292327) (lf 1117015860944044118) (lf 12819292327) (lf 12819292327)) (node (lf 5973401685) (lf 972886377069330440) (lf 5973401685) (lf 5973401685)) (node (lf 1693419988264583256) (lf 7969876249829001691198) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 84023517546408279781031942) (lf 119858310889516) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 55531042054213) (lf 1130514567211335702) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101305037) (lf 1044942875085275148) (lf 15101305037) (lf 15101305037)) (lf 3473693)) (node (node (lf 14966595743) (lf 900822187169611834) (lf 14966595743) (lf 14966595743)) (node (lf 58829174317131) (lf 138004279984176) (lf 58829174317131) (lf 58829174317131)) (node (lf 1035953273856082082) (lf 8781650060673777647638) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3391845))) (node (node (node (lf 1597603) (lf 15301927012) (lf 1597603) (lf 1597603)) (node (lf 90673421238059478307602444) (lf 8265096220299510841420) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 123709085556937) (lf 107756703219720) (lf 123709085556937) (lf 123709085556937)) (node (lf 7449960495) (lf 8781442903887011250214) (lf 7449960495) (lf 7449960495))) (node (node (lf 1433735) (lf 126454307012636) (lf 1433735) (lf 1433735)) (node (lf 32439015923739) (lf 16845283336) (lf 32439015923739) (lf 32439015923739)) (node (lf 8120901705) (lf 5682272791614206427148) (lf 8120901705) (lf 8120901705)) (node (lf 2105595) (lf 7674737355146901635140) (lf 2105595) (lf 2105595))) (node (node (lf 50031738740763) (lf 8265096202707324796972) (lf 50031738740763) (lf 50031738740763)) (node (lf 125907840311429) (lf 1130534358689366042) (lf 125907840311429) (lf 125907840311429)) (node (lf 123710025195679) (lf 6125039690877872898070) (lf 123710025195679) (lf 123710025195679)) (lf 3424567)) (node (node (lf 1008894837821505680) (lf 13422641224) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1679437) (lf 1130514570432561222) (lf 1679437) (lf 1679437)) (node (lf 61029808365607) (lf 6494001599448057430048) (lf 61029808365607) (lf 61029808365607)) (lf 3408241))) (node (node (node (lf 581639) (lf 109960491778120) (lf 581639) (lf 581639)) (node (lf 4228243499) (lf 8486511192379956658252) (lf 4228243499) (lf 4228243499)) (node (lf 14295916739) (lf 1071947978161569800) (lf 14295916739) (lf 14295916739)) (node (lf 974899) (lf 8781623047872106397734) (lf 974899) (lf 974899))) (node (node (lf 5436219409) (lf 9150503880653881835548) (lf 5436219409) (lf 5436219409)) (node (lf 4228341791) (lf 138001460477960) (lf 4228341791) (lf 4228341791)) (node (lf 50033349713947) (lf 7969687071156861091852) (lf 50033349713947) (lf 50033349713947)) (node (lf 17249009888) (lf 1044949476047454278) (lf 17249009888) (lf 17249009888))) (node (node (lf 8043618172539877081226) (lf 102266795671606) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 127007486189767) (lf 138000520839204) (lf 127007486189767) (lf 127007486189767)) (node (lf 12986944727638820388896) (lf 1044926383081701398) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3342667)) (node (node (lf 1368103) (lf 136353669906516) (lf 1368103) (lf 1368103)) (node (lf 130305886871749) (lf 127558247948382) (lf 130305886871749) (lf 130305886871749)) (node (lf 135805726941383) (lf 1044942876427452448) (lf 135805726941383) (lf 135805726941383)) (lf 3219847))) (node (node (node (lf 1663115) (lf 7114244107) (lf 1663115) (lf 1663115)) (node (lf 401455) (lf 9150566961834990714964) (lf 401455) (lf 401455)) (node (lf 14832836821) (lf 1071953475719790600) (lf 14832836821) (lf 14832836821)) (node (lf 991351) (lf 7305793455477668479024) (lf 991351) (lf 991351))) (node (node (lf 10403111059) (lf 9150566931048665137180) (lf 10403111059) (lf 10403111059)) (node (lf 5570650179) (lf 1130496974353940492) (lf 5570650179) (lf 5570650179)) (node (lf 1810525) (lf 7674611223571009454092) (lf 1810525) (lf 1810525)) (node (lf 3195149) (lf 1071984269562069086) (lf 3195149) (lf 3195149))) (node (node (lf 14832345229) (lf 8486421108292781178934) (lf 14832345229) (lf 14832345229)) (node (lf 48933703852041) (lf 1130534359494672422) (lf 48933703852041) (lf 48933703852041)) (node (lf 8302034753247350751392) (lf 7674728322658879438870) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3178841)) (node (node (lf 3288637449) (lf 126459138850916) (lf 3288637449) (lf 3288637449)) (node (lf 5436465227) (lf 1071933684510195720) (lf 5436465227) (lf 5436465227)) (node (lf 136355080093896) (lf 972868784883023908) (lf 136355080093896) (lf 136355080093896)) (lf 900805696709787676)))) (node (node (node (node (lf 1204357) (lf 13690830859) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 1026930672914841672) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125297862) (lf 747685501624123400) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906676941) (lf 127557308121124) (lf 15906676941) (lf 15906676941))) (node (node (lf 385041) (lf 100066027552796) (lf 385041) (lf 385041)) (node (lf 16577388711) (lf 8412724223781565628506) (lf 16577388711) (lf 16577388711)) (node (lf 66526426882121) (lf 936859778536783880) (lf 66526426882121) (lf 66526426882121)) (node (lf 16712130793) (lf 8191246185913173721150) (lf 16712130793) (lf 16712130793))) (node (node (lf 100066162565254) (lf 11543593004) (lf 100066162565254) (lf 100066162565254)) (node (lf 117111478853827) (lf 1130491477735243802) (lf 117111478853827) (lf 117111478853827)) (node (lf 14832738461) (lf 8781541968785162420236) (lf 14832738461) (lf 14832738461)) (lf 3211559)) (node (node (lf 12819095703) (lf 1008908577555529786) (lf 12819095703) (lf 12819095703)) (node (lf 99739700883462732043010058) (lf 1130512370872401982) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13134604257418382426148) (lf 7453250302382673575962) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3539301))) (node (node (node (lf 2483101701) (lf 1106026) (lf 2483101701) (lf 2483101701)) (node (lf 130304007577741) (lf 9150539935839179931724) (lf 130304007577741) (lf 130304007577741)) (node (lf 1008921229322191048) (lf 118753161674760) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 131407076245678) (lf 8781505954281794551846) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695919) (lf 7822320292945868685340) (lf 1695919) (lf 1695919)) (node (lf 11584834533905444192282) (lf 138001997799494) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 136903762026697) (lf 6493929530858903093260) (lf 136903762026697) (lf 136903762026697)) (node (lf 2105565) (lf 7969903274725300846660) (lf 2105565) (lf 2105565))) (node (node (lf 85232590957989897410068490) (lf 1008900880974135340) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8412634141899923931268) (lf 1130500274231050272) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1008928926708908190) (lf 1044923084546768918) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3309885)) (node (node (lf 1335331) (lf 119860458373196) (lf 1335331) (lf 1335331)) (node (lf 44535388921869) (lf 1130525565549002822) (lf 44535388921869) (lf 44535388921869)) (node (lf 13208400242012121219142) (lf 7969786161343779700768) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3359091))) (node (node (node (lf 4899020805) (lf 1008918475777507404) (lf 4899020805) (lf 4899020805)) (node (lf 7449600047) (lf 9150611993433217990732) (lf 7449600047) (lf 7449600047)) (node (lf 981901281160872082) (lf 972870983906312200) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 13651122103079349665842) (lf 1044931881982099498) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 11879587985) (lf 8486457122796149047324) (lf 11879587985) (lf 11879587985)) (node (lf 105015911309471) (lf 138002265882632) (lf 105015911309471) (lf 105015911309471)) (node (lf 12765561280206010400794) (lf 7453205258689818394636) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3227907) (lf 1044957172628963398) (lf 3227907) (lf 3227907))) (node (node (lf 51129505521691) (lf 109963377180726) (lf 51129505521691) (lf 51129505521691)) (node (lf 1035941177416278150) (lf 138002668584996) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 141302345490649) (lf 7305703369191469744150) (lf 141302345490649) (lf 141302345490649)) (lf 3178833)) (node (node (lf 100617059360931) (lf 15435874390) (lf 100617059360931) (lf 100617059360931)) (node (lf 130306155323589) (lf 675616911396012040) (lf 130306155323589) (lf 130306155323589)) (node (lf 9076870068535266394278) (lf 7969903254934091546656) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3441021))) (node (node (node (lf 81000833945388945089052676) (lf 119853881704459) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879694508) (lf 9150593983432754987092) (lf 11879694508) (lf 11879694508)) (node (lf 52232775721031) (lf 972881979022753800) (lf 52232775721031) (lf 52232775721031)) (node (lf 974935) (lf 7674737344151785357360) (lf 974935) (lf 974935))) (node (node (lf 14295474323) (lf 9150593952646429409308) (lf 14295474323) (lf 14295474323)) (node (lf 14161584323) (lf 1130512367516958732) (lf 14161584323) (lf 14161584323)) (node (lf 6241869853) (lf 7010555458514021908492) (lf 6241869853) (lf 6241869853)) (lf 3162383)) (node (node (lf 2214846487) (lf 109963645616186) (lf 2214846487) (lf 2214846487)) (node (lf 119311039013063) (lf 1130512369530224682) (lf 119311039013063) (lf 119311039013063)) (node (lf 9445746396616225063072) (lf 7969885235038023893014) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3473755)) (node (node (lf 1400875) (lf 136354877866086) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 747680004065902600) (lf 5302214727) (lf 5302214727)) (node (lf 58830516477995) (lf 1071950177184858148) (lf 58830516477995) (lf 58830516477995)) (lf 900814492802809900)))) (node (node (node (node (lf 1204359) (lf 704519) (lf 1204359) (lf 1204359)) (node (lf 59926672416811) (lf 8486511190180933402696) (lf 59926672416811) (lf 59926672416811)) (node (lf 5436448841) (lf 891800691847462920) (lf 5436448841) (lf 5436448841)) (node (lf 1957999) (lf 127558247759908) (lf 1957999) (lf 1957999))) (node (node (lf 1187975) (lf 9150422815860589019164) (lf 1187975) (lf 1187975)) (node (lf 2039991) (lf 1035947768177016922) (lf 2039991) (lf 2039991)) (node (lf 66526963769429) (lf 972891874627551240) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712016089) (lf 8191291221909447508030) (lf 16712016089) (lf 16712016089))) (node (node (lf 5972877321) (lf 7822338316140471222316) (lf 5972877321) (lf 5972877321)) (node (lf 125908377182403) (lf 1130500273828397082) (lf 125908377182403) (lf 125908377182403)) (node (lf 6510338139) (lf 8781559983183671934988) (lf 6510338139) (lf 6510338139)) (lf 3195179)) (node (node (lf 1318945) (lf 1035930175990972474) (lf 1318945) (lf 1318945)) (node (lf 120410416455883) (lf 1130522266477199422) (lf 120410416455883) (lf 120410416455883)) (node (lf 128108474425541) (lf 7674701303260138422298) (lf 128108474425541) (lf 128108474425541)) (lf 3457383))) (node (node (node (lf 4630814725) (lf 16643981323) (lf 4630814725) (lf 4630814725)) (node (lf 129753983303820) (lf 112157300277324) (lf 129753983303820) (lf 129753983303820)) (node (lf 1008921229187940496) (lf 765703198936973320) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 202317522370640) (lf 7674737338654227218470) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 2214731789) (lf 8486403079600620503068) (lf 2214731789) (lf 2214731789)) (node (lf 1126004372998013082) (lf 137998104625160) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 136354006204616) (lf 8191029985643268849676) (lf 136354006204616) (lf 136354006204616)) (node (lf 7986864191) (lf 1044949475913236548) (lf 7986864191) (lf 7986864191))) (node (node (lf 120407060603027) (lf 981879283881033772) (lf 120407060603027) (lf 120407060603027)) (node (lf 1630279) (lf 1130514567882424352) (lf 1630279) (lf 1630279)) (node (lf 53332690051161) (lf 936831191234150422) (lf 53332690051161) (lf 53332690051161)) (lf 3547567)) (node (node (lf 3422904355) (lf 13691076684) (lf 3422904355) (lf 3422904355)) (node (lf 59928820162629) (lf 1130525565817438282) (lf 59928820162629) (lf 59928820162629)) (node (lf 128108608643239) (lf 7674701306558673305632) (lf 128108608643239) (lf 128108608643239)) (lf 3252619))) (node (node (node (lf 1138699) (lf 116557292945492) (lf 1138699) (lf 1138699)) (node (lf 16040468655) (lf 1008922871206690900) (lf 16040468655) (lf 16040468655)) (node (lf 102762974726248130400632900) (lf 855780690384781320) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056419) (lf 7969876238833885413418) (lf 2056419) (lf 2056419))) (node (node (lf 1812127763) (lf 1008892084881113116) (lf 1812127763) (lf 1812127763)) (node (lf 105015575691422) (lf 15570214920) (lf 105015575691422) (lf 105015575691422)) (node (lf 122610245066907) (lf 909804095509135372) (lf 122610245066907) (lf 122610245066907)) (node (lf 3318163) (lf 8191327260602071187536) (lf 3318163) (lf 3318163))) (node (node (lf 10478164998020239958028) (lf 119858981978166) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 48933166964805) (lf 1130500274633703462) (lf 48933166964805) (lf 48933166964805)) (node (lf 141302345490593) (lf 1044931880639922198) (lf 141302345490593) (lf 141302345490593)) (lf 3391829)) (node (node (lf 819750800901554310) (lf 125358956118106) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 130305886822541) (lf 792710503452475400) (lf 130305886822541) (lf 130305886822541)) (node (lf 9076870067985174806694) (lf 1044949473497317408) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359103))) (node (node (node (lf 95118293082253) (lf 123152416636939) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879678096) (lf 1117009263874359380) (lf 11879678096) (lf 11879678096)) (node (lf 103367511432038939215151174) (lf 891820483057057800) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986667575) (lf 7969930285327948841008) (lf 7986667575) (lf 7986667575))) (node (node (lf 1745053) (lf 100067101294636) (lf 1745053) (lf 1745053)) (node (lf 15235342531) (lf 1130534357749841932) (lf 15235342531) (lf 15235342531)) (node (lf 6241820749) (lf 8781442889593360089100) (lf 6241820749) (lf 6241820749)) (lf 3293455)) (node (node (lf 4228112411) (lf 119859250413626) (lf 4228112411) (lf 4228112411)) (node (lf 128107668906181) (lf 138004279935018) (lf 128107668906181) (lf 128107668906181)) (node (lf 6778806339) (lf 7969903249436533407766) (lf 6778806339) (lf 6778806339)) (lf 3375457)) (node (node (lf 90067113590792198824411146) (lf 8265060189303468556360) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731143) (lf 891795194289242120) (lf 7449731143) (lf 7449731143)) (node (lf 13355929156955920744490) (lf 972874282441244708) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 12214919222))))) (node (node (node (node (node (lf 548871) (lf 981886982408585274) (lf 548871) (lf 548871)) (node (lf 102815948431523) (lf 8265096218100487585864) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040730831) (lf 127553415331848) (lf 16040730831) (lf 16040730831)) (node (lf 7315742765) (lf 127556100014116) (lf 7315742765) (lf 7315742765))) (node (node (lf 112711552835717) (lf 7822194192156302082076) (lf 112711552835717) (lf 112711552835717)) (node (lf 65424633159703) (lf 1026943867054456918) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287348821) (lf 127556502716424) (lf 53332287348821) (lf 53332287348821)) (node (lf 2039929) (lf 8781623053369664536624) (lf 2039929) (lf 2039929))) (node (node (lf 5838725143) (lf 112161729380396) (lf 5838725143) (lf 5838725143)) (node (lf 55531042021443) (lf 1130496975025029142) (lf 55531042021443) (lf 55531042021443)) (node (lf 14832853197) (lf 1044939576550342668) (lf 14832853197) (lf 14832853197)) (lf 3162395)) (node (node (lf 10805829787) (lf 136351925076026) (lf 10805829787) (lf 10805829787)) (node (lf 1044953874766045382) (lf 1130514568956166192) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 15369789603) (lf 1044953870872805398) (lf 15369789603) (lf 15369789603)) (lf 3514795))) (node (node (node (lf 1597579) (lf 15033491552) (lf 1597579) (lf 1597579)) (node (lf 33538124849165) (lf 1117002666804592712) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912858317001) (lf 127554086502408) (lf 114912858317001) (lf 114912858317001)) (node (lf 909359) (lf 7453277330577507614758) (lf 909359) (lf 909359))) (node (node (lf 1433739) (lf 119857237147676) (lf 1433739) (lf 1433739)) (node (lf 33539064422427) (lf 1117015860944126048) (lf 33539064422427) (lf 33539064422427)) (node (lf 66526963769417) (lf 1071975465952673800) (lf 66526963769417) (lf 66526963769417)) (node (lf 892989) (lf 1044957172092092478) (lf 892989) (lf 892989))) (node (node (lf 1269787) (lf 9150503889449974857772) (lf 1269787) (lf 1269787)) (node (lf 117111478853765) (lf 1130517866014703642) (lf 117111478853765) (lf 117111478853765)) (node (lf 6376054815) (lf 7010456384819777716246) (lf 6376054815) (lf 6376054815)) (lf 3457325)) (node (node (lf 123705863954589) (lf 123158724870216) (lf 123705863954589) (lf 123705863954589)) (node (lf 981897982156300426) (lf 1130522266879852612) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 129757741859012) (lf 936836688792289312) (lf 129757741859012) (lf 129757741859012)) (lf 3506539))) (node (node (node (lf 73735) (lf 109960223178824) (lf 73735) (lf 73735)) (node (lf 4228259887) (lf 981896876067078220) (lf 4228259887) (lf 4228259887)) (node (lf 6107619411) (lf 972868784883023880) (lf 6107619411) (lf 6107619411)) (node (lf 958563) (lf 1044949473899970598) (lf 958563) (lf 958563))) (node (node (lf 5435957257) (lf 8265060165114212745244) (lf 5435957257) (lf 5435957257)) (node (lf 1423171021246398492) (lf 137999849668616) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 51133398212635) (lf 6493947545257412608012) (lf 51133398212635) (lf 51133398212635)) (node (lf 210014640521278) (lf 1044946177512521798) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 8043492070650799079562) (lf 1026915280154820652) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 98531217821735768226848774) (lf 1130534359092019232) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 12986944728738600517712) (lf 7674593214670058078230) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3342663)) (node (node (lf 124256223805603) (lf 125358553464916) (lf 124256223805603) (lf 124256223805603)) (node (lf 114912724082885) (lf 1130534362313244752) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407143526599) (lf 7674728328156437577760) (lf 131407143526599) (lf 131407143526599)) (lf 3473785))) (node (node (node (lf 1155211) (lf 123151745466379) (lf 1155211) (lf 1155211)) (node (lf 16040452263) (lf 8412697198885266473044) (lf 16040452263) (lf 16040452263)) (node (lf 14564368595) (lf 972874282441244680) (lf 14564368595) (lf 14564368595)) (node (lf 958565) (lf 7969849220534656024624) (lf 958565) (lf 958565))) (node (node (lf 1237139) (lf 8412697168098940895260) (lf 1237139) (lf 1237139)) (node (lf 5033746499) (lf 1130491476795719692) (lf 5033746499) (lf 5033746499)) (node (lf 9224371956933029609626) (lf 7231889365801174908940) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3514795) (lf 1044957173836922968) (lf 3514795) (lf 3514795))) (node (node (lf 14832345243) (lf 136351656640566) (lf 14832345243) (lf 14832345243)) (node (lf 48933703852101) (lf 1130517866820010022) (lf 48933703852101) (lf 48933703852101)) (node (lf 141302345441441) (lf 8191210135125922136086) (lf 141302345441441) (lf 141302345441441)) (lf 3359063)) (node (node (lf 3288653861) (lf 126458870415456) (lf 3288653861) (lf 3288653861)) (node (lf 8707854107422429315212) (lf 972854491231649800) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136355080093924) (lf 1071984265401319456) (lf 136355080093924) (lf 136355080093924)) (lf 3506559)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116994971498381370) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 837765199746654346) (lf 9150539933640156676168) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14966972615) (lf 891797393312530440) (lf 14966972615) (lf 14966972615)) (node (lf 7315693645) (lf 936857579513495588) (lf 7315693645) (lf 7315693645))) (node (node (lf 7527046280383705464964) (lf 8412490002516081475612) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819292311) (lf 125351439925334) (lf 12819292311) (lf 12819292311)) (node (lf 53332287348809) (lf 999907975236206600) (lf 53332287348809) (lf 53332287348809)) (node (lf 206716307144792) (lf 1044942878440718398) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 819742003734659206) (lf 123156845821996) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 55531042086981) (lf 1130517865746268182) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101304989) (lf 7453376395475658784780) (lf 15101304989) (lf 15101304989)) (lf 3522845)) (node (node (lf 10671579287) (lf 8486421110491804434490) (lf 10671579287) (lf 10671579287)) (node (lf 50032947060803) (lf 1071953476190060592) (lf 50032947060803) (lf 50032947060803)) (node (lf 1876069) (lf 1071984264730230806) (lf 1876069) (lf 1876069)) (lf 3424613))) (node (node (node (lf 7158066364012550996100) (lf 15301640203) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390292621) (lf 8412670172889455689804) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724066449) (lf 108856349065224) (lf 114912724066449) (lf 114912724066449)) (node (lf 16040902862) (lf 7674701309857208188966) (lf 16040902862) (lf 16040902862))) (node (node (lf 1695879) (lf 10469851164) (lf 1695879) (lf 1695879)) (node (lf 11584834534455804051498) (lf 16845283364) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 103972048137830297584173128) (lf 675616912335618060) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 2056429) (lf 7969885260326791331908) (lf 2056429) (lf 2056429))) (node (node (lf 85231410240267290920763402) (lf 8412670155297269645356) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125908377182341) (lf 137999446999072) (lf 125908377182341) (lf 125908377182341)) (node (lf 123160269373646) (lf 6493974572352735019030) (lf 123160269373646) (lf 123160269373646)) (lf 3359035)) (node (node (lf 123156108132508) (lf 136352864600136) (lf 123156108132508) (lf 123156108132508)) (node (lf 44535388921925) (lf 1130517868967493702) (lf 44535388921925) (lf 44535388921925)) (node (lf 56631493189671) (lf 7674593220167616217120) (lf 56631493189671) (lf 56631493189671)) (lf 3441009))) (node (node (node (lf 1237127) (lf 112159246434380) (lf 1237127) (lf 1237127)) (node (lf 7449468971) (lf 1008918473831350348) (lf 7449468971) (lf 7449468971)) (node (lf 14295916691) (lf 792726996127137800) (lf 14295916691) (lf 14295916691)) (node (lf 811091) (lf 1044957170481479718) (lf 811091) (lf 811091))) (node (node (lf 10805715085) (lf 954848888681562140) (lf 10805715085) (lf 10805715085)) (node (lf 4228309039) (lf 138001863180296) (lf 4228309039) (lf 4228309039)) (node (lf 12765570287955625001034) (lf 8191048000041778364428) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3187075) (lf 8191327255104513048646) (lf 3187075) (lf 3187075))) (node (node (lf 1286173) (lf 837769592020877366) (lf 1286173) (lf 1286173)) (node (lf 927851487757353094) (lf 138001460477988) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 123710025212121) (lf 8781397859094644441110) (lf 123710025212121) (lf 123710025212121)) (lf 3375437)) (node (node (lf 3691307043) (lf 14630469718) (lf 3691307043) (lf 3691307043)) (node (lf 112713566560397) (lf 1071978764957499486) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407143297191) (lf 7969885240535582031904) (lf 131407143297191) (lf 131407143297191)) (lf 3375485))) (node (node (node (lf 1155085) (lf 136348502523990) (lf 1155085) (lf 1155085)) (node (lf 401453) (lf 8412724220483030745172) (lf 401453) (lf 401453)) (node (lf 14564368581) (lf 882809985133166600) (lf 14564368581) (lf 14564368581)) (node (lf 8121147495) (lf 7674728336952530599984) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161207443) (lf 8412724189696705167388) (lf 14161207443) (lf 14161207443)) (node (lf 6644392003) (lf 1130500272888872972) (lf 6644392003) (lf 6644392003)) (node (lf 6510321755) (lf 7969759128750899150860) (lf 6510321755) (lf 6510321755)) (lf 3244301)) (node (node (lf 990879889489084556) (lf 8265096208204882935862) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 114912455614661) (lf 1130500274902138922) (lf 114912455614661) (lf 114912455614661)) (node (lf 9445746397716005191840) (lf 7969876227838769135638) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3359067)) (node (node (lf 162730942447652) (lf 15301689444) (lf 162730942447652) (lf 162730942447652)) (node (lf 5436465223) (lf 693636807732150280) (lf 5436465223) (lf 5436465223)) (node (lf 136355080077512) (lf 127554489204772) (lf 136355080077512) (lf 136355080077512)) (lf 1116978478823964700)))) (node (node (node (node (lf 1335429) (lf 13691347020) (lf 1335429) (lf 1335429)) (node (lf 26941055131685) (lf 109958277021768) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712209) (lf 792721498568917000) (lf 1712209) (lf 1712209)) (node (lf 15906676909) (lf 999917870841004068) (lf 15906676909) (lf 15906676909))) (node (node (lf 647185) (lf 8043600157037493141532) (lf 647185) (lf 647185)) (node (lf 16577388695) (lf 8486511200076538052698) (lf 16577388695) (lf 16577388695)) (node (lf 5973401673) (lf 972888576092618760) (lf 5973401673) (lf 5973401673)) (node (lf 16712130777) (lf 1044943977952362558) (lf 16712130777) (lf 16712130777))) (node (node (lf 819742003734659206) (lf 136350985551916) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 125907571876035) (lf 137999044345882) (lf 125907571876035) (lf 125907571876035)) (node (lf 8265136760400524181660) (lf 7969903243938975268876) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3227943)) (node (node (lf 14966579351) (lf 8265123232001670463546) (lf 14966579351) (lf 14966579351)) (node (lf 99740291179273090748661770) (lf 1130514569895690302) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 107598678076771388835266596) (lf 7674611231267590848538) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3359079))) (node (node (node (lf 4630585349) (lf 868363) (lf 4630585349) (lf 4630585349)) (node (lf 96768634470540) (lf 981896874993303628) (lf 96768634470540) (lf 96768634470540)) (node (lf 941365585509941392) (lf 122052099211272) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 131407076245678) (lf 7305793449980110340134) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 7600842271574581133446) (lf 900805693153017884) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015911211163) (lf 138002668888144) (lf 105015911211163) (lf 105015911211163)) (node (lf 136904298930377) (lf 7305586270103599759372) (lf 136904298930377) (lf 136904298930377)) (node (lf 1941725) (lf 1044946177378304068) (lf 1941725) (lf 1941725))) (node (node (lf 102815008792731) (lf 1116987273641639980) (lf 102815008792731) (lf 102815008792731)) (node (lf 8412670170696942895236) (lf 1130507970812559392) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 123160269275294) (lf 747680004066017302) (lf 123160269275294) (lf 123160269275294)) (lf 3244351)) (node (node (lf 2617548835) (lf 123158993305676) (lf 2617548835) (lf 2617548835)) (node (lf 51132458688581) (lf 1130534361642156102) (lf 51132458688581) (lf 51132458688581)) (node (lf 13208400242012121219110) (lf 8191147090228696973344) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3391859))) (node (node (node (lf 139273) (lf 1008918473160097803) (lf 139273) (lf 139273)) (node (lf 11879702699) (lf 1035940071595622476) (lf 11879702699) (lf 11879702699)) (node (lf 1744981) (lf 999892582073188360) (lf 1744981) (lf 1744981)) (node (lf 2056439) (lf 7969849217236121141290) (lf 2056439) (lf 2056439))) (node (node (lf 14027071633) (lf 954848890023739420) (lf 14027071633) (lf 14027071633)) (node (lf 105015844192430) (lf 138002668584968) (lf 105015844192430) (lf 105015844192430)) (node (lf 12765570287405265141786) (lf 7969714092754625363980) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3252619) (lf 1071984267951456326) (lf 3252619) (lf 3252619))) (node (node (lf 51129237069837) (lf 112162400469046) (lf 51129237069837) (lf 51129237069837)) (node (lf 1035941177349128326) (lf 138003608223780) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 123710025179297) (lf 7674638250666331865110) (lf 123710025179297) (lf 123710025179297)) (lf 3211601)) (node (node (lf 127005338427555) (lf 868438) (lf 127005338427555) (lf 127005338427555)) (node (lf 114912724033677) (lf 693631310173929480) (lf 114912724033677) (lf 114912724033677)) (node (lf 8781695141208057757862) (lf 1044946174962384928) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3473789))) (node (node (node (lf 81000834017446539126980612) (lf 119856096428122) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318457409680) (lf 1026937270387376212) (lf 97318457409680) (lf 97318457409680)) (node (lf 52232775720983) (lf 999903577189629960) (lf 52232775720983) (lf 52232775720983)) (node (lf 974903) (lf 7969885249331675054128) (lf 974903) (lf 974903))) (node (node (lf 1745043) (lf 1026906484061798428) (lf 1745043) (lf 1745043)) (node (lf 15235326147) (lf 1130514566540247052) (lf 15235326147) (lf 15235326147)) (node (lf 6510321749) (lf 7453277316283856453644) (lf 6510321749) (lf 6510321749)) (lf 3211535)) (node (node (lf 4228128799) (lf 112162668904506) (lf 4228128799) (lf 4228128799)) (node (lf 128107132035271) (lf 1130514568553513002) (lf 128107132035271) (lf 128107132035271)) (node (lf 1859683) (lf 8191246163922941165590) (lf 1859683) (lf 1859683)) (lf 3490139)) (node (node (lf 58827026571307) (lf 16643981418) (lf 58827026571307) (lf 58827026571307)) (node (lf 6375989323) (lf 792716001010696200) (lf 6375989323) (lf 6375989323)) (node (lf 13355938164705535475786) (lf 855780690384781348) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 94567060389932)))) (node (node (node (node (lf 1335431) (lf 1106006) (lf 1335431) (lf 1335431)) (node (lf 33538124898341) (lf 1008916274808094792) (lf 33538124898341) (lf 33538124898341)) (node (lf 6510223437) (lf 909815090625380360) (lf 6510223437) (lf 6510223437)) (node (lf 7449960551) (lf 1071978764487606308) (lf 7449960551) (lf 7449960551))) (node (node (lf 1302673) (lf 109961632350236) (lf 1302673) (lf 1302673)) (node (lf 2031798) (lf 9150621008329054142554) (lf 2031798) (lf 2031798)) (node (lf 6510288981) (lf 127557308121096) (lf 6510288981) (lf 6510288981)) (node (lf 1153058410315186392) (lf 1044949475510583358) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 5972959241) (lf 8043699245025388494892) (lf 5972959241) (lf 5972959241)) (node (lf 117111747322053) (lf 1130507970409906202) (lf 117111747322053) (lf 117111747322053)) (node (lf 6510338135) (lf 8191327223218675843084) (lf 6510338135) (lf 6510338135)) (lf 3260715)) (node (node (lf 6509830175) (lf 112163608428616) (lf 6509830175) (lf 6509830175)) (node (lf 120410282221763) (lf 1130525565012131902) (lf 120410282221763) (lf 120410282221763)) (node (lf 130307766132933) (lf 8191210137324945391642) (lf 130307766132933) (lf 130307766132933)) (lf 3359083))) (node (node (node (lf 1155205) (lf 16644137080) (lf 1155205) (lf 1155205)) (node (lf 129754184654988) (lf 1117004865827684428) (lf 129754184654988) (lf 129754184654988)) (node (lf 1728595) (lf 882796790993436680) (lf 1728595) (lf 1728595)) (node (lf 202317522370608) (lf 7969885243834116915238) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 3288473613) (lf 900805694495195164) (lf 3288473613) (lf 3288473613)) (node (lf 137451504222362) (lf 137998775795720) (lf 137451504222362) (lf 137451504222362)) (node (lf 136354476007624) (lf 8781325796003048243212) (lf 136354476007624) (lf 136354476007624)) (node (lf 7986733119) (lf 8191327254005001420868) (lf 7986733119) (lf 7986733119))) (node (node (lf 120409073885339) (lf 9150566939844758159404) (lf 120409073885339) (lf 120409073885339)) (node (lf 56630687899719) (lf 936836691275677728) (lf 56630687899719) (lf 56630687899719)) (node (lf 53332690018385) (lf 972859988789985302) (lf 53332690018385) (lf 53332690018385)) (lf 3162439)) (node (node (lf 6644129827) (lf 136353133035596) (lf 6644129827) (lf 6644129827)) (node (lf 44535388872717) (lf 1130534361910591562) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407277777095) (lf 7969849211738563002400) (lf 131407277777095) (lf 131407277777095)) (lf 3375481))) (node (node (node (lf 106507) (lf 1008922873824018516) (lf 106507) (lf 106507)) (node (lf 11745452199) (lf 1035944469373567060) (lf 11745452199) (lf 11745452199)) (node (lf 12544308438262711230546) (lf 882802288551657480) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 2056403) (lf 1044942877098541098) (lf 2056403) (lf 2056403))) (node (node (lf 3422740499) (lf 1026906483659030556) (lf 3422740499) (lf 3422740499)) (node (lf 860289795624386718) (lf 16846225416) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 122610245001371) (lf 972854491231846412) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326211) (lf 1044953874765119568) (lf 3326211) (lf 3326211))) (node (node (lf 10805813403) (lf 123157516910646) (lf 10805813403) (lf 10805813403)) (node (lf 40136939708425) (lf 1130507971215212582) (lf 40136939708425) (lf 40136939708425)) (node (lf 123709890961617) (lf 8781442895090918227990) (lf 123709890961617) (lf 123709890961617)) (lf 3424597)) (node (node (lf 1035923583015338118) (lf 126458467762266) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707854109071898132676) (lf 882782497342062600) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136904835916005) (lf 8191327234213792120864) (lf 136904835916005) (lf 136904835916005)) (lf 3383707))) (node (node (node (lf 112710479126669) (lf 1117015861950873696) (lf 112710479126669) (lf 112710479126669)) (node (lf 3959873587) (lf 1026940568519524438) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151126) (lf 909834881834975240) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130791) (lf 1044949474571059248) (lf 16712130791) (lf 16712130791))) (node (node (lf 1745029) (lf 102266124582956) (lf 1745029) (lf 1745029)) (node (lf 14161633475) (lf 1130488178931875862) (lf 14161633475) (lf 14161633475)) (node (lf 6241820701) (lf 7305766414088694906892) (lf 6241820701) (lf 6241820701)) (lf 3326223)) (node (node (lf 6375596059) (lf 123157785346106) (lf 6375596059) (lf 6375596059)) (node (lf 128107668971721) (lf 1130534359763107882) (lf 128107668971721) (lf 128107668971721)) (node (lf 6778806307) (lf 7969930271034297679894) (lf 6778806307) (lf 6778806307)) (lf 3408225)) (node (node (lf 90068884478223274941366282) (lf 8486421118188385828936) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449862223) (lf 909809593067159560) (lf 7449862223) (lf 7449862223)) (node (lf 1941613) (lf 127555160375332) (lf 1941613) (lf 1941613)) (lf 12214255627))))))
set_option maxRecDepth 524288 in
private def p31485 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ff45b450038d422ddc7a08b74a0031a841d38ff5075a00cc03a4fff8f7a1c5a7fec1e703d62b127fdc22504362d2a7fbc195051e3f2e02781149f1b1a8456a8f4115a52da63518f8d000e3f2c7fb8fb30d422c145b4817503062cc45b58f1d1ff93f2e351805d00c2018c58c8b5b03223f2a7fbc0c5158d2da60038b051fee3ecc7fc82490d461a847fd8b3103163e6c05080b505ae0a047e2853903622dac23b8b690aca3ff631d8b669ff704645634ff98d420fe41fe8b651e822d8a7e2c04901323f140864ff781b603747fb472f8fbe1cba7fbcf9716313fd6350806d1e820e9c57a83cb175d3fce0ba817b16293fc623b8a829fdf085c5744fed96ca16cc5d64feb8f9a1bb278ac6550d563c543da47dd8d563c543ee4fe99df61e2a7f3cbaf17863f962078fce9fc705cc0a8809900ea3f8637a87cb0dd53f7e351862113393cc62008f309fbb0fe41fe8bac8dc31d1c04c86e10dfd1b5e36b8fdb8df202627ecc099068a1be47ebc7bd0e853f56025804d16c53f4e0da82129e63019c3508f309fa30b9c23d83489f9f1a8429c4fcd8b660d127e5cf7904c23f2601482129f831a841fc83fd1f732e1c7a08b849f1301a47c446d39e822ed2003c0070da63eca7c7c0db01ba3e5c58d4f7f80da100405b46d39efe3e3c13280510d621a8c350828d1f360b7c0ee80a5016605c40cc8191005a06d40b783ab1f721b4c59a8b1d15de2d345b78b8b170e0544265822111151b4e0248fc91f821b4c10b821b15d13f060248fc116a53f26358816f0d422bb45a58b1b16662ddc5bd822502a2132c4454fb9832a02947c78fb9160d3f1e3de87009f8b1c043de86f89f8705ec0bf8b109f7b01840318b1a9f6f019c0b48f84800f001c1328051051a07727d0c47b0219001e357826500ce3ed411c8fb30d42005c014802d1f2e3efc04f80b302e206640c5808f01160eac1d6814f000e06547db400780523e5c0da86af04ca3ed411c8063049e3ef402480071f822c745c58b8701ba0ffc26585f307323e840984fc183da085c56a86d3849e018c35083f90be624f40ff871d0da61bdc04c80c9162a132c5a24007969a2c5c5978b5716a6037406480069f7f09943518fba9f7b1abc1328fb504721a8c7dc8fbb851a0b7a7dcc0291f2e00b435080b3033206541d58b0916062bfc5868b11042e17cc265893c9f6f2c1c5998b6f16362dec5bb80c90492018406e800787fe132c0034fb58d4607041094fb39f5e3eb27d8c5ab06913ebe351828d05ad3eb65ac8b6d03d22b827cfc1611f3d3eae0f58b909f531a8c16d4f7f8d5e08fa3a5c09f1efd1cfe1d686a11e820f3c1e58bb717562f1c171835b0d9e2f44385c40b0a711b663e5873e8d9f0fbc026817f01321bd437c86cf0dae1d543a184250a360d0a003c1310e121c2c36986d90dee1d2c04c800707293e9e0c58fa58d463e8e12d82da9f431c2c3d4874a9f3f1a8c3508f9d80d205227c3cf8702a2019c57e4f9b8d46062c16d4f9983d62db27cbc1911ef13e3e351806b1f1d3cc61e583a68e3301b479846dd8dba1c627cac7e11f271f4c3d0410f851e043a7c8c0d104ed3e2635186a11f113e3e130820e9f1b0a3c16b4f8b80d23e26076814c9f0f053c0a88afd1f0b00fc0454f838d420fec1fb8f81976e3d045df47b18fca18fc372c6e50f613dfe05082da9dfb19b43628efd0d113df629089369ef7105c1ef4f798d461a847bbc06902993bfe207853885b319b477f42d785b202c416b4f75863e3dce28884729ee3070c3314f6f896a1f262f1869e8d1b117c3b1868d0dcf1b9c3e44f6d89f606842a44f6b8cde1a22374c7bf0dd21f747b4c66d0d8d3d7e355854b1ebe1f427b3c6730d8d3d962a4866908821e043af845e8e571f7c3954f638a8e3d863ae8f5f8fa61dfa7aec5070d710a2e084828a8ebf1f143af4f5b8eb61dbe3ef876e9eb3035413946e38dc61cb414547b989a219543b987c50f713d5e3ad87678fbe1d9a15dc6a305753d56014802b0b1901fe28a807f035205ba7a9c67d09263d46084847e9e9f097c1064f4d89661b2c34f4f4b8d8618f43ee87df0f553d262a3843d8f861f143c04435886a028c21e4f478b421adc2394f458cd21224220845c9e87005401583328ad30be42b44f4180da102417c83aa857f1a8c15f4f3f814602cc0d64f3d86c232421a7c053069d3cee2dd85c30cc53ce605480af005d3cde355878f0f8a1f5279ac05308120d3a799c06d15b63cc620583aa9e5f014c34f867f06ad3cb607584549e5714341f241b38a1a0fa20d7c1b3013e06ba794c6190d713c9e06a827a9e4b097431a456980da10241d145618ad2158435c4f238ab2154435c4f21880a10ec04f85349e3f2b542658ada9e3701b41798f1a8a67100c029836f05e20d42297c533016614ba78ec18d0ab6101429a4f1b878e10041d14f198a2a1ae278bc4cf0d561dbc78ac7df0f9d3c4e131820e841707041054f118c0a0e442fd4f0f8cca1a2c2ca8f0d8f821e363e9878c8e4f1aac39387b30fad3c2e30c8f098a1a1ae2783c4f307221352782c4ef09a13c0e2158433016d3c06332866d0bba187477fc68b0d8a3bf63df8efb8fbe1f7277cc6650ce212643464ef781e2051a77ac6610cb617642e9826703b93bce226844f005d3bc6277851b088e133a344c6650d113bbe20e842314a1) (ReplayFast.packedGroup 6 0x2e5c4a7cf41172901564a7819500aa3f367e6825304aa2d7a7e6cb6d04a22e8a02ac055162f2db40f48b5880ab2c5c02a8fb19f622daa369c6d317792ea683f8ba89f6307a45ab4055929e065402a908703d62d360f48b4c95e72c640f58b1c80ab3e0c02a8b191f06410a02ac94f0312065402a86c1166d01561ff907502e2011c030809900aa1bd43e586eb129e06543608061016202943518b71041e418c10a8fb115e105563608b7080ab0ffc83a8171008e018404c86f90f7a1d0c37b87cd0e921c7438486f50f961bac4a78189032a02cc05286a102aa3d041d383ab075a0b847e682f3082e3cc48498af300aa2bd40a8900095e701845b08aeb006e054403a405580c2011c2d9834500aa0d7c7f18af2a127011c5988b3b167240ae2d9907e9f9b029405986a1129e06540c483ff02e2011c03080990dee1f34384871d0e9205541d582e11e821be43de874320562cc45a08b3b06c63f32815c94f0312029435080b3032a0ffc0b8804700c2026437b87cd0e121c743a48155074e0eb47a086f50f961d543608b9b172a150c1b1842482ab01841ff81710d421a8c7cd86c116be40ac5598b97099617cc4cd81ff07320e6c15382ad0d7605527cdc6a10d463e6c59b50818be6266a83ac94f0312065458b8f8301621a8435180c3018a02ec0638b15166e2d145a38b3515ce2d048318f3116663e6e59e82ab0be6132c4cd494f929e2c0a0aac61300160bb41778f1502aa04c258bc94f032e2c0e58281e91605253e32b8103023242047cd82c90536253a4a8c6a107f20ff483a494f9f0607a458b81e9165e0a140c69093129e423c095851d112a069c4af494f8d421a8c4a78950a12b17cc5b8508d831a066459b4f9ba102046404f80b103d642547cd908ca12b027c058827b17011ede3e987b70ca9424e04f80b103d609ec5c5509183760aac10a81fca11b09ec59a494f8d4614844a75081816202cc8469080a11f1a84351895d059625f2846c119166206345b580b11f36421e3608b5ea10702cc0588632a05702c405286a3036a06ec81550798a7614ba7d8c0331f6140d62d586369f6305440394f83830e41e481a9083206a061c0c980b30162416c84390891f063ec2844c6b10d5a018c02f806516662bb45bb90031e6211ec2b88b790a86219a7d8d05b206a061c7d8811916653ec681a8187032205c405280470d421a8c7d88119166e4224126803301d202640a586f5029e1f2c375807304422cba7d8c0bb1f61422e12682431701422680c8ae69f63049c0a48187016602c406180c716822b9c7988fb11679421e81a8187032604645a245cf8b9e18da842c5f31779420e08c8b30a10318cc5b64f8387fe18cc7c1506f84aa2dfa7d8c5f320dd2d2e82d8b4a83cb02cc05880ab014a1a845cb8f4107562e5401682e108f63ec40f2507f86be0d1283ec5ab03bd41ee05980b10b8218da83cd03520da061c0f58119166941de1ff8f82a0eb2cf47a08b3aa0e7027c13d50718d822dfa39cc7a90e7141be3198b46a0db027c058827aa06b3e240c88b0b016240d2139c21504e51c863bd8720a0d341a4596506b87562d4a834c2ab16fd419e39d8746a0cb034413d506380ce1a8c117820ea0c309743194fe19fc2026282fc6f7013141765b782ab1701416e035903ea0b3030c597505789de111c28d84d0a0ab03547c486571f4e410414d505380c607f2828c191053507be81981ef0e361f1a827c0d5208140ce3329032a09b0964139809f1f6b03a47bc4149a04a01a435086a31f6a061c0af8148a08f095c109503f8d4640fa816c26505b53ed6812902f1f1201a435086570d5e1a8c8229047023240b47da8b08a08f3e2403486a10cae1abc3518b3520123ed680c80e90536053412c809f1f6a08f4139504583da2cbc08c8b02a04b2b048128b1d03da2c5a812cac1204a4114149902ea04b411c57f9025023209647938b14a0971d64824c73b0de5411e3518fa704b62c5416d819502322bfa822cb19208707a458b46f18e421dec378504184b209ea81fc1c104be084a36dc721001e1dec36d50359f1240d281ecb110d822c4a81dc25903b940e634590378d561f043e987d08e371ecc38d50358166064c58886c10c662c4a817d029205d1a363328443094a13c434646e78dce1d8a819c66d0d152da65b48b5ca05f1a8c16b8839205e2c7a818c7e10ee31f4c3b8502f8d421a8c0749009029640bc0af8b3702322b323e1c7c50f851bf637e8098a05f2c7c7c48b0aa05b402457f476b8ed61e1c3f3475d8fa61d72815c21316e140a63519023a0462612813cb2d0d822ca2812cb19163e195c3518aff05360a144a9902385962592810c6750a3e1b1a80fcb9707f22e8a80ec0690d460844107802901623de280dc1871f3d3e260c78f88a03301a435086a301d205940a542b184fe0b2c1584fb7819e3eda80bc269202b101c3195013963617cc5924f1f9e3e2b027becf7d127d404620986329f43101c05b4f8f80922dec5ba8f8f03063e82807c6a3032a0a3c16f500d83220b6a5a4c1ed1691402e1348632a01303a47cb4f85813e02947c2410f809e06540874ffb87d618ca7d4cffb04d23ea405986329f533fec1348fa89fe73fcc57f8173160140160b88b3302e605d458d8f89160d3fee13590049fdf3fec7f78aeca00f02cc05a82daa00b)) (q (ReplayFast.packedGroup 6 0x2e7602381b5001a06ec1a2907d16c908760a786b10d5e085410e808b012201041ef421d97720fc457b80710a3a10920b8c4cb15ca3fc45ce90028037006c0b8826921262e7a0b8c0550d46424c16d8b9e803704ac0968061008e006c0b88417043a090412e826904c63e6c5b89001170202ec019821b1fc201ca367c021016d05c600d80610d621a84357817100da10341d383ab075a0b8417983e900de087412082691f361b3c850421da02605c600d84cb00aa1a8c5cb826905b5006e26586a10d460aac0b8801f0036008405680af04260872849c2ab16f601ac7d8d03f1f61404e206863296032e5c134900e82e3132c1558b01213e01ac81f81711fe31a8c0358263042600b4350840d07552c0615584cb025604b40308055008e1a841fd8ff11602105c06b84071f062ddc59c806d074e02ec01980b7075a01d41208fe09603132c02a86b10d421abc572806d081a0e9c1d583ad005a0b8417983e91602033c58580b704c62de27f8c3fb0996018402386a1173a105c2038f8316ee2ccc59c806d074e030c01983ad1fc609043194f83880e2f261318632973b132c02a86b10d421abc3518ae500da10341d383ab075a00b417082f307d201bc5808b0b1672098c1094b0b80c21b3e06383630d9d2c063518241048e02dc10980d116dd2b965bb806b15c740fc0b8cb65012b07a45a94055816202cc7c181710176031c02a8ae5164e3cc4319901280ab05c406380bb016602c435086a31602062c0c680951fea2b8c319805516162e7c5de8bd105564202585c05515c605c405d80c7016602547fa8b0103161a843518b0b13362e74360909c973b2b8c35186a1161602c40598171018e18cc580818916262f1c4c984770a3e2f2c2b289969617015405880b302e2031c04a863315c602ec7fa8b010316062435082ab16162e8c5cb85f317923fc45ce4bc99602062c0598171018e025402a82ab1736424c5ca4055816202cc02a8633160206340c5905b21352b8e0b880bb018e02cc04a8ff5160206340c580b1214218cc852906b012a2c040c681710176031c0c48ae309962ed4855811d179142ae0b880c7031a2f0c0599093813e0dd42b2843a812b2c040c6818b031205c406380bb00aa416c35086a32106025484d90ab0556266c4c990ad0be6424c36d50ad97a211ec58950ab8d422e7c5858ba317362bc423d8f31213a2a0a04ad083160206340c58171018e02ec7cd9093012a1b6a849cb570d82416657d8f3117852d5e57e8f31178d1b6e8358bbe812b015482d81710176031c580818d1672062c7cd82ab03122b8c06e9083012a3e0c7de82e709962f442f986db16ad3e6e5cf8b9b15e2132c8494ae3a14e2b8c7988b0e96732dec5768b7909963cc45bb4b0180aa3ebc0b880c301762b9c0638b411e622cf402a905b1666420c5a385f30d421a8c59b8b0105560b944cd8b39071e0f5c4c84b0182e2030c05d8ae7018e2d047988b3d00aa416c5999083168e17cc04a8f831f7a2cdc7cd82ab168a065c58080dd20b21b6e023803503721b6c10150a9976e2cec7ee83f302a23fd2842c6c121093e1e5a38ba31f0e0aac10a8135001207f284dd09b16e11bfe37f8098a0d71b045de4ab989ea0aac2f984cb099a0e4c1008203072e2ae435e82c520d5429e58884cb161942965e884cb1f01428e5db86c117692c5658a824d049e2e542e78ba2962b416c5b88b750b9e2c52843cb15210d3e063508f80a1431a845ca8b9f1e82132c5cb509fa006132c5bd509d8be62e5a843cb71049e2e8a4a8c3ab12a20bcc5c9503d9f7a421c09a80dd2079421e83482ab210d426e8438b7ea11b11bc260507b875a0e9a0b8d06d02e109ce02380990df21ef43a186f70f9a1c741af82e3068a16ac0ef81b504e607f2837c01703bd41ae0df81bd0c263c52809c05520b63e0c5d4c149171b404c5964b4b8be60e6a58ac24d20dd254637c87bd0e860b84016804706be41f41a2421d87562dda0b8c05502e208745c0800720f62e321ffc2c51e290e4e12682ab0016003409a8393040508760b88b8d02e2015483d8b91043a2cd43608b8b032e0464584421d831a07963608b8a82e302cc058863316963e0c02a905b1f7a05c4023800720fe25448468b37163e2acc5d18b71173e06241ff8b0b0132037437b81e50f9a17cc26587090e3a1d2409a813107320e6c15682a70a021aec00682ef05da08740ff495180aa416c003907f16963e0c7de8171008e1a8c5d483ff013241ac37c8b1516661ef415589850e8617cc4a843ff87f20ffa835c18d17521b040f68b56975307b45ac495187fe02cc05280470d421b043148951031a2cf47a083ab16760b84179834506be2ce24a8c0b3014a011c3508bbd1e820eac5da82e105e62ea21ffc6a112a20ffc83550998636169a843c6c116f541ae1fe818d0da541167a08bbc843b087478a41e582e2400404c86f90f7a1d0c3508b9703ca3d041408b95205311ec7e24b4b80aa02cc0588633000e09bc82d8f830d5e1a8c84c8b4b165a2dfc11c90869697015405980b10156029435081ed208a07745a59029005a17cc835504580aa06741499044a13307b45a74fdd9fba2edc1fa8bbea12f1bd404c50939e622e5a843c2ab11fd41fe845824716e1015605980b10c66015283acb8d0b7e2e12821c2ab132d400635083f707f6) (ReplayFast.packedGroup 6 0x418a36bc4cb177a1b5c5cf8aef16173ebc5b54aef89961cfe39f8ab980aa3e9236bc01b09962f441fc8061008e05f412a80990dee1f34384871d0e921b5c82d8b7b0be60aac55c8203001204ba36bc01b09962f441fc806102fa011c12a80990dee1f3438e8b6b0dae2dec2f982ab0376080a36bc4cb16d6006c5e883f900c205f4023825501321b5c39fc1eb17151b5e03586f70f9a1b4437a87cb0dd6132c03080470d46095c831820f04262bec10a81b500660e3e85b8073071e04a6094800e8997006c02a84cb0dae2bbc585873f018602ec0638f9b04ca2e8c003473f8dae006c2658aef16161c04127806d20ee05fc03080470d42026437a86f90f961ef437587550e862e4c0038b8121421cfc5cd8b831f352d8610d8b609727006c83b806102fe1b5c2658aef16161c04127804701321be43de87430dea1f2c3aa805504b21b3c85a8faf17352c2e0bf80611616096485e8b0b04b22e4a585d071049a2c2c5c9c6c120ee093402380990df21ef43a186f50f961d5437586a11e822edc5c8873f00da1a845ab8bc71707086c2008b61a0f642da585c6c100aa1b3c83b804701321be43de87430dea1f2c3aa86a11e822edc39f8bc69603028c13d4aef8996006c5858b611602031405d80c71f36096c5774b018036132c5858b610e0201b435080b507560bcc17082411e8241dc0bf8061008e026437c87bd0e862e4c12d8b01170616cc5b44b9380361c0402390a116be40ac5c94b6180da1a8405a83ab05e60b841208f4120ee05fc030804716c20264838c0bb018e1b045ab4b618d821be43de874320ee011c5db8bab06be14841a14b0b899601545858b610186031405d80c71f362bbc5d1c6cf1f4e2d025b0c6d700362c2c380824f0d42132c7a0907702fe018402380990dea1be43e587bd0eaa41c458087170e8601b4350873f17463c6c20083ab05c2188c5b05071803641dc030817f0dae2c2c380824f008e026437c87bd0e2e1d0c37a87cb0eaa1a842658f4100aa1b3c83890b58d423d0402a86a30e7e427e16d8b94a0e32e8c5d7500f80aa1a8c7f7c2db16bd3e3e14082de8d9f01b435086ce9747093c02a80470d462d9c5cd81bb0b660b7c14081d29617006c26586d702fe01843608b0b0176031c5ab4b0b849a41dc02380990dea1be43e587bd0eaa1d0c7d586a11e822edc036907700aa1cfc5e386cf8802036436783aa8e7f011c1b1806d0d42148428e8343084a0b841d683a88daf0154351873f0dae416c8168b708daf1cfc36b8b0b04c2095c59ccb5f03d62e02585c6d700361cfc38084cb00aa1a8c85c8b0b05b63f32585c6a100da1a8c109802d07520eb410782150cae3d0432e85dd20ee05fc030804701321bd43e586eb216e42d404486210c463f7c09588f88e033ecc5d146d78e7e1a842658f41003641dc0bf8061008e2dfc5ad8b7104a62c2c85c86d70e012c2e39f8b7104b642b2380c70100aa1a8c16f82811f1e403c583473f899601b400d907702fe018402386a10e7e02d412083a707560eb417082f320e2416c12c909f16e62dbc5858037018a2ce404c806f0dea1f2c3758fef00ed41c639f907104ae42ea85ec0c5018e2bbe5778f31171142ee00d86c11f573eac5b65071803641c239fc4cb003642e439f905b20e142e603680550d4602e406280bb018e2ce4109801f016e10045c4906315f11cfe00d82c91f9a132c83b817f00c2011c04c86f50f961bac360873ea16f00cc03b50b595d607a4574473f80da018402a86a10d462dfc1078213042a00b41d48b59075a1cfc01a807715f9132e26590b5216e2e5c132825b043942de265801b214942d600d84cb00aa1a8c85290b385b62e5a852c6c1177d006e00d90a52166404a852c01b2166405400d90a52167097413390b1971607ac5b550a5a14a18ca853c3ed008e0b9c85350af808e429e1b18344a14b006c5de8bc3015210445da90af173e3ec45bd90a5201e3f0a852c6a300aa0b7c1b1801b177a0b9c1f68047214a2ef41f680c700c2011c3a187bd0df20264121824b17162dac7d38299168a046485350af803610445da836305ce02a41f680c700c2011c0be8fb116f6093404c86f90f7a1d0c852c345200316ac318401ba002006c133825d048202d405384cb02fe018435090a51e820e9c79883c707560b84577862f0b562c045c1c04707f61b5c5b04aef818a02ec5774b61808e1d0c1a2835f16c207ac5c150ad96de42ae0f58b5aa14b099c12e821ca13b086478a50018036099c12e8241016a029c26586a1043a3d041d383ab075a0b84800909396ce41f60f58b88a0032c2c580cb6315c707ac5c2421d970e05c60f58b6480374054319801b02e20874265817f00c2015435886ad0d460fac208840d175a2e5c5808bb905be429c063828101ba11ec28e8fc5132a090c2b88fa7170d08762658633015210345718b7682e340548098171049a4004265817f0036018402390a71772037406383f101321bd437b86f90f961f343de87550e121c743a1812f0c662ee41f880c7015202bc0518411175a0d8c5ce821d03f905c626586a115ca05c4036840d00420eaa800d015009e006c0b8824d202618cc03084cb1772031c0bf804707e2026437c87bd0e861bdc3e6871d0e121bd43e58755009e015405480a308222eb41b18b9d03fa087409780db0221))) (q (q (ReplayFast.packedGroup 6 0x16400d8129081602d402a86a3040642cc00d84130cae103c32e85dd00b21c0405a80550d4617cc4ce85b31fdd080e02c801b08261c04094824f08160fac05a806100aa011c351812d01321be43de87430e2e403c0dd85b3214e074c7c78b968253006c20980590252080c82d800716e1080e00d841302520164380840b081e0fac32e86570bba080c0968fdf0b6618ec5ae4203871e09241298b5c82530164094905b1f5e2dc2094c0590036104c380840b081e10141f58061008e197432b85dd04062ac42e7812915de2dc45ad8fa704a63e9480286e08253016457881291f4e05cc57345cf8d621abc03783b507ca1a8c4c88629131d080e02c801b07d602d403080550d4604b409585cf040604a457782db16e104a602c801b08261c0420583eb15da04a457545cf80b2006c209870108160fac5bb8b650253094c094420380660ed403a86ed0f9a1d5c5d140598036015435082030186031c02c85cf1e3a3f9459d4953850a17cc4a945cf8a323f9a0dfc405081e2eba02cc01b0406030c05d80c71666019c0628ae9037e0aac05c80550d42197432b86a3067a016429a8b3520c22b8c5ab85dd1e620e9c5a08b67079e155c2d985cf0702262a59ac05104b202da02cc01b08160162599c6a115f23c745734ae3867a1a8432e86570d4641842ee8ae31e3a2cf45a38b310be62e0a571cbb9178e17cc5714ae98d422cd478e8b88837f1a8404b8f1d16662bbc573409795f22bbc5bc40598406031c05d80c5012e006c023840520562ee45c48af905ce2bbc5bc81bf0f9a1d0402c8623068906fe384871d0e9206fa571c33d0cba195c3518b9316cd2abe1f98b451f011af603686a108160eac17980550a6a0e9c15586a320c2424c2a9842d12ea173e1b2835f174d080e350801b00aa1c2c10145b180da1a841d582f300420e9c35782590d9e02dc06881b28407006c02a86a104060fac29c421d84ce173a101cae3049a05f400d806100aa011c35080990dee1f34384871d0e92080c10e81bf1dfe2eb210ec2030439133612c8632843b1a8400d8055043a14e21cbc62f03d641d210ec40f08262eda101c01b00aa1a8429c8ae3049a01840be804701321bdc3e687090e3a1d2410e81bf0b62014437c87bd0e860aac00d80b5080a2ee41b18b9d03fa0854101863b170d080e05180b504ed06fe155824d02fa018426684c7072617cc1cb82030402184c00481b9037e06f435e812f058a2abc78a45b1843a187419e8ae3049a01840be804701321bdc3e687490e3a1c24155865d0cae17742d88ab19fda3f7a2d8c61d0cae0cf432e85dd055609340be80610d46133426383930be60e5c101899d0402184c00481bb037e06f42d8812f15620ffa10ec01b043a2ba45df901188262d12574c01b00aa1a84574906e843b404483c821c8f431e843e990718fc21b0a808c01b20f609648379011177d41be0288ae3049a01840be804701321be43de87430dee1f3438e86f50f961d54155801b00aa1a843519071214e2e8c2d583ad07220ed4837880d040214e410a80a30826023c57e507b803641e42658bbea0f32b8c126806102fa011c04c86f70f9a1c7437a87cb0eaa0aac00d907100aa1a845d18391040614e40dd841316d941c602a86a10a7240ae2028413178d2e8e350836320f21092571c01b17462b8a5b9c06d0d42102c1d582f300aa14d41d3838b024e1ac48018b7307de0d7c5bc8f311e3a10b4576816f1666054444f4ba38d4201543854ae3803601545858ae31fca3f72571cba304aa05f400d806100aa011c35080990df21ef43a18ae320b62ddc815904fa09e418e02a8fcea09f416c2028b7916a7188c8534ae3974609540be801b209e04a45a9801b15c6416602a86a11dfe2d8a571c0550d423bfc5714b5384aa05f41c7c21d00c20e3c5a48b5c95d302d429c438f808e026437c87bd0e86015435085b3214e14e4202907c825301ac03080470132006c02a86a304ae2bbc1078213042a06d40948fe5175a1bdc3e686d10dea1f2c3758061008e2d4457a8035071d04a6030804701321bdc3e686d10dea1f2c3758ae9006a07a45b28aeb05ce04a2574c6f70f9a1b4437a87cb0dd601840238b5315d20b9c0198129825201ca827c25500c205f402380990df21ef43a180550d422ddc5ad8fa520573bfc5ba4fa580aa1a842d990a716f23e6e20285389747006c5858b1796fe01ac81f8b169617104c5858b4584ce18ca585c41309962f24856498d90162eb45ba83ed1f062eba405c3f507de2ddc7c18bb88daf091c1288b5c8997104c830401b8036132c36b898d022a2e7c39fc73f16150456405806102fa0aac08a480b8176031c82c411597a2093c3508f41176a0ff4036804701321bd43e586eb022a2e2c31d8bc31e6210045b08afa822b1a847a08bd1176a0ff4127804701321be43de87430e2e045402886f70f9a1c7402a82590d9e2f0c40590af0b56077c0da86290405202e127800d0c42080a08acbd1049e2ed402a80470cba195c3518b6b0bba06ec2d981d310160a0414281151621263626586d716f601b47d846d78036132c5e88bbd0dae030c06280bb168a2e2c57d8fa7173e2bbc5bd85f30556413c0638bc317a22e8c311865d0cae1a8c4ce80590baa0ddc4c64ba396d62f4432e86570d462ed45c9c5dd170716cc4ce4aef84ae) (ReplayFast.packedGroup 6 0x6c03086a10d462f4455d8bc7162e036415581bb133604cc09a81fd13321afc7c380e501c6085416286070b5e3c540ab8fb715f9025600180951f9a1b6c851840317861b045e346db8cba195c19e85dd15ea05f4030804701321be43de8717016a02a400d86a10d461b6c2d9899905560b2c3608b7b1fa6074a36dc17d00c2011c04c86f70f9a1d2438e870900361a843518bd115762f1c58b8401214a0aac0dd8393133604cc09a81fd072a17c42fa86bf0a02039407183fe812b02d40be800300c20154023840d080e10445dc8bc316ce2ebc12880990df21ef43a190011fa22b9c58740038db602545af800300aa1a8429c801b00c2103c209840b172a1c045cb85b305ce429c58287418e8226263e68748812b025436dc3eb07de0fcc1f690611f01025600180550d42025429c41ad80d6095c05b412980da0e9a04ac17d0006006c0308047081e104c2058fcd01321bd437b87cb0f9a1d543a4809516c62d945b682e715d62e8a04ac6570826197420785dd081602bc0d6806102fa011c04c86f70f9a1c2400d80550d421a8c04a82ab026a266406d80dd0b660444589409580c205f402380990df21ef43a18b170b66429c04a400382520d040018b0316bd0d0635083f107da1b4a001c003025241847e690a315ea01840be804701321a847a086f70f9a1d24384817d0036018436d8989055604cc0a78afb00aa0d041a349898d423d0437b87cd0e92006c0308989162d1b6e37b87cd0e1205f400d806100aa002c09a813103d20aac0a78b170db60d0606a81aa800704a400d8061008e1a8405480b507d60d045cf8ab3172a05fc7a08411172e3f3438080990dea1bdc3e587cd0dd61c2438e8749160a000c005800d05da0bbc09a813105862cbc5b882ad0be607fc1cc86bb0c260ec478a4b2f8d462bbc1078af1042a0ed403b4b0596960e545b883b515de2bc2581c1e9169d2bee5a5906a93131b045de8b7b072a2bbc1da8afa868304a4023801b06820fac030817d1f9a0264851898915eb2dac3608b6c93131a847a086f70f9a1d244c48af50dee1f343a4870902fa0fac05180a9003601847c08b17072a0aac1d683af076a04cc5d58afd029e01040464af587d602a400d80610d823ec45de8b4b16f5262637b87cd0e1205f4051801b00c201540058135026207a4155814f162e06ac36dc4170d621a843568571165e06843108a98868305f41f580b501520184351840d08222eb45b1825101321bd437b87cb0f9a1bac384871d0e920d041ca800307262dd4577820f15ea085403b434184a2028c0548061075a0ebc1da8ba515ea2bbc0208b752122023a0d6c1e916a104a600d86a10cba195c19e812920c217740d68b5f082a1c020d6c12920c23f341b183ef003601840938055008e1a840be80990dee1be43e687bd0e121d0c0d6834101aa1b6c03683ab004200ac05b8257022240f236dc6f90f7a1d0c37b87cd0e920cf41f7801b00c21b6c85789891fda16cc1ca8aeb96960ed45ad8aef15d526261f7801b0db61bdc3e6874906c6018435086a317a22efc58b8475072a0aac5e583af17a626241be8baa8db70b9c36d4341808e0fbc1b1833d20c21be43de8743035a1bdc3e687490e1205f432b865d0bba1a841a3834100da0eac1708623215d0d0620b86ad0d6215c41f7833d003601841a090af1fda187c1cd4347882e1ab4358857100361a843518bd1168e2c5c2a190428683006c03086a100160b9c1a08131167a068454b41ad867a0d0c1a382e105ce0e3c7f68bbe82530cf400d86a10cba195c0948b9f16be05fc0d68ae98e021d1e2ee84158b66188454e41ad816a0fbc00d8061008e10345cb82e7035a400485341ad8e821d0c3e687bd0e921be41ca8099076a092c5788aef16e104a61f7833d082e0184023817d0e8e3f3420a8099035a2ba4057805502512ba6030817d008e026437b87cd0e1202a400d8127207a3ec423d8b02835b1be43de87430dee1f3438486f50f961d540be80a301520d8c1f7801b00c2015402386a106860d1c170800b075204d409883ad0556053c2128b170a7606842d981ad16611d1e0be80b5015e02a41f7806100aa011c351874715d20264126825116d62d6c23d8213160a00a40884ae5814606c23a3c40d02fa02d4054836307de018402386a316660264126825115ca2d6c1738aef041e0d0c57582150e8e0ed482490b69667011c37b86f90f9a1ef4384874300b20d0a574c40d016a0fbc37b86f90f9a1ef4384874300b240048574ae7815e04a6073811080b305f400d806100160b9c09a82ab15c9006e02a86a30036016409480c3018a031c5588fa315d12b8e80587008253006c3508055025214e2558c6a117363c7459b499d8c6609a459c4991824e1a8c0b98ff3166e262e14c82de8ddb034459a45cf8d423c747d38b9a871f1a84101c06d075508060f58b628253015405a86a300b2006c2078129213d04b60f58b668253015405a86a300b2006c202812905b62e6a094c0590036104c38081290406001c31d8b808253016400d840b040604a47d78b96825304b402c801b08261c04094824f014602d403086a30be60804311899c840316ac853874104ee1f3410a871d040104b600d840b016a016402a86a321660fac03080590036104c3808129049e011c09680990df21ef43a18b528407)) (q (ReplayFast.packedGroup 6 0x422c04c86f70f9a1c2438e80db0b9e0aac0abc1eb16bd036e03080470006422c04c86f70f9a1c240fa801b00aa1a84351905d100e04d406d80dd02222c2202cc00302ae016436b824516bd01660ab813300c2011c04c90ab1fe2098c81a805882af000c5c08b6f1fe2098c0ab41338006006c139905b0266001c2d883ff02fa18aa1ffc01b000609cc82d8133000e16c48438061008e026437b87cd0e121c741ff85cf055618ae31d87008b9f006c0308135001209bc0fe45b18d421a8c82e899917210ffe5b781558c762dfa099c273016a01543518413026616bc4c58fc2826709cc05a80550d463eec20680b5000601840238155081a09cc82d80b5000601840238b7116de091c0994273800609cc156863b1f5509ce001841304e605fc858427380aa02d435182db04e50ab65a68b5c84e7103405a80031672055e0018061008e1b5c0994155a11604ce0ab80988007006c02a86a10006014482d825902660fac0aa82ad0c6641dc1ff870107f209cc06c80b70c5621da1ffd077003601541a382ed9fca0e9a156c15507d6096419e83f507f609cc36790611fb909ce3508bc3177216c429a415587d61a841f783f307da0d047c08535043a16c45d641338006096402a82ad026605f44c88fa70b9e16ba099c00304b2015435182db02660ab4001825920b6014400d8055037e18cc176895104e60552176cb9b0e0203643678ab3016d09ce35086a307fd05560aa8b7e837f06fc0fd827305da1b041a342ed9736100c5ca427383f62f1c2018bb683f7101c2088bae8267000c12c801b00aa1a84351813305be0a040fd90611f6618b413985390e7d07ee099800300aa096435182df05320a047d382ad20b6006c030804703f63ecc31682730e7e10142058b791772093c176462d8266000c02a82590d460b7c14c82ad20b6006c0308047161e2c1c367824f161a0bb604c83b313121bda139c0610d42037423d8a830c5a3f120fdc0610d621a843568413080e0b642b88b79161e0bb406e847b150607ec7e24133855a000c12c905b0036018402a8047026618cc84380990dee1f343a48273132e000c12c82ad026618cc028801b00aa1a8435188b907ff0aac40486c1016e03645e34133855a000c82d8061008e04cc16c908701320ffc5cd8405173d0ffe37b87cd0e920ab416c800320b6006c030894f022a1014205902b07662ee216cc413080e2f0a099c2ad0006096482d801b00c2015402382d9210e026437b87cd0e9204cc139cb7117361c0436783b3172d04ce030804701321bdc3e687490e3a1c2405182ad00060964028801b0d421a8c45c82ab133609cc09a81330d821afc5d5800b001203940718abb178e3c6c0fe90a5058a181c2fa874707290b6603086a10d4610342038bb917362adc5bc82e7049a0aac04c899b0dee17c42fa86bf0f9a1c2438e8749026a0ffc09942ad8006096402a86a105b20ab40be89911f4e133629c85ae855b0ab47d78002855b0b640018055099a0ab45a28951173e3f945ca4ab38db62e5a4a8d05b0036015435086bb8a720d1e35086a3176a2dec5e88f41055642045de42ad80c2011c16c800304b2133458a80990dee1f343a4905b00361a8435186bb068e2acc5b88701172a3d041568b96899b0b64001905b0036018402a80470d422544266908701321bdc3e68749132e2dc43808b9f076614d42d88b96932f1bdc3e687490006416c02a86a1132714e408ac01b00c22f445bd811507662ef24a8c2d90006096482d80510036018402386a10d76421c04c86f70f9a1d241a38b710e020ecc5cb806d12a10d1e16c800304b2416c028801b024e015435086a3068e035405b88090d8241a21a3c5190d820d1a35dc2d9099b133400143b385ce2d2a177ca990a3e2a0a176c6a10d46265c28f8992855b17cc582899b07320bb417782ad054e1aec1d883b31e292666310899a929f416c5bd840b0df21ef43a1905b162e413c5bb48b98d822c5a1ffc3950a02002407280e307fe07f22d7c17d02fe2e7a16cc0a32082000a0abd00100b31be43de87430dee1f3438490a7215e01645cb40039572000a04ac66505b1000e00d86a1012a000c1f59061203e16bc4a74003800602545cd80550d42055c7cd8b9e82af000c04a8b9b01b22acc5af801b00c2015402386a10d4605fc0ab90611f9a1c0404c86f70f9a1c2438e87490b5e2e540298f41172e1b6c05b825716e206ec2f98b4b133607fc1cc800b05da0bbc15682a70d76184c09887478a023c5236dc6a100d6425443b45af8e022d7c350865d0cae0cf43a34157800602545cd8b5f00361a8432e86570806101c5748b94812b0154350809507d614e40ab43a78d420fac02a85350036049c3588fdd175e01b41d38f311e363c742a9842d02de2e948548bb106d622e20abc6a102ae41dc5e883fd07f24114851415787d6418204ac0950006418c00d86a10cba195c202840f082640ac0df874716cd025604a906115ea05f40308047000602548308fcd0132006c35086a302ae0cf47a085af0db60aac842899a8db7014c02a86c117862dec06c81ac8b5f05f4030804701321bdc3e687490e3a1c2400d86a10d462f1c58b8f8101b20aac0dd8393072a202409981fd075a01c40a7821501222bf20abcfcd0006006c350865d0cae177485184150dee1f3438e870902fa) (ReplayFast.packedGroup 6 0x102c0aa40978d4201b402a86a30532025c0018055008e1a8458e8aff1f7a2cb406283fd01321be43de874301c60e3c17082f316420d7c1a1847b0a722ca214cc0551f12038c1c7802b022107ee2068b44837f006c00386a100da015435181fd01b7053401580db0755038e20581be800f001c0fd801b01c607f20fdd05b01c607ea139cb8716de17cc5c842018992131478a400781c6001c5a2801b03fb000c57940078036015435086a30152025c0034115a11641fc5b740078006104c0068407022a10441f580b5163a2c945938b23048e001a00dc00300aa1a84351801b02662c7a00dc1e500aa1a8429c801b00aa3ed40df41fb80062ea20f2c0a3016a09ea0aac6c102a9036e35180a90d42036a0dfc003204d006e00d800302af038c58f413380d2025a00dc25d00b2045400d8632822b000c02a80c30176031c5a08af91f3e2c9a00dc00308260034208840d07d602a400d824d00b2097402a86a10d4604cc08a8097164d04ce00180550d421a8c04b8b22822b000c02a86a10d46001c04b8b248037016400d905b00062c6c071c6a10d4601a406dc055012f03a40a64059880e418200dd061012e097400180a9081a104c20880db00360164006825101c5025e05d80c7012d038e03283eb04ba000c02380990df21ef43a18007164e0b648008f891fa22c3a00dc00300aa1a843518b2300362dd206dc00300aa1a843518b1900362d6a02cc00300aa1a843518b2516ee006e7e4814c801b06040c28b111f122ca2003d001008e019437090a68007015c001800d003601647d98007022a07ac7fc4059803600341f5900a8037006c35086a301b6039400680e320ee0164350901f0e022e7c7a083fd074d038e00680e304ce3fea071c0e302ae036c00d86a10d460396155897c81c700341f58b4500062e0406d800d00aa04cc5c280e307ee0392099c00d00b2000c1fa83fb170e1af45c540db801a0164001805501b641dc08a813307fa0fe417681558d421b4a099cb7f00d640fc7cc41159f822e4206dc00d01b6045480183f716162dea08ac3fb10162dcc5bd40db87d62f22006c00301b6003408a800703c904b67a085dc822b0034134805900aa1a8c16f80db022a090c0aa9015050201845b38299168a2c3c0fd82d901ba05ec814411581b60164006901716f201ac81f812c801b036c02c80030036018402a80470d4204cc100905b20fe026437b87cd0e121c743a48273055a04540df8b9b0e022e547a08b970db617cc5a58399001600341d6813103fe053c10a821b15e2034c04841bf837e41fc09980610d421a8c155899b026a00240fe821b042e3fd45ac86c10be60d1c7f28bac822b0ab413980590266018402380db0006080482d907f01321bdc3e687490dea1f2c375801b0d4204545cd870107662e5c0368f3108022d845784115855a09cc02c813300c2011c06d80030402416c83f80990dee1f343a4871d0e12006c02a86a1055604d400481fd042e0cf408a8b590d82264a08ac405022a1b045ac433d8d461a844cd8621178d0ab613980590402416c00d80550d422dfc5b882ad037e0cf2156c2ad040209cc02a905b0d4214e484d42ad8402416c02c8b7916e209cc5bf813300c2011c06d800320fe026437b87cd0e921014360811484e701640998061008e036c001820120b641fc04c86f70f9a1c74384826704e60ab45cd84070c6e17045d042ad84ce016400d8061055604d400481fd042e40545aa427384ce416c5bc84070c6e17045be420181b62d240aac1eb01b504ce0be8173156216ba06dc00301b604cc06d82c900b2000c5c4861d080e2b8a06dc00301b601645c48273080a418a06dc003170205f402c8b891f06036c5b740598006015402c83eb07de0fb41a08aaf01c63f941f7820081c71a847dc40598006038c02c800702aa07960f58b6882ab000c07180590267001c15640e59fca2e2a02cc0e300b2006c02a86a101ca04cc0f2905b0c56055419ec6c10d75055607181e520b6421c030804701ca18ac0be80990dee1f3438e8709024e05520f2c0e502ae039402c81e50d8207ac82c8b6a83cb038c7cc80e482670394071833d20b6421c315817d00c2011c04c86f70f9a1c74384905b01c6016400d81270266103c0f2433d81ca055c02c80e30266103c0f58af483cb0d1c360815596fe41a42e741338c762eda072c00301c601645c08b851722039483181e481cb000c20781e481c7016402a86a301c609a416f828d000603940aa900a81cb2e14208900a81c70164001801b00c2011c35086a302660cf482d8b4520fe104c20684110b5e2ad45d68bb5172a2dd404c82ab0dee266c3e685f10bea1afc384871d0e920e4c09a83950012039407183b1213a07f219ec059026601543508155099a0164099815500060cf41cb8b5e867b018402380590266091c04c86f70f9a1c74384862d00b204cc0aa863304c642aa0aac411040104ce0018b85082208741cb8b5c80b3000c00d86a10cba195c19e80590266001c7d685dd0c7610545ae41338266015435084cd00b20ffc82d801b000616c4315805907fe416c8438061008e026437b87cd0e3a1c2400d80030b620554316c2ab0b9d0ffe001805902660154350853904e618ec7cc4273970207945c840598266402c0018133168a01640be899c80b3000c030804700b2)))) (q (q (q (ReplayFast.packedGroup 6 0x6e601c81b900e61bc40ff475185ee0bd4331474d8da61c242a347498d3a17b216fc43b05be10da0fdc16903f51c7e38f873905a1052602f81488e8f1464844474380be42da39fc0031e3d1cf61b68f3c8e771a8479945978cce165a097c061025d01de02f807680f7017c03d41ff80c607fa098c061026104d60308134868b01341a2407380be01ca1a1c04d06850d26026834883a7012c0e9410d809204321cac065072901d602f807480f3017c03c44618cd21182232c66908c9118e334846288bf19a422f439b80ca0e6a345c6650d151a3e332868e88bb19a422e45998cce16622c9c6670b25165633385948e6b1f143cd47338f8a1da2396c7c50e591c0e3e287028e531f143c746d18fa61b42392c7d30e4918b63de862c8e271ef4389471d8f96425a38bc73d0e651c3e39e87288e171cf438747058e7a1c12384c7870f091c1e3c387768e031e1c3b146fb8f0e1d4a37cc7b30f491bde3d9879c8deb1ecc3a846e18f661e4235dc7df0d751b7e3ef879e8db71f7c3cb46d78e761d62163c77b058d1b563d487788c571f3431546ab8fb61aaa369c7d90d551b463e886aa8d9f1f3c35546bf8fae1aaa35ec7d50d5519563dd86548d771ed432a42c78e6a0b1a007c6df001d18b636a800e8c571b4400745f580a240ea2f8c67f1edd173e0358f4e874701b41d1409380ce024a047c067011d077602881dc874b01b41d243a980da0ea20f0c05103c1077e02881de83c701440f1421380d6084a106c06b0419083e035820e841701ac105421180d60842272c6a109c9139e35084e689d31a8427444e38d42138a1a8c05306a1045e0278116811b019c046408b80ce022a048c067012104460278110857b1a8c15e42b98d460ae22d8c0691ded051e0348146828b01a40a2414b80d2052a275c6a109d50d4e029835286ab014c1aa40e580d603922d7c0031f19133617c8f34882b000c56d43ff80062b621fcc00315ad0ece0018ad28757000c56743a780062b1a1ccc00315890e5e0018ac28727000c55f435780062af21a3c00315590d0630a86b8867b06247e542ed81ce044e027811285c31b3435c42df87b615820fdc0cf035506fe30c8238836b18641ef41718ace1ae20abc05306ad053606b843681c7147c49940db8e761d3204cc00d0d46096c83982da80b31f2c383400d80062b340018ad500b2026482d800d00062b245658aad0d421abc351901901d22af411d8f7904362454486819311fe17c42fa80db15b502660fd805980b2014400680690d421a8c04c8187029a00a482a903a8133006c02c825900a200340018ad501c62b8404c815700d2064c0df40998006416c56485f307f209347c48abf00922b0c0bb8065012e026437b87cd0e3a413410a81ff03722b12071c17105b1016600680690d421a8c0718187029a00a402c80e58d46411a02cc00d01c63e2432b829b00062b340c38f9f024e40bc7c4908f00061ac43578ac715aa2afc5648285072217cc4ab8ae100b20f92071c01b001a3e2432b829b024e40bc7c4806900061a8c5638ad515862afc1288177050a038c57085f31592095c10980291ef2064c0ab40e380ca012c00186a304ba016456b809707da026437c87bd0e2e038c0e981b50376084c56440e384ba4002006c00d20b6039407182670c62170459542ab84b209da0b8c2590b8218c2072c003159a003482d86a301ca2ddc155898502e240443108bbe81cb03940064269813e028c29c40e5a0b60394808826885b3000c56f421d88220872156c06b1e250a66131863684e7103c2ee426980061a8c5708ac9040317cc1558984801b00340fdc15100063ff456341718d421a8c4be8bbd0a4225ea0a8c0031595045637d809881cb000c35086a315923c7c072400d82aa006c0018ad504023f3400686b10cae07ec14d8171031a0454577816f00c2000c3508ac7157e2b845618ac5157a012c14283f90072054405e88991fc60e4444b41158cae07ec14d81150403420c0064171801a02cc8308170822b000c08a8ac883fb000c57041fb801a02cc830819702e10036006815580062b02006c00d0037000c566400d80c20034351801b00d6095c109801f041e0854577817d03f607f4001815515a907f606c8403016d05560018ae107f22b1c025815483f71a8c00d806b04ae084c00f8aef041e0854006806102fa3f747ea800315aa05540b881bf81b2101405b417180062b840abc6c115b500360018ac10036055c2088003001a2b320abc2570c650036030800d00b2006c03582570d46083c10a8aef03ea3f544c6800315aa05560018ac715ae2b1455e825100720ed406081499fc201da006c149163e132c0064149899616ba08ac2ab00061a8c5638abf12a62b8206dc6bf054a0aa4100401b80aa006c06d80e3971a409206dc0030d42197432b86a3158e2b3456a8ae1055617cc4cd8f1f1fca17745c18ad28037006c830409780062b0c0658ad680ab000c564401b8146001e12e827a8007001c00180551f7d000e001806d00aa1a8435180db012d000e00380550d4640b400181490036001c071826104d209cc7d990ad0be605c2071c6a300aa0b6c003409783fa006e55c80078006055c00d800300aa1a8400381bf00a2416c08a81fb012e1c2c00640978d423d04036838b0006015435180971f022c8c0a6802b0756) (ReplayFast.packedGroup 6 0x79c0f48c6690f73f0c43d4fd39a7e30d408c8da89fa3352408c8db090f73bb443d8edd103e3f240288e49015a07ac6a5c7bd1d0521ee776881f009e3f446c08fc9009e01446a580ad03d61ef46ad48019002074443d4fd180a6207c23c8ecb1dda3f2402880531c8202b40f58fcd8f7a39e27e4c053009e328c6028479191d211e0278053015e027421d8edd1b023b2c1b28479108d3f0e05780ab0a6d3bb605580af0a6e1a740278d8b015602bc29b869d195202ac04e81190362378a76ace4f1daa16cc7764fc196261df27dfc6330bb53eae7d58f529f7b0f4c35c4fbb815a027413d4fb983da309a7d9cc9f1c8e07a470a4fb183d2327a7d6c5830bb13eae3b3877c9f4f02bc04e843a9f4b19840e34fa3831e04427cfc51308e53e666dc81eb1b652b960598ae48c6f028c05086369f1f13747bb4f8d9ee207727c3c17b01ba04327c1c3010cc53e060218335067211bc1c34f6f82ca2bf27b2c9931ded3d3e35f86f90bed3d1e23783e89e7b1be43ba4f3582220a6a799c05103be009405b4f1f8f821e342c947b989ea09fc09587b89e3b1a8c35c4df78c1e37da3acc3850eb20e2278ac4b51ee93c4e1868eff8af6164a77bc50f0ae137de18585929b3f062c5994d298c021474694864f0c961e863d085f69a5314743008b1d1a512c0e27b8b02996f1adc0b7803f011d1bd62c18cb6878b1afc37a83c495cf1824310857b15ce17da694c4ef0a3a133a693c61f0b0217da11dc619011208ea18bc317065200ba020c041012533d639487ae99b713fc5c64cb78bc216822ccc1c90b312f4e20e863c97a301b4034850909cd2b361828acc979702a404d843a978f00940ee474d883e1d325e1cb370a912efe2168574977b3bec36246558caa2ee6380845c976f14541f24bb58cda2e825d8c06700d62ebe30b823c975b12c42394bab8f821a2a5d4c48b13212e9e110821719e92e9605480a500da01a429b84e69747336c10d8df69743199481c4b9f8d7a2e763e1868e97370e442674b97893e2e56221845e9727124c28d8d84970f01b40348505170d0a2e33e828a971b1104246845e971713fc33e8109091a11fc7ab845e97130e442fe4b87889613a25c2c6b702dd2e0e2bd859497031afc372863c8e631be43984b7f8d7e1b842c94b7d814e026c13d4b79933617e25bac7dd0d892dce300860d0ff11b8e37187e296e310ec1f24b6f8a3a13425b6c6e708bd2dae37286be96d32ac435e4ad995b211725b3c66513212d9612f81c103bd2d8e020808e96c31ab45afc1c50cc52d7633181c5057d2d6e03182430df92d6629b809f08710e6e3a0839a96af036421c4b5583220adc0a24b538ce61b125a8c50d079a1ae25a7c18d016d2d360158b2f1de60402587c609161d2d2e786868a8b2f15ec2cb4b49966602dc03482be968f18fc5a2c6e50f8d2d063af87a2967b40c4268400f81b6003a59dc5b3196d2ce612d82dc966f1c243694b3380d6098405b4b3184ca0772597c58916571a0c3314b298b4e185430b8092964f063c076811695d310245744b218bf22c7e16481f505712c7638387e70eea1be431085f7162f1924361427d846a0344047427584fa028413a4b158c4618fa589cefb0d852c4635484871ec92c3e2bc8594961b1104243845e961716dc36d878a960711045814b098a922c1638487e69607121c810845f0ebe1f8a57fc50b08e52bf6074814495f718843624af98592408257ac6570d712bce23986610b412bc62258f7495df098416e4aeb889611ca574c2f906a12b9e2c9833b8e521e8a198c33100320cea571c6bf0dca190a570c0d3011d2b7e02083cf05e60cca56dc69f0cb2168a56cc7010da52b5e36586b895ab1f048194ad3827e0afa567c75d0f1a164c327845c89af148426b4ac38c022b0a2fdc6070d9e1b7c2fd4acd8ebe1172565c7c10d1d2b2628c8f68958f0cac2d34ac58f8640ca561c6210bf52b0616482ba957f142455b4abd8dbe1d3a55dc75d0a3e2ae63bf8546956f04fc2724ab5864a3d1a559c587005d2ac63af845e955f098416d4aad883e0f0630583c0933b161c2c2802e93371b7c36749998896138a4cbc06500c618042fd44d589e213524c9c1a9034e02da4c8d0370d11262e032805f131526363e187a29317107c1e049538f861a224a8c57b0bf90ad613f82cb0569135622184d4929f141c27448b985e20dc41a74899808202320c0c12904060bcc0d9417d82fa05ec44c417d82fa349c0c18d9e82fb06040be81851a5122660bf817d1acd225e43b8e7706d639b243bc35f06ca39c2405c18f01da0512404c61907cd201e26e85b08ae7028c05086328adb15cc35a856c8fbf03a40c3815f02891f6e0a28f9d01e2138a3ecc18b036117361bf87488b8f00ac07581570b8e173433147d781ce04423eac4c30a711f4e28986b88fa3096c13c47cf85fa0bec33147cd8ac206ba3e5c25b0f791f163a883328f7b036413d47bb881e055a3dac25b20c91ece2ad81b08f53065c08b47a5816206aa3cfc0d5086d1e7606a81ab0f3702c479347978a221ae23c8c25b04f51e3e3a883368f0f13f43554785881e0d523bdc40f069d06e611081b880eb0efc03a477988060d3a16fc0cf05bd1dde17883328ed300b419a476385e2055a3acc40302ad1d4e0c581aa8de3182436841ff8eaa10920cac1951f95)) (q (ReplayFast.packedGroup 6 0x3f32423c0531f7639d41b68e768fef02b41b183650fee15647dd8e7c8fef352c76e455780a2155c1b1836503d639242ac8e448aaf014c02881eb1c821564175403d8012014c01e855705d630bc7dd85ac8acf08943fb81488aaf155c2b38c348fef041c3fb456780a2311c7dd81e718cd155e0288361188a30cc7dd854f83ce319223ec6e920650fbe010801108e21434199403d86b202bc04e803d086d0f4e648835d190d00f6141800907a60fbc1d6855b0ab215442ab8359015a0274029804f008a007c2b38c8d1806308c61a8c8302ea00f435c8d770c320f6c64b8277041a2f9c1fa8c670a9e02f423e81488acf15642a885570ace3c8c0298c2f00a23104056809d0c3209dc2d6c1e718c1159e056809d00a20d7461f8c2d0d72186413b81e718bd155e05780ab1f9d153e0288245048630f21f7c3d5078e0a0c00483d307de3c8a23ec21b044a30a21f7c0ad01561a8c16d800c87a73f2440f41b7804200441e984710665041635c80df87aa10da004c28306b2159c00485530aca157c2b18c251952105434e80df18d238e435c40df809e30140ba80c9015e027421b8415001e321435c83ad00a231241228053191e02b4022801f1aee18641ed8c99041a2fa41fa8c570076032e10d8148801f11bc06f40098ace00247dd8c3680130a0c2b3800906b2155c2a78555001e0d6c0658051004200441d3887f187d037e1288fee819702bc0108011019606dc1f7846f06663fbc1c78105001a3ea406f43ef87561ae20dbc09d00220944643869d0bde185430b808f185a00e45ef40cb809e06dc1288c8717f6306c0ba80cb0d3a01de1f7804508fa3144031824b0e3a1bac2f780af013a008400886150c2e023c1d28c2d17be31fc11083b500ed11f6056801f041a185c2f7425188de2c4a0dbc1b701be041435c41b79ffa1ae2082c0af00420e3c04c40df82a21ae2007c2830aaa153c1fc86b90ace327c34e8359108e00242b38c9f04a211bc640804f1802014462280af013a008400880df098603f40468c3317ca00f40db800f074a3252007c05f05c601141fa83b9109e0e54082800e889304fc15d42518d3a0d6425e40098ace014c64580090ace014c06f8c8e81c313c45ca40df815e02ac29c40098ace014c648869d0506323c2ab8c1d0196013c5fe817500a231045688045181e1124437866d20661f043df8efb0d8e1b0c128828507e63f147ed800901be03847ff87b70b5a074a224c56700a6324434e883b0ace014c2428283191e155c60e8c910d3a0d6425e846f18fa19c434487bf1df61d9c23e844900a601446208d6d04a61b0a6b6c053009e2ff40828053191e303c06586c307e635b2607c05300ca018464484df181d35b6029804f17fa05d40288c41008a3f6c617803d036e18b22b3c2831ada159a6bbc0af013a0f2421b4d6d86be0da4029804f1ada154c2b28d77023237426b6c05300a238f46b5c1e91c1d159e2b382829627008400883370c2a0cca43fc46f066e0ccc30a8fee90bf10dc423c6150bdd159e001835900a6013c010801d0022211c23783370666040430a8f190ace158c2aa885f023235dc1b18d8090bf376c1b18dd0908f014c027884706c63ac46b585571b89211e4238ebb1ada155c08c8dc6908f154c2b28d710232372a141cfc305050ba61ac84be85070ba41ac80af01560a0c1b18537108d0a0e05780ab0506215629b8ca28bb71a2458987be85d3016c17485db100221540298c9106b217ba42ac05306b23244057809d0876322c20e88550c2a3fb2174c5db00a60ba420b885f08de0bac1418fa690bf105c400887f00a6217c2508e0b1f4e0baa705c35921190ba64008e0b05d10a0e2ed880105050ba61ac805300a238f4645908d05d13e9e64682e983d20ba2175c05300a238fc7ee8e3c85d338441b68e0e850f3b341b68ed0850712b443f400b8b66094c7ed8fd70692002c17582e91f8a0a1c14186890d761efa705c3591f4d176e29d84230bb6382c1ac80af013a10ec6194ff98af6180c2ca4e0b8bb60d64057809d0876382a7fac5830b453fbe00e80111e320402705c4231c1612a464e4ca18b6618d46504e0b88460d64400908d193e382c6328e391fdb17bc2f68fe78b06169a71cc0ad013a17bc30b82769c1701440f38c448bb7108c1ac85db1c163f9c1af8801211a02bc04e8051087607a471c4fe7815e02740298051087607a471e4e0b86b2108c705835f015e0274029843b1c1d382e2ed83591002423421180af013a10ec7054fe58af2164a2edc5db06ca108c1ac80af013a014421d8fe39c8a07a470945db8952108c1ac80af013a014c21d8ec88baf176c32c85d68c9b194c326847c9b8b04646e24fe18cda1b0a7e1c3591f853f7e30c808907d13f0e40084be9ddb0b9c1ca4c3780a2312461b81e718d1200677688008b3318442cc4e258c2e1ae2400cfc3015602740d88e251002013c6c281191bbd38964008fc3194521ee220845c9003389440081eb023e0474055809d036202b4027827b1a5d2006712887b082e02ac04e8053009e0a740d88fdf17fa2fc41b08545102220042f183869fbf02ac04e81b11c4a02b408d8c1303ce09ec60b4e2581560274028804f036238945fa811b18293896028804f023a047c6964d3788f234da6f4cde903da38927eec05300a20d841b68c409fab) (ReplayFast.packedGroup 6 0x18846944b1d8c063c4a58dc601163901d60608074963311045c544d7888e135a4c5c60b13152c4e2858bac94eb142453a484b8a0a212a172c3ed05c92c3628a8fde8313062408845978c06165a585c0ed1f452b763008d2695a313dc586474381761d0a39dc0030e7521fe03086a100ca2c947a08b2300c62c6c82d8b191fe22cb432e865710fd0fbe35086a3029600ac7ce80b30406064400643b38156014c1d986a1015e0fbc29c841481e3064c07848078326201a105c25f0415023e5128ad1011d2ade09483a5005a0bfc55b821095a3005c00c820d016a0e9253ac13f09cd289605080a3041a00b41d248b9917230c40f58dfa9173079c0f48c6290ff16cc2ee883290ef103c45c4875883e151a437c06510da3bc443a4869896215aa425c13f0c61211625b84b310960c3c42248638e4e08aa42fc4b110bd217642e8d2690bf112c57f485d9f261eb431f484f84b2078a423c98d0d11204e3218b450d1d024606980908fef0b0c452472189e21c8239fc6010c161824529473d8c1a24c2390c4ff09fa2312373c68306a5003e1b1800e850f188c3108a24807b00f464f873d194900f601e828681e303c47c7463188961392317c0c107e605222edc58b005d173e33685da8acf0bc43bc42e585ca0ebc1ca45598382173a2abc0f109c23dda005cde903d6002a260c6b31e4e09d412b823c821f03b408743fb8c5e02d431843498c461b143f1872d0e6a0a2432885b6868315e4587862316150bae2468493093229d2174c60f0b2509de33785791e3e1a2a03bc0770d1d092e278844308b901de3e084f1088601da122c6090c7905e66258c6b03ce30e20b8cb370a990416829872116b5037e0f48dae80ef1d7422e404588aa198a00ec6151e3100462b1855f0d71003e75983691d99002e0f48df880130d64057809d001210ec007805b0016002417481048017014c6488c8706b6327a004c05b001e041400480ad0156014c0278045003e1304005801118fa30745fe85650306322c0fd83f117c200ec06083bf1e4e31841228149042a086c1068c52802300441ac80ab009e0fbc00e8bfb1836060c23d856502e232040fd8341190e2f7c0608077007230b200ec01d0aca309c34e856307de00441ac86b90a320baa00ec2e306b60fec05780ad015601142ab8c21030611ec0fd8be51e4e319400e9067069216ac650401d80be091405f86fe8017130402d800f020a00241ac80530022002c648805318fa037c5f0803b017a0ecc0bc819d0a32092c2b1801c8497014c5f08c7d0ae2322c35983bf07d2204a06fc69d00a60ecc0ce851901be15c43598fec81bf158c2ac86b8803b1ae405780ad013a014c022801f086e0eb430c83c9041a322462983f70496052410d827718c1002e1ac805b0022002406f8519033a1acc2b8855902f2013c00e8c0717d602f40054559815e02741ed8436803b041400e84b3001214640ce801101be0d64175401d820a016c0048359009e007423d84bd0d3a301a00ec359020a003c02d83410979004600e80110a16143c08040df80120fbc082800f00b61ae42b180df0aaf013c5fd835b18010fbe28c80af0156013c010801d0d420e4c1c78f7908f61cfc43142eb8d661adc17585708017017c082800f00b6002423d834107f613042428359008a2b7464382d907de0d6c64f85630d7217fc437800b0aa31a3c5a2863c86830074008869d0d9612cc64382d910ba040418683090a1e21a41a0884e8983016c007810506b2014c0288c41187e0d6c6228c4b0abe158c34e8051074e0bac35c43ef803a004423681010a1e1302175c0af013a217a174c69d05d109462c185a0801f04141ac80210022003c2378332801f04141ac8021002211bc1288337001e168c34e84bc801f11bc32e800e8507094c0a4400f801e1a6c25e41b78dce1a3a082cfbb0012013c08281b706ca0a0c17581eb1ab10bae00480df036d0a0e028804f01be35220dbc00900a6014402782831c7e06dc6a242839f760414029804f050607ac6aa428380123eec0298283036e39da141c1eb020b0024029804f020a323406f8c02820b0024029804f020a2ff40dbc477103d041623a881e81bf11ec40f40cb9d660dac76840c586be0d94760403d86ca0d8c76f400986b202b41418009007a155c082836306be0d9406580c501be3c9c2ba40df86b20d8c1af83650196155c00180af015a02743fb843681970fbc75f85511d71031601e8105050600242ab81b706ca0d7c0018359015e02b404e8051009e011400f86b901be3afc6b78e3b10ee156c6bb80c5048a372421b8eb502ea0eb430c83db07ea083468580cb1cb906de1b2836300a239140f58e7c820b0a0c004803d0aae014c08282eb036e0db46b541b785d6014c143800306b202b40278045004200446ba8ec906d2031c75783ef0aea384401a86b90b3e3c9c19a8e77075a2d4430c83dd048a3b1468883ed0acd041e0838148820b00f40048053020a014471f81e91c21037e057809d01bd041601e836b0506002408285510aae000c1ac80af015a02740298437036e156444b87f79e5209da2acc05300a207ac71b40cb8066032a0dbc09d06b202bc21b8283001200f408285510aae0f5400186b8820b155c0018359015e02740298ecf06d60db47588ecb036e04122abc0ad00a6155c3fb88470ab2))) (q (q (ReplayFast.packedGroup 6 0x40027a2c51d1ec539fe4d283ad083610d413a890d04de39fa55dc49b15763d127b1c3090836126c7b1824a9aef147c62b49f98c4235dc4fc50cd883e1902853d0a7206e005c01683330b49432e18b85a0804342ac28a861500423a742d050c9851a0ae2863caef013e062c65b4aef857e2bbc15d43298652169284fc681206e00b484f4e81886a09d44968a2d140e09bc20e8e80a18b09bc4874b218f5a1eac7c98efb0d861b243248b20a0b71eb43d58f931df62b0c58f905aa18741a465b90c1814614da85fc6210cee1b0a838c6d120e1401620583a49ed70afc15d826120092d168398b451ed542f62c185a4a17707d415f4ba98ce22ea2859c3b50c813f5e7eb90b2a173110c78350b78c4218f2802d005041a42d600b802d066542ce85984f909de28aa859ca2d09e62992858d0a70b4542be2c18b2aa0f741ec3028607123d2dbe2218b6e924342bc3028607124142be527861312853a762c385851d391cf6300873ca15b19dc36250ab8a2a185400c8085065a37a2854c26f20e90d2633b8348836f06dc23050a78b0e40da852c4f709e2276a81cc28d2071428e205853696e3019c036809b01522dc226ac4f109a934a6694909aa1433b7c6f085431dcd427e0148455210d426e84d8e9c813b01a4012903680430274057802108760f7a6c0d0570a36360284ec5810c3e17e2618c4ef0a8e30c4269509b815a08327c8c2571f21425e30a8661158d42562498936857b01a403582bc9d3b00bc09d90368a8b12642568a128a7f14fc74e85451b8114fe2a0853f1b79424e6df8e9b0a863a82848c587038d423e0d8816ea11b0e444834de99bd20f9a3a6c4f90e99422e17983a4a11318847f050878d46161c331508587222c8a492c601124942062c0862916422d4a83fc6010c1a24f282cc60120b141f683e86050c0e249a83ec94b0c2629627e7c64b059217e478281f51f9d41ee49e8613148d41e628f89cea0ef10fc2395075968e40ca839c6230c7941be2ec85d520d710441a7506983320aea833c6151929418e30a8fdea0c3147c24885cea0bb2c6c2674e0b888e382a79ac68105720aec2ac813702763cd282dc6210bee192436250598c1a252a82ac4f709de29aa827c51f1ed9413627d84f9119541263b987331ea5411e17983a8924b182c3068924a08b1ccc3b949478c1a18244a35043807e022a820c4fb09de23aa57ccefb15f1372e28e8dcaa07f059415e503d8d06162c331503b8a42147454648f5a0762a6c27a88f4a07713bc27d88eca073156415c502d8cc2196c8165037857e0aec130820ca06b13bc27c89b4a05f229c27788a8a05b07642ee502b8a422a1a19ac043066923c627c88f0973f19945cf5029840e08f2813c2d30571409681288cd09f223d2812c50109f6294280fd01f136e1404454501f89f213ec4504ac19ed2049c5604a6994d213cc51850178c52349c7cacf9516a5403e35186810cc540167f7820ca007111c494500185ba0ae27a4cf490d1d2d2e3018b4b1dfd2ee630886d08f273bfc5dc87929ff7143c0a382be9fe3110c2208a84948713c427e8a429fdf161c2d34ad98c1e0c3c56c4fdf8d463c62567c30f159d3f760e48f0e9faf13c427e84f714813f3e09382bc9f9b07d44a847018e021e4a7e4c51f0d853f1627e86be931b26342fb4fc38db61efa7d3c5790cde3c3a612c5810c523092559c5a90b460cb45594ad98cd22b62423c84712a13e8e13182b89f3b2c7c3624f8f82121d9438281209f070e947adc2ff1f053d3e35f86f91a4d248e301892294a7294c308860f1249294e4a3861314a5248e303860512453c8e21f845e9e3f10342ee4f1391b2140451a4ef1936214044514ecf8c0a180c52a4ecb81a60232762c2e91e1a1a3a380c70108c93afe229814309c93aee20083a49d6b1a8c5974eb185f210241d24e5d8af6180c2cacf370b2939162bd86031e9d390628883c7080211cc226844b040538f6200843a9c7319fc2ee4e378146080a707c0f5005d382e29084ce9bf72c142a34de9840610041f44ddb834222aa6e8c0b305b92a2e2908a8a9b97147c53f48118f461ca477f4009801220426e3cfed0b51264633889909b8b095c1094daf805200ac10980b50405342e05880b31a1536063b88ab89aef108c31e4d6d885e02da010c0211ad9254630189509aeb1b7c3d54d6d815e080a6b5c30104052eae2c0866f0f6e2eaa6a5c7010f25351620682631a1534a60e285a29a17084c0168202994319bc4238adc9933315c562cac50fc5325619086f4991f188c77e40ed831e03b40a34c8981ae10ea5a0cb4108bd3216182846298ff177c2c18c5084a3177c1284c699f26318e3d6863c98af19cc31186c298a72c3c31f81e70b6d314633f85d29893188c4f94c3f8c4629ea61ec51d0a3e296a61bcf2d0cc5135622184d51eb61172544c521151130c63b7877c985b02c40d8443d887a1a3a374c6e90d11309619f85b4983b18842e74c0f8bba17542f1834e980b10b425b856a97d30c842d34be58c423bf25f0c32307d12f7e37c87e50d892eb619685a6974f188c5a94ad58da22b525d1c33b0b292e5e24d849d144d2e2e12b827a96b7070412f821296b319cc0e88348966f1824554499189222642596cba71745171e2028b58819710442e3400f882e003a062c0c501952c962788b969647) (ReplayFast.packedGroup 6 0x275c32584188b2f273c4f086750833188436141f787ba067c0d189d7053a0f744ad90bf0fc21dc45b780fd1549068e33a844720ae1dcc38387330fce408436182c90c423cd47a98964833f0f7441189cf13c2209433a84930af6188436187e10fce1e347c98709190a17dc2a48547043e07dc0cf81a30832165c82f898905c9038e28e80e287bb147483c41c5838a145415d82c9206e00b43518021192a19fc3408aef0166062c07e815702de1a4c34a86970d720f6c1ee8381007a282264aca0b01fa2a7a0e2c021192a145415d9037057e07146b6900f15de062c0b7802d16ba19fc0598157059207d46c0866b0d46145434986950d720f6c1ee8381007a26b43108bdf97be32126c0cd6d0d2e2d726b6ca0b206e00b401480fd08a932162bd85f89417282c5124b5d8d462d7481b4a0b827e321415d82c9057e1564228844b0cc2196c6b68509004212e414e8aef07a2027c059906903163f7c21d834f09ce1a642ec838b007a282c504ca0916062852505cc951416127c8504a0b941a405c5054d6d8eb228926a5c509027e2afc27490692145289609f82bf144a41a414e8aee992b180c4a34759853a3254284813f057640dc15f8aef005a156413081c5016641a40c586330d261a6c34c84e702de303c1e78758992b142435183d10d71321609f894f157e0e74834853687a3142409f82bb15de41a40c584e707a205ba3c4c7050f1130c60848d5c954b2a944e14b958b0219ec30f8b7183a216da298c40b0a612d162068f5b04052ae62138d6c956300b422a4a5388c6352c77f44d587220c3c12584d50ec2049c37c8fcd057d248e4918a52954b25644e0844715492a7e3519037057e00a454f4aa58a36412482b4aa38f9e055a54fc02d08aa2d7a502c30f0f252506254849314090086010813f1282418c81b801f15621a643664a7b894612345094941804203f409f82bf0a121a8c4a086cd0d72289483490c3145b43040d84a258a12139c55b808f144a02cc8474943883e26f24a0c2bb057e098414e8b7105ba179404f818b196e42c2490cb0313b119062788443190a169a2a8cfab0a8d126e06b81b100ef02cc21c402180ee18540108c950642154424d864112862a8c3068a2c8c8303f431086010c8242a449646418c2a14548548941094a32845a2862987163dea03bc5511242126c03b8a99157624e203bc55101fa126c33680770d1a29ca03bc0770aa3154430a8021192a126c07e86290c8224f454e907f145b188c85446418a3a254c53d86230956173a314c615192a18a483f8641157624aa320d07f093a1a3c31087c10f8e1efc7c986e51df6420474e893a8c53185419085150a3a254c39e862116422c8c1c583df082e18f22a8c49b01fa15444928629127a19045234629924a254c49886411465154607e849b124a18a43108551125619045154551893a42a448f841f0aa118a6314849a8c8312ac6c046298a3a12ac60e449b893627a424d80210c520c8430a8c951ed62aac4a58aa10a3a416413786230f62315a314c49b0c522a8428e80fd14fa296482a841f093e30c455c462993c2008407e8b951395126e24d89db0936008432083210c2a32547b5893f0c522a7a320c49b0c82107c4da4641921a188483d826f0c8241e4590449b8042126c5168615192a3f5c4a28aa50c53181c314826f13ff18fc3d689ff0f553f5e30a83211ed528b624d8077924203f47eb892d145a0e4403b4fd7936e110c07e8fd70722417429089d08937008424d832120c618543668f6b8bca16a224dc49b16460e444df449b804203f45ca849a9ec7102c0944b95893e179428e84ef18621dfc2a4819d1ec6049c5b787730ebe2e527b1d0b1213e32dc04f8aee9d3b09bc31f4e818a3e2a1273fc4010251360620f8d2984de204a5cbc62120e92aee31090a880ef1884137905b0c7d008601080770d9a418a558c61501f2027474e85a292a7147427b866d093a254c3b987e315822dba20dc38b060a0f7a03bc0fd0836271420d89db083600844d389b7061227ac2508076883703f420d89c31396126e59183911361106e07e8fd70042106c4f08b970a3a30c43e0868f144e3d8c52c441b81fa3f5c0108ab1134a26d424d830908362aec542868f0f821d742324ab181fa3f5c010851d1562126c7b18c310f821a3c4df4c3188861d7422f4ab1a10a267a4ffcf9313f33bec8404021804227e434c906293f300842ef83fb01fa27e44ff8a730c423a024ffc9f913b627e44db89f901fa2dc40938d8093f303f44ff89c3124a272c28e8621164242144fc49ff81fa00842ef8fd716e2049c4ff89b501fa00842ef8fd716e2049c4ff89a50612106c55d89ce93ff110c4ff849b16de2ac43b949ff93fe2dba5b8c2bb1ed60a7486349ff924a1dd438386f90fce26b4840908513fd00866188515215618545b880210636185469482b9057e064409d8ab3053a007c8004c31986239fc4db509b8a423d163b784d09cff03f461889b1186226d461880fd133e14bc25c849b0a3a3b9a618c0fd075a429c0938c31138a276c6c0c9a70612128c26a839113d130c61d680fd214e049c7eb8e7f1e8a426c20d84a9186236041c88a60986312a461e8c30a13742145064f4581fa0eb47eb90a7024e39fc7a289ad08860eb47eb90b90ee61d7c24f845ea0030274017909b015a)) (q (ReplayFast.packedGroup 6 0x17f23abc0a1013e0b72399c2f106a5193626a8c85071607d481f83e089ab15ec2fb401f81fa007a263ce4b1d0a07ac65243eb8a420faa20cc4f109fa291a03cc6830ba9007e0fb8079003e106426384f113c2188477e868f05921f0458482b8898f131c4f0868f08862b0429089d6898f2484486866d0886251a262c4430882273a20cc9cb0af61064263892b183a188434784c51319131e3368a0a8833248448443eb888e3d4200fc079003e0fac4a1884709fa26f21f5c9431395007e09f82bb057e0984343801e87a30c3c5d141c58f1a318a03cc079124607144e683d113c626fc26a89f687a327dc09f82bf07a22bbc4e682bf03ea0aec164829116ba10fc310841917be13f433a8a3e87a3008428780b30a5a2adc53a41c58042143c351861b15ad01e603c81c484f304dc834421f9e8a1b3a10cc6750ed61b0a0e2c9f7129627340e289e309e2188410c86751ad9086610c8936838b04fc15d82bf04c2007e00f82d5053d027633a867712e501e604e81f70f2613c44e580210a1e1a8c56b83d10af613c4333862100f2087c31e81c5173a24a433a85210d861f843f1878d0f6e1ccc77f835b0c9907160e289c0843f188459084c520b5071631086750a421b0c59087e1038a18fc7c9821e80f3188427889a10d960eb4287853b029e12dc2168c05177e09e40c685390816104c1f58ed91dc2131c0668da1084a05843ab8d2104de3fac03c47938042143c3518ad707a207dc4f080210a1e1a8c56b83d1138600843c98621134a0c3458e82430f1607d477d82b905921b1433a89ce8f271884365850f180a2efc0c68539081e104c20583eb085a12dc1ac83ad0a7609e476c8ee11da603341738425072a26243ab42798d96143c25b8c05177e06340d48539016a104c13c8e868ee719fc64a43d1827e0f4415d82d305aa007a04ec09d0f2600844e5891b0cd619fc3408773088626b4512830d024e117415d875b059231245de491b9396130c54f81271236289622189ad061a11743ad909b13ad246e010829d0ee51e4e0fb879301391dce22184c30d96143c2168c05177e14640c68aef0a72049c0b0840b09a20f8456687728f271e4c335867f0c4235b44858abb13a91e4e52f84431b02130c0108a9f024e04dc3c98621167a086448d47938d96143c2168c05177e14e40b0840b144a1e4a6c0c30d0f25325636584b70f91297e64a866b0cfe18846b689291576297a6b6c521167a1b0c09387e116120afa64ac4c3153e049c3108b3d043224a259ec6750a42111c59e86c2977f1b2c25b8bbe813b325479a82d305aa007c04e4c958042143c3518ad707a202764f089211219007e04e8021027e40dc03f801f016e0e742958a7497470c345014b9d8886400a5c1c443088e298a55dc61f04312a1e2188429016d1f7624c8a868dc33cf478340218dc200843ee419f8c0e2aea010c0fd0dc200840cf8b4189ee271a0cfc0210dc2067c5a089c712a627725a0c19f0dc200844e98491108e271a4c8c6651321176e2c485da838b180c0e2492da07a00ba370c0fd0dc227a40cf866d0dc22d0457c84a512592d060cf86e1168219b434487c10eba282c070892c9683067c4a1866d0dc22d025b7c52112692db62908ac09683282c49c49438cda04fc28482bb057e0b240fa894296470c1483b419f81fa067a3b5c76b08fd2c5e562908895831f043df87711df62b042684b0983ea3e4c6424a0b8c0607245054af98af6180c7ee46e98cda1ba24a8d021173a1f8a4a1c6890f821efc7c98efb12a23da41c5851909cd1b8607e819f0dc213dc24e88470cda250a423c66d027e0aec16486890f821efc3ae8efb08be2be47b446e193961b840cf84ab1386147460e46e1833e272c09f82bf03ea0aec164866d0dc2146423e46e18a1204fc27384ab0716211a0cfc021033e27c40cf86e113d5248631082188dc32c240cf8917033e24844fb819f13c6067c4a58b250ec21b840e48b829243067c09f82bb059224824a5c6110c06252a584c19f13992be628c843f157d2a968258424944b0c141f04419857e07d420c481196da1a3a10cc6110cce086436886cf1cba1eb436f863f043f085c642421984321eb43c68f931706087c642424390223212082c2430209282e3448f0d1705251e5b68688928713dc24e86890f821d74568845f0886273a3eec02113c91b565de87aa8b2f0b243ee419f833e165c4f44529822a1b5429447dd8cea111c2908b3d0d8d1df62908a388b2f03f42cb819f13b627444e284f10cea148431086c30eb31f843ae8b8c8b2f03f409f82bf144a067c3ac84b9053a2bbc4e283d1016629ec7ef8bc90d321884775422396121b1a0e2cfe91705068e58b85f8833f067c0e28a0b004227bc4dc908513b9067e01081c5141640d449183dd033e068c1118b230b2e42320d1c9d71286068c2498547024e1df457c82ba8b2f248c3108b210431067e1ee8667121a165c0cf87dc838b00840fb81c4844713bc33386d10d9e1f843b786df0a3a15ec31086c91f9e1b0a10cc57b0c7e08641118ba3190910665a08c8483ef18044a341c583ee008450581c5024e372c4e981a313b907de0e28127141607dc20c4a098cea18847e085488833038c48581a3121907de0e28127141607dc27b84ef01fa270a0fbc3dd0cce07dc36886cf0fc21dbc2cb81a31e0a) (q (ReplayFast.packedGroup 6 0x30ac5ec821717b930ae10d8221185530ee70b82da985311bc19b4bdb97b630a41128c4e97db2fb4636822518752ace30a8ab28b4318542d050db938a13ec4514ae787d20f94182838b15cd40be81784fb09ea276a86bd0d721b3081c15c50d7805e050c15d50d5873a14ac2715041847a03440464a99a08223cc27a8a9896cf18045b350d3858a13ec36850d1861e3bfa59acb350ba90f2e1e580d3080210da1ebc3d71131433e341829a96e319dc16582c316e919ee33d8b70a18f09ac7eb50c383923fe2860c2ff09b6080a114c2c1045142fe10382be8ed3005c3b450b1807e024a854c02d03b941a630b8ff49ce3185c2d14e2b86d239c26f7c511065611ca5fec19320d105e60bc8bfd03d607a46ff4bfd9bde07b47154bf1808e01240268bfc82e705ec0b98bf0a14f140c2878146872b144c1ca50a3846209d2850cc1d05e6003284fc04308e52e6e2238b9aa13718842fc50958c2a16a2849c6230ce63d2a847c9830596258a846c2630425422e2018354a0f715ac06b856ea0f319a427f86d0978f2f1c05b5077a0ee047c08c8d58a0ef41e45fb4d3fa0ee047c69f50798236319a83bcc3502362fca7b8c1e303be0a547b84033806600e461c413181ba04c2839c4c3028d4176178834ea0b70fbc0aa505781b210da2b3c36f0acd415617383f50689045e04f80b3086d03be0778116a0a71004845504b832e3f2a824c06300c23312822c6cb0ae914fe29f90929f9f160c2ef85a29e4b070412f81dc99eb102417c8156975706844524b0184ba2c04792474986fa1d2256ec5b509d213942d28ad585e640124cbc26703c5254627d8bc2902312444a8471f89fe119237fc441091620422dac66109ca13a4180900489931074185863d19ea0ba21fbc621169613541d7863c876314441f443959de611ca082c2c30da1036e310866d0cca16048198095144a41d47e787c10f8e061413682711f261bdc372899715ba17e42da85b720e60fdc02682e703a21bfc08281bd01b60a945d58ad509920ec41ca41bd855206f438f90529faf1be47eb4f5d8d423d72634cc690bed40fe36584b70d3d40ee3078a58a06b08140105009830e0512801c61904e940067b881e09fd7055c551802d052a07821a1c3f505ce0d0a318c5050c6134fe08c8d3e8dc719d437190208dbb1b740e94e4989f21b42142c051009e39241428d8490eb13e443a4fe98256415a7eec35f1d793cde79b82e89af7188c6bd4fd7990a07d411c4c5388ce198a0ddc5790c121f843f187e50f1a1cd43728c52820b188c337860115ba16042fc907320ea0fdc2db81bb02093f3e137860d20e904160668104989b07b40f38c4c980b143460243418ce60d0255bc089156d135630184d4990b180c6424bad8c322eb277fc6031dfd2b1e30a8ac6931713e44c54fcd8c2e3cf2575c50515d506260738188987b1a8c61e4b4d9e8200321f1c02d16990f861f186b707c12ee63338bb8960b151c58286c69e87010c7a181009f8316241a74fb580860cca6ecc3af1bb13eae300860b14b137c603480671be13ea6033806d07cd3e5e034806d09d13dee0628ca49ed70a443314f538b0a0c742d04f518b52168c2c283329e8b1a0c2ec4f3d8b0e168a740c0a118592a6e81d8e8115353cd6017813b0575392e70c8ca503d2392a786c15f1e0f0aec0c58aee845307e41144ee1a12a251276ccfa902a1394e19583e89c2f01a403582be9be3026c052908e992b01b464a4cf99c0a399c1128d0499bf337c7298cf9044237f266fccdf042e08946774cdf99be086c6f84d1f9c2e347c1128e829d0f05447d4800c9ceb242427b890e9cbb13dc2a64df789ee13e44d841b181aa06c26d0c257041d360635c8fb502dd35b614882ba8fa31d2c3e84075807601d2690c1911eed0ece1d9816f00d230f407490090086003464ac2f3005d318e1d4858505e6169a130c261042530f601680290d423ddc7cb80b3183b0e3c0064bbf85fe0e8a5dec26503bd2e8e85184e8973b0e7c1ef4b3d98ca39bc1af8e74953f1424229813d153e40142744a9f8a122a7c27283a5027a3ce22a2c4ab0a892c860778662963b168c2c28587161303cc0174a65987a29924a5c98d12952b8e0448bb694cb29742908a649283127c4a04acd92f20b2c4ac4ac58a1e2b5a560c0eb0cc50276336809c9577063429b4ab78a2a202254fc50909c5298620e8a6094eb01f40b74a618c162b8a52fc60b174128965628fe0931b12944c64973957e29d422883a48ed719b45a5464d81fa007c32689370ed519360fb801f00421dac4b986210cda143c4a3842d20662d2c04a87c1060a0b247c9864c92e719b457c476b8ed625cc00f4a0b881e0e1a49bc4a5126d263624c89c092e70a744a5c9cd091a27624a3c4a5095a24624a1c4ad094a2682494c4a5093224a249bc49914c1128649b84a10916285a49bca0d092a298238ccaf10e311dae00f80fd0ed6246a423c937108d246e48d8937894612344d1491b9342125c4e0484794c6125c507476b803e1214010842d0042143c3b585750ada1acc13c8aef027e14e420581651e551dae3b580208f6f19f4223839109e614841f59045099d1e4e2bd8df68e33143c18f842d1eea11343c986b307d20f7c0b487190ad91e4e28785750ad605a438c83e08bfb07d42fe476b834e057c57745fd8716) (ReplayFast.packedGroup 6 0x332e19b83330c2a3fd25dfc05f00ca332a26dc4db08162efa471c8ed0a42238a6ebc2690ad90ee61dc8dd6a267276429089e29fb3018c02f806519d50b8e1718fd89cf311e423b8e789d2b3a5423d84771d253a5674a84791d413f6602683fd1fb144c622389c2a25f1a84331912d88a611440174ce985fe2cba605c67117412ea630c81b29183230446688c30e422ea25f7c7bd016a33a22fcc575031a15aa10bc46b1e5905d634587c11f262d1c10b85f882e705cc605817517dd36c608e8db09437286c2b84e5f813e02cc21d43bd877a0ebc2fb4d4d9d86397c2f98eb6809301240258d4c9e273c4c27f84fd119944ae225845302014496281852b09cd28461898a1099d3036421d47418a8a124c510470180c6017c67443f587ea1d041a142e989fa0c3c38082e89433151450c84a91519358623a84771ac1436e0c9840b1ef200ac1c75097a21a17726f7d0971bdd04163338609020943562f08ff4a197019c11b489b83be2d9412c823687db3f3486543b591360b2c44a4149876a0fb40a4507ba0f606ac2b7509384f608da364c6210d91412686d84ff09ee22a27fdc60114653f2611b8b6502f13e462da85a69f1744944f44145828a13a27aec2cb20412b3e3078ace9ddb19d47e44eb98c02426a114c60704512e6e2798b9a9d5f182484947b3831a1eca54fc029153d0ece35183b28c9b163c326401f8b1e007a38cc4b10e310fd61fa8eec9d5b18647ae4da5845e3e426d1c50321a91bb603386ec991710345e44c058d9630124ccc505133132060b48da298fb057c6d24c0f80be41220c7c18f1f150f5e32b865d07f6176420886a11e82402c00640d381a60f5a1f1c02707c52ea63348ba88cab19a432a4bdf8c062f7a502c60314092e7633f8c0e953f005454f43eb8cea0faa556c60d1a51286e2818ffa9423141c5ce48479286211a44cc4f91559090e301824289b3284428f8a1a819f033c44c419183222cca0b3c19301d2059c26c4aab95563ae41b2836106ba3202555caab18fa0dac1b38c8a98fb3ab41b68c7c95572aac75751298a1612cc365856aa24f143430a842d06420f7a132c26503c544960d088ae887b12ac21e8f6c960b147c582512380423f7e30c8fde8dc70424371449d8ce2127427b86890f821d74627512187121d8c1c3511f896a2bc2808c69d1bb93cfe0c68f3e8dc70b2c13f86e28a6b141c29a4db38c1636ca7d6c5831f5a40442e9511d83b2071a0ddc6230376315a145c27f05152da63348b68a2371e342bb8592843f13d4095821e968f2d1c34551018b062b1a567c4fd159d251633489448deb0c1437a4ec98c323c7233dc5790cf50566093806f02b134e6162860d0d792aae8808ec894f741ec21b856a94bb18843118aaa940f101c21d4727858a01c42808727045907163048621038a3bfa36ac6d50c7925064a08a7b140e125c52e4c29808630a2657cd39195e32ca269c4f309a5446609f9036a22f3c9415c82bf04ca064416e459f8b3e17a288ac65f08d21ae2370c3910dc217da3d8c7350cf51b263d886c8a2270dfc21a4be78232046c5f345c18b82265a888c3212129443e44182c111353546162890e92070b141618902828b05140a5819309c534e60378caf1a7208946a8510d8f9e0d3a885c017005204023d2c0a10f494426014802d216a2acc19b510781f203cc2ed478f80861e3a882c3e90a0e080c1f04fb18c423212765c1f92139294e1878a528e6317e439882ae925b2cbc4964e51933a43ea0a3c0e9028d0ee666c83b91b9936b601f8eca9b4b03a40c381469b47033c046c03f0119305e3e783529827304c6d18c1703d236b26d1c1ed03ce3052609cda5182607ac6d14e4f933a16926d9c41f0c7932a67288e2103d232aa2a1cca91b5638742a18e149953391c65481e91b66150c7274ca9984e150c6544e479f62391a174c30f05d10ca62c185e1065133ee35a83e88c97192c4a24cf38a02182c35e494589fe2da2493c945083e249a175c2eb220a12942558a5c969f01b42058b4e8443088467d8ce1042e33ca882c2eb220a2a320d9c42d03654416175849f14c52a06540851f152d3cfe79f8536a207328c65386c118e9440675c8369191943fe2c287cf05e21abc2d350fd8c3210da269c3911636134a84ec601213943ee30b85a6a1f308540104b6d888e2db22cbc2bf0572049c2cb50f7860a0e2c55b50f58d9a3c62879c61900413956069808a8fa71a8c3e94ae38c322b8a6f9c3f1030a1c721e7c3cf208d08866f98e55044237fa6f9c225043637ca878c50707d12d8e1e78b6289b313640a341ad9f7606b27d0c0d91f4143be15d82128ba3172c2e88662a1db0ddc3bc502da05a40f21a2c3fd0b660d127d0c25d1f4143ae5af8212a1d317140ef50c188164302829c3c720a5439e2f086171fd93ae68738c8306c63ae2873c35b06be3272872c1ed1c31438e4b082cb1301438647e82cb11fd32d64af82cb12fd32be6578221042e32d2657ccaf043634ea86fc2bf03220ae27cccf99184d43761b1835b190d391627f85011461313e220848b08bd216630a885890e707e4406c06d00ce01ac034807119d633141c8812b10192166288832b1f51214e439885909de214a439c4f309f221ca61dc6a10a061ae2615c6671c892f7630c8f1897b7029c0528c3a89a3111c2684bd997b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x235627788c69193235472288c89b97372c46b84fd1195372e27f8501146523063548721227a23025a0c2b921be0b72544cdcb2055290e15d82b9026e40d405b4a2f948628bc2798a6695032d044f24a6f950214745444a4b9efe29bc52548d59c8a23528abd1571155459667a8382a2c722b416289128287050c81b496f858225fa4b5d16312d613f44b7516389f213dc4b4449d893a25ea8b0c94d058223f2778cef109fe13f4450515f893a22924cac499132923ce82688f2a2bb26e428088aa8083024402048f18a0223c28adc5011401456630c8796a2af0b1448851559f3615ba8a7c5db0ba93fee60d856c8b430c6c2d04fad847a08e4068808c94e32d948a74a4d95820402518c60b1ff52526300860d129121de5188a4d09fa29c21bcd0bd1f5a0de47fa86b70d6642f42ba88770ae13eb67fa86b70d6642f42ba856f06de3eb28a9c617047d450e2c2914287db185c1f6515184ea05e28a7c1df04b208e28a6c0a1016a10e243bc8771f590cbe2c1832f2259452e0ed8632940f15cc503514981d20aea7a8c5a900863d42545ca8b0019451e48682c5114d451667a83e0a287161c84b514184b23dc27aacf55158101060208388919313f44644f4f8c0a0e447a74a3189ee13e4518498392260b044c14d9f862a367a564c2c9159139263078e48a21f443c16182c511fd40ae8158a94a27f18c4205814494df13f45374145889614140a280e909d144f627988d0a2771a8422586629517026476c42ef95160bba897c03f047944b66a18b2aa0130b4c804510982820b5415d500985aa02da229c45108a60e9480484e687c700641f1510796160aea86ec589212f03fc84b50d78bae17542078fc0a18f2b941d24727880644320a5c0e90295184e3098726a12f03dc0175065888225127eec4ff09e2239a7ddc2bb16160a6a7d0c1d91e893dfe27c84f7145d3da67a2834d0c653d9644f8501133d3d7e3df8efb0f823e4c7d88b1f963e2bea79bc0e9020137665008501117d375679281789b7f18846d94db58d9a448a6d4c13f089228640cc8aee97730b145dc4a138a1a15d226cc4d90a3a14845094d7f811214540b747958c421e526bec609176925d64aa82cb12e935966b28c75023236fa6b7cb5f042103b6076829a96ff199c5bf4d2f881e4432695c4fb174132be657811d17b1307e35b823e981330244ba4c1b814602cc0d54bff823a04646da81ed1b512fee5fd8bff023a046c60f8c1b075e30825ffcbff0232320c64e83af192d2ffe6e48dd91ba92fee6b78d2b17f630041d78bfe9a57047c69781ed1a5535be6bf8d6f075e35f2511cae10ae9146e28d8f5e942b288c24c8a149e6b12644fd4f03a0ee36d277ac23920ca08f2590cb2105353bce3309096801300248974ed3801244b21f6c00907d9064600481909c9f00247274e51801239425a7c009169d3a5600491089cf700247b245db8012176a721c009220d24b6004892c9c5b00247bf4e2780123e82707c00921ad2676004899c872b00241ca4bc780122f1a6f5c0091e692c760048b1c992b002464a4d9f8012383a543c009150d2ae60048ab895670024559431780120c5a6c7c0091b3d0f8e00483e2966700245994b4980122d224c9c009132502de00480b69af70024781402f801200ba6a1c0091de532c60048ef49927227c162890498873b2432648b3861e22ca604c2c3113d1f6e3ed84e6957f129455f422984523fe2565c619011208f23cac6e50c12431c31f422984521e5219dc39106752ac60148ab0957f2b3c5654a0f882614da1e8ca0f07a2288a50cc0f9157d1d063a08a18901309ac60942ff840e14540448c0905ea0bfc4044c09801203ac0174abf80122b4c55f82072259061e0c3815f03550c6618c8f729613002407c8b08971703545c5407983b201e2590cb2102212cee59d8cb0917311045b448698bde05e2267c3af099d215623d8854844719dc165822290770c144184835917237ac71381ed188520c6246887a904f304c83b811f023634fc40fc1e717e920460f48d4290032f6466f811d195d1ff671681e918d90e8e26183a28d133a546b345cf860a2baa142c0890c3208fa057c617158902b623d8d588157183c2bc8f3680a7142c43440518a1615aa027c6010c3e18f2004c009103e013c24288270a3e200441d85cf0c4220d2027c827015e02ac028804f103e14dc28f88011076204424885cf05920a1431187fd219e20c2004c81f1af6002441d866d0d121efc77d805318ae3da4056883080a735ec004883b0cda1a243df8efb00a620c40568afb106902b61648051009e433c14f4053815e02b4028804f0b56188c31a805308f6353c6048fbb03d6357a029c05300a2390c6498fbb03d639ea6c4c1ed188d20b674a8d648013002405780ad00a6013c3b984b7106218d43398623103e3b4c6c4847b105a3baa6bdc009015e02b4029804f103e3f7441d87731b1e20c431a847508ee35ea7eec499103d363e40f8009015e02b43b988310c6a188c33a8053009e20b476b84791b1d20b62f281bb1059224e16082c31125003e0078c9f1fba3b32007c00f21ba324289cc3210b412bce2f28325096a1a7c35986b515e544de34f86590b4944d630f83bd877a18f255ac6590cb612d455a4bd38c162f4a19dceff06761352387c8e50a422372114c70f0451) (ReplayFast.packedGroup 6 0x3a2c63783651d1944c68df856ea0830dac1ae8c7092af255c16589769c7b38f41f34fdd8f9e3ce45514fa3816a402c7d14eef8582261a6e8c0b51ba129be5d38a6e987f188461f4d4d8b1235342e9416d847a05b435c4ec7803200b4036800902512a564ad82cb12f529e6820823894ab3b1c52a8a7891b33f7453684f511b1299e54a8a6694ab0c241868a549d8f0c2c1868a34901f1fec0fc880e94073bbc5014e998a063afa737c2c5116139660d089ea9a0f182c3048a54964f350c898421b9cb239a410d8d068be73a6472b85f31d49290627d8a408b2b199c2ca4195964e065415d4c6598ea0d7c7494aa782ae0e02549caa70a3e2a4a5d1cba309c928e624c84ab1471240e875823687d31ac435086af001a42841f4489d8bde0b62449c89312062272402ced71d8e32aa1b3c80506ce0dac1b68e6e86cf31941b38c5e900b201463351c18aea15bc06c91bf880a10da8dec28723770fec6544fd188de3d0a7bdc2591f1939ce7e981e91fa11dde01e8777144103160628f7a9cdb0da41b18e6c94432884739836b06ce327a739cc8706da3af2706cc871c1a07b473951b588e61adc2d3510783c605e26b9c7691c55335e6e68c87023235ca65dc84710992f9e65d8be719ad3f562d28ec18b0e16145844a219d823b7c1b48ca49407280c20f8a209c9f144c28a83309c5707840bc4e2981fe393a309c1c90c2537b651f852114911d066f687409bfb3dcc42c8d429bdb15148da4d898a220f9a6a6c65b060530d67fb910690e7378465281191b0d21364268fd5186a07ac6fe484d9c5236246f6484980862932421c043066d20167158e7c8fdb213442188050fea1fb4439884894fb35346234a278b660b8a244c4a1152629f42448a26843f0b0c10f43e987d204a28dccec1194a3dec1b4908b1dbd39860158019020138fe81b80431e6d38ee35284650e79353671d835f1c7d2f2e21a8bcb0b410f4e1e98d4d06be398264dc7cf1e72443262ccc5f06b631821e9cc9b18b217cc65540c5818a0f4a8dbc4050add439665290e51d093b9652e8ca89bab186c6ea82369d8f0d8c7724e619dae3b1c2f98e6097b3016c5ec46d58c421b528dac4a9092e2a328a1c6150f2d41367758e850c763b7a114c1c9045120c633a8afb0fc21d744184fdd89fe13c44764a0fa106283a50fc0d70871285e50b8a0d1606287a3c4c4230342016c72e878902493f0e35085091c4930967e1868a918728dc27a88c293fb3d944fe8501114a309445644a7894e239627c84f30a022392253c6a50d52129c462914309ea29024fec9b3133e30944dd4885910a1404279888a910b221427a891e914327f44da84f51141299e45184f51385135682689c088371e347c98eff08361352469cfdd14ce13d446948c789ea13cc46351b3850a2b2c12b90eaa36326dc18789c4a35f188463450d399ea0f7a527d0d309fa13dc52751ad8f1a1d742c9864f08c52f4e035806704792a5627f8bd28bfb15ec2fe8b4a93fb140427988a693f72e544f348c18d4a2302429cb8710a523be54a84f511dd129e4fd84a7092a28e24fdc9fb092227f28d5c0a121dd2f4e27888a6964718845e948eb99ea0e02262c4c511d51aee2bd859316461aea8d4c207234f0afc86f8146a34b18547f6909492df25bc48751a3862e43ea8d0c60117690cee187833aa33f12644e8519d864a383a8cdc1a1121d4666137890aa32f0a145c58aca9b8b08f46e2823ea32b1a1c14f519381f603d44ce5191961a3254571514389f62e7a869ca3309f229ca7aacf5502013d4e48489c91d9625e274ac907058225da58ecbb10c2e2c722fec3050bf92c7607c8b1c9ca3181c8694b739a86081c7d24ac7958e21648a148d596e624948a18ac6918b23544624e0f81ee03fc55b4ddb9762185c7a98fcd212d310e6ed89e497a30d4c17d847294332f4450c4bbf8a2a310a0ddc67303752ace0128e0e81b7180406d45a18b422aca03cc58b00f12ad63048fe485eb179455a421785ea085a3d9c0d70f652a7e0158a9e87671ac41d945a18b0a1682529c061177d0396357823f01ca08f2325c60f14a51916322864a98d3180463446e18c0a1b82707c0171d29132630784c8837b09340de4a0589fa281255bcbb11ca10af615e8e0e8bfb2b2c2fe8ab6a31f24241608978a31b12648c4518b912a0b1447e518992160b14452494d929a0b0c44a47f78fee25ea21ec9e9115e275c28f843c930b24541608984a30f242416288a2a30b22841628906a307245416288aea30325dc16188a0a2ff261416188aea2fb196c7794313862606ca514c019010e010c6f44969861a0c2c4b48109145145ee74b8c7906be3a3a89fc145074a02cc57e913ea11b42342eb43398ea2010c19c5179a0661e543e35177880e10da8bac6630ea211ac7da5131a2e62c4a22dc6650af62d2c22d86ba8b6316c45774a5b9ebe40ca467c8cf09ea296a473c4ef09f6239a145c2cb0515413627f88a491d744c44e048cba09a23ac27988caa09b13d42808a4691e741344798501149d45ce18a9096a2e311cc8b7c44d212d45b68a69014a2d706b415c5167a2ce2602791cf230cc545a64e98c4f138d459e16188aaa27b39fc1c147dd89561f7281ac6211dd940ae09f8aee9eff00b417d8cb0843f111c290821e9c8b081c0e348c18e42230428084f51455)) (q (ReplayFast.packedGroup 6 0x28cc20e8a0c8833246448e8b23126106ce02780fd0652385c76080790b4a169c35986b70c2a106425281b288331a1c14f868f0f821d740d9846109fa106422482c9191e2f9452b446181c21a8c7918c4f052211244e741b3804230fc51280950a320b2415d815f0ae217342b74079809e0ca470b8ec10d4603f40d98461232a1a0c3a88b090942178403c44618652013c0d98e171d8203cc23085e1062e465403cc07903b23e8c7b444618d0e013c19481b31c2e1a8c07e829f04ea1a0c3a88b0903b212f442641b38d0e013c1948e171d8203cc07e81b3232a1cf4010904f062e071c10484a5090a385c61f8a25012a146416482bb026e057c85c41b3860a013c19480f31c2e3b0435186871dc2465439e868f0f821d740d98317038e0824253846501c2118427e843f08823dac2248a36894f013c010850f0d1e1efc77d8e171d8203f461f866d0d863bf428c82c9057604dc0af8d7b0ae215b4359837d0b450ca602780fd0d0e0ca42c191950d06129c85e85a70bc21abc30a88470d1e1f043ae85451e4613f4483819f1379129e31484a5094d1286250819f128d129e02780fd0c52129c4944629860a013c8ca80f3065209d407c80fd0a8a06dc21f90af0fa2054464a8ffd03b20e9a2a2c909094f067c4e543298d0e0ca402780fd0a8a263425345458a2a18547708fa91d81129e2a284a709fa241c33688ef033e3122253c9250d1e1f1c37287c11f261d74232845f173e193c4c28e95226a260a194c04f01fa263419444198c52036c20c432983660c8419486a1208e1f42194c305009e465434787c10eba03f42a28461087e06cc07c80f304ea129c33182950651151634787c11f263d4a253c59d23c62672194c329062e0294799874910990ca6650837d02f106ce02780fd0a89013e0278583232a1a0c25381b3065243520d9d19504ea1a1c25381b305c312f44239039109906ce34384a7221e250c17091a503650b868ca84a7009e0b84182910f0d061a3c3e0875d23be38ec3508a67173d0b8688781b3924a3bc45cf404f894e1a1c02786a3221625248ed90371e6e00fc5fd82e111aa18540d948d5a31a2352170c04f094e46548858949206e3cdc39e8bfb04ea05e434386a323b600fc170884d06fe368430a90f09b431a3c3df8efb0f823e4c84388d49293442c71f473d96ca4322027c4a7131a372c2538da10c2a1cf434787c70dca1f047c9910f176a13b47a984ff009e22b239ec4a71b962fec6d0868f0f821d743438ee10cba19844a4873d19321464070907f0a0e0b842728f851edd372e253898d17f6129c1908da1a21e23244928b9e994321346d081c697f7129c2a2c68704ea17b42a248d5919224945da4545897a211c87242e18bfe24940d9c50703660b82253d195158e37d46e586830b0642f42f0913b0b4e09d446a86af0d661adc1f18c53075246fc0d78545086a129c5da8ca1230a30d45fd4dcb9b96458c06d91829b972b1c6fa8dcb11aa2ed4450844b1626407a6e5cdf501fe03dc3438dcb23c2413a843d1632102460a6fad1950d0e0c946fa86a31c2e47442358587210e2cac14a904f84ea388e2f681789beb443c563831d11aa2ed489f88a09b9717b42d247d1801a1f44743432986521abc5264c5b8a061392539c493209d28c67118df503d2316a464c8c901b6372a03bc09f00ed204e3de84e115c5187e518861f04d608e45b2884c8c3f204c31f8a730c3e27228f1c0a51e67026c05380a91e6605e28f0c1c3133a029c0ef4fad933a00227aac61722163d547d691ab84c2095c8774f55a216454c7aa808d04c246aa8efc6150b0621242d34f55847208dc30b803f1ea9424e03580670136029c8494ee18c2a477c2d14935926a3b82620d14d0f7916b600585ad1881477e5f485ec91df183447750b99af615b2153c7711f261b4485c82a71e2129ce539841f1465477613789169fe346742f68dda9493292447684f31199292628084f5149126562f09068895712ac4ca4d4199b62a3a46ec4ab11b930e66bd857481570c3c05548dd8932237249ac4ab093224d25a3cdab1a82046461c48ef84de2d1a473c8e711dd39b645882c3130d033e0d580d5019e08da62cc5db18a52cf659e8e6d18b12cde3008b3687cf3d6c1f34a559fe2118a505ca0b2241291633489c680a3142c522805087a329541e851dba21642328ecd08b0189475e5d8899ca3ab32046d68574a3a737a401f8e5501160f7c0518d6aa37f473c13491bf2081474618e9096808b1d4402251cf94f602cc83d51cd807e0402650d10f173d30de2c68c36942b1a1c2568a1494d303dc07f802f0ea245c2522c269208118a653484f109fa29122cac6490b29013e457804f0c5232828e5c5790b6d40ee72a83de9ea73d4c4e5492b8c7a106e20b841a910f221c27f84f5125523ae47583de910f221c278888a9d9f25fc27b89789cdf3b3c81d4ae99cde245a3c2cae90f0a2662846d0371a62051a72cce5911610ec618f83b09a6302c410690de82cf2ff40b38aee95b313f456c4c1996b642325fccc19023e046c5fc4c199832047469851c9823235a28e3c46f23852f9e3bc80c4917700442a983c909c522d65f38fd3044a3c0a18cd16f0632425a459c8b5116622ea8e1ce61108541062fc81ab0ae92c9e07f8b2698cb470c8208c64a38b13c427f88daa387) (ReplayFast.packedGroup 6 0x33a191c08706462ea23c9c0f323211dae304862112551d3627e89c48e9301ac86543959b3e0e52042c515010a2f8236ac9c309de271220dc62115f61b5420d87e08dd3420c713901315c5173e1bd837f08e510f674b85b31c65014e216850d063e014c2588b130aea43047db83e082eb19b4310817487ef0fdc27784f511190fde49c84fb11150eee28f88da819f013c06789b9076f0edc02780cf0c161aa48b3866d0d161efc77d87c11f261d748ca8e170d46274c4f7916916da420407b80ff13ba27b4895892c876f013c067860b22ba302c4e940cf819e0edc3749180819f033c21e880b07ed033e3a483f71c2e0edc8ca83bb01fe12c42858b27005a173c8d48207057a44245758a79019e0b4c3598c388b9f1aa48c1918d23123be42bd8b6d1d8a173c8a3474987ee0eec02786870bde202c4eb89ad0616125402d8c8708de32921fbc3b70d4e1fdc77c86710f821f1c7c986e507ee45fa1ddc3b70d0e1a9c4a5868f07761f043e3857b0f1a3e4c37284a11dfd02060408dc487772afc4e543b7876e182480f8bb4876f0eec1db86e98cda40cc7af89bc877718241dd9195076e19b48198bb50f8e1bdc07f80f7102e22844de86a10896051449684b113f90eee1dd804f0e7d0eee7788bb4876f1f448ca860f07761ba442988e50cda40cc350844b0f823e4c4798b4b01ee03fc1db892d1a4e23c21ddd1950fa21ba445b8e1701ee03fc351850120661f043c6874d11961dac2bd8793060a0edc1dd87488e9b40cc3e08f930a02183c225874d125a0c1418583b71626376469388bc916f183c81987c10f8e3e4c37288b711961dac2bd84a0916f140430781450e9a12c41858f64901719b452d47d19de21ba23b5c76b11951d3613b876b11f240cc34187c1223644ea3a4c74909622bac8d788ca8e9346bc45f46e98c1e2ed2309c26f0c25192e2c78e6e8c632394462462f865637f2314c5df21cd187e2c5911c8b9b13bc46342f585ea2bca0bac60702e916562f0913c8b0f182c3a645459c2e36a229bc48d20c9145e2c590dc85ff01ac17f44eb8cea2c12260c4fd0c9512ee8a0829a894f2ff429b44a18c420ef2232c59517411186350844b1655106605185731de506ce0d98a7085e746dc2ba4081807e020212ac00b0b5a30ba0bbc601172d05160a28aeb05e644fa0a4c255008e031c0bb814886fb14dc1d2899886f31a0c2ac820f055a35bc05a8ef286cf318c0064333832e18c2194c4ad093222da175c4ad1e690b562f0837884970c940dbc5e1217903b654a8975067e423a072c2530c5d013e343804f00f2465407680e501fa26320d9cb6503aa3bd2076c0f917623b0487d80f3163a03f435180ed0bc21a0c49687c505fe2b2a076d0fb0bda1cf4722831681cb013c8ca807901f22ec476090fb0d0e03cc58e80fd01ca03b42f08683216a1f141998c95001a43fc164828d1e0103b6343804f00f246540728bb11d821a3c3e386e50f821d7487d8305163a03f430b874907fe03b43668e2509da119430f40ed8d0e01e40278bb11d8243ec58e91950e9217b41ff837b01fa039418286170a1e1ae407685190ada05a4260915281db1a3c3e0875d144a30fc23281b709fa110464c8a3a81cb03e45d88ec121f603cc28a8089050a3b845659197076605bc12b87bd04f624b4571809f0aad020653c808d0142084a03cc0e5009e2ec403c90fb0b0e185c2c18a710d0e16a47f68659053e06cc0768ba9224e10b4125803f0102121455b83812292102480440eda0661efc77d86870d9a3ab407682c914de11f2076c0ed0575092e027807920661f047c9875d03661a1c5d890fb1c1e0a7c07286170b523fb42c185770cc22ea401f8081156e3cdc8a482bf059240240fa80951b4630fc0708c8f1d722a720d9c687009e2ec403c90fb0b0e1614707829f01ca185c2c18a710b523fb432c81b3090a0bac7dd82c905a60b5423e8d7b0a3215b460d8aa68367013c03c86871c1e43ec2c185870b0a0a7c07286170b523fb453886590cba19840d986cd1c4a145c1258f3701d200fc11e8b551f75092e34382bb059211f428c84eb09763ac475d83808367013c03c90330f823e4c3ae8e0f21f6160c46480e50b0e185c53886590aee19847dd82c908fa025428c8c3f0dfe03840d98f3701d22d5489741b3857e316c0fa8eb915050396027807921f6161c34385830cb21974707861714e20a7c0d98f5501ca0a6c0738101007e454c8d5823c8367202c8288afc80f31a1c182804f008601e435191950652040479b81b30576160c16483670642211c34787c10eba1ba404a8519187e092c23284ed09fe3afc31188e886cf160c4648367012a188449b43678d1e1f043ae8465187e0252194cbb11fe24744235903c83671a8c0218f371ada212203cc687009e010c30b80790cba19642c191d70b0e3fc407380e9232a29c47aa829b01cb1d2c1308791037d01e6343804f1ce201e42f080e5158e0c74235913f232a411c54590ae81cb0a7c8858f430d06477c0728adf001a098404c81be80f3013c73886870086185c77085ed1fe229e41be910b1e6e2d944c691ab1099013e02780fd0d0e0ca470b8ec100f216942d385ff0c2a06cc2f0829f094209d434787c10eba106423084fd120e13f43438d2904de067c20b8a01097a0d9a20cc68f0f8e1b9420c8d29033e))) (q (q (ReplayFast.packedGroup 6 0x99415c917b159a438c1868cd6887717a41fd828719523c9413282b909450536792884f046d024e0a0846d029a024a1bec6cb1e15053639985e9053e470c8e38471007a034c0a6856106fa10ec21a87bd07aa08fa1bec5e90d9645641be45618e6617a48e391c308e209d42b0843b220d158613a87330bd200f456b83d51ae505360d78c1b0ac20f540a6446d812605048e18141012617a414f91c708d61f6c236869322b21da41fd828703c232a23edc09308d60bb40a085e904ea24143ed81791e4a3dc40509043195e22d23edc5e90f4a441a236d0011419096e15c825b1681024e0a0809308da12e414f86970d3617a4730910b182e0784506800f0aa6157c0088a4d1e16045c2c68ebb0cc63cb43ed8a5782f2428c3de825b057129362f4915094771e94793817894030b5c2978a0088db0a7c04984b30d2e1a6c0a085e908ce11b460b90010d72283400784351467400c0bc4a31a3b21692049c141012617a47308353018a442c0f08a0c943b0b5c4ba8ea2941b17a48de437da3823f22049c141012617a414f8aeb06fa1ad4365869314d214bc60b91a9018a0b5c500c97509b23a9a1becaeb01fe024c2f4829f0d3e456432d8aff08e606bc29784350d6e169453c84d91e4a378c621854303762872049c2ed0bd20a7c1be8aeb0126196c60b8f4d018a06bc26c852f120a378c62181c91a7d0df613a85e9221638aa049c2750bd203fc57f8aeb08e614440d7852f012610d42d2890509b2347c5008de2844b2b946444141828203f4112829f0b462c741be490380424464698903702be455482245a380861a5434c801d0f890506112829f02821a6c2cf437d84ea0df22cfc46f1fa2290425c44dd928221321becab31c5505061fd82250e660a7c021837d0c2e13748858f3702020784075814115b61b2c3498ca9050e00f421d80d31cbe1ef448182dd21de2d020a0c043028113766ed84710d3238921bec225053e09d41be84dd0d961a645e580291c55137626e8f430c2a3ef226ec275065611c421a86b9239e167c2028a0d086d0df613a8225053e0df435986990d26168c33084dc86fb010c176829f00a23d0c30a8adb02831a542ce8a4c80a309d41fd8733063a0cac235847121621ae42cf803d120a0a1c5f68141227e01445194141850e0fec5f68a3114662b740a0837d016a441a519c28707f614bc26c8d1f023a3632518d041141b028488345a594422aac34a8c16894725d475543d99cd638240f68c7a844b0a7c1768a3b07b203f400e80f31faa03e476086950d3a2adc2d38663182e09d435b859b022e2b842d28a0d20560b5c63290e1211e2b3454a833f0946344470882251ced283608b843515623e6c53d856f016a37440af8aa68b4b045c13a83fb050e24142d2902b05ae25d47358e09044a34222d2c905050e045c13a83fb156207842d2815f029a2bbc6e8897504222cb451845a584ea28322cdc3fb15560a1c2cd802112820b5c4ba8ea48b370a1c1fd90450bf2057c57782d712ea246c75243d9853e0f6434e86970b52169430b866104ea1376800817887b30a7c51d82ed09ba44dc5198695211610d472f8ac70c2a442c35c83d90a0e051c577894904ea2bcc2cd4a3b8d661a642d44a3389ba0bb414f91370d2a305c1fd8aab050e166c7078937128207846538e1b03d239322cdc9050b36442c4a081e11465166e13a828707f606bc07f914315d6024c29784d91a3e28046f244dd85da0a7c36591370d2a295c52084dd1b5a185c8a9823d04ae1ef226ec6cb226e290408b8a6f2216305c13a90b114762bcc2818c3b239e166c2028663086e13740508757154f2bbc1068aa695e7398479691db1ade2b7e16b8aa798ca29c640090e094771b2c52083fb050e28ec4824a418c2a3c2251dd10b2162045c52085031876473c2cd84050cc610dc26e80a10eae2bbc1068a3a94df142c8a18aeb237d295e14f86cb226e28dc730910b06a62aac52b86171c4a3c2c0408c3b02ce469c2b6820519023c9c8a94a57853e1b2c52d869514ad296e7db8a132161295e4828275050e0fec88581e10d962904281904520821e943ab820d14622d044ba8b2c9483398479691db1ade0b5c51dc975165a396a51bcaeb00a128ce13a884c903f304c02d811b1a7e207c83b4a0d920a280e45a8c131403047c08d8d3f20ee08945ea49fd8b5a37e24d3cfe3193922060d089a6880f101c31a4273882609ca407c80f110117ae2f5822093331ef411d49919bba379c31d8db8930b081c30f443b814202d421d803c9293185c6e2494796ca2ef415c43bb8a3a0eea49bc6171fdd18e650f83808923264483084910c723d22498c1f5213924ae833842d224e0c848b249298146410a48ec58116f124667ab80e08f4314643d048f38c1a188c47948f98c1a23ce5b58e9c91e3145430a8d8091df0f8c84b48e98bce477413a83fb14ba3a22472c6671c9123560e290f718d1232e6d989b091932b447b08a72918f38f421a48c59eb60ea2318c52f153610d45018741097e3b72199cb0b066618c2055c66709fa02aa45ec9cd09ee27aa45bc6231701223633c86231119195622086790ca9223628f90708c631414318488b96be29e2429c511207636222e6c8e50b9918c62258ba28b9b18c42e68a408dab429436a4817939613dc4f4480b814610bc55347d18c32) (ReplayFast.packedGroup 6 0x198c7bf906f222e03b450e4007853e004c00e80fd05da19fc2ef86990f1e001c04081171e4a1714555807d086a2f7478c9123022501f633f80fd0f1e2aac7928ac500fa2f741ed8f25222e2b7a08bc08101fa177c26e80fd0cfe1e3c562850f041a1c9c0b6842907b62f7408b890304222b7a0b6c67f01fa1e3c287816d041b2aac697856a8103177c07e80811e4a16f41068941222e25d416b8e671c0a07b463a420d8cfe198c07e878f158a01f45ee8905041a0f6c400420d8a1e284c2b5816921820f8203ec20d0c36143c11b816900fa44c2106c50f208a05a41064117805a162c08b81c682db1c9c562816d0c35086e0788b8482db19fc8498e430cc6177420c9176822f2f245ce4081909a03f448d4007803a03f414f80130cfe177c3c7869904ea07945ee910d000e415c5554007803a004c5be8e43053e1a6413a8bdd03ca03f40038f250bea17040eb8b4102da00b4793897505ae1adc1d291c1128217cc50b40078cfe198c0f2910d1c721064003401d85da0a7c00e80250136029405381ab03ba020434e809396fa05e2040c025014e077404d909304f6213440f806714061fd200ec29f002619fc00e869d0d36024c04080f701fe3162040d1c72216398425c8081043609cc3bc85530abe0044658811706fa22ec1ed908d042205e4598917b17b2438208bc67f221639843bc8cb1022e36b430d843b046e138c60c814715dd09ce730910b001e0d3c05a81dd02f1086e0f2834f001e059c00840938b3e42f2040c4b90102004410d837d0125086e0b38dad1ba9059e13a87bd01b21da2040c4b92216059c040837d120a45447928b3103ba0ae405089752086086a040d10b010205e479281dd01420234106c2370c35020625c84850101059e25c910b090a19fc2fa827514760df404086b70ae2132c86b4081987625544d1899f134a1edc4d6401d853e004c33f801d0d3e1ad436580810a2e29a4331913b005a11ac8378f25234e03b4500408180260a7c33f869f0d960202076cbe7144102064a081af05da21ca00ec29f00260bb433f85df0d32007407b80ff0bb6198c89d916f08d6113488a80ed0102059c8d4861b041a397c2d8420d955613341a7892907c1059e33f80f701fe176c331916f08d644540b3844d041a1de421a83db22b22b7c5038f251c71083633f80f701fe176c331916f08d644540b381af089a2aac24b85c5103d059e5f790a3155617147d24081853e004c17685df0d32007433f80f701fe176c331913b22de03b488a844d08d211ac0b3820d234e46a479282090c3602045438779210638e2106c0f701fe176c331844d08d211ac89d820d0ade15d43bc827322b20f6c7cd8adf0162083a139c66308d244ec8df420d98361e941a78aab05be035c87e820f15bd059e80184a281db03b426c852f02ce469c2d88f250166420c8be4167835e25d416b8bf91d4103b688a846908d603fc8df8a3722b2400c2148e55120a03b48d38f25179245f2076c97505ae33e45fc8cf90f4a083c657401d853e1a6400985df05da19fc8858e610f1e0074076894102ce125c5f7884d1e4a2cc415c4167928206bc009829f0bbe19fc3c7910b0d320bb410681670127324c04941679e523ab40b384d91bbe328c08c8d84841b25040d78fd3041a39cc0f685f51e0508366418c23110222ca076c29f00260bb434c801d01da00742ef867f0f1e442c106850d06fa09d46988081206e2a1c83d87a5100e198c2de884d04ea207a106c78f1cc2083408b8aef01d2429c8e787b3100e470433185bd103e2132106caab0ac217142dd834f04e6473a076d10b053e1a6400982ed0cfe03b4106850d06fa10c413a89051a62410c0d5903720f6201c33185bd1405083608b8aef01d2429c8e787b3100e470433185bd0b3503b614f910b0d32158482287a5168203b4764820c81db0a7c2b0904522161e940ee80ed0b37246c42645618a06059c2b68c7d1e0d03b614f869901da128e3ce91c081db140c0b391a7171615b200ec5df0cfe1e3c730801d035e250407684970ef2128c16b8c65076a068465a4497955617141a781e5109900762ef867f0f1e398488580ed003a143479486b904ea0844040877902270f6c56f40819556296c26683e0803b1e3c730910b05ae00748df91cf0a560d3c5558c650f6610dc54a90e3159a47040508497061a07747818a7d03d6320a00ece6122161adc281801d1e5a3cec5558dad01022bca076cc09012726a44d0889f1346182429b401d84ea1adc040401380261a8c16b800d0716006c07685ae80270a7c0498b7d23c61a74049829f002603f4053802706a600940f080a901361a6413d90930bd221342d1801d128210dc287859a80270a7c04980130d3a01465be91e28027024c14f8e17004a004c2b08b87014e008c08980a9013609ec84991e30d3217a431787ed086e01442d245618046004c08044a39b92373c1af8c2288773d6c75d414197f239cc63a40938126050421d8e4f0bd20a7c07e878f06622acc3498af503c228ca21dc093028210ea236c79b036110ee14f85e901fa10ec2518ac505da11b4518837d0d2e305c00785650ac2078c0508769816a43f22b0c5e9001e295c16b917b211e2a548718cd7067e25a46bc44a3928212e48dc446d887603f42f4829f05da28c434b84b9182e003c2b28a4d1e4a)) (q (ReplayFast.packedGroup 6 0x19dc20d8816862f0a74128c95909ee257a09ecdf70e9a26da041d0490642292c30b808312d604f4128887703a20d241648449063504f61908a4b074e1a842768e25174a04f418b8fb50d261d4209eca9f2091020e1908a4b09da41245d28681065a0e9c1ab813d01063eb21d3c9371f9a179485a43578d020cb430b86a106ae3e443e285e51f9a3b4c56e4357802e020e0418948865b04fc15f8a9f0b6a081c7d6804321f50c8614e896b2092151418d867706421f843c68df7149e46c477f432195f6293a18dc2cb1d9d08be2ea85d908222f220bfc28504ba1ba2072c26b037d026630a868104a2160c1968f3d001100e6351832116b6095c350865d0cae197c1d68617042a15c418d905b07320e9c025822f047e0d5c04c8039078e351439d83f903fa05fc072422f8d462d6c1d3822f03ce0542190c65d175a1a8412b8617047a2ca40df83cf013107fe6f981fe84af02248cb8d7f01d2095c7ef8bdd1f8623c46908c3d016202cc1f482131331095e56591971afe03a4034828504ae42ac4ce90fb063600bc10385ac84af0a1412b91971afe0c84356813f102643aa190d1971afe03a403485a10d220c822d6d06d1eed0ece3518d0b1ef10c86044861701e62c748a98acb1d82169c07c8321063617b4017919703ca0a7c0e08bc9076645f459545a58d4643d22d1c2070c99021630c8ab9010a46422cfcab915c5166e33386128ae3169c35786628017002c42641b9837220b2248c51f0921158628f8dfb1dd9157e25b8c05085a282a2a9ca7102d913760d084fb0a991366261852e899703ec6a144bb83322cca25cc60d1d39128e30a899d213237aa24bc1e9239511d64d789ab01b626b2229c29d000d10ee39e8fba8867184474e442b8d061a8c19787c487eb1d5c3c843e588ea11ec6c343d984de24421c9c65909750b8e02b8e76849f018c12782e285d31acc67d42df853a004a13ec8ad0342279a139c6b304ea41b40d6823c825b2d14096426780ce01b41f24241823604746134235861e071210dc4f31e9d084616288f8841b13dc3ac8eec840319a47e241e18c2a2fa20e6c2d70019045e74180579cf2356c23a8d548017015c005811703ce16b423c8bf4822f30bc23c8bf28017002c0f681eb1a6d03c65728637185a18d200dc26f1211004e00982ed0d3a1a6434a80070bca178c00d80f1022e3c340e640f19cc2442c07881af039b445c07640f184ea079455180f11d5a30da00dc0130d3a1a64003801b0a1e3c34822856f08562ff481585388037004c34e86990d2a001c2f285e30036001c17681cc803715840a0910b1cc2006a0e6d1170d3a10cc0be80ed04ea1f2c13d8205057105f60c38f0680af27f423c8d3b10222fda009c01305da1a7434c869500ae001a08bc27503ca2f7455180f1867231041c0405785ae17942f1811700ae03c40b6908f21c62a545668cb50af219e42468ad101da3f4c7818761039a078c0f686f7016202d460188550b7105b65fc8d6481e305a45728aa301e22f7455d816c81e30ce431c40578bc6179408b850f00ae15bc076900121820fec16b80ed02fa3c9480080f103c23f4c78181ed18ea329c6088c97040231520f0c2d717f205362468a9480af143c0a7816900ae05341bb87b302db0b5c0b6884d1e4a337c870882d121505b616b816d091a2b340dccd610d1105b616b9199152a354c08e8c5c829b0d640a0833906e60eb45a883fb029a213416b8f2503c6337c12090e11d3617cc72b8c751c0a341406381b8829b05346578d6f042e130c0be8f25091a05b20bec3fb05ae30fc56683d882db0b5c8cc8a951cc60fd44fe414d921612344844057834e05a40af850f06b2424c5ee814d06720fec0a083771af610ec1208a5300ad05061c0856b081e2a8a08bc2d706b2213c580827503ca2f74551833907022d5c3de8ac50482095c11a843b1fb2015c08b814080af0b5c0af87b302fa0b5c0b680570227423c8718acd0af2044a02bcc751d2638c47468ea500ae289a0b6c16d05ae123461f8acd1ac23aa20b6c2d7152a275c3108e091c6a07a463d40ed904e2132009c2ed0d3a1a5400385e50bc6442c730801300371634424401380260b5c88581e1003606bc1da8a95159a32d40d0848d1ce6308a00dc1af0281004e73080130f76055c8768ffa80270b5c88581e11cc20e04216801300362b04331845501da045e84790e3152a2b342bc848d02270ba44ab40ed870210b421581410f66114a00dd10b1cc21632009d10b1cc2140c61b4007853e004c33f80070d46197416b800d099a006c34e8c510bb2103413390a9071d006e00386a305ae00341c582ed0726006c2d783ff08f22a52049ce071cd207b463c408187b615d203eca210e4e031200ecdc50f6a08e2003c29f00260074003869d0d3603e407e867f00fa024c3318f7f199612e485e867f00fa024c040872718a2099c80a40818cfe03e4562807d222e020407e878f0126198c7bf8f2d022e31440898267202618cc07683e0822f1334886840f224a1f7c77b411381fa3dfc796867f01263c945628c5104ce186c11b90130c6603b60b291248127198472180a71f1902065be90031ef6096413e827b014606a406c821b1cf501f603e80931c8501f63318f7f20dd001e00e80fd053e004c33f80070d3e1acc35a86cb1fea37c44a0878f1c86) (ReplayFast.packedGroup 6 0x14740718e51150509564268255001612bc3b686d9068620d22c3c29d207e001a2b0c26f12290abe5d581a1055d0d16137890484a7094c1a2450d896a114a248c26f05cd0fa61f48d2c891f27a44fd895e873743ec13a42e7a336220a10fc66714890266161851f0132087c2498586843f068429d821f01320eb42e3841f029e3cfc59f421f858602641d6860b083e123c31286230a7619d428f84fb043e2f0421a835903422d0c2a58a1f0efe100c200877117662eec7f482e707364152247c51f0cea3d2a10fc62120e2087c2e38a0f1789087e5e7916d178102662b0848f013214344f789e10cce087a247c2c309f618bc04c82c3091e27bc27d851f0cea18043108a4520e1123e04c82c30922123c55485618c2640d2247c0990c5213ec88f89a90846123c2f989ee813318a404c85610c263bb22b0d067017f188462440998c5218f416582c3092213ec28f80bf0846123c2f985610a8e1dfc3b88fe913ee20e462489e10132259205fc4fb034202fc4d646298c520b0c27d89b90c5f16dc318462989f618a44cf8423091e17cc4de46298c5226ec31a862f0c7118f630990208c730bd44d846358586124427d8a59034202fa317c2c309f6121c31786318efe29ca317c75d20f221ec2ff86f4892313ec24846299aee184e3f3870914e5154624985508bfb19fc3e445b78cce1bc22cac5e5163905460a8803904e9157e27e8a60899f142c8b991708947183c27e830f235905162258f750289091e3508faf169905ce30090330cda18840bb8bb50f8e34ac04a8a25048e140437281730c79128616590ac885717941a8441981f226721e8c2f508a50ece27984470a423abc62b87e10f1a1dc42678ab485c3419c17043af8d420eca1a8c7730abd065e2c58fa0826305ec09840ef832e03ba198c6030d750cbe30084a085d312a43c442e19e821652143ce1714850a0e14e8773000d08f630185fc83ff1be44fc4173819a0fc40ff414396362e6a02dc6051711014e6158b81075e2dfa024c31f085a2c4c258805305d2112c8218fb71bad00c60188173009203f4224829f051a016a024c0310092005407f8043007e050c0a49153019e0f442f78e0c8287012407f829f00620b8202dc4bd197501260b9912b0092050c70b86a300b624b414f404982e644ac14f805b1d6a0a7c0b9912b00621a8c15e828d009242bc434417380b60a7c34181730bde08f435190af01d6160c022823d02e617bc027805b0d460a7c85780310c5247744238ab1186a12f481b8d5918ce31f45ff423d82e617bc027805b0d460a7c85780fd220211ac23384690c62371c35991be82e7016c14f80311c2e1a8c0bc81d902e603f44774173806205e414f828d057631f41498847097a21ca0a4c619050a473411f405b853e00c42f6873d02f10126711803184ea385c83681e5053e184c0688031175e17bc15c828d05220afc050823d01d218cc02480fd01fe1f448a78ee48093079470b906d053e184c050827501a218cc018823d0c320afc0748baf0bde0ae4147828d052203540d683310092033c07c8287229e003c20c835080930cc41e88cd680630a7c13a8e170d4608c41038049057603a401885ef1fda17b419780430856128c080403184ea08c402482bb01d2079470b906d053e184c0508633040e034406a81ad042a016c0b98283066216dc584802f074a033c01883d11d7a3a3c6e68d0d190e3b0c0a48eb68b6f385c13a823100920aec074805b03ca0a7c0d6906d0c260344103817305060cc405086330d4600647308449025210641438295128e16763e78d4c850f32a41438683229d106600c84bd0eed0a0e13a81e5035a385c836861301a208c410380e900b605cc050863301fa45bc84b8147019e3ad43c28a5d100a26ba0b9ce1702e614447a3831882e705cc00c91911cc105ce421910480b7376c2d08f508093079470b906d053e184c05082750c66081c11880d101aa02e40d68291051a0a3c130841904ea08540f280490baa3f042eb4049a3760a1c2db803300b6012464f8c4b02e60fcc20e828288331a8c2f78fed0b3a17b420c86628c2740248b541ad83ca41b406c87bd035a409a2fac1e520ad177e2ef90688183188c83a4075818201d22f9c6210ac10ede1d683b68bb340f484b45c18c7a2e043d786470f6116e647d88ed072223322dbcce10b6b33940f48bea8b63238c7be80711bd916162c285a6828700a40a145ad8b420cda128c6210a2a186412840bf8926147c50440bd817a02fc6dc408b9bd2022c71b88528a1b18244f744f78cde30942db4345868a16cc36e874488fb143456b441b98f247246e143e99b6230521e7ce89195607b471043bf809e29748dd43a792ba2e544f0439f893e2b3212ec0a104ba2cd2130c2b704c10d5e891843486930a048ca431b882602da03ac3bf154a01d2157c109112909fe33386090d9d09462bd808915ce105c46a4083a092020c10a80211d9e094413f904901060854010881706360aba128c251010609bc40b8177053a22f204cc5df01310cb66ba8eca855f07e431086a50d520abc39887170c920cb2114c26f04510cb63f48afa86430e7c584413d88920b2423e85191431020e09e80831cea1b54350861921ea412218bc61921e9020e73a86d52092020c12b8a81062e4124041829d0a8a186427686a50636)))) (q (q (q (ReplayFast.packedGroup 6 0x364607810f047641b4099410f80c6017c607818f196633c42b483510e01036602e81391a8a043c5578213010a02bc030805f199e0364668410f80ba04e46854085827214ba02ec139015e04a40bf80850a620172042c06100be018c04f80b3026e33146bf8d8f057501760578139025205fc28a90f300c2017c031805d198a333c6bf8205191628a466882ff010a0b7406cc6c1199102168078ae51ad501760949123015e017c031805d056e08ec0d8810f0d36334c659811b19dd017686c805d014202d4143405d827602bc09c812900ba2c34021919080bb017409d808502fe14541e380d9050905fe879805d00ca017c0318bb719d6294c1038205026e098480a859f1a023474790816082cb34740b0c6c11a3104a60948139815e142409c813f02de2b9402e813f14a60184031805f198a081c19089730a122aec0b74139827202bc0b091971afd058602e86a102fe2f740b084e10d2646ca0b0c06500be34743108836827305844144129825221c409c852110cd05860308063102a200c4c5874f0e5e0a7415a87fe815f20a404480ae8273018442b887d09a621c2094c81500ca017c44c84af0e9e1dbc43740af902a12bc41b408180c20194031808103262b1409c8233015e05946ca40af83262b1411986cb17ba143c057806100c63ac40fd8f63208e04a473f83a9046202cc2b5802b02c2044425b8d931b220ebc69241fb8d96064c5ee8eb1158a08cc057806100c62a7c0fd84db09be2b5429681111a4a364c03180611b220ebc3b984b716260fec6cc8d9b08f230fc435885110da116426043af80c2018c1e58d9706b63034420811d108a36620fdc231034e07ea118c50f0d9615bc77b84b7079504e6365819317ba143c057805f00c604e46078fd91d621c0411884df19e22c2c659835188f62082118cfd91d621c04365805f00c63d8c8238e7f19ce33b42b5835b096e2114420413980be019409c8193158a33741188cf700be01940f68be28273064c56282310a1e018402f8139198e05bc660835116b6079c66143518352069c28786cb040a2d3c716856b096e114a09cc1930d962f742878139027e3d8c73f88c50d2e15aa09cc6cb03262f745ad82130272137c6458aaf16161f7c77b84011d62017c1d283011c7220cc1a88821075e2cec65f43af80be11ec68a86c119fd0d466718d230b66344a109cd0b1b5e3dda0c9c06500be018c35186a110fe064c57683af15ed064e43f8c3d0d421a8c044901b03260984109800d016a04a20c9c87f1f1201940318b0716ee1d1c86d8b7a81031b2c032805f00c6020443f901d15da2ddc80d8f3121b63bda040cac50d960d4422984b70326020424c83cd02be294a1a8c35108a50206287816901010d4628786cb0ee612dc0c9842d09320d442fc838103f60d0a0c9c6cb096e0a7428780f90a7a13ec0af85750ade13740c984df1f3514f66408a2289f7018402f816f199a2f5c19e811d19591376032805f1a2e335408f8be2875f36bc1d743ef87de21fa257c06500be018c44c8abd1585127649685e688cb119407e849c88cb19b42328af9115d12762328215095e0b0426e90f912fe12748c744dd9152457c45144af810612b63088bb488cb0724162861108ca13ec81987c10f1a12ae7fc89e8893310b450941cd8d46073206cc0d9086a1864463439ba33a179a194d0bf005d032606180c918d50906439824106510e4e1c9839a892b4364010448b966e3eac12b90588637063418d432b86561dea005c1e3001512260f180b51fd5108e19e904b0add0ef62f28ada86870ddc8a243319e4a213c11c432b881e1eec2f18f2e8653301c08f8d3485d712a421184dc84ef0b2c5ac41bd807a1ccc5104175837a05d402787dc82eb013c1948175234206f42568277131a0bac24280fd22ce455c70b91a9099d06f60de83298932275a0dec32b042a2634194850b0af6465414084850cca19b48198621162e1f043df80950f1a3e4c1988185037a3ae2195c175124205d44c683290a16180c2428bb50932199433690330c423d7c3e087bf012a24043c682a306610ca60ba86870652248449a43298af6180c0ba866d20662ed43108b4b0f821f1c1948f930dca09441de8a3886532374343898d05d6121416282c3126a12ac70b80cf23520c62175c98d05d60bbe07e80ce85d7263424284ad15e209da0bac175131909de24c89a282eb03f413b834305d60cac24582ef065619c434587c10f1a3fe42bd87c70dca1a1c46084ed02ea1dac30c888685df29ac27a88d685d7126413b86a905d60bbc27a84ad10c221940b942ef84ee0bac1a182ef11b613cc46183290092118630c9178868709dc24c834300f2237a1a1c4f500f229fa195d1c5119d0bae47084f5150509de242868706860bac2448aeb04ee118424a8a8f11c20cac2808a3c88c326a445f832b22b509de242868706860bac2448aeb060a1a9433690330f821e342c98577093209da175c343090a0bac3368b4b060a2bac4a142eb8686250c2428aeb06521404175832b14290d0e24c8485095e135213bc6a5232a2d2c230827715210bbe1a182ef068612143438741010612be57880ce868703f404142ef85de28943108a9885df14f48cf40e381c60fdc0cf8a9881c7199434787c101c61c3c1a182c5173e181c177434396de24e2071c3bb0a3e) (ReplayFast.packedGroup 6 0x3c2f78fed009e185c8ee82751679010e004829d007a005455580c5008601447f686b30d6e059c0228c5e80a3002400a80c5155600f414e8fed0d661adc0b38897008b17bc0278e2523b9010e0048015053a010c0628aab001a3fb42f785f50c2e013c8ee889718c1010e0048015018a2aac14e835f06ba00347f685ef0bea185c02791dd18cd00f6357829d00123fb416c4023807a002400a8aab053a00f400480150046031201ec29d097d008e21a800da34a17ba004c009002a008c341803d0b060a741478293001a42bc3a8804f006245d4235884904ae20fc58483790c3d00f6021803c801b19748508f1f0019010e14e85ee807b008c14e8015032e1a0c004889d0526175c022803d202a029c021404580460a74341889d0ea230a2011c29d00120a4c00480230bd20b6400a82970ea21e3c614833501fa00f41ea879701a61b34214843104e605e2011c00900460a7414983be80470a742f64009853a008c2f68023053a005434180510142433c0ec85bd0011010e3a8807c8013010c2f7909323a200240bf8ac10089028614e8683051a00c42f790070b06402c2ee407da12e1e3a028c275002a008c03e80f301fa010c341829d00a21d443c7804f006220fc584902d055a187a028c65f1db20144867407d80861a0c14e827500fa470c7a18101009e160c56091dd02a101f6021868301ee11ac028829b17b63b6449640518d0607642de8c951d0e198a014ce5905ce11946214023802a008c341819705b21d440218ccb01fa11bc84b809b014a06ac1204023804611bc1158023853a005401e802305220a340c8802901fa2f6c02180f7133a0bdc32e807c805344ec78d8a8b042e198a011c015007a0a74094829b0cae19640288025005200b40fd818f01fa028405a802300f9014601e80510323211c725405181fa014418c824118361e7c0bc418f804a00b40fd81c701fa01f47e68031041d01f619a83d500f904a600a803d052a04a40ef8025005a070c0fd846b2276198c78d800c82532d9439e82950086005401e829d014e02c405a825903aa42843a88b09212e00bc0698afd10861f14423812901d6226c4a7804f19be14e47be8ee680fb1f3412040238b4210da00ac07d042608c400a82f1031e0644373804319350056178818f03221b9c011801520ba1ccc8358779016a028c803829b0b9643a414e912d066e211c25e9069055641320c8c6e7048e0a6c8038190846301f40738230842701f4014821304634174059811084570a7425e4213a0ba063c17886e7200e0a6c0ec835283f700a400b85ad2169063e14e803080fb01f4016802b004e0bec00c82f903f600344968355016a077c051818f04f605e20c7c07d05f207ec006818f0f9d07ee03e82f905222a2c3e7407d80fa02cc1a7407d80fa0a741a780b500620b6a0c9c50f0ad501f637384cd069e0d4c00680b3032601f42e285bb1641064e1a780b30fae0a7425e84cd001a0d4c373829b08ce17420c8c38f1515063e34085c30bd905fe30b803906cd05960d089da82c312546f5413984de2432099ce41074904ae17c83010bb904a61e38fb4821f39c48d185ec8193130c899806302560b0c27a89f113b213443b7827e80c7467407e8063170e385c42c87fb0fde21e442d880f1019018e19280fd233a03fc07b8063133a196c32f844b08d2119c6f7824b1652169c83e83fb14ba29244fa86b30ce603240a08417021e3d2c2d8826f04ea33f2087cf7d1e95032683e8a9b0a5e3ba470f8d23179e24d41139070817b2a6c2978e59035e477413a8db680c70c9458980c915361414064851909c60e2c1928b1301fa4674563824b20fa2a4c03189f514ba16042fb8ae9017a266a064c0f701fe26741928b1301fa467406486a10666092c2b883fb14ba1a1414883931cb206bc8ee8dba81930c9458980fd11ea03fc4ce919d0a5e03245638e29049646d41d4907d07f629742b891131db62f3c3358ee30b7241c4162892681930c94589852f01fa23d48ce802d019227d43398ac720fa0fec52e8bcf211a224c83840c9864a0d2c1708302817b467412583fb23ba09d452e8b8e815f19a43c34085972a1e6437b8f930fca4202032c863040217ec37290b280c73c4c42f902480c3032405e8cd880bf1804368405d80ca018c02e87c11f26021202ed03300ca018c02e87230dbe021202ec05d00c21fcc162805f00c61834137822a80c3018403280af0f4e1c1c08784d71041043e087882480bb01743f5410f821e20dc40a805d0fd61404302883d07de019402f80631586188425787a710521bec365850307820f0c7128821082e1074422882f0cea15ac2bd87a0821f20f402e83ef00ca018c283861915ae20a441b8ac30df21f9481a882081b312c41ca408195a603e41038ed31a95017641e808100ba008414e805d00c21fcc40188290ffe0b0415887170fd23d7441040af80ca018c042cac3106d017608780af01b2294c02f806500c633ac02e80851a021d2c0c8408580ca036402f80af010a04a468e4085815e017c03280d900ba294c0878139031e32e40428d19104211ec687813300be0194031829919d504ce02f80650b7e346a094c08502c1043e09c805d015e0364042805f00ca02d4529818f197234648068d01021e10441a88d0e821f019402f816481b3021402e8139015e)) (q (ReplayFast.packedGroup 6 0x46a401b8165114d00de06081db01ca0b5c0038773001a14bc0d785e305da12d46f18de11a6a370c23b8a94801b00dc0ed80e5000e1dcc060806f075a08540a388a7010618240758823001a276a072c0c1006e25744ef80db8c1209dc0f3897c81830a740ed4037806e2772037c03713ba076c14e806f028e228413f86db074e277a037c1db000e1dcc2e689b5000e076c33381470c1e1b443d6877313b636fc4f0400d8cce1aac38586bd0ebe1cb438181a1093e23240ad89510e3e251409281210c8a05740c18311060e194c22287430dde1bac7e3800d00b23e1c0e7813505960a22003c009000d00de06d8617176200dc6ed919d1c1e2b1c062800901fe474423583a914f20a7c0e6869516bd00de06d80c1028e01bc01b89952222179446c8a6d13ea2974550866900be180448e87ad03ea039431f403780de00dc0d58191036f002414f419181b600e430b847d114e0ba44ed406f832206dc0d5800903be03ac0a380db136a19a420e83090abe0f14135806f22a5076e06089e2836f077c0db81da83bf18043058a4683b703040a88a6c836f036c0c880c1028e19a435e875f036e17944768537150906de30b85a9060a131423140db8182051c06d81db127e018c30688d914da19a435e88f30ebe27d40db830514a9076e06d81470bca0bd40ed9067125641fc041852f03be19a45328bcc83bf077c4ea88f31265077e36887e103be2a5c81a8a9c83bf2234479893883b7036c17a8147124a229c0a88537139d06463908a2b0a02234206dc0c108a6278a060c191028e030483f8bb48183076c0c880db03be070c83380c083bf076c0c888e711a601240e140db83b606448ca800901b611940248a6683b722840ed81471769076e0c881470d4a19b452f860d123d06460c8860903b506460ed81910252277a0c8c0cf232a051c5da84ed0322299c096c009085a186413386830962133c28b8f75063e076432f812d0369076e02789dc8323013c4ee81470c1240bc5da40db87ee22140248886818341fc06d826f033e030454e414783b627740c8814713c5064681981df0cda3d7c4f04147853a076c4ee81df0d4e445c4ae89e10cee18840c887291ff2469c0fa8bdf190a0b247c982bb0f5a051c31f90831899079e4ae808513c1076e0ed81df92fa0b0c45341db93c2013c8a381db0bbe278a0edc04f0d4e278c14e89df010a257206dc93d01b624ea0eac3b7230906060318008828b094432640c9811218642168ae303020794142409981fa22c406489eb01322762064c0fd11620a8425880c9028a278a0e9c6a3158a00820d5c4530355014e2bd8052838f05d400f41c3801246520d5c009232a26ba0cbc62103231e8c3f18f9d1f61063e0fa891c82ff13d436841738ea20f9a0b3c31f07c1042e0dc89d5087a3aaa069c3bb0e1d03362f2903e818f0544021c9cd009e00564e389c102a227343388015136240cc3e386e50f823e4c4e58b4b0af60cba00ac151139a40cc3e380150c32013c4e38795139500de00480ea802b054406989c71212183406680eb050220644e690330f821f1c3df878d0e361b943b3800904de0d6425c81c90b32190c33686270c4a3c3c0f781f30c9e15f42bf80c7006e094c0e987151ffe270402180150a4e042c24140d382a2013c4e640cd81d6034c0b34011819a0fc400840d381a603ac0948167853a27320a8c29d01d504a631185790c1213dc06081e71f4d045628e8eae81d7045422981510252273407589c10bca059c36589c50d66256477687e30e6a05cc7fa89c882cf04a44e680eb0bca25644e0867d103605440b38773096e40fc4e4865916b244e41648acd1362182c0bf87e50d86146429089c30a06112474c856b1de20fb420b91870b8105fe37b8173972a272a0b3c1510252273407589c112b2020c4e2851f1dda1f943f386e50e12059c24288750a9226c40d086e31146418c4bc41678bca1a7c32c91391195054631089ca8253013c075c0eb022b46544e640eb81d627243b989c50bc625644e0851f0dc604244bc8195222e362c253834d0826175a080cea70a82370a075c9c70c1225645ac8acd010a272a069c04f138d031618e8584814314848cc407d8c2a394a02ec05d02e5014602e8df2808b0174294404380ba18aa01ec05d0229008e02e905e803b017438e401580ba3f6a008c05d0df9003602e862c8013002414e800d009e17ba007c0e30a5e377a004c009053a26ba006c009001a0a7423a400d853a003407e84bd108e392c70c8ca50526076c0f682411e4e3a12006c009001a0a7401889af019e0b641f190930d06003c84b81d90b1641ba007c6192216371401f810101ce03ac00781bf02f2097c875400f9b8a36940f2906d0dda007414d400d853a002413a8345135e013c6ff89a903922412004c01500120a74011803d0086003c0088563008a00340b38051019e03f425e405187f617b452e83ce801b059c1ed83c914823c2c006803100a2082c0bc405187f617ac1e98914808b00f40218023001e00440b38563053a002400a804508520f6c1e48f0b001a00c41bc8197044201442c4807d07a61fe484b84bc80fb17240bc40518d063d148a585d2808b1a0c01e80430046003c008829d002a00c40228c53097901160b3858b0b12160c30d85ef0e9230645848dad046d003e14e8009002a) (ReplayFast.packedGroup 6 0x275c3ca870d0ec21e0c28388a50d522eac17581ab001e031c24f8e5d08be3db420b843f0a322b9c0ac84e480c7003c0414049809226cc01c89d3004e018c03c8c050ee614640dd89d480f301244d98063001e00e44e986090cce020c35e86bf0e5201e448590c313ad01e630c879513ad018e2298026809300e44e980270092274422980270cce1dcc4ea829d0c4602ac4ad867b018e1cd407e8cf31149012620f84f90072274c30486670d7e1b9485b89d68073009c1e8802713ae1884300881d018e19a400989b309fa080437c86e5007227542ef8283233243344e8403980be1f843108601213a086c69388b716a6315c126838d1b6610840c280448027009c4eb86210c2a004c12b890b03a625ec01c89d5065a12e201cd06708a5009e4ec8687004e40cc3e08f93009e274c02480c7129619b456789b30072242c11e89d68073072401c4061828a275a024c0fd004d00e63c680488027275c31080610072177c14e837d07f606bc4e880131756379a030c0c70cd2135445282111215009e02788a50d0e01844a5868f0f82031c26a875d0e3e19b4346800d13a62ee4187890b13663ab436680610cda009a030c34912b6002402ac00f019d01267fc89d6804f1a1c45280c709aa252c346868f001a1f043e3875d0dca1c7c013804f13a5009e2818bb9061e242c4d986190ed6275a007c31f001e009c88f8f15096a113407e82ed00aa30140d780630bfa1acc02482d700c2003c01382f5223e12d407e8055180a0c7c78a844d00c617f43598049010e0bb4006807d00f1021e16b81af1512310c8718dc080fb25343fb8109172501e6013911f001a147401384b500aa301488f800d09de199c18f80fd00c6178c30481af001e0bb478a844d0bfa1acc024814b05ae066c2888fa922de198432d843f1e2e0e2c1ef84271572075c12e817880c7009c25a8055180a003c18f82ed01fa447c0068f15089a10fc17a8063009217fc30c9003205e01e4043866701161b4c3678f1700fa1c1c3848efb07163c14093880b0576410c1648167082e152c7b3827c8117460c8c5808522c5021e0d78c4307b236da03ec00f004e0bd488f84b501fa0154602831f1e2a11341768063009217fc30c865b0d661a7c81780792006445c21f800d0d0e115c1ac86671e2e0e2c40590430686095203cc00d01a62a24333851d1aa21af439a848e80c70034031851d05ae06bc03c83b5152a06842498dde80f306bc29f8dc1082e310c08a827c80c70b5c0d78061996a05b202ac02701fa12d488f85110a5e09a4365842d2081012607f85111f52425c8d4808a8077359c6e0811918ed00a607e807900c5009e14f800f863e0eb4013842f085a012413a8055001e1a845c38af10896447c1ba837f01fa03fc07b8333125a06bc821802917e223a41fd8dd319b201846dc8dcd1a6a379c01d83d9233209241fe8465020d003e14e8027085a012407e80bd00aa00a40d7839700fa05d4007407d81ee03fc297848506fe119c03e892d01b620fa03ec52f01b623a202ac027063e37bc1bf90948093009c21680fd233a0a740d786190d9a45641cb8c431f1645e472c4027804e186418f8511009223ac0718383096a0e6a024c0270c320ec40438511063e3ea40da8b0d20ce0124096807d096a015203ecf410701015629780f7001a119c4969019075605541a38415035e2a6c54480d307320e5c819859102a605fc3e04049804e1864288831f1f521a842258a110bb1009e0138049223e112c5c386a1158e03f407f80f704ea06bc014892d0bce36ac7dc8db8804f009c02a861510b20c7c28881e12326474a02ac027053a032c024831f00aa01b47a082030706179c57280fd00520e5c816909680ab009c14e831f0a220f7c0b386af00aa01f4024827501fa06bc014809703b2304a04bc06722dd01f603385d880ab0c7c0b38027053a179c1c18157014603aa013c0270c2a0312013c0271f6e113414e80cb063e14441ac807d07be0e2c7a083010706179c2d5868302561564149866320323fcc02a83ab03fa025c12785ae80fb113400c802b005a0a7418f86af165e179c1c1807d052a454203ec6af1fb9009e22680190056009c14e831f0a220ec403e83e10d5e3d0424e838281970c7c28880cb1e2a12d4340865f168a0f7c35985fd07f5032e065831f0a2204e41d8807d07c21abc2f3840d19d2080a09cc57301d703f482140cb863e0e241c184671e8208740b383d700ce00fc065892d07f5038e18f851106ea434a024c7190091036e0718de2819b141c006c00d08a603aa006c0eb01b60bd44e78151001a276c106862113c1003607580db05ea05444e785e5001a143c36580cd096e1a044ae8423091a04246c340db81d604e43b989df13ba0a7406d895c8273273c4ed852f13ba03ac14e84930a3e0034075895d02121b8c4be86a3032a361425a869b0d2e05445df89b506720c3c6b84135895206aa075c9e3009e277409a800d01fa03aa09ac9e30cda04d481987c11f26003411e89e0826b278c09c817713c1036607d80d880eb01d411640eb93c6031c55f89b481cb09ac14240c19d8203cc30b81b7132a468c10390910e7a0cc2037c41d035500de18681aa801b00340ed8007114e03942f1877302ca06bc13a81391b710036037861917a6076c00380e50ee601bc00684b50632))) (q (q (ReplayFast.packedGroup 6 0xd740d5416586da06aa0aec33f0355056e2618454801b1394006415989ce00320aac4e90019054e1d0800c82a314ac006413f827e00320a5c45100190526284800c828f141400641458a0600320a1c601216d01e64c280788183385c0604133880204ca014c2f5005104f6277851a82730c04763412d872214840a1406589fa0192095cb1f1d7104a681a803c808704a4021800f036d04a602385010045010e01184ff0085045675184791ad104461f28d7908ee3b42087c30b0355041e0de81aa820b147411140eb90960032000c00113e1039600081808133000404c40e38002122a070c0011cb1036e00089f481a7000447440cf800239b2064c00115d10316000864a817b000468340b980023bba04bc00123b902560008a5c810300045c1407b80022cda03ac001107d01760008a6280ab000454640518002261a027c00113d5012e0008a348093000451f4047800226fa022c00114a100f600089f6806700044b3402b8002245a011c0011161007e0008305061e27c44ca89371d82043a00cc0010c9a418c4f8401588960032008c6a30cc5001613789128003013c0e1800100220152000c001002200648ab81f702ea2e7c00c800509fe24bc0cf8a76800b006447b819f111d000600890330f820004002801911ee29dc3ae80191a81001600880c48003001415090330f7e3bec3e386e50cda085484481770c0242dc57d827104da0fc40c2800106920b42000d0330f8e1c6c00c8000800b00440e183590032459c00c88ab10560172000c7370e721c4c01e804b008e000400281cb03e1004600c801107b200640bb89ee8023004400c801f13dd004639f90330f7e3bec3e386e50f823e4c3ae80190022130c07e866d027a00ac4f7882b137200540bb8dbf216e2bec844826d094a13f413883f1059a2d9c0118045054a262443d82e515850046006873f042a40cc3df8efb0f8e1b943e18019029e199401982a101fa28bc35e89ef10560b1c8448177216e148c13680108067003400c80fd145e1cfc81987c10032199401589ef1372005431082a6805700644c0401f81ca05da00cc019019e03f48ca8019018e00ac0678abf003e00cc278800d212602044bb4033803e006481987c1018e00ac0678abf0eba03e484980f3094a117c070843f001a1a84040892d0252263a015c0c720661efc77d87c11f261f0c00c858f0cca1cfc3368abf137a00ac35e8afb054a3ec2015d0330f8219b43df8efb1f26116c57d82a91f6100668ca80330386007c00c802b005a003c30c81491cc21e4c04481ad1b8900ce0198461003d00ce8ca80490386003c00f90330f7e3bec34380332216014403d8075001a19b434689ca80f7070c007801f0d0e1b34756800d13d2254c06340758a0e0c8c01782bd15923afa028c687003e465481987c103860124019800f22fe014435288af20f2272a028c7c122fe16da019c3590c320eb410a858f029e145404480f900a214ec2168f2b00c603243508ead01e60e74017823f1596465c139906d16b605bc05c8557022240f42f38b471c8e16d4019807b0de61b5c21283f32375018e81480f3005d014630c85a501122b2c14283170d42025c5458d0b0361012600f861917a5009e271800c803f012402890330f8e1b943e087250f1a009c0a7801f0d0e070c1ac800f12961664232853b0c2209bc21981c9017a2ab2028c04908ca14ec03a4049809214ec0e1801f0b1e07dc0698063176901260e18359003e1fc481980750f8e1efc1d686e51df6012406d827101c63f841228525084a1d5413680510129038e310856081b705dc48a40d3803e11944879033120e23943e04075804e034c07e90330f8e1b943e087250f1a009c0a7801f03860d6406384a3120e09bc21984a50c4a07242cc80751559034e2c781f6804f070c02a90330f821e340138883218622ba013d0330f82009c06384ff01a6041447f40d3803e12b2013c1c7004d0316067800f0385009e06280268197217c0064027804e40cc06580c709fe22243388f5f1121032e00f8d7c804f031c00f861120661f0483c90330cda3d7c457401f803e009c0948982804f032c00f918f094a443c8ca90330f82128c74a85150cda1d7435480f901e61a3422f800d087e1a847cb892c803f007c35480cb230e1a1c37f8026803f032c343894b003d032e0e1800f01fa0752062c1c3001e0bba05ec62500e902ae18481aa812f1ac435786a31b8a30f40b7408b99b612347c740818a1204fc56984490a8a286410280810a56264c53a9008810f18741064085a04e3bd203cc617040e06cc848406195560e040d5401393ae01844e9804900f2004c4d980270af6188426481ab00fa274420f9085046a071400680c7060a1434575407d8fee1a9c013829d0ee601f203cc06113a6004c4d98049004e275c2bd8621099206ac07e80c7061e08d419d90d10486107c006878b03ea274477d8ad30ee625ec4ea82a5174d018603080490d4e009c4eb80790fee177c14e807d93aa02144ad407980c2009c2ca845280c30124353802712164624160897b13ae00848cc862113fe0a0c4ea401380c2274c563801280c30124030897b0fee0b04485825113ad018602480610c9a4622030c04900c21a8c013837d13a201e429783dd037627540d78bab1bc6178c22940798d46009c1be89d10c32) (ReplayFast.packedGroup 6 0x428881470a26001c2348023216209d434a86b10a1606bc35a85fd053a03dc07f8aa31fba02cc6e88b5f20e60aec2a9402388e211cc35b8aff1ee63e7c0118dad188208fa013c00105ea10d2011c00108e61ad4011869f0cfe0e240834023800e00042398f731f3e1ac435a85fd004e0234051806102ae0bf40118000804f000423986b50bfa1ac460f81e500c2055c17e80238d2a198a004c0010d3e19fc083400180120004072829e803f01a40364001804e008c00080fd001100060158001003e009e004800f000d008e01880010012011c0288099021e01bc0e2803c803f008c2cd8046803300540134011891a24641f54009807a188400880230032011c0638669008600dc0048031042200aa004c6210046010c067805100be1afc5b887ad0066002431f86f904d6025c30c8fd70002265406d8931037d0066063801f007a00dc00886210cd2010c0288023006200ac06480131a7219d4220875f16ea012c16482b903ea006200fc03d006e0044310866900860a84067805f0f5a1f842508033001200640fc802d0055006610086f90c4219a47d8909d0002036c4ca802b012e0192008c0c70032011c01b801f04021b9427e8011005619a414f8009007a00b631080530c7e000413589950c2e08e40c780da803f0044015829f001201fc0288019008e031c03a8013129600f422084fd140a00044ca80f301b6007c2c08655054620c2008c29f0022031c00c804709fa19a401680370172014405782010da21c5c37c87e1007a18840fc8f1116f217ec0d186510716146402e82b28033006414f8037001200f402480db012a0fec027809704ea034c5c8803f07162172027c25704a20002024c03d0012419c0008251007a08a401540198032014201fc615224e43d200cc019009100de300803c801b0554802800c806300c403c8001007a15ec03d829f0012003c0098675032e1ca42c98305006e050c023841f025a032c02740378f5a1eac7c98efb025500c603c803f0062018c000803d0af601ec063808f0e52164c03e8036806300fc03c8001007a15ec03d86670062010c35f86cf0df23bec04e812a807f00fc031c079007a000406680631dfe1e343d680471b7e013a031c063018d00fe04f8e1700f2000401e857b00f600c47c980091d7207d415f90df0572409c0428f3701d235ec16486b3007e08dc1358f270d92146450d409f80f2000401e857b00f6199c01880430fc2031c04f86bf0df204ac33a8012813f002403ec0310046000403e867519b61d7c0cb4079853e385c01e8617001202144ca81f501b6025403c82c91f2a427203cc009132a01e415d80e92346196421d408f811e00ca008c0110011023e33b81968103437c83982be80ab2f4c445802e8097031c42380ab08b900b6287804f0a2a0524023908500790046018804900320154010808f007a17fc70b80f9053e025c13a9039002204fc15d80f305920b4c148899d005a02dc0a880e107163ac480985dd009500b60d4857305aa0254040401180aa00c470b829f005203e404f82bb01e640dc148899d005a056c008409f9616015414f8031012e09d481c81790bc20fec04a815f18da357c08c8dba80930a7c04f82bb059203f4063804909e2004c29086750eb21b1a04fc09f0276385c20c8054813f012407e80c700aa00f407180090c8243543b0875b03fe036a036c06d02a9023e04f81a7026e32da02dc08f0add015602d803100a9016e018805b0c36012202dc047002600f41c884f3000215ec70587750df2016c0fa8596811f0bcc3ea40198d6600c400c407f806200aa02ac64d0001012609f8e1700620124330865916b9012602480550d46052435c807f01c215740b782bb057e12ec06880310ab21a8c0a486b90aba15547fb80ec81031ff4700407f8092015435181490d7200c4040800d04f215740b782bf011e01fc59982ba8103012402a81490062052c15f9037074a08242d1807f132600040b78b630b4d0156351803101660544070838b0812103415d8aef007a038c81b82c9205a012e80b80da809300c4010404584662e12018c03d018200042bd8031027e049c0228e17033e03f404086210dc2011a018c0451c2e012407d80f5065200b406c80308093011470b819f0092015405e804b007902f6060800100c70c3c0234055818202f400082bf03ea00f42bd909b0f461ca477f4049808a385c28782bb01f203cc15f8329040a052c0aa800d02a606644c98a75169101166da8045029204fc3668f1d0576030400080c5008a052409f86a305920124119816f1e0e062c02a8a2d01c1015601e838b202e036c3418f5b218d012609f82be808b018c0ac803d009201140968054809300f406080010af6421402481290fc23e4c85d8eb882b3013c28e812702b2134c01e415989de14740938db5009204a481884d081c304fc0a48158819b1a8c3668f29019a45640318619007a18043108173000203840d78031053e265406d81b3101227fa0b9c7950ec2013c59280c6811303a483940639c2e1a8c30c851501123f7c07c806302e61a4c366419f8112186407980f9205200bc189803080bb049c0ac404b809604b402e419b9bba374c0c08c26804f051c013419186b606aa0c2c3610355060e1af81aa83030d8c0d5417f86ca06aa0bbc369035505d61b581aa82cf)) (q (ReplayFast.packedGroup 6 0x3c01480470d5a01fc03e807500b2018428b8663002a0e8c23580fd008200c4792806d09b2378c1dc802680db09d411082e68063136413a80351f32310c01882e680c3001c1a5800f008e01fc03a86b301fa145c84b801714f23c9411740578c422592027c06b006a18dc131829901e20c6c2038c1b00fa064a013c51d0ef9003618a8035001a055c29987bb013e2b92006c007062a11ac027800f001200340af87df004e012e023804a809f001c00783150052013c7c0800f00ae01cc3d980d7031200d41fd80fd02fa1e940f180ba80af026424d404f86f603f40d7804f013d00d601a8065000d00e6171811700ae02b201ac047006a00e42b2822506ea2b9474080a303ba18cc2c58090806b018401c8485033a00040d7809500da13b428985150292058c02380c9057603544b78e95083e00d206ac21f018e035422189b715b2279206ac9230a3a2f0a036c04700d9028e0388fbe80db025400081af01463c9403c816901923a047ac806d0125028e0008ae5035e3a046f8863300e2390c2ea40958072014c01c8001035e2b94740806100b201c402380c90146025406a833902d218cc2ce8001035e01c457280f91d0211b4319816b01e637c458482370382453a06ac0711f05025604a81cc81472c348508bdc812b04e460e4061807201840008e8115ca001c05186b70c6637c404a83711fa9018603880af035d00e601c8071010a01f435981af08da05a411f4039807201c4042807d007b03f40d74039818e01c4042807d00723a047ac8047007a09bc7428487002500f67408f590192127c01e90e11d4500f688b84c6807301c4042807d0106011c4e280c9121e00e44b78027057500e6038808500fa183433486b30d7a1ca43af803913ca072425540399fce20ec01c403780c2017401b803c81a7018402e838281a3031c05f820c819f466428f90c4819b14642908145019701f42b740c98eae1f6205dc2d70175031606480c502ca061463840c998e63a440bf8e9a818b31d40c08e928177042c8478a9502223b5204ed0d90176125430d8431013900f601e8ebc8183103c05ec00902ae1d8c22684728063072401840018506000205dc1d3000102e62ef8000816f0cac00040b58bfa0002057c587000102ae215800081473f3c00040a186fa000204fd129000102768228000813340fc00040978ee6000204acc7f000102466288000811f17c4000408d896e0002042c69f000101fe34c800080fb1b2c000407b8d2a000203ac693000101ce340800080e319fc000406f896a0002032c5e30001018e2f2800080bb1a7400040598d360002021c4b3000100d6021806300ba00d408c80650a76020c023806300b201c43ae877f0a8e017e28f8a9480b313ac009403580020fe4031805f0a76020c2a6877f0f021d743818121024a01bc0388e9b173213ac7018dbd0d3600d40d787df029e05ac0b48d9d0d72340c0bd80dd0bfe02ec0b8822700e61bbc3758fc700b204340978105026101c60238acd171a2a52037c0790576009c06f8da680db0884870406380da018c03780010d460b7c70a406f800201b403180790d460b7c723406d80be011c037813480c7011c1cf405f8002011c16b80790d46001c164806305be05e42a181991671010e000804700be01c403a806d05ae1d5c0ca817d00861a74739805c8087010c76f406d80ea01b474f40758002011c03a8079808e445a037c06f18e501d616b8e9b0d3a3a7a038c00700020b2402380711e4a0ae465a84b70ee6384c4278e7d03da0172038c06d1f65010e023819502fa010a036c0010d3a269a02fc05f00d901be037800080c70004023806318e601be70181ed03d239947178e9f0bc6213a031c04705ae1d5c0be405f808e047408d8c2100de017c16b875700c501be0238c3300de445c0be8c4501aa153a037c047029a2b32036c00700de00040368047067a01946b18d3d180232d40f681e90ee6355c4278d4680df01b4242804700ca01bc0738fcb0f5241b42b68cb518e6380c0f68e6480df34cc08f8c0080cb011c032406d808e0b5c032d117032a351c69e81e91801018e023811d023605f4610405f823a31ca02ec001193e1a7464e403f8166028c05a8405007d014e2868000808b144c00a813f01d6055415f840b15760112028c0090e662f42027cc1b031a1f52025c0010d9612d400482f5001e385c78e8b270c36081c8ea825b046d012600086170d96001c25b83bc808f0a7400040438002404434e8c9f0232360a01fce2d003100de01b8c870322324201ececd0306327a01bc17703023aca019c13f057500ae015803318e205d4749403382ce060c63a402b9d1a31bc0bf8e8a804f057c0d74023892612344e2400980021ad4288850b0a26051c015869f0cb619ac33f868109b206bc0118009004e45340488407006600dc2908de2806f27543118de6806700cc00940098d6a00ac0048471071100ce13e8623188609f417386670af2148422384d90066124c15782188067111c4db88a912be01c408487b9197a06544bf403184ea37fc0508e1c805b248c8cc83d90cce00b48c283b322c500b6248826f121e241c20f813c8057000423885130a1606bc00386b50bfa14443588469004609d4015806100ee45343eb8f7101d900ae00086950d6a001c2fe86b100561f5c0598aa28057) (q (ReplayFast.packedGroup 6 0x4402e80008023001c00883fb000e00646238017191a004465385b30c4227ca00cc007008e004403c8265132e006200bc007008e0ffc0088489001a001c008801b13da011c00783ff00020dcc641830f1376213413a83f503ca41b45808017014214d4881401b800e311c023801103a2015c6538b011099006663a8ca70c46423a006c00d000d002600480d08023004405a401780223ca200ac011177d004e5ee801180fe0002006c0630001002e0048017018d00060068001001601e48dd400d817e002e0058001000e025c05c8047001a2794007849f002627bc3008010801f0024063400d8012031c3048001000e025c023800d001e004c008c0090106083428f8b031172188402b8b11059200440198f8a801f00240008007012e020c0098675171a1d7c0cb89e8801b002401180128003001c023800d0002003c00a8017891a004a00ac00905ae2b341fd8c3f1d55003e006800b015e195c0508049011a000402382d71d460024089400d8012031c0068047001e004c10686212045003e00480c71606004a006c04705ae32d44af8b5913ce00d4049841b20da3f2a005c007008e09d4005808d001a3a141768d5d023a31aa006c009000e002c04b808d008e006c8cc8005091a188c77589971c95002e0048275008e002c04180c7001a431400980cf0882083402b863b0aa10036023800d001e2582006c047001a23f4007c2ed1862004a006c1c91bfd002e00380090026031c246844104ea011c33a800b11fa04240078b8d0eb61cac3b3828b08fe23fc28f8079121e0234263400b8012004c0638275008e183400a826f001a002c5c691610ec201e43728b1512c601c404b85830baa021c4af4015801218340098675018e12342208109001e002c5c682c50eb61d9477d87670e0a11fc24081210246147c2928527009a030c0d28711003a0b3c31386c4801f0024276808300fa02342118d86801b002404180ab00020fec00686231d1100360048083000214ec00684fd12d9003600489c5000225c2005c441091a2da2004c0270012023c0034009800e03f4004804b001500260038019002e0054005802700de00240428473213e01cc18a800d001e4482006c01700de00242398315004e00540428073213e0064005800d001f02a40598dd102c2022400a806f004e02140398dd10576002a006c00d00de009c00a808500e6003c005807715dd003600b806f001211cc18a8027002a0214039909f001e00a400c800d001601a4074802f00ee10e483987570139006600a801f003233d4003806f070a0c540998386803f007c00680150042103c01f8413004a066c009827d02ba188c76b4025802a01bc5054021894e002a00fc00b004e1f4c0228020801b002c0138035003e0034021806f15ca0d5c1aa846f006d003600f8513002e003200fc017003e0094006c473001a001a012c043035d007e28581ae802f009c00a865b00a6021200ac01708d601740048025003e002c351807b000e005418a804700f230d484b8b5f04b603b2012c007002e01ec07e846b062a002c3518e17212e03dc5af8080802f01740048473000e003c014800b004e3c7403c8e1701fe2dcc30d4015800e009c047805d001201ec00586a3001a11cc226801501a605045728156802b01740048007001a11cc226844f001e00a4005802701ae061c00a8017004a0ca430d9114802b001c02e8009001a035c0c38473001600543a982ba802b002c70b84ca8017011c005853b007a002c29d8027000e00a4047806f001e002401584d9002a11cc182802d0062438c84789570c1e188c77687e10f1a3f92016c00705da0b5c54a806f02d900ae003806f0012002c16b802d007214fc01585cf0a3a005201cc02d00be002a016c00705ae002c03782ed00762a542498ddf1b0a03f4157402b82023a8a005c007005632d401c804300160bb4120400b80562a54013808f196a142c01c802d0086032c02885cf002a03bc02d80b120da002a01cc02b196a010c2858a95004e00d419e8007001a11cc32d865f089a021407e81410f4a1e74876800a8057004c16b80390056001c176800f00de01041bb85c7037101060378009004e021432d847306de045474b402b85ae142c021804101960144015805506f6001a02ac0431d2e0bb408a402b8086142c16b8041019601440138aff05da005402d80b10f7a002c0218027011e00aa028c043004e159c05b844d15fd010602180350ab60cf40dc8403017900e60188039008600d428580270ad60304003800d01a500e601882d700a600d419e8039001a01440624039801200d4239801515ca136405e81b880630b5c02982ed02d900b6013850b008615d2013c00700fe0164013838500b201f403f8007001e009c01c86ad00ea0c9c18a802d01ee11ac01886628073171c1c340318b16176c79c809b08720e1a016c04700aa001c356807508d6198c02c800f00fe03f40208315001a0bb413a8027005201f42c6802d16c200640369053006100b613a802d0072004a02ac061000e0c5419380fd001e1ab403a86b301ee11ac02a4061804e001c03f8059070900c61fd807f1321009e03f8059004e02f402380b31f9601f45728240804f001c023807f00fa1acc01a834d004e01ac033809b014a029c07e8bd316fa2f1c0368f98804f001c1a6834b006a) (ReplayFast.packedGroup 3 0x1c00180650001000e007801113aa001c004808d0022011c4b18003115a022c58c819d0199000e006801113da002c00180470882123400289bb140a27ca004c01113ce00440044005800201740098015000a09d416b908f1ccd002600489d48023002c00880170ce6188c3048019162a1eb43d7878d0e6a125c587401983d607b41a04017801a011c4b04011801a188c005800100ba074400b801104ee2d640818119023a2604164807905720fa40278e4c802f0744311867b0e6a1ebc304834103da2c52008c00d00160744000805d008e188c13b8b5913020b2403c8195057235246a7811f1602013c609400b8016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31485 : (runProg 6 (evenMask 217) (s31485,get4 s31485 0) p31485).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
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
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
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
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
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
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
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
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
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
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h32 h52 h56 h63 h64 h68 h76 h82 h84 h89 h90 h94 h96 h107 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u92 := (R (R (R u90 (R (R Z1336 u82 82) u89 89) 90) u94 94) u122 122)
  have u74 := (R (R (R u90 (R (R Z1339 u82 82) u89 89) 90) u94 94) u122 122)
  have u10 := (R u74 Z440 74)
  have good : Claims4 f s31485 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4342,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1047,(R Z5659 u117 117),Z1047,Z1047⟩,⟨(R u71 Z2007 71),(R Z6759 u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z7521 u82 82),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨Z289,(R Z4716 u117 117),Z289,Z289⟩,⟨Z1341,(R Z5791 u107 107),Z1341,Z1341⟩,⟨Z2213,(R Z6858 u68 68),Z2213,Z2213⟩,⟨(R u121 Z3048 121),Z7726,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R Z5226 u107 107),(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨(R u65 Z1704 65),Z6176,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2368 62),Z7003,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3425⟩,⟨⟨(R u7 Z722 7),(R (R Z5515 u32 32) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1866 u68 68),Z6500,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u57 Z2518 57),Z7284,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4435 u32 32) u96 96) u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1082,Z5691,Z1082,Z1082⟩,⟨(R u56 Z2046 56),(R Z6788 u68 68),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u63 (R u56 Z2827 56) 63),(R (R Z7566 u52 52) u82 82),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4980 u32 32) u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1447,(R Z5833 u117 117),Z1447,Z1447⟩,⟨Z2256,(R Z6877 u68 68),Z2256,Z2256⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7791,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R u12 (R Z569 u10 10) 12) u28 28),Z5261,(R (R u12 (R Z569 u10 10) 12) u28 28),(R (R u12 (R Z569 u10 10) 12) u28 28)⟩,⟨Z1750,Z6264,Z1750,Z1750⟩,⟨(R u63 Z2413 63),Z7033,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3524⟩,⟨⟨(R u12 Z771 12),(R (R Z5588 u32 32) u96 96),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1908,(R Z6596 u52 52),Z1908,Z1908⟩,⟨(R Z2607 u122 122),Z7394,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4471,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1129,Z5725,Z1129,Z1129⟩,⟨(R u57 Z2086 57),(R Z6811 u68 68),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u56 Z2902 56) u64 64),Z7615,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z5002,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u62 Z1509 62),(R Z5968 u68 68),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2294 u76 76),(R Z6918 u82 82),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R u63 Z3231 63),(R Z7813 u52 52),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z641,Z5293,Z641,Z641⟩,⟨Z1779,Z6332,Z1779,Z1779⟩,⟨Z2461,(R (R Z7213 u52 52) u82 82),Z2461,Z2461⟩,Z3644⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5608 u32 32) u96 96) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1948,Z6677,Z1948,Z1948⟩,⟨Z2646,Z7458,Z2646,Z2646⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4589 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1169 71),(R (R Z5757 u107 107) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2160 u10 10),(R Z6832 u68 68),(R Z2160 u10 10),(R Z2160 u10 10)⟩,⟨(R u121 Z2961 121),(R Z7671 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z5025 u107 107) u117 117),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1659,(R Z6028 u68 68),Z1659,Z1659⟩,⟨Z2339,(R (R Z6957 u52 52) u82 82),Z2339,Z2339⟩,⟨Z3328,Z7845,Z3328,Z3328⟩⟩,⟨⟨Z680,(R (R Z5437 u32 32) u96 96),Z680,Z680⟩,⟨Z1823,Z6420,Z1823,Z1823⟩,⟨Z2495,Z7258,Z2495,Z2495⟩,Z3712⟩,⟨⟨(R Z967 u84 84),(R (R (R Z5628 u32 32) u96 96) u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1972,(R Z6724 u68 68),Z1972,Z1972⟩,⟨Z2695,(R Z7484 u52 52),Z2695,Z2695⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4392,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1060,Z5666,Z1060,Z1060⟩,⟨(R u71 Z2016 71),(R Z6763 u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z7538 u82 82),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨Z293,(R Z4928 u107 107),Z293,Z293⟩,⟨(R Z1363 u28 28),(R Z5797 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2244,(R Z6863 u68 68),Z2244,Z2244⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7732 u52 52),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u12 Z503 12),(R (R Z5237 u32 32) u96 96),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1723,Z6192,Z1723,Z1723⟩,⟨(R u126 Z2384 126),Z7008,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3443⟩,⟨⟨(R u71 Z736 71),Z5524,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1870 u68 68),Z6516,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u121 Z2547 121),Z7289,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4443 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1098,(R Z5708 u107 107),Z1098,Z1098⟩,⟨Z2058,(R (R Z6794 u68 68) u82 82),Z2058,Z2058⟩,⟨(R u63 Z2836 63),Z7584,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4984 u32 32) u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1458,(R Z5858 u117 117),Z1458,Z1458⟩,⟨(R u12 Z2260 12),(R (R Z6881 u52 52) u68 68),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u62 Z3193 62),Z7795,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z606,(R Z5268 u107 107),Z606,Z606⟩,⟨Z1754,Z6284,Z1754,Z1754⟩,⟨Z2423,Z7185,Z2423,Z2423⟩,Z3534⟩,⟨⟨Z799,(R (R Z5592 u32 32) u96 96),Z799,Z799⟩,⟨(R Z1922 u117 117),Z6620,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R Z2612 u82 82) u122 122),(R Z7407 u82 82),(R (R Z2612 u82 82) u122 122),(R (R Z2612 u82 82) u122 122)⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4484,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1139 7),Z5730,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2097 57),(R Z6815 u68 68),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2939 57),Z7627,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z342 7),Z5007,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1553,(R Z5984 u68 68),Z1553,Z1553⟩,⟨Z2306,Z6923,Z2306,Z2306⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7823,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z649,(R Z5303 u117 117),Z649,Z649⟩,⟨Z1791,(R Z6352 u82 82),Z1791,Z1791⟩,⟨(R Z2477 u64 64),Z7223,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3663⟩,⟨⟨(R u20 Z877 20),(R (R Z5612 u32 32) u96 96),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1953,Z6692,Z1953,Z1953⟩,⟨Z2652,Z7464,Z2652,Z2652⟩,Z3863⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4598 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1175 71),Z5763,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u74 Z2169 74),(R Z6836 u68 68),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7703 u52 52),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z5031,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u1 Z1674 1),(R Z6048 u82 82),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2346,Z6975,Z2346,Z2346⟩,⟨Z3341,Z7850,Z3341,Z3341⟩⟩,⟨⟨(R u74 Z689 74),Z5454,(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1831,Z6436,Z1831,Z1831⟩,⟨Z2500,(R Z7263 u52 52),Z2500,Z2500⟩,Z3719⟩,⟨⟨(R u20 Z973 20),(R (R (R Z5634 u32 32) u96 96) u117 117),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1976,(R Z6728 u68 68),Z1976,Z1976⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7494 u82 82),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4422 u32 32) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1074 u117 117),(R Z5672 u107 107),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u71 Z2022 71),(R Z6775 u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 Z2790 62),(R Z7548 u82 82),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z297,(R Z4933 u117 117),Z297,Z297⟩,⟨(R u92 Z1374 92),(R (R Z5807 u107 107) u117 117),(R u92 Z1374 92),(R u92 Z1374 92)⟩,⟨Z2248,(R (R Z6867 u52 52) u68 68),Z2248,Z2248⟩,⟨Z3102,Z7777,Z3102,Z3102⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z5241 u32 32) u96 96),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1732,Z6224,Z1732,Z1732⟩,⟨(R u126 Z2391 126),Z7018,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3469⟩,⟨⟨(R u71 Z745 71),(R Z5538 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1879,Z6532,Z1879,Z1879⟩,⟨Z2579,Z7335,Z2579,Z2579⟩,Z3780⟩⟩,⟨⟨⟨Z35,(R (R Z4450 u32 32) u96 96),Z35,Z35⟩,⟨Z1106,Z5712,Z1106,Z1106⟩,⟨Z2071,(R (R Z6800 u68 68) u82 82),Z2071,Z2071⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z7601,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4989 u32 32) u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1470 u61 61),Z5902,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2279,Z6904,Z2279,Z2279⟩,⟨(R u126 Z3198 126),Z7800,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z621,(R Z5273 u117 117),Z621,Z621⟩,⟨Z1759,Z6300,Z1759,Z1759⟩,⟨(R Z2449 u107 107),Z7193,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3594⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R (R Z5598 u32 32) u96 96),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1926,Z6640,Z1926,Z1926⟩,⟨Z2630,Z7419,Z2630,Z2630⟩,Z3829⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4519 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1146 7),Z5736,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2126 121),(R Z6821 u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2946 57),(R Z7632 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z363 71),Z5013,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1574 u32 32),(R Z6001 u68 68),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R Z2318 u61 61),Z6931,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3319,(R Z7828 u52 52),Z3319,Z3319⟩⟩,⟨⟨Z654,Z5423,Z654,Z654⟩,⟨Z1814,(R Z6376 u82 82),Z1814,Z1814⟩,⟨Z2482,Z7227,Z2482,Z2482⟩,Z3675⟩,⟨⟨(R u20 Z926 20),(R (R (R Z5618 u32 32) u96 96) u107 107),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1960,Z6708,Z1960,Z1960⟩,⟨Z2659,Z7471,Z2659,Z2659⟩,Z3874⟩⟩,⟨⟨⟨Z267,Z4623,Z267,Z267⟩,⟨(R u56 (R u20 Z1201 20) 56),Z5769,(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R u74 Z2180 74),(R Z6849 u68 68),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R u57 Z3021 57),Z7708,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z431 65),Z5037,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1689 65),Z6068,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 Z2354 62),Z6979,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3378⟩,⟨⟨Z705,Z5468,Z705,Z705⟩,⟨Z1846,Z6460,Z1846,Z1846⟩,⟨Z2504,Z7269,Z2504,Z2504⟩,Z3735⟩,⟨⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R (R Z5641 u32 32) u96 96),(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨(R u7 Z1986 7),(R Z6749 u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2729,(R Z7508 u82 82),Z2729,Z2729⟩,(R (R Z4201 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4429 u32 32) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1078,(R Z5678 u107 107),Z1078,Z1078⟩,⟨(R u56 Z2038 56),(R Z6784 u68 68),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u126 Z2818 126),(R (R Z7562 u52 52) u82 82),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4962 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1384,(R Z5819 u117 117),Z1384,Z1384⟩,⟨(R u12 Z2252 12),(R Z6871 u68 68),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u92 Z3115 92),Z7783,(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨(R u12 Z551 12),Z5248,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1743,Z6244,Z1743,Z1743⟩,⟨Z2401,Z7024,Z2401,Z2401⟩,Z3505⟩,⟨⟨(R u71 Z751 71),Z5561,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1895,Z6581,Z1895,Z1895⟩,⟨(R Z2586 u52 52),Z7339,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3786⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4456 u32 32) u96 96) u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1124 u82 82) u94 94),(R Z5718 u107 107),(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨(R Z2080 u120 120),(R (R (R Z6804 u52 52) u68 68) u82 82),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u56 Z2881 56),Z7607,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨Z334,Z4994,Z334,Z334⟩,⟨(R (R Z1495 u89 89) u94 94),Z5942,(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩,⟨(R (R Z2290 u76 76) u107 107),Z6911,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z7808,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z629,Z5285,Z629,Z629⟩,⟨Z1763,Z6320,Z1763,Z1763⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7203 u82 82),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3610⟩,⟨⟨(R u1 Z817 1),(R (R Z5602 u32 32) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1931,Z6656,Z1931,Z1931⟩,⟨(R Z2637 u52 52),(R Z7442 u52 52),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3837⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4528,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u71 Z1161 71),(R Z5748 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2138,(R (R Z6827 u52 52) u68 68),Z2138,Z2138⟩,⟨(R u121 Z2955 121),(R Z7658 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z370 71),Z5019,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z6016 u68 68),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2325,(R Z6944 u52 52),Z2325,Z2325⟩,⟨Z3324,Z7839,Z3324,Z3324⟩⟩,⟨⟨(R Z674 u10 10),(R (R Z5433 u32 32) u96 96),(R Z674 u10 10),(R Z674 u10 10)⟩,⟨Z1818,(R Z6400 u82 82),Z1818,Z1818⟩,⟨Z2488,Z7244,Z2488,Z2488⟩,Z3696⟩,⟨⟨Z958,(R (R (R Z5623 u32 32) u96 96) u107 107),Z958,Z958⟩,⟨Z1965,(R (R Z6717 u68 68) u82 82),Z1965,Z1965⟩,⟨Z2663,Z7479,Z2663,Z2663⟩,Z3878⟩⟩,⟨⟨⟨Z271,Z4644,Z271,Z271⟩,⟨(R (R Z1232 u96 96) u120 120),Z5777,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2198,(R (R Z6854 u52 52) u68 68),Z2198,Z2198⟩,⟨(R u57 Z3032 57),Z7715,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u90 (R u74 Z483 74) 90),(R Z5047 u117 117),(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨(R u65 Z1698 65),Z6084,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 Z2362 62),Z6988,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3385⟩,⟨⟨(R u7 Z714 7),(R (R Z5511 u32 32) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1855,Z6476,Z1855,Z1855⟩,⟨(R u57 Z2509 57),(R Z7276 u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3754⟩,⟨⟨Z1032,Z5653,Z1032,Z1032⟩,⟨(R u7 Z1993 7),(R Z6755 u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2741 u61 61),(R Z7515 u82 82),(R Z2741 u61 61),(R Z2741 u61 61)⟩,(R Z4240 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4371 u32 32) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1049,Z5661,Z1049,Z1049⟩,⟨(R u71 Z2010 71),(R Z6760 u68 68),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 Z2777 62),(R Z7534 u82 82),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z290,(R (R Z4924 u32 32) u96 96),Z290,Z290⟩,⟨Z1355,(R (R Z5792 u107 107) u117 117),Z1355,Z1355⟩,⟨Z2215,(R Z6859 u68 68),Z2215,Z2215⟩,⟨(R u121 Z3059 121),Z7727,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z493,Z5233,Z493,Z493⟩,⟨Z1706,(R Z6180 u82 82),Z1706,Z1706⟩,⟨(R u126 Z2377 126),Z7004,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3434⟩,⟨⟨(R u7 Z723 7),(R (R Z5516 u32 32) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1867 u68 68),Z6504,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u121 Z2535 121),(R Z7285 u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4437 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1087,Z5696,Z1087,Z1087⟩,⟨(R u56 Z2047 56),(R Z6789 u68 68),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u63 (R u56 Z2830 56) 63),Z7577,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4981 u32 32) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1448,(R Z5843 u117 117),Z1448,Z1448⟩,⟨(R u12 Z2257 12),(R Z6878 u68 68),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7792 u52 52),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R u12 (R Z570 u10 10) 12) u28 28),Z5262,(R (R u12 (R Z570 u10 10) 12) u28 28),(R (R u12 (R Z570 u10 10) 12) u28 28)⟩,⟨Z1751,Z6268,Z1751,Z1751⟩,⟨(R u63 Z2417 63),Z7035,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3527⟩,⟨⟨(R u12 Z776 12),(R (R (R Z5589 u32 32) u96 96) u107 107),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1919,Z6600,Z1919,Z1919⟩,⟨(R (R Z2608 u82 82) u122 122),(R Z7398 u82 82),(R (R Z2608 u82 82) u122 122),(R (R Z2608 u82 82) u122 122)⟩,Z3805⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4472,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u7 Z1132 7),Z5726,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2089 57),(R Z6812 u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),Z7617,(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R Z5003 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u62 Z1510 62),(R Z5972 u68 68),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2295,Z6919,Z2295,Z2295⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7817 u52 52),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z644,(R Z5294 u117 117),Z644,Z644⟩,⟨Z1787,Z6337,Z1787,Z1787⟩,⟨Z2463,Z7216,Z2463,Z2463⟩,Z3645⟩,⟨⟨(R u65 Z853 65),(R (R Z5609 u32 32) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1949,Z6680,Z1949,Z1949⟩,⟨Z2647,(R Z7459 u52 52),Z2647,Z2647⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4590 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1171 71),(R Z5759 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2161 u10 10),(R Z6833 u68 68),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R (R u121 (R Z2964 u89 89) 121) u122 122),Z7699,(R (R u121 (R Z2964 u89 89) 121) u122 122),(R (R u121 (R Z2964 u89 89) 121) u122 122)⟩⟩,⟨⟨(R u1 Z404 1),(R Z5027 u107 107),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u1 Z1663 1),Z6036,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2342,Z6968,Z2342,Z2342⟩,⟨Z3333,Z7847,Z3333,Z3333⟩⟩,⟨⟨Z682,(R (R Z5438 u32 32) u96 96),Z682,Z682⟩,⟨Z1825,Z6424,Z1825,Z1825⟩,⟨Z2497,Z7260,Z2497,Z2497⟩,Z3713⟩,⟨⟨(R Z968 u84 84),(R (R Z5630 u32 32) u96 96),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1973,(R Z6725 u68 68),Z1973,Z1973⟩,⟨Z2700,(R Z7486 u52 52),Z2700,Z2700⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4402,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1070,Z5667,Z1070,Z1070⟩,⟨(R u71 Z2018 71),(R Z6764 u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7541 u82 82),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨Z294,Z4929,Z294,Z294⟩,⟨(R Z1364 u28 28),(R (R Z5798 u107 107) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2245,(R Z6864 u68 68),Z2245,Z2245⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7769,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z506,(R (R (R Z5238 u32 32) u96 96) u107 107),Z506,Z506⟩,⟨Z1724,Z6200,Z1724,Z1724⟩,⟨(R u126 Z2386 126),Z7012,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3446⟩,⟨⟨(R u71 Z739 71),Z5527,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1871,Z6524,Z1871,Z1871⟩,⟨(R u121 Z2548 121),(R Z7290 u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4445 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1100,Z5709,Z1100,Z1100⟩,⟨Z2061,(R (R Z6795 u68 68) u82 82),Z2061,Z2061⟩,⟨(R u63 Z2839 63),(R Z7586 u52 52),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4985 u32 32) u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1461,(R Z5864 u117 117),Z1461,Z1461⟩,⟨(R u12 Z2261 12),(R (R Z6883 u52 52) u68 68),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7796 u52 52),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z609,Z5269,Z609,Z609⟩,⟨Z1755,(R Z6288 u52 52),Z1755,Z1755⟩,⟨Z2429,(R Z7188 u82 82),Z2429,Z2429⟩,Z3572⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R (R Z5593 u32 32) u96 96),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R Z1923 u117 117),Z6628,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2613,(R (R Z7409 u52 52) u82 82),Z2613,Z2613⟩,Z3826⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4491,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1141 7),Z5732,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2115 121),(R (R Z6816 u52 52) u68 68),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2940 57),(R Z7628 u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z5008 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u63 Z1566 63),(R Z5988 u68 68),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2310,Z6926,Z2310,Z2310⟩,⟨(R u126 Z3302 126),Z7824,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z650,(R Z5308 u117 117),Z650,Z650⟩,⟨Z1794,(R Z6356 u82 82),Z1794,Z1794⟩,⟨(R Z2478 u64 64),Z7224,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3666⟩,⟨⟨(R Z889 u26 26),(R (R (R Z5613 u32 32) u96 96) u117 117),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1954,Z6700,Z1954,Z1954⟩,⟨Z2655,Z7465,Z2655,Z2655⟩,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4599 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1182,(R Z5764 u117 117),Z1182,Z1182⟩,⟨(R u74 Z2171 74),(R (R Z6837 u52 52) u68 68),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3018,Z7704,Z3018,Z3018⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z5032 u117 117),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u1 Z1675 1),Z6052,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2347,Z6976,Z2347,Z2347⟩,⟨Z3372,(R Z7851 u52 52),Z3372,Z3372⟩⟩,⟨⟨(R u74 Z691 74),Z5457,(R u74 Z691 74),(R u74 Z691 74)⟩,⟨Z1833,Z6440,Z1833,Z1833⟩,⟨Z2501,Z7265,Z2501,Z2501⟩,Z3722⟩,⟨⟨(R u20 Z976 20),(R (R Z5636 u32 32) u96 96),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1977,(R (R Z6729 u52 52) u68 68),Z1977,Z1977⟩,⟨(R Z2716 u84 84),(R Z7495 u82 82),(R Z2716 u84 84),(R Z2716 u84 84)⟩,(R (R Z4071 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4426 u32 32) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1075 u117 117),(R Z5673 u107 107),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u71 Z2023 71),(R (R Z6779 u68 68) u82 82),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z2792 62),(R Z7557 u82 82),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z298,Z4935,Z298,Z298⟩,⟨(R u92 Z1375 92),(R (R Z5812 u107 107) u117 117),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u12 Z2249 12),(R Z6868 u68 68),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u92 Z3104 92),Z7778,(R u92 Z3104 92),(R u92 Z3104 92)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z5242 u32 32) u96 96),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1739,Z6232,Z1739,Z1739⟩,⟨(R u126 Z2393 126),Z7019,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3491⟩,⟨⟨(R u71 Z746 71),(R Z5551 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1888,Z6572,Z1888,Z1888⟩,⟨(R Z2581 u52 52),Z7336,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4451 u32 32) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1112,(R Z5713 u117 117),Z1112,Z1112⟩,⟨Z2074,(R (R Z6801 u68 68) u82 82),Z2074,Z2074⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z7603 u52 52),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z331 71),Z4991,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1472 u61 61),Z5918,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2280,Z6905,Z2280,Z2280⟩,⟨(R u126 Z3201 126),(R Z7801 u52 52),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z623,(R Z5277 u107 107),Z623,Z623⟩,⟨Z1760,Z6304,Z1760,Z1760⟩,⟨(R (R Z2450 u107 107) u127 127),Z7197,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3596⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R (R Z5599 u32 32) u96 96) u107 107),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1927,Z6641,Z1927,Z1927⟩,⟨Z2632,(R Z7421 u52 52),Z2632,Z2632⟩,Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4524,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5739 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2128 121),(R Z6822 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2947 57),Z7639,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z364 71),Z5015,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1590,(R Z6004 u68 68),Z1590,Z1590⟩,⟨(R Z2319 u61 61),Z6934,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3320,Z7829,Z3320,Z3320⟩⟩,⟨⟨Z655,(R Z5427 u117 117),Z655,Z655⟩,⟨(R Z1815 u107 107),(R Z6380 u82 82),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2485,Z7239,Z2485,Z2485⟩,Z3677⟩,⟨⟨Z943,(R (R (R Z5619 u32 32) u96 96) u107 107),Z943,Z943⟩,⟨Z1961,(R Z6712 u52 52),Z1961,Z1961⟩,⟨Z2660,(R Z7472 u52 52),Z2660,Z2660⟩,Z3875⟩⟩,⟨⟨⟨Z268,Z4624,Z268,Z268⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5770 u117 117),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R Z2183 u122 122),(R Z6851 u68 68),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7710 u52 52),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R Z5038 u117 117),(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨(R u65 Z1692 65),Z6072,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2356 62),(R Z6980 u52 52),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3380⟩,⟨⟨(R u7 Z707 7),(R Z5479 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1847,Z6464,Z1847,Z1847⟩,⟨Z2505,(R Z7270 u52 52),Z2505,Z2505⟩,Z3737⟩,⟨⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R Z5643 u32 32) u96 96) u117 117),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨(R u7 Z1987 7),(R (R Z6750 u68 68) u82 82),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2735,(R (R Z7510 u52 52) u82 82),Z2735,Z2735⟩,(R (R Z4203 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4432 u32 32) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1079,Z5680,Z1079,Z1079⟩,⟨Z2041,(R Z6785 u68 68),Z2041,Z2041⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7563 u82 82),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4966 u32 32) u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1393 u89 89),Z5821,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2253,(R (R Z6872 u52 52) u68 68),Z2253,Z2253⟩,⟨(R u92 Z3116 92),Z7787,(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨(R u12 Z553 12),(R Z5249 u107 107),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1744,Z6248,Z1744,Z1744⟩,⟨Z2402,(R Z7025 u52 52),Z2402,Z2402⟩,Z3512⟩,⟨⟨Z754,(R Z5562 u117 117),Z754,Z754⟩,⟨Z1897,Z6584,Z1897,Z1897⟩,⟨Z2587,Z7342,Z2587,Z2587⟩,Z3787⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4462 u32 32) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1126 u94 94),(R Z5720 u107 107),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2081 u120 120),(R (R Z6805 u68 68) u82 82),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u56 Z2888 56),Z7608,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u7 Z335 7),Z4996,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1496 u89 89) u94 94),Z5950,(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6913,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨(R u63 Z3228 63),Z7809,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z631,Z5287,Z631,Z631⟩,⟨Z1764,Z6324,Z1764,Z1764⟩,⟨Z2454,(R Z7204 u82 82),Z2454,Z2454⟩,Z3613⟩,⟨⟨(R u1 Z823 1),(R (R Z5603 u32 32) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1935,Z6661,Z1935,Z1935⟩,⟨Z2642,Z7443,Z2642,Z2642⟩,Z3840⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z4548,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R u71 Z1163 71),(R Z5753 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2141,(R Z6828 u68 68),Z2141,Z2141⟩,⟨(R u121 Z2956 121),Z7659,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z387,(R Z5021 u107 107),Z387,Z387⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z6020 u68 68),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2332,(R Z6950 u82 82),Z2332,Z2332⟩,⟨Z3325,Z7841,Z3325,Z3325⟩⟩,⟨⟨(R Z675 u10 10),(R (R (R Z5434 u32 32) u96 96) u107 107),(R Z675 u10 10),(R Z675 u10 10)⟩,⟨Z1819,Z6404,Z1819,Z1819⟩,⟨Z2489,Z7245,Z2489,Z2489⟩,Z3707⟩,⟨⟨Z961,(R (R Z5625 u32 32) u96 96),Z961,Z961⟩,⟨Z1966,(R Z6719 u68 68),Z1966,Z1966⟩,⟨Z2664,Z7480,Z2664,Z2664⟩,Z3879⟩⟩,⟨⟨⟨Z272,Z4654,Z272,Z272⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R Z5779 u117 117),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨Z2207,(R Z6855 u68 68),Z2207,Z2207⟩,⟨(R u57 Z3033 57),Z7717,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u74 Z484 74),(R Z5052 u117 117),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R u65 Z1700 65),Z6092,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2364 62),(R Z6990 u52 52),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3386⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5512 u32 32) u96 96) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1856,Z6484,Z1856,Z1856⟩,⟨(R u57 Z2512 57),Z7277,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3756⟩,⟨⟨Z1038,(R Z5654 u107 107),Z1038,Z1038⟩,⟨(R u7 Z1995 7),(R Z6756 u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2743 u61 61),(R Z7516 u82 82),(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z4248⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4376,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1051,(R Z5663 u107 107),Z1051,Z1051⟩,⟨(R u71 Z2012 71),(R Z6761 u68 68),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 Z2780 62),(R Z7535 u82 82),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z291,Z4926,Z291,Z291⟩,⟨Z1358,(R Z5794 u107 107),Z1358,Z1358⟩,⟨Z2242,(R Z6860 u68 68),Z2242,Z2242⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7728 u52 52),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u12 Z497 12),(R (R Z5235 u32 32) u96 96),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1712,Z6184,Z1712,Z1712⟩,⟨(R u126 Z2380 126),Z7005,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3439⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5517 u32 32) u96 96) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1868 u68 68),Z6508,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u121 Z2541 121),Z7287,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4439 u32 32) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1088,(R Z5698 u117 117),Z1088,Z1088⟩,⟨Z2052,(R Z6790 u68 68),Z2052,Z2052⟩,⟨(R u63 (R u56 Z2833 56) 63),Z7581,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4982 u32 32) u96 96) u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1449,Z5845,Z1449,Z1449⟩,⟨(R u12 Z2258 12),(R (R Z6879 u52 52) u68 68),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R u62 Z3191 62),Z7793,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R u12 (R Z572 u10 10) 12) u28 28),(R Z5264 u117 117),(R (R u12 (R Z572 u10 10) 12) u28 28),(R (R u12 (R Z572 u10 10) 12) u28 28)⟩,⟨Z1752,Z6272,Z1752,Z1752⟩,⟨(R u63 Z2418 63),Z7176,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3528⟩,⟨⟨(R Z782 u32 32),(R (R Z5590 u32 32) u96 96),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R Z1920 u117 117),Z6604,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2610 u82 82) u122 122),(R Z7400 u82 82),(R (R Z2610 u82 82) u122 122),(R (R Z2610 u82 82) u122 122)⟩,Z3806⟩⟩,⟨⟨⟨Z88,Z4475,Z88,Z88⟩,⟨(R u7 Z1135 7),Z5727,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2093 57),(R Z6813 u68 68),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2933 57),Z7623,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z340 7),Z5004,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u62 Z1520 62),(R (R Z5976 u68 68) u82 82),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2297,Z6920,Z2297,Z2297⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7819,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z646,Z5296,Z646,Z646⟩,⟨Z1788,Z6340,Z1788,Z1788⟩,⟨Z2472,Z7220,Z2472,Z2472⟩,Z3649⟩,⟨⟨(R u65 Z856 65),(R (R Z5610 u32 32) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1950,Z6685,Z1950,Z1950⟩,⟨Z2649,Z7461,Z2649,Z2649⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4591 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1172 71),Z5761,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2162 u10 10),(R Z6834 u68 68),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7700,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u1 Z405 1),Z5029,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u1 Z1666 1),Z6040,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2344,(R Z6969 u52 52),Z2344,Z2344⟩,⟨Z3335,(R Z7848 u52 52),Z3335,Z3335⟩⟩,⟨⟨(R u74 Z683 74),(R (R (R Z5439 u32 32) u96 96) u117 117),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1827,Z6428,Z1827,Z1827⟩,⟨Z2498,Z7261,Z2498,Z2498⟩,Z3715⟩,⟨⟨Z969,(R (R Z5632 u32 32) u96 96),Z969,Z969⟩,⟨Z1974,(R Z6726 u68 68),Z1974,Z1974⟩,⟨Z2706,Z7487,Z2706,Z2706⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4408 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1072 u117 117),(R Z5668 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2019 71),(R Z6767 u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R (R Z7544 u52 52) u82 82),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨Z295,Z4930,Z295,Z295⟩,⟨(R u92 Z1372 92),(R Z5800 u107 107),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R u12 Z2246 12),(R Z6865 u68 68),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7772,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z519,(R (R Z5239 u32 32) u96 96),Z519,Z519⟩,⟨Z1726,Z6212,Z1726,Z1726⟩,⟨(R u126 Z2388 126),(R Z7014 u52 52),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3455⟩,⟨⟨(R u71 Z740 71),(R Z5528 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1874,(R Z6528 u52 52),Z1874,Z1874⟩,⟨(R Z2556 u117 117),Z7291,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4446 u32 32) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1102,Z5710,Z1102,Z1102⟩,⟨Z2067,(R (R Z6798 u68 68) u82 82),Z2067,Z2067⟩,⟨(R u63 Z2840 63),Z7587,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4986 u32 32) u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1464,(R Z5874 u68 68),Z1464,Z1464⟩,⟨(R u12 Z2262 12),Z6901,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u126 Z3195 126),Z7798,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z615,Z5270,Z615,Z615⟩,⟨Z1757,Z6292,Z1757,Z1757⟩,⟨Z2431,Z7189,Z2431,Z2431⟩,Z3575⟩,⟨⟨(R Z806 u76 76),(R (R (R Z5594 u32 32) u96 96) u117 117),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1924,Z6632,Z1924,Z1924⟩,⟨Z2626,Z7412,Z2626,Z2626⟩,Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4500 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1143 7),Z5733,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2117 121),(R Z6817 u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2941 57),Z7629,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z344 7),Z5010,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u63 Z1569 63),(R Z5996 u68 68),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2313,Z6928,Z2313,Z2313⟩,⟨(R (R (R Z3315 u96 96) u120 120) u127 127),(R Z7825 u52 52),(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩⟩,⟨⟨Z651,(R (R Z5418 u32 32) u96 96),Z651,Z651⟩,⟨Z1797,(R Z6360 u82 82),Z1797,Z1797⟩,⟨(R Z2480 u64 64),(R Z7225 u52 52),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3670⟩,⟨⟨Z917,(R (R Z5615 u32 32) u96 96),Z917,Z917⟩,⟨Z1956,(R Z6701 u52 52),Z1956,Z1956⟩,⟨Z2656,(R Z7466 u52 52),Z2656,Z2656⟩,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4607 u107 107) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u56 (R u20 Z1189 20) 56),Z5766,(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R u74 Z2175 74),(R Z6838 u68 68),(R u74 Z2175 74),(R u74 Z2175 74)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7705,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u65 Z424 65),Z5034,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u1 Z1677 1),Z6056,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2348,Z6977,Z2348,Z2348⟩,⟨Z3373,(R Z7852 u52 52),Z3373,Z3373⟩⟩,⟨⟨(R u74 Z696 74),Z5459,(R u74 Z696 74),(R u74 Z696 74)⟩,⟨Z1836,Z6448,Z1836,Z1836⟩,⟨Z2502,Z7267,Z2502,Z2502⟩,Z3725⟩,⟨⟨(R u20 Z982 20),(R (R Z5638 u32 32) u96 96),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u7 Z1981 7),(R Z6730 u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7497 u82 82),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4427 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1076,(R Z5674 u107 107),Z1076,Z1076⟩,⟨Z2024,(R Z6780 u68 68),Z2024,Z2024⟩,⟨(R u126 Z2815 126),(R (R Z7559 u52 52) u82 82),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4953 u32 32) u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u92 Z1376 92),Z5817,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2250,(R Z6869 u68 68),Z2250,Z2250⟩,⟨(R u92 Z3106 92),Z7779,(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R (R Z5243 u32 32) u96 96) u117 117),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1740,Z6236,Z1740,Z1740⟩,⟨(R u126 Z2394 126),Z7021,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3500⟩,⟨⟨(R u71 Z748 71),(R Z5552 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1893,Z6576,Z1893,Z1893⟩,⟨(R Z2582 u52 52),Z7337,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4454 u32 32) u96 96) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1118,Z5715,Z1118,Z1118⟩,⟨(R Z2077 u120 120),(R (R Z6802 u68 68) u82 82),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7604,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z332 71),Z4992,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1473 u61 61),Z5926,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2282,Z6906,Z2282,Z2282⟩,⟨(R u126 Z3202 126),Z7804,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z625,(R Z5278 u107 107),Z625,Z625⟩,⟨Z1761,Z6308,Z1761,Z1761⟩,⟨(R Z2451 u127 127),(R Z7200 u52 52),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3603⟩,⟨⟨Z811,(R (R Z5600 u32 32) u96 96),Z811,Z811⟩,⟨Z1928,Z6644,Z1928,Z1928⟩,⟨(R Z2634 u52 52),Z7440,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3833⟩⟩,⟨⟨⟨(R u20 Z157 20),Z4526,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R u7 Z1149 7),Z5741,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2131 u107 107),(R Z6825 u68 68),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7641 u52 52),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z368 71),Z5016,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1591,(R Z6008 u68 68),Z1591,Z1591⟩,⟨(R Z2320 u61 61),Z6940,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3321,(R Z7830 u52 52),Z3321,Z3321⟩⟩,⟨⟨Z656,(R (R Z5431 u32 32) u96 96),Z656,Z656⟩,⟨(R Z1816 u107 107),(R Z6384 u82 82),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2486,Z7241,Z2486,Z2486⟩,Z3689⟩,⟨⟨Z954,(R (R (R Z5620 u32 32) u96 96) u107 107),Z954,Z954⟩,⟨Z1962,(R Z6714 u68 68),Z1962,Z1962⟩,⟨Z2661,Z7475,Z2661,Z2661⟩,Z3876⟩⟩,⟨⟨⟨Z269,(R Z4635 u117 117),Z269,Z269⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),Z5772,(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨Z2194,(R Z6852 u68 68),Z2194,Z2194⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7713,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u74 Z473 74),Z5040,(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R u65 Z1694 65),Z6076,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2358 62),Z6983,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3382⟩,⟨⟨(R u7 Z710 7),(R (R Z5509 u32 32) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1849,Z6468,Z1849,Z1849⟩,⟨Z2506,Z7274,Z2506,Z2506⟩,Z3738⟩,⟨⟨Z1023,(R (R Z5645 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u7 Z1990 7),(R Z6751 u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2738,(R Z7511 u82 82),Z2738,Z2738⟩,Z4208⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4433 u32 32) u96 96) u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1080,Z5688,Z1080,Z1080⟩,⟨(R u56 Z2042 56),(R Z6786 u68 68),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2825,(R (R Z7564 u52 52) u82 82),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z319 71),Z4977,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u92 (R u90 Z1424 90) 92),(R Z5828 u117 117),(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨Z2254,(R Z6874 u68 68),Z2254,Z2254⟩,⟨(R u92 Z3117 92),Z7788,(R u92 Z3117 92),(R u92 Z3117 92)⟩⟩,⟨⟨(R u12 Z555 12),Z5258,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1746,Z6252,Z1746,Z1746⟩,⟨(R u63 Z2404 63),Z7026,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3519⟩,⟨⟨Z758,(R Z5577 u117 117),Z758,Z758⟩,⟨Z1899,Z6588,Z1899,Z1899⟩,⟨Z2589,Z7365,Z2589,Z2589⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4463 u32 32) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R Z5721 u107 107) u117 117),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R Z2082 u120 120),(R Z6806 u68 68),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),Z7613,(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4997,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1497 u94 94),(R Z5956 u68 68),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6914,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨(R u63 Z3229 63),(R Z7810 u52 52),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z632,(R Z5288 u117 117),Z632,Z632⟩,⟨Z1765,Z6328,Z1765,Z1765⟩,⟨Z2455,(R Z7210 u82 82),Z2455,Z2455⟩,Z3620⟩,⟨⟨(R u1 Z828 1),(R (R (R Z5604 u32 32) u96 96) u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1936,Z6664,Z1936,Z1936⟩,⟨Z2643,Z7456,Z2643,Z2643⟩,Z3854⟩⟩,⟨⟨⟨Z194,(R Z4554 u107 107),Z194,Z194⟩,⟨(R u71 Z1165 71),(R Z5754 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2157,(R Z6830 u68 68),Z2157,Z2157⟩,⟨(R u121 Z2958 121),Z7663,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z5022 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z6021 u52 52) u68 68),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2334,(R Z6953 u82 82),Z2334,Z2334⟩,⟨Z3326,Z7843,Z3326,Z3326⟩⟩,⟨⟨(R Z678 u10 10),(R (R Z5435 u32 32) u96 96),(R Z678 u10 10),(R Z678 u10 10)⟩,⟨Z1820,Z6408,Z1820,Z1820⟩,⟨Z2490,(R Z7246 u52 52),Z2490,Z2490⟩,Z3708⟩,⟨⟨(R Z964 u84 84),(R (R Z5626 u32 32) u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1969,(R Z6720 u68 68),Z1969,Z1969⟩,⟨Z2665,(R Z7481 u52 52),Z2665,Z2665⟩,Z3880⟩⟩,⟨⟨⟨Z287,(R Z4659 u117 117),Z287,Z287⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R Z5784 u117 117),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨Z2210,(R Z6856 u68 68),Z2210,Z2210⟩,⟨(R u57 Z3034 57),Z7723,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u90 (R u74 Z485 74) 90),(R (R Z5209 u32 32) u96 96),(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨(R u65 Z1701 65),Z6100,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2365 62),Z6991,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3388⟩,⟨⟨(R u7 Z719 7),(R (R Z5513 u32 32) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1858,(R Z6488 u52 52),Z1858,Z1858⟩,⟨(R u57 Z2515 57),Z7279,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3758⟩,⟨⟨Z1044,Z5656,Z1044,Z1044⟩,⟨(R u7 Z1996 7),(R Z6757 u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2744 u61 61),(R Z7518 u82 82),(R Z2744 u61 61),(R Z2744 u61 61)⟩,(R (R Z4318 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4390,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1054,Z5665,Z1054,Z1054⟩,⟨(R u71 Z2013 71),(R (R Z6762 u52 52) u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 Z2781 62),(R (R Z7537 u52 52) u82 82),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z292,Z4927,Z292,Z292⟩,⟨Z1361,(R Z5796 u107 107),Z1361,Z1361⟩,⟨Z2243,(R (R Z6861 u52 52) u68 68),Z2243,Z2243⟩,⟨Z3071,Z7729,Z3071,Z3071⟩⟩,⟨⟨(R u12 Z500 12),(R (R Z5236 u32 32) u96 96),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1720,Z6188,Z1720,Z1720⟩,⟨(R u126 Z2382 126),(R Z7007 u52 52),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3441⟩,⟨⟨(R u71 Z733 71),(R (R Z5519 u32 32) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1869 u68 68),Z6512,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u121 Z2542 121),(R Z7288 u52 52),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4442 u32 32) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1093,(R Z5703 u117 117),Z1093,Z1093⟩,⟨Z2057,(R (R Z6791 u52 52) u68 68),Z2057,Z2057⟩,⟨(R u63 (R u56 Z2834 56) 63),Z7582,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4983 u32 32) u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1455,(R Z5848 u117 117),Z1455,Z1455⟩,⟨Z2259,(R Z6880 u68 68),Z2259,Z2259⟩,⟨(R u62 Z3192 62),(R Z7794 u52 52),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z599,Z5266,Z599,Z599⟩,⟨Z1753,Z6276,Z1753,Z1753⟩,⟨(R u63 Z2420 63),Z7179,(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3531⟩,⟨⟨Z788,(R (R Z5591 u32 32) u96 96),Z788,Z788⟩,⟨(R Z1921 u117 117),Z6616,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R Z2611 u82 82) u122 122),(R Z7406 u82 82),(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩,Z3808⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4478 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5728 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2095 57),(R Z6814 u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2935 57),(R Z7625 u52 52),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z341 7),Z5005,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1521 u26 26) u32 32),(R Z5980 u68 68),(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,⟨Z2304,Z6921,Z2304,Z2304⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7821 u52 52),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z647,(R Z5299 u117 117),Z647,Z647⟩,⟨Z1790,Z6348,Z1790,Z1790⟩,⟨(R Z2475 u64 64),Z7222,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3651⟩,⟨⟨(R (R Z859 u82 82) u89 89),(R (R Z5611 u32 32) u96 96),(R (R Z859 u82 82) u89 89),(R (R Z859 u82 82) u89 89)⟩,⟨Z1951,Z6688,Z1951,Z1951⟩,⟨Z2651,Z7463,Z2651,Z2651⟩,Z3862⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4595 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1174 71),Z5762,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u74 Z2166 74),(R Z6835 u68 68),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7701,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z5030,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u1 Z1672 1),Z6044,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2345,Z6974,Z2345,Z2345⟩,⟨Z3337,(R Z7849 u52 52),Z3337,Z3337⟩⟩,⟨⟨(R u74 Z685 74),(R (R Z5441 u32 32) u96 96),(R u74 Z685 74),(R u74 Z685 74)⟩,⟨Z1829,Z6432,Z1829,Z1829⟩,⟨Z2499,Z7262,Z2499,Z2499⟩,Z3716⟩,⟨⟨(R u20 Z971 20),(R (R Z5633 u32 32) u96 96),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1975,(R Z6727 u68 68),Z1975,Z1975⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7488 u52 52),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4416,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1073 u117 117),Z5670,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u71 Z2021 71),(R Z6772 u68 68),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 Z2789 62),(R Z7547 u82 82),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z296,Z4931,Z296,Z296⟩,⟨(R u92 Z1373 92),(R (R Z5803 u107 107) u117 117),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2247,(R Z6866 u68 68),Z2247,Z2247⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7774 u52 52),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z5240 u32 32) u96 96),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1729,Z6216,Z1729,Z1729⟩,⟨(R u126 Z2390 126),Z7016,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3458⟩,⟨⟨(R u71 Z742 71),Z5537,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1876,Z6529,Z1876,Z1876⟩,⟨Z2560,(R Z7292 u52 52),Z2560,Z2560⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4447 u32 32) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1105,Z5711,Z1105,Z1105⟩,⟨Z2069,(R (R Z6799 u68 68) u82 82),Z2069,Z2069⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z7600,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4987 u32 32) u96 96) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1469 u61 61),(R Z5898 u82 82),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2263,(R Z6903 u82 82),Z2263,Z2263⟩,⟨(R u126 Z3197 126),Z7799,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z620,Z5271,Z620,Z620⟩,⟨Z1758,(R Z6296 u82 82),Z1758,Z1758⟩,⟨(R (R Z2448 u107 107) u127 127),Z7191,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3589⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R (R Z5596 u32 32) u96 96),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1925,Z6636,Z1925,Z1925⟩,⟨Z2629,Z7418,Z2629,Z2629⟩,Z3828⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4518 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5734 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2119 121),(R Z6818 u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2945 57),(R Z7630 u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z5012 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u63 Z1571 63),(R Z6000 u68 68),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R Z2316 u61 61),Z6929,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3318,Z7827,Z3318,Z3318⟩⟩,⟨⟨Z652,(R Z5422 u107 107),Z652,Z652⟩,⟨(R Z1813 u107 107),(R Z6368 u82 82),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2481,Z7226,Z2481,Z2481⟩,Z3671⟩,⟨⟨(R u20 Z919 20),(R (R (R Z5617 u32 32) u96 96) u107 107),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1957,Z6705,Z1957,Z1957⟩,⟨Z2658,Z7470,Z2658,Z2658⟩,Z3873⟩⟩,⟨⟨⟨Z247,(R Z4614 u107 107),Z247,Z247⟩,⟨(R u56 (R u20 Z1195 20) 56),Z5768,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u74 Z2177 74),(R Z6848 u68 68),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R u57 Z3020 57),Z7707,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z428 65),Z5036,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u1 Z1678 1),Z6060,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u62 Z2351 62),Z6978,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3375⟩,⟨⟨(R Z702 u94 94),Z5466,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1845,Z6452,Z1845,Z1845⟩,⟨Z2503,Z7268,Z2503,Z2503⟩,Z3733⟩,⟨⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R Z5639 u32 32) u96 96) u117 117),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R u7 Z1984 7),(R Z6748 u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z7499 u52 52) u82 82),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4428 u32 32) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1077,(R (R Z5676 u107 107) u117 117),Z1077,Z1077⟩,⟨Z2030,(R Z6782 u68 68),Z2030,Z2030⟩,⟨(R u126 Z2816 126),(R Z7561 u82 82),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4958,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u92 Z1377 92),Z5818,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R u12 Z2251 12),(R Z6870 u68 68),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u92 Z3107 92),(R Z7780 u52 52),(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z5245 u32 32) u96 96),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1741,(R Z6240 u82 82),Z1741,Z1741⟩,⟨Z2396,Z7023,Z2396,Z2396⟩,Z3501⟩,⟨⟨(R u71 Z749 71),Z5559,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1894,Z6580,Z1894,Z1894⟩,⟨Z2585,Z7338,Z2585,Z2585⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4455 u32 32) u96 96) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1123 u82 82) u94 94),(R Z5717 u107 107),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨(R Z2079 u120 120),(R (R Z6803 u68 68) u82 82),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R Z2877 u117 117) u127 127),Z7605,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4993 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1487,Z5934,Z1487,Z1487⟩,⟨Z2285,Z6910,Z2285,Z2285⟩,⟨(R u126 Z3207 126),(R Z7806 u52 52),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z628,(R Z5283 u107 107),Z628,Z628⟩,⟨Z1762,Z6316,Z1762,Z1762⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z7202 u82 82),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3609⟩,⟨⟨(R u1 Z814 1),(R (R Z5601 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1929,Z6652,Z1929,Z1929⟩,⟨(R Z2635 u52 52),Z7441,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3835⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z4527,(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨(R u71 Z1158 71),(R Z5743 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2136,(R Z6826 u68 68),Z2136,Z2136⟩,⟨(R u121 Z2954 121),Z7656,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z5017 u117 117),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z6012 u68 68),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R Z2321 u61 61),Z6942,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3322,(R Z7832 u52 52),Z3322,Z3322⟩⟩,⟨⟨Z661,(R (R Z5432 u32 32) u96 96),Z661,Z661⟩,⟨(R Z1817 u107 107),(R Z6392 u82 82),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2487,Z7243,Z2487,Z2487⟩,Z3690⟩,⟨⟨Z956,(R (R (R (R Z5621 u32 32) u96 96) u107 107) u117 117),Z956,Z956⟩,⟨Z1963,(R Z6715 u68 68),Z1963,Z1963⟩,⟨Z2662,(R Z7477 u52 52),Z2662,Z2662⟩,Z3877⟩⟩,⟨⟨⟨Z270,(R Z4636 u117 117),Z270,Z270⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5775 u117 117),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2196,(R Z6853 u68 68),Z2196,Z2196⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7714,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u90 (R u74 Z476 74) 90),(R Z5043 u117 117),(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨(R u65 Z1695 65),Z6080,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 Z2360 62),Z6986,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3384⟩,⟨⟨(R u7 Z713 7),(R (R Z5510 u32 32) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1850,Z6472,Z1850,Z1850⟩,⟨Z2507,Z7275,Z2507,Z2507⟩,Z3739⟩,⟨⟨Z1027,(R (R (R Z5648 u32 32) u96 96) u117 117),Z1027,Z1027⟩,⟨(R u7 Z1992 7),(R Z6753 u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2740 u61 61),(R Z7513 u82 82),(R Z2740 u61 61),(R Z2740 u61 61)⟩,(R Z4218 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4434 u32 32) u96 96) u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1081,(R Z5689 u117 117),Z1081,Z1081⟩,⟨(R u56 Z2044 56),(R Z6787 u68 68),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 Z2826 56),(R Z7565 u82 82),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4979 u32 32) u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R u92 (R (R Z1445 u76 76) u84 84) 92) u96 96),Z5830,(R (R u92 (R (R Z1445 u76 76) u84 84) 92) u96 96),(R (R u92 (R (R Z1445 u76 76) u84 84) 92) u96 96)⟩,⟨(R u12 Z2255 12),(R (R Z6876 u52 52) u68 68),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z3118 u122 122),(R Z7789 u52 52),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u12 Z564 12),Z5260,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1749,Z6260,Z1749,Z1749⟩,⟨(R u63 Z2407 63),Z7031,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3522⟩,⟨⟨(R u12 Z765 12),(R (R Z5587 u32 32) u96 96),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z1902,Z6592,Z1902,Z1902⟩,⟨Z2598,Z7367,Z2598,Z2598⟩,Z3801⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z4464 u32 32) u96 96),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R (R Z1128 u82 82) u94 94),(R Z5723 u107 107),(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨Z2083,(R Z6810 u68 68),Z2083,Z2083⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),Z7614,(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4998 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1498 u89 89) u94 94),(R Z5964 u68 68),(R (R Z1498 u89 89) u94 94),(R (R Z1498 u89 89) u94 94)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6916,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨(R u63 Z3230 63),Z7812,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z635,Z5290,Z635,Z635⟩,⟨Z1773,Z6329,Z1773,Z1773⟩,⟨Z2459,(R Z7211 u82 82),Z2459,Z2459⟩,Z3642⟩,⟨⟨(R u1 Z830 1),(R (R Z5606 u32 32) u96 96),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1937,Z6672,Z1937,Z1937⟩,⟨Z2645,Z7457,Z2645,Z2645⟩,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4562,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5756 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2159 u10 10),(R Z6831 u68 68),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u121 Z2959 121),(R Z7665 u52 52),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z401 1),(R Z5023 u107 107),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1605 u127 127),(R (R Z6024 u52 52) u68 68),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2336,(R Z6955 u82 82),Z2336,Z2336⟩,⟨Z3327,(R Z7844 u52 52),Z3327,Z3327⟩⟩,⟨⟨(R u74 Z679 74),(R (R Z5436 u32 32) u96 96),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1822,Z6416,Z1822,Z1822⟩,⟨Z2491,Z7247,Z2491,Z2491⟩,Z3710⟩,⟨⟨(R Z966 u84 84),(R (R Z5627 u32 32) u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1971,(R Z6723 u68 68),Z1971,Z1971⟩,⟨Z2694,Z7483,Z2694,Z2694⟩,Z3881⟩⟩,⟨⟨⟨Z288,Z4666,Z288,Z288⟩,⟨(R u57 Z1248 57),(R Z5790 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2212,(R Z6857 u68 68),Z2212,Z2212⟩,⟨(R u121 Z3046 121),(R Z7725 u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u90 (R u74 Z486 74) 90),(R (R Z5222 u32 32) u96 96),(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨(R u65 Z1703 65),Z6172,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2367 62),Z7002,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3390⟩,⟨⟨(R u7 Z720 7),(R (R Z5514 u32 32) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1861,Z6492,Z1861,Z1861⟩,⟨(R u57 Z2516 57),Z7283,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3759⟩,⟨⟨Z1046,Z5658,Z1046,Z1046⟩,⟨(R u7 Z1997 7),(R Z6758 u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2772,(R (R Z7520 u52 52) u82 82),Z2772,Z2772⟩,(R (R Z4319 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31485 ok31485)
