import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s23881 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 774704904928591900) (lf 90117) (lf 90117)) (node (lf 105015777091751) (lf 8486529214475047567450) (lf 105015777091751) (lf 105015777091751)) (node (lf 1794139) (lf 936831191234035732) (lf 1794139) (lf 1794139)) (lf 3244321)) (node (node (lf 3288473613) (lf 9150404810258172526636) (lf 3288473613) (lf 3288473613)) (node (lf 15235375299) (lf 1130500273559961622) (lf 15235375299) (lf 15235375299)) (node (lf 9445746397716005191840) (lf 1044928583044513828) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3408225)) (node (node (lf 6375612447) (lf 954863183674900534) (lf 6375612447) (lf 6375612447)) (node (lf 128107668906183) (lf 1130522265537675312) (lf 128107668906183) (lf 128107668906183)) (node (lf 1630362445917470762) (lf 130856783380574) (lf 1630362445917470762) (lf 1630362445917470762)) (lf 16643981323)) (node (node (lf 102815948431523) (lf 109958277021768) (lf 102815948431523) (lf 102815948431523)) (node (lf 53331750395977) (lf 972878683709308936) (lf 53331750395977) (lf 53331750395977)) (lf 136905775456473) (lf 109963645616186))) (node (node (node (lf 1409359877) (lf 8486340029205837201436) (lf 1409359877) (lf 1409359877)) (node (lf 16711622839) (lf 138001460928574) (lf 16711622839) (lf 16711622839)) (node (lf 6241869853) (lf 747685501624123412) (lf 6241869853) (lf 6241869853)) (lf 3391803)) (node (node (lf 14161207443) (lf 7822338316140471222316) (lf 14161207443) (lf 14161207443)) (node (lf 125907840311491) (lf 1130514567479771162) (lf 125907840311491) (lf 125907840311491)) (node (lf 1876069) (lf 127555698212902) (lf 1876069) (lf 1876069)) (lf 3391851)) (node (node (lf 2885984291) (lf 9150611981338590085174) (lf 2885984291) (lf 2885984291)) (node (lf 1663051) (lf 1130517868430622782) (lf 1663051) (lf 1663051)) (node (lf 15906480301) (lf 130857454616650) (lf 15906480301) (lf 15906480301)) (lf 116554004594699)) (node (node (lf 90673421238057828838834188) (lf 981896874993303628) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14698586323) (lf 1044957168468213768) (lf 14698586323) (lf 14698586323)) (lf 2105581) (lf 126457259802696))) (node (node (node (lf 319495) (lf 918820093004709916) (lf 319495) (lf 319495)) (node (lf 1423171021246398492) (lf 1130512367248523272) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 14832738461) (lf 127558247759892) (lf 14832738461) (lf 14832738461)) (lf 3227975)) (node (node (lf 50031738724379) (lf 1026915279752052780) (lf 50031738724379) (lf 50031738724379)) (node (lf 8412670172895966150788) (lf 1130500274499485732) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1062977070777794724) (lf 1044939578966261808) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3408249)) (node (node (lf 6778363941) (lf 9150539925943575281722) (lf 6778363941) (lf 6778363941)) (node (lf 44535388872717) (lf 138004682899536) (lf 44535388872717) (lf 44535388872717)) (lf 2023635) (lf 102265050841116)) (node (node (lf 3288719399) (lf 981901273039814740) (lf 3288719399) (lf 3288719399)) (node (lf 120960776315090) (lf 999876089398591500) (lf 120960776315090) (lf 120960776315090)) (lf 3260675) (lf 14227947604))) (node (node (node (lf 81000833945388945089052676) (lf 8486484144393913319452) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 17248428193) (lf 1130517865075179532) (lf 17248428193) (lf 17248428193)) (node (lf 53332689952801) (lf 828753601236353050) (lf 53332689952801) (lf 53332689952801)) (lf 3375445)) (node (node (lf 18143888236565) (lf 7527109351664846848054) (lf 18143888236565) (lf 18143888236565)) (node (lf 48933703852103) (lf 1130500274902138922) (lf 48933703852103) (lf 48933703852103)) (node (lf 8781695141208057757862) (lf 972885284000301124) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3383707)) (node (node (lf 126456052375714) (lf 9150611983537613340730) (lf 126456052375714) (lf 126456052375714)) (node (lf 8707800064226900869260) (lf 936823494652624904) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 8121147447) (lf 11543429164)) (node (node (lf 1466515) (lf 9150611997831264501844) (lf 1466515) (lf 1466515)) (node (lf 66526963769431) (lf 1044928581433901068) (lf 66526963769431) (lf 66526963769431)) (lf 3211535) (lf 136354475212896)))) (node (node (node (node (lf 286739) (lf 7822239228152575868956) (lf 286739) (lf 286739)) (node (lf 105015642841255) (lf 9150621008329054142554) (lf 105015642841255) (lf 105015642841255)) (node (lf 12765570287955625001034) (lf 738675003700232212) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3522857)) (node (node (lf 5435957257) (lf 837764094462738476) (lf 5435957257) (lf 5435957257)) (node (lf 46734412161093) (lf 1130514567211335702) (lf 46734412161093) (lf 46734412161093)) (node (lf 6913040483) (lf 7969930278730879074340) (lf 6913040483) (lf 6913040483)) (lf 3375461)) (node (node (lf 4228112407) (lf 1026920777310191670) (lf 4228112407) (lf 4228112407)) (node (lf 128107668906181) (lf 138001998348358) (lf 128107668906181) (lf 128107668906181)) (node (lf 893035) (lf 1044943978355015748) (lf 893035) (lf 893035)) (lf 1116987273641295883)) (node (node (lf 12483649698) (lf 9150566955237920948296) (lf 12483649698) (lf 12483649698)) (node (lf 12396644407632368042000) (lf 7305793433487435923464) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 1153058410315055288) (lf 119859250413626))) (node (node (node (lf 2483134469) (lf 7822320292945868685340) (lf 2483134469) (lf 2483134469)) (node (lf 34638710399003) (lf 1130480481410842632) (lf 34638710399003) (lf 34638710399003)) (node (lf 6241820749) (lf 127554489204756) (lf 6241820749) (lf 6241820749)) (lf 3522875)) (node (node (lf 10182981046450943836164) (lf 8412634126500250615852) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 112713432342661) (lf 138004682457114) (lf 112713432342661) (lf 112713432342661)) (node (lf 130307766132963) (lf 7969885243834116915238) (lf 130307766132963) (lf 130307766132963)) (lf 3539307)) (node (node (lf 6644129827) (lf 918836584336949306) (lf 6644129827) (lf 6644129827)) (node (lf 12175328519691862294538) (lf 130855038001220) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 24696946736) (lf 130857454665808) (lf 24696946736) (lf 24696946736)) (lf 116555346771975)) (node (node (lf 130304007577771) (lf 8265123241897275113548) (lf 130304007577771) (lf 130304007577771)) (node (lf 14698569875) (lf 720652908340871180) (lf 14698569875) (lf 14698569875)) (lf 7986733119) (lf 13690912844))) (node (node (node (lf 13422895236) (lf 8265096193911231774748) (lf 13422895236) (lf 13422895236)) (node (lf 4228341807) (lf 1130525561388253192) (lf 4228341807) (lf 4228341807)) (node (lf 6510338135) (lf 999900282413105174) (lf 6510338135) (lf 6510338135)) (lf 3490121)) (node (node (lf 85232590957989897477251082) (lf 8412697176895033917484) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 56630687883331) (lf 1130525563267301412) (lf 56630687883331) (lf 56630687883331)) (node (lf 135805726957799) (lf 1044943977012838448) (lf 135805726957799) (lf 135805726957799)) (lf 3506553)) (node (node (lf 15369281699) (lf 102261695627322) (lf 15369281699) (lf 15369281699)) (node (lf 100344827939109294114897932) (lf 130856782831710) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 2056371) (lf 10469687324)) (node (node (lf 4228243495) (lf 1117009263874195540) (lf 4228243495) (lf 4228243495)) (node (lf 52232775721031) (lf 6125012663782550487052) (lf 52232775721031) (lf 52232775721031)) (lf 3547567) (lf 15301640278))) (node (node (node (lf 94568470126724) (lf 8486511165991677591580) (lf 94568470126724) (lf 94568470126724)) (node (lf 140750240481440) (lf 138000520839188) (lf 140750240481440) (lf 140750240481440)) (node (lf 12986944727638820388896) (lf 828753601639006240) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3490133)) (node (node (lf 18143888187405) (lf 8264979114614571089974) (lf 18143888187405) (lf 18143888187405)) (node (lf 44535120437257) (lf 1130512369530224682) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835916005) (lf 972886383511928902) (lf 136904835916005) (lf 136904835916005)) (lf 3506559)) (node (node (lf 3288653833) (lf 8043699260418551283784) (lf 3288653833) (lf 3288653833)) (node (lf 1712331) (lf 130851010674696) (lf 1712331) (lf 1712331)) (lf 7986798679) (lf 126455380754476)) (node (node (lf 12550824099) (lf 1026940568519524438) (lf 12550824099) (lf 12550824099)) (node (lf 66526426865737) (lf 909828289194442764) (lf 66526426865737) (lf 66526426865737)) (lf 3326223) (lf 15435907174)))) (node (node (node (node (lf 1204357) (lf 819740901202378780) (lf 1204357) (lf 1204357)) (node (lf 7010591510958326464662) (lf 1035951066711900256) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675210) (lf 855768595756695572) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3375405)) (node (node (lf 1543675923) (lf 8486340038001930223660) (lf 1543675923) (lf 1543675923)) (node (lf 55531042021381) (lf 1130491477735243802) (lf 55531042021381) (lf 55531042021381)) (node (lf 6913024035) (lf 7969786164642314584102) (lf 6913024035) (lf 6913024035)) (lf 3506533)) (node (node (lf 1297054836638056464) (lf 8412697182392592056374) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 119311039013001) (lf 138003206307928) (lf 119311039013001) (lf 119311039013001)) (node (lf 893029) (lf 1044953873959813188) (lf 893029) (lf 893029)) (lf 1116992771199516683)) (node (node (lf 26941055131661) (lf 9150611991234194735176) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085556937) (lf 7674737322161552801800) (lf 123709085556937) (lf 123709085556937)) (lf 958557) (lf 12483117114))) (node (node (node (lf 9463472261) (lf 900805694495195164) (lf 9463472261) (lf 9463472261)) (node (lf 11584834534455804051482) (lf 1130488177992351752) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14832853205) (lf 909835981346619412) (lf 14832853205) (lf 14832853205)) (lf 3309887)) (node (node (lf 10256777044239291965446) (lf 8043735273822407524396) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 125908377247941) (lf 1130507970812559392) (lf 125908377247941) (lf 125908377247941)) (node (lf 130307766132933) (lf 1044953871946547238) (lf 130307766132933) (lf 130307766132933)) (lf 3441009)) (node (node (lf 15235063971) (lf 8486421110491804434490) (lf 15235063971) (lf 15235063971)) (node (lf 119860459299010) (lf 1130525565549002822) (lf 119860459299010) (lf 119860459299010)) (lf 974947) (lf 1026940568519524363)) (node (node (lf 130304007577741) (lf 8412724216084984234060) (lf 130304007577741) (lf 130304007577741)) (node (lf 51133264076869) (lf 792710503452540940) (lf 51133264076869) (lf 51133264076869)) (lf 25636356158) (lf 126457528238156))) (node (node (node (lf 13422895236) (lf 9150539909450900865052) (lf 13422895236) (lf 13422895236)) (node (lf 12819316918) (lf 1130493675819008012) (lf 12819316918) (lf 12819316918)) (node (lf 6376054815) (lf 7969930271034297679894) (lf 6376054815) (lf 6376054815)) (lf 3342667)) (node (node (lf 120409073885339) (lf 8412724198492798189612) (lf 120409073885339) (lf 120409073885339)) (node (lf 13490512067) (lf 138001058676774) (lf 13490512067) (lf 13490512067)) (node (lf 128108608413863) (lf 130857454403632) (lf 128108608413863) (lf 128108608413863)) (lf 3375485)) (node (node (lf 15369281669) (lf 8486484160886587736122) (lf 15369281669) (lf 15369281669)) (node (lf 130306155323589) (lf 1044912088490803208) (lf 130306155323589) (lf 130306155323589)) (lf 1126035161941164210) (lf 126454307012636)) (node (node (lf 401453) (lf 981901274113589332) (lf 401453) (lf 401453)) (node (lf 65427317907479) (lf 6125039685380314759180) (lf 65427317907479) (lf 65427317907479)) (lf 3227913) (lf 123159932829786))) (node (node (node (lf 918828892453707908) (lf 9150611967044938924060) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 5033730115) (lf 138002668584980) (lf 5033730115) (lf 5033730115)) (node (lf 123709890961569) (lf 127555698163744) (lf 123709890961569) (lf 123709890961569)) (lf 3359067)) (node (node (lf 88521223397517) (lf 900819988146356278) (lf 88521223397517) (lf 88521223397517)) (node (lf 12101460473106039078920) (lf 1130525563669954602) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1117020816129425608) (lf 999910180299456586) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 12482723847)) (node (node (lf 162730942431240) (lf 954873077937373256) (lf 162730942431240) (lf 162730942431240)) (node (lf 1663175) (lf 7969732104954111623176) (lf 1663175) (lf 1663175)) (lf 16712130743) (lf 109963377180726)) (node (node (lf 1507506) (lf 123152416637014) (lf 1507506) (lf 1507506)) (node (lf 136903762026697) (lf 7969876222341210996748) (lf 136903762026697) (lf 136903762026697)) (lf 3211543) (lf 6862963500321660567580)))) (node (node (node (node (lf 1597587) (lf 837755298369716252) (lf 1597587) (lf 1597587)) (node (lf 9076653869361651826838) (lf 1117018059967381604) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810525) (lf 972862187813158932) (lf 1810525) (lf 1810525)) (lf 3522861)) (node (node (lf 3422773267) (lf 8043681230626878980140) (lf 3422773267) (lf 3422773267)) (node (lf 112713432342723) (lf 1130500273828397082) (lf 112713432342723) (lf 112713432342723)) (node (lf 15369789603) (lf 909828290939273254) (lf 15369789603) (lf 15369789603)) (lf 3424615)) (node (node (lf 1297089471455658000) (lf 8486511180285328752694) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 7969930299079227113608) (lf 16846274744) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315693613) (lf 1044953874094030918) (lf 7315693613) (lf 7315693613)) (lf 918844280247222279)) (node (node (lf 26941055082509) (lf 8412670172889455689804) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107603027) (lf 7969930263337716285448) (lf 6107603027) (lf 6107603027)) (lf 1711431637323710524) (lf 13422477384))) (node (node (node (lf 13221601413) (lf 8043699236229295472668) (lf 13221601413) (lf 13221601413)) (node (lf 1126002723126591642) (lf 1130496974085505032) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101305037) (lf 972891874627551252) (lf 15101305037) (lf 15101305037)) (lf 3195205)) (node (node (lf 12215050386) (lf 954857686116761644) (lf 12215050386) (lf 12215050386)) (node (lf 8412670172896167502018) (lf 1130525562998865952) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1062977070778040516) (lf 1044949474168406058) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3391859)) (node (node (lf 12013887651) (lf 8265096210403906191418) (lf 12013887651) (lf 12013887651)) (node (lf 44535388921869) (lf 1130525565817438282) (lf 44535388921869) (lf 44535388921869)) (lf 679987) (lf 1117018059967332363)) (node (node (lf 1062946280693907596) (lf 8486529206778466173004) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 102762974726246480931749908) (lf 891789696731086860) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3162371) (lf 119860995244116))) (node (node (node (lf 614411) (lf 85769021210652) (lf 614411) (lf 614411)) (node (lf 12819243169) (lf 138001058463756) (lf 12819243169) (lf 12819243169)) (node (lf 1843297) (lf 6051252716781923729434) (lf 1843297) (lf 1843297)) (lf 3178833)) (node (node (lf 119859250954395) (lf 1026915280154820652) (lf 119859250954395) (lf 119859250954395)) (node (lf 1646665) (lf 1130517866820010022) (lf 1646665) (lf 1646665)) (node (lf 131407143297191) (lf 130854635896894) (lf 131407143297191) (lf 131407143297191)) (lf 3473789)) (node (node (lf 88859811120685952352403462) (lf 8486511182484352008250) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 121509793800333) (lf 765686706262409224) (lf 121509793800333) (lf 121509793800333)) (lf 2023543) (lf 102266124582956)) (node (node (lf 3959873587) (lf 1008922871877861460) (lf 3959873587) (lf 3959873587)) (node (lf 53332287348821) (lf 1044925282898968588) (lf 53332287348821) (lf 53332287348821)) (lf 3195149) (lf 136354072559706))) (node (node (node (lf 385035) (lf 8043600165833586163756) (lf 385035) (lf 385035)) (node (lf 14161584323) (lf 1130491477466808342) (lf 14161584323) (lf 14161584323)) (node (lf 141302345441441) (lf 1044953871543894048) (lf 141302345441441) (lf 141302345441441)) (lf 3490139)) (node (node (lf 120957017759884) (lf 8412634131997808754742) (lf 120957017759884) (lf 120957017759884)) (node (lf 110514274869385) (lf 1130511270421233712) (lf 110514274869385) (lf 110514274869385)) (node (lf 136355080077512) (lf 130855843856464) (lf 136355080077512) (lf 136355080077512)) (lf 14630469639)) (node (node (lf 58827831894059) (lf 954873079279550536) (lf 58827831894059) (lf 58827831894059)) (node (lf 1958087) (lf 1044926382142177288) (lf 1958087) (lf 1958087)) (lf 1693419988264583256) (lf 119858981978166)) (node (node (lf 30239992635415) (lf 136347495776342) (lf 30239992635415) (lf 30239992635415)) (node (lf 136354476007636) (lf 693636807732150292) (lf 136354476007636) (lf 136354476007636)) (lf 3195163) (lf 8043555121041219354652))))) (node (node (node (node (node (lf 155653) (lf 9150359765465805717532) (lf 155653) (lf 155653)) (node (lf 105015777091735) (lf 1026940568922259546) (lf 105015777091735) (lf 105015777091735)) (node (lf 52233044189259) (lf 972859988789870612) (lf 52233044189259) (lf 52233044189259)) (lf 3277089)) (node (node (lf 5435957261) (lf 7379535393577343860780) (lf 5435957261) (lf 5435957261)) (node (lf 8338874188302428700867) (lf 138001058545686) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9445746397716005126304) (lf 7969786163542802956324) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3440993)) (node (node (lf 2080595991) (lf 9150539923744552026166) (lf 2080595991) (lf 2080595991)) (node (lf 119310502125705) (lf 1130525564072607792) (lf 119310502125705) (lf 119310502125705)) (node (lf 1630362445917274154) (lf 15973810360) (lf 1630362445917274154) (lf 1630362445917274154)) (lf 1116978477548142603)) (node (node (lf 11544125602) (lf 1117002666804428872) (lf 11544125602) (lf 11544125602)) (node (lf 5436448841) (lf 127555697967112) (lf 5436448841) (lf 5436448841)) (lf 136904835801273) (lf 112162668904506))) (node (node (node (lf 2483101701) (lf 837755299711893532) (lf 2483101701) (lf 2483101701)) (node (lf 2039993) (lf 138001997799494) (lf 2039993) (lf 2039993)) (node (lf 6510321749) (lf 855771894291628052) (lf 6510321749) (lf 6510321749)) (lf 3440955)) (node (node (lf 12013756563) (lf 918828887755554860) (lf 12013756563) (lf 12013756563)) (node (lf 125908377182403) (lf 1130517866014703642) (lf 125908377182403) (lf 125908377182403)) (node (lf 13134604257418382426180) (lf 130854233096230) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3441003)) (node (node (lf 2886000675) (lf 9150620988537844842550) (lf 2886000675) (lf 2886000675)) (node (lf 58829979623499) (lf 1130525565012131902) (lf 58829979623499) (lf 58829979623499)) (node (lf 130307430383788) (lf 1044953874765119568) (lf 130307430383788) (lf 130307430383788)) (lf 1026937269984591879)) (node (node (lf 90673421238059478307602444) (lf 1008918473160179788) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14295916739) (lf 130857454075912) (lf 14295916739) (lf 14295916739)) (lf 2105565) (lf 13422641224))) (node (node (node (lf 581639) (lf 9150503880653881835548) (lf 581639) (lf 581639)) (node (lf 1564735) (lf 1130514566271811592) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 828753600967917590) (lf 1826911) (lf 1826911)) (lf 3260743)) (node (node (lf 50031738707987) (lf 94565114232876) (lf 50031738707987) (lf 50031738707987)) (node (lf 8412670172896167501956) (lf 138001058660388) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1892455) (lf 7305793455477668479024) (lf 1892455) (lf 1892455)) (lf 3424633)) (node (node (lf 6778298373) (lf 981886979388653626) (lf 6778298373) (lf 6778298373)) (node (lf 51132458639373) (lf 1130525566756962392) (lf 51132458639373) (lf 51132458639373)) (lf 2023603) (lf 109961632350236)) (node (node (lf 4228259887) (lf 1008922871206690900) (lf 4228259887) (lf 4228259887)) (node (lf 118761551708356) (lf 127552744226828) (lf 118761551708356) (lf 118761551708356)) (lf 3350935) (lf 136353669906516))) (node (node (node (lf 81000834017446539126980612) (lf 981870487788011548) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 104465954111648) (lf 1130525561656688652) (lf 104465954111648) (lf 104465954111648)) (node (lf 53332287299617) (lf 999900282681540634) (lf 53332287299617) (lf 53332287299617)) (lf 3391829)) (node (node (lf 18143888236557) (lf 7822257256844736544822) (lf 18143888236557) (lf 18143888236557)) (node (lf 44535120453641) (lf 138001058709546) (lf 44535120453641) (lf 44535120453641)) (node (lf 9076843046387410583718) (lf 999906881764573252) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3408255)) (node (node (lf 15436529831) (lf 1035930175990972474) (lf 15436529831) (lf 15436529831)) (node (lf 8707854109071898132620) (lf 972852292208459784) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 974951) (lf 119858310889516)) (node (node (lf 12550856883) (lf 1035944469642133588) (lf 12550856883) (lf 12550856883)) (node (lf 66526426882121) (lf 7969786150348663422988) (lf 66526426882121) (lf 66526426882121)) (lf 3244303) (lf 126459138850916)))) (node (node (node (node (lf 548883) (lf 8043600157037493141532) (lf 548883) (lf 548883)) (node (lf 105015642841239) (lf 1117012562409242714) (lf 105015642841239) (lf 105015642841239)) (node (lf 12765570287955625000986) (lf 747682203089190932) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3195179)) (node (node (lf 5436088337) (lf 8043618180232095678508) (lf 5436088337) (lf 5436088337)) (node (lf 55530505183301) (lf 1130517865746268182) (lf 55530505183301) (lf 55530505183301)) (node (lf 7181475939) (lf 1044953871812329508) (lf 7181475939) (lf 7181475939)) (lf 3391845)) (node (node (lf 6375596055) (lf 1035927976699150390) (lf 6375596055) (lf 6375596055)) (node (lf 119310502109321) (lf 138002266783818) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315742821) (lf 7969903274725300846660) (lf 7315742821) (lf 7315742821)) (lf 837769590141796363)) (node (node (lf 1417261) (lf 1008916274808094792) (lf 1417261) (lf 1417261)) (node (lf 14027432137) (lf 7674728314962298044424) (lf 14027432137) (lf 14027432137)) (lf 1153058409375531192) (lf 123157785346106))) (node (node (node (lf 4630618117) (lf 900805693153017884) (lf 4630618117) (lf 4630618117)) (node (lf 34638576115755) (lf 74774642589704) (lf 34638576115755) (lf 34638576115755)) (node (lf 6241820701) (lf 127555160375316) (lf 6241820701) (lf 6241820701)) (lf 3309885)) (node (node (lf 1243039678521843716) (lf 8486421102795223040044) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 125908377215173) (lf 1130496975696117792) (lf 125908377215173) (lf 125908377215173)) (node (lf 128108474425541) (lf 1044943976341749798) (lf 128108474425541) (lf 128108474425541)) (lf 3285391)) (node (node (lf 11208532131) (lf 8043699252721969889338) (lf 11208532131) (lf 11208532131)) (node (lf 13758980291) (lf 138004682801220) (lf 13758980291) (lf 13758980291)) (node (lf 202317387923504) (lf 1044957173836922968) (lf 202317387923504) (lf 202317387923504)) (lf 116555346771979)) (node (node (lf 130303739125925) (lf 8412697194487219961932) (lf 130303739125925) (lf 130303739125925)) (node (lf 981901281160872082) (lf 738667307118788620) (lf 981901281160872082) (lf 981901281160872082)) (lf 25636552798) (lf 119860458373196))) (node (node (node (lf 13422895236) (lf 8412670146501176623132) (lf 13422895236) (lf 13422895236)) (node (lf 4228309023) (lf 138004279656456) (lf 4228309023) (lf 4228309023)) (node (lf 6510338079) (lf 127555698081814) (lf 6510338079) (lf 6510338079)) (lf 3162443)) (node (node (lf 85232590957989897410068490) (lf 8486484153190006341676) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12027664485213765386246) (lf 138004682539044) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 131407277777095) (lf 7969930285327948841008) (lf 131407277777095) (lf 131407277777095)) (lf 3539321)) (node (node (lf 11611185285) (lf 1116994970223034426) (lf 11611185285) (lf 11611185285)) (node (lf 114912724082829) (lf 138004683014238) (lf 114912724082829) (lf 114912724082829)) (lf 1859795) (lf 119857237147676)) (node (node (lf 1450033) (lf 8265123246295321624660) (lf 1450033) (lf 1450033)) (node (lf 52232775720983) (lf 7010456379322219577356) (lf 52232775720983) (lf 52232775720983)) (lf 3383707) (lf 15435874390))) (node (node (node (lf 112160656171140) (lf 1008892085552283676) (lf 112160656171140) (lf 112160656171140)) (node (lf 140749837828256) (lf 138001460477972) (lf 140749837828256) (lf 140749837828256)) (node (lf 123710025179345) (lf 1044926383752790048) (lf 123710025179345) (lf 123710025179345)) (lf 3359063)) (node (node (lf 33537319477261) (lf 8412553067204515938358) (lf 33537319477261) (lf 33537319477261)) (node (lf 48933166948361) (lf 1130514568553513002) (lf 48933166948361) (lf 48933166948361)) (node (lf 128108608659657) (lf 127556637884486) (lf 128108608659657) (lf 128108608659657)) (lf 3539327)) (node (node (lf 3288637449) (lf 8265060189303468556360) (lf 3288637449) (lf 3288637449)) (node (lf 1712327) (lf 1044917586049024008) (lf 1712327) (lf 1712327)) (lf 7986798647) (lf 11543593004)) (node (node (lf 12550824083) (lf 119853881704534) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769417) (lf 936849886958714892) (lf 66526963769417) (lf 66526963769417)) (lf 3195157) (lf 136354877866086)))) (node (node (node (node (lf 1335429) (lf 9150404801462079504412) (lf 1335429) (lf 1335429)) (node (lf 9076653869361651925158) (lf 9150621011627589025888) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029675162) (lf 891797393312530452) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3391789)) (node (node (lf 1812111379) (lf 837764095804915756) (lf 1812111379) (lf 1812111379)) (node (lf 97926681115943860034904130) (lf 1130493676758532122) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7181459491) (lf 1044931881713664038) (lf 7181459491) (lf 7181459491)) (lf 3539301)) (node (node (lf 10625756950164884652048) (lf 981884781439172662) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 128107132035209) (lf 138003608961118) (lf 128107132035209) (lf 128107132035209)) (node (lf 893005) (lf 130857454567492) (lf 893005) (lf 893005)) (lf 1026922976333217799)) (node (node (lf 33538124898341) (lf 1117002666804592712) (lf 33538124898341) (lf 33538124898341)) (node (lf 123159329734856) (lf 7969885227341442498568) (lf 123159329734856) (lf 123159329734856)) (lf 893021) (lf 136351925076026))) (node (node (node (lf 11074084997) (lf 9150485866255372320796) (lf 11074084997) (lf 11074084997)) (node (lf 11584825526706189451290) (lf 1130491476527284232) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 14832853197) (lf 999907975236206612) (lf 14832853197) (lf 14832853197)) (lf 3350935)) (node (node (lf 84023517546408279781031942) (lf 8265096202707324796972) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 117111747289221) (lf 1130514567882424352) (lf 117111747289221) (lf 117111747289221)) (node (lf 130307766132901) (lf 130857454321702) (lf 130307766132901) (lf 130307766132901)) (lf 3457393)) (node (node (lf 11476983971) (lf 918836585679126586) (lf 11476983971) (lf 11476983971)) (node (lf 1679437) (lf 130855172218950) (lf 1679437) (lf 1679437)) (lf 974931) (lf 1117012562409111563)) (node (node (lf 130303739076749) (lf 8486511192379956658252) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933972254741) (lf 101164465160204) (lf 48933972254741) (lf 48933972254741)) (lf 17249018081) (lf 13691076684))) (node (node (node (lf 106507) (lf 981870486714236956) (lf 106507) (lf 106507)) (node (lf 12819308721) (lf 1130494775330652172) (lf 12819308721) (lf 12819308721)) (node (lf 12913153249393756520478) (lf 1044949472826228758) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 3375437)) (node (node (lf 120409073868947) (lf 8486511174787770613804) (lf 120409073868947) (lf 120409073868947)) (node (lf 127007083520195) (lf 1130507971215212582) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407143526567) (lf 891817192172601406) (lf 131407143526567) (lf 131407143526567)) (lf 3391869)) (node (node (lf 1026915284114751620) (lf 981886980462428218) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912724033677) (lf 675614712372822024) (lf 114912724033677) (lf 114912724033677)) (lf 991349) (lf 10469851164)) (node (node (lf 401425) (lf 9150566961834990714964) (lf 401425) (lf 401425)) (node (lf 103367511432038939215151174) (lf 7010483400919983849484) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3260681) (lf 125358956118106))) (node (node (node (lf 139275) (lf 6863008545114027376684) (lf 139275) (lf 139275)) (node (lf 5033746499) (lf 122053643190292) (lf 5033746499) (lf 5033746499)) (node (lf 123709890896033) (lf 130854233047072) (lf 123709890896033) (lf 123709890896033)) (lf 3391835)) (node (node (lf 120957017759898) (lf 7822338321638029361206) (lf 120957017759898) (lf 120957017759898)) (node (lf 114912455614661) (lf 130853293170730) (lf 114912455614661) (lf 114912455614661)) (node (lf 136355080093924) (lf 127556906319946) (lf 136355080093924) (lf 136355080093924)) (lf 12482723851)) (node (node (lf 1400875) (lf 8043735289215570313288) (lf 1400875) (lf 1400875)) (node (lf 1827019) (lf 1044925282630533128) (lf 1827019) (lf 1827019)) (lf 16577781943) (lf 112162400469046)) (node (node (lf 1458340) (lf 1117015860944044118) (lf 1458340) (lf 1458340)) (node (lf 136904298930377) (lf 1044949472155140108) (lf 136904298930377) (lf 136904298930377)) (lf 3227927) (lf 7379472334386467536924)))) (node (node (node (node (lf 1597603) (lf 8043618171436002656284) (lf 1597603) (lf 1597603)) (node (lf 9076653868811560468630) (lf 1117019159479009382) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321755) (lf 999883785980035092) (lf 6510321755) (lf 6510321755)) (lf 3424567)) (node (node (lf 5570256915) (lf 8265042159511796252716) (lf 5570256915) (lf 5570256915)) (node (lf 117111478853827) (lf 138001058578458) (lf 117111478853827) (lf 117111478853827)) (node (lf 15504007363) (lf 936849888703545382) (lf 15504007363) (lf 15504007363)) (lf 3457383)) (node (node (lf 15100813469) (lf 1008906379203444790) (lf 15100813469) (lf 15100813469)) (node (lf 8560226109437932765320) (lf 1130511271360757822) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315497005) (lf 1044957172628963398) (lf 7315497005) (lf 7315497005)) (lf 1026932871938015239)) (node (node (lf 90673421238059478307651620) (lf 8486457149184428113996) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5704933395) (lf 1044949471886704648) (lf 5704933395) (lf 5704933395)) (lf 2105595) (lf 119860189937736))) (node (node (node (lf 13221798021) (lf 8265060165114212745244) (lf 13221798021) (lf 13221798021)) (node (lf 4094124077) (lf 1130500272620437512) (lf 4094124077) (lf 4094124077)) (node (lf 15101304989) (lf 127557308121108) (lf 15101304989) (lf 15101304989)) (lf 3227973)) (node (node (lf 1491095) (lf 9150539918246993887276) (lf 1491095) (lf 1491095)) (node (lf 7822338331541218279556) (lf 138004682506272) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1062977070778040484) (lf 972878686393663536) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3473779)) (node (node (lf 15235113123) (lf 8412670162993851039802) (lf 15235113123) (lf 15235113123)) (node (lf 42336231399437) (lf 138004682850378) (lf 42336231399437) (lf 42336231399437)) (lf 13651122103079349665842) (lf 136347495776267)) (node (node (lf 1062944631225090188) (lf 1026932872340865100) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311307530437) (lf 909804095509004300) (lf 119311307530437) (lf 119311307530437)) (lf 3187075) (lf 123159530176596))) (node (node (node (lf 1155085) (lf 1116978477548617756) (lf 1155085) (lf 1155085)) (node (lf 12416589985) (lf 1130507969470382092) (lf 12416589985) (lf 12416589985)) (node (lf 53332690051153) (lf 6125039693076896153626) (lf 53332690051153) (lf 53332690051153)) (lf 3211601)) (node (node (lf 981886983818403986) (lf 9150611975841031946284) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 44535120453701) (lf 1130525563401519142) (lf 44535120453701) (lf 44535120453701)) (node (lf 135805189808295) (lf 891820490707484740) (lf 135805189808295) (lf 135805189808295)) (lf 3506557)) (node (node (lf 127005875298467) (lf 1008908578226700346) (lf 127005875298467) (lf 127005875298467)) (node (lf 130305886822541) (lf 855758700151996424) (lf 130305886822541) (lf 130305886822541)) (lf 991351) (lf 109962706092076)) (node (node (lf 1499315) (lf 9150593983432754987092) (lf 1499315) (lf 1499315)) (node (lf 48934106603593) (lf 828753600296828940) (lf 48934106603593) (lf 48934106603593)) (lf 3244301) (lf 125359358771296))) (node (node (node (lf 9961448981879765155846) (lf 8264961094718503436332) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 15235326147) (lf 1130493676490096662) (lf 15235326147) (lf 15235326147)) (node (lf 141302345375905) (lf 7969741127546529169444) (lf 141302345375905) (lf 141302345375905)) (lf 3277151)) (node (node (lf 2214846491) (lf 8265096208204882935862) (lf 2214846491) (lf 2214846491)) (node (lf 119311039013063) (lf 1130512369932877872) (lf 119311039013063) (lf 119311039013063)) (node (lf 59930564976683) (lf 999917876880851032) (lf 59930564976683) (lf 59930564976683)) (lf 15033171975)) (node (node (lf 90067113590792198824411146) (lf 9150539933640156676168) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1958111) (lf 7969786148149640167432) (lf 1958111) (lf 1958111)) (lf 206716307161204) (lf 125356540198966)) (node (node (lf 34638307581975) (lf 8412724223781565628506) (lf 34638307581975) (lf 34638307581975)) (node (lf 136354006204616) (lf 720658405899026452) (lf 136354006204616) (lf 136354006204616)) (lf 3277083) (lf 8264916049926136627228))))) (node (node (node (node (node (lf 548869) (lf 6863008536317934354460) (lf 548869) (lf 548869)) (node (lf 101717107859607) (lf 9150612001129799385178) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909905995) (lf 999881586956746772) (lf 52232909905995) (lf 52232909905995)) (lf 3227943)) (node (node (lf 2214731785) (lf 7527109346167288709164) (lf 2214731785) (lf 2214731785)) (node (lf 1613893) (lf 1130507970141470742) (lf 1613893) (lf 1613893)) (node (lf 9445746397715736690848) (lf 1044931881579446308) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3490145)) (node (node (lf 4228112411) (lf 981884780365398070) (lf 4228112411) (lf 4228112411)) (node (lf 128106595147913) (lf 138004682637360) (lf 128106595147913) (lf 128106595147913)) (node (lf 13355929156955920744490) (lf 7674737355146901635140) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 837764092583575559)) (node (node (lf 12483657899) (lf 8265123239698251857992) (lf 12483657899) (lf 12483657899)) (node (lf 6510223437) (lf 130854232850440) (lf 6510223437) (lf 6510223437)) (lf 1153058410315186392) (lf 116560715481146))) (node (node (node (lf 4630585349) (lf 9150422815860589019164) (lf 4630585349) (lf 4630585349)) (node (lf 1531963) (lf 138002668888144) (lf 1531963) (lf 1531963)) (node (lf 6510321741) (lf 972865486348091412) (lf 6510321741) (lf 6510321741)) (lf 3473723)) (node (node (lf 14161240211) (lf 8043699245025388494892) (lf 14161240211) (lf 14161240211)) (node (lf 117111747322053) (lf 1130525562596212762) (lf 117111747322053) (lf 117111747322053)) (node (lf 13134604257418382426148) (lf 1044939578295173158) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3457387)) (node (node (lf 3422871587) (lf 7527172404258653405242) (lf 3422871587) (lf 3422871587)) (node (lf 58829979607107) (lf 138004682752062) (lf 58829979607107) (lf 58829979607107)) (node (lf 1958118) (lf 1071975472529342544) (lf 1958118) (lf 1958118)) (lf 1026937269984591883)) (node (node (lf 97318390292645) (lf 1026932871938097228) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916691) (lf 675616911396077580) (lf 14295916691) (lf 14295916691)) (lf 1941725) (lf 136352864600136))) (node (node (node (lf 9740205138888510980100) (lf 954848888681562140) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 34638576148527) (lf 1130517864806744072) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690034775) (lf 855785094336987158) (lf 53332690034775) (lf 53332690034775)) (lf 3342663)) (node (node (lf 85231410240267290920763402) (lf 1116987273641639980) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1630279) (lf 1130507971080994852) (lf 1630279) (lf 1630279)) (node (lf 1612353544697692230) (lf 7969876242132420296752) (lf 1612353544697692230) (lf 1612353544697692230)) (lf 3449251)) (node (node (lf 11611185315) (lf 1008908577555529786) (lf 11611185315) (lf 11611185315)) (node (lf 100344827939109294114947084) (lf 127557845295192) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 2056419) (lf 112160655638556)) (node (node (lf 3154468903) (lf 1026937269984608340) (lf 3154468903) (lf 3154468903)) (node (lf 120960574963908) (lf 130851279110156) (lf 120960574963908) (lf 120960574963908)) (lf 3482023) (lf 14630469718))) (node (node (node (lf 112711552835717) (lf 9150566931048665137180) (lf 112711552835717) (lf 112711552835717)) (node (lf 140750240546992) (lf 138004682342412) (lf 140750240546992) (lf 140750240546992)) (node (lf 12986944728738600517712) (lf 127555698114586) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3424597)) (node (node (lf 33537319477275) (lf 837769592020877366) (lf 33537319477275) (lf 33537319477275)) (node (lf 48933166964745) (lf 1130507971483648042) (lf 48933166964745) (lf 48933166964745)) (node (lf 9076870068535266164902) (lf 127556503666756) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3441023)) (node (node (lf 3288653861) (lf 7822338331533634011208) (lf 3288653861) (lf 3288653861)) (node (lf 8707854107422429315212) (lf 999873890375335944) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 974935) (lf 123156845821996)) (node (node (lf 12282388643) (lf 1117009263874359380) (lf 12282388643) (lf 12282388643)) (node (lf 53332287332425) (lf 1044931879968833548) (lf 53332287332425) (lf 53332287332425)) (lf 3260687) (lf 15301689444)))) (node (node (node (node (lf 548899) (lf 8264961085922410414108) (lf 548899) (lf 548899)) (node (lf 105015642742935) (lf 1026943867457142880) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765561280206010400794) (lf 765696601867108372) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3260715)) (node (node (lf 5436219409) (lf 8264979109117012951084) (lf 5436219409) (lf 5436219409)) (node (lf 55531042054213) (lf 1130525562327777302) (lf 55531042054213) (lf 55531042054213)) (node (lf 7181492323) (lf 130857454305316) (lf 7181492323) (lf 7181492323)) (lf 3424613)) (node (node (lf 6375858207) (lf 100062672371766) (lf 6375858207) (lf 6375858207)) (node (lf 128106595131529) (lf 138002669437008) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742797) (lf 7969930296323065118788) (lf 7315742797) (lf 7315742797)) (lf 900819985864507399)) (node (node (lf 26941055131685) (lf 9150593976835685220424) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101206733) (lf 7969876220142187741192) (lf 15101206733) (lf 15101206733)) (lf 2056411) (lf 125356808634426))) (node (node (node (lf 4630683653) (lf 8043681221830785957916) (lf 4630683653) (lf 4630683653)) (node (lf 34638576050203) (lf 137997836255240) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241755165) (lf 972881979022753812) (lf 6241755165) (lf 6241755165)) (lf 3211583)) (node (node (lf 10256632915856606773254) (lf 918828889097732140) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 117111478853765) (lf 1130500274231050272) (lf 117111478853765) (lf 117111478853765)) (node (lf 128108474425509) (lf 7969930279830390702118) (lf 128108474425509) (lf 128108474425509)) (lf 3375473)) (node (node (lf 11476967587) (lf 8265060181606887161914) (lf 11476967587) (lf 11476967587)) (node (lf 14698520779) (lf 1130514570432561222) (lf 14698520779) (lf 14698520779)) (node (lf 202317387923504) (lf 130857454731352) (lf 202317387923504) (lf 202317387923504)) (lf 1117009263874179083)) (node (node (lf 97318390243469) (lf 981896876067078220) (lf 97318390243469) (lf 97318390243469)) (node (lf 1744981) (lf 747674506507747340) (lf 1744981) (lf 1744981)) (lf 25636552766) (lf 123158993305676))) (node (node (node (lf 13422895236) (lf 8486457122796149047324) (lf 13422895236) (lf 13422895236)) (node (lf 11732412989545260630046) (lf 138004682309640) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6376087639) (lf 130854232965142) (lf 6376087639) (lf 6376087639)) (lf 3195211)) (node (node (lf 102814874558611) (lf 981879283881033772) (lf 102814874558611) (lf 102814874558611)) (node (lf 12027736542807803314182) (lf 1130496976098770982) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 131407277777063) (lf 1044949474571059248) (lf 131407277777063) (lf 131407277777063)) (lf 3187075)) (node (node (lf 15369347237) (lf 8265123232001670463546) (lf 15369347237) (lf 15369347237)) (node (lf 130305886871749) (lf 16846274792) (lf 130305886871749) (lf 130305886871749)) (lf 1859763) (lf 123155772080156)) (node (node (lf 401455) (lf 8412697198885266473044) (lf 401455) (lf 401455)) (node (lf 48934106488855) (lf 7969687071156861091852) (lf 48934106488855) (lf 48934106488855)) (lf 3178761) (lf 868438))) (node (node (node (lf 112161729912964) (lf 9150593952646429409308) (lf 112161729912964) (lf 112161729912964)) (node (lf 1597507) (lf 138001997414420) (lf 1597507) (lf 1597507)) (node (lf 123710025179297) (lf 1044931881311010848) (lf 123710025179297) (lf 123710025179297)) (lf 3424599)) (node (node (lf 51129505521677) (lf 837769593363054646) (lf 51129505521677) (lf 51129505521677)) (node (lf 48933703852041) (lf 1130517867088445482) (lf 48933703852041) (lf 48933703852041)) (node (lf 136904835915977) (lf 130855172767814) (lf 136904835915977) (lf 136904835915977)) (lf 11543085063)) (node (node (lf 162730942447652) (lf 918844282260521032) (lf 162730942447652) (lf 162730942447652)) (node (lf 1827025) (lf 1044919785072312328) (lf 1827025) (lf 1827025)) (lf 7986667575) (lf 136350985551916)) (node (node (lf 12416606373) (lf 1117012562409111638) (lf 12416606373) (lf 12416606373)) (node (lf 123709622493385) (lf 999900281742016524) (lf 123709622493385) (lf 123709622493385)) (lf 3227925) (lf 16643981418)))) (node (node (node (node (lf 1597573) (lf 7527109337371195686940) (lf 1597573) (lf 1597573)) (node (lf 9076653869361651925142) (lf 1117015860944126048) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029609626) (lf 909811792090447892) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3440941)) (node (node (lf 1812127763) (lf 9150422824656682041388) (lf 1812127763) (lf 1812127763)) (node (lf 97926090784102505085681668) (lf 1130494776270176282) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504023779) (lf 882806693175001126) (lf 15504023779) (lf 15504023779)) (lf 3359079)) (node (node (lf 10625756950164884652048) (lf 9150566945342316298294) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 128107668906121) (lf 16846225592) (lf 128107668906121) (lf 128107668906121)) (node (lf 892973) (lf 7969930297422576746566) (lf 892973) (lf 892973)) (lf 1026922976333217803)) (node (node (lf 24741897609229) (lf 8043735291414593568844) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 1044943974328483848) (lf 1728595) (lf 1728595)) (lf 892989) (lf 112163608428616))) (node (node (node (lf 13221568645) (lf 7822338307344378200092) (lf 13221568645) (lf 13221568645)) (node (lf 1126004372998078634) (lf 1130493675550572552) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 14832853149) (lf 127556636950548) (lf 14832853149) (lf 14832853149)) (lf 3547567)) (node (node (lf 12215050386) (lf 8412670155297269645356) (lf 12215050386) (lf 12215050386)) (node (lf 125907840311429) (lf 1130517866417356832) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108474179749) (lf 7969786166841337839658) (lf 128108474179749) (lf 128108474179749)) (lf 3482023)) (node (node (lf 12013854883) (lf 954865381355978810) (lf 12013854883) (lf 12013854883)) (node (lf 44535388921925) (lf 138004682817606) (lf 44535388921925) (lf 44535388921925)) (lf 811091) (lf 1026943867054456839)) (node (node (lf 792728653582860428) (lf 1008918473831350348) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 102762974726248130400632900) (lf 855760899175251980) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2105593) (lf 136353133035596))) (node (node (node (lf 221195) (lf 1008892084881113116) (lf 221195) (lf 221195)) (node (lf 12819308705) (lf 1130496974353940492) (lf 12819308705) (lf 12819308705)) (node (lf 15101321435) (lf 1044953870872805398) (lf 15101321435) (lf 15101321435)) (lf 3457357)) (node (node (lf 102265051635858) (lf 1008900881645305900) (lf 102265051635858) (lf 102265051635858)) (node (lf 15503794375) (lf 1130512369261789222) (lf 15503794375) (lf 15503794375)) (node (lf 127008828350631) (lf 999903583229689918) (lf 127008828350631) (lf 127008828350631)) (lf 3416479)) (node (node (lf 3691372583) (lf 9150566947541339553850) (lf 3691372583) (lf 3691372583)) (node (lf 121510062301325) (lf 693629111150739464) (lf 121510062301325) (lf 121510062301325)) (lf 958565) (lf 136349911810076)) (node (node (lf 1450156) (lf 8412724220483030745172) (lf 1450156) (lf 1450156)) (node (lf 103367511432038939215151126) (lf 7969714092754625363980) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3326217) (lf 126458467762266))) (node (node (node (lf 253969) (lf 7527091331768779194412) (lf 253969) (lf 253969)) (node (lf 13356277955) (lf 16846274580) (lf 13356277955) (lf 13356277955)) (node (lf 141302345441489) (lf 7969930276531855818784) (lf 141302345441489) (lf 141302345441489)) (lf 3440987)) (node (node (lf 990879889489084556) (lf 8043699250522946633782) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 119310502125765) (lf 138004682588202) (lf 119310502125765) (lf 119310502125765)) (node (lf 128108541542600) (lf 972891881070067792) (lf 128108541542600) (lf 128108541542600)) (lf 14227767307)) (node (node (lf 58827026571307) (lf 8265096218100487585864) (lf 58827026571307) (lf 58827026571307)) (node (lf 1958091) (lf 828753600028393480) (lf 1958091) (lf 1958091)) (lf 136356019617974) (lf 116560447045686)) (node (node (lf 1507492) (lf 125351439925334) (lf 1507492) (lf 1507492)) (node (lf 1117015867454554312) (lf 8191327223218675843084) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3277079) (lf 7527046286976412385308)))) (node (node (node (node (lf 106663500726404) (lf 8264979100320919928860) (lf 106663500726404) (lf 106663500726404)) (node (lf 1515703) (lf 137997837049864) (lf 1515703) (lf 1515703)) (node (lf 6241869909) (lf 127553683800084) (lf 6241869909) (lf 6241869909)) (lf 3522871)) (node (node (lf 10403111059) (lf 900814490588217388) (lf 10403111059) (lf 10403111059)) (node (lf 125907571876035) (lf 1130507970409906202) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504007331) (lf 972878685722574886) (lf 15504007331) (lf 15504007331)) (lf 3539303)) (node (node (lf 15033704604) (lf 9150593966940080570422) (lf 15033704604) (lf 15033704604)) (node (lf 8560262142083443769480) (lf 1130512370872401982) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906676941) (lf 130857454583878) (lf 15906676941) (lf 15906676941)) (lf 1117004865827602443)) (node (node (lf 90673421184014633310388236) (lf 954875278302806092) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 6107619411) (lf 1044953869933281288) (lf 6107619411) (lf 6107619411)) (lf 2056429) (lf 123158724870216))) (node (node (node (lf 73735) (lf 8412634117704157593628) (lf 73735) (lf 73735)) (node (lf 4094124061) (lf 138001058430984) (lf 4094124061) (lf 4094124061)) (node (lf 14832804045) (lf 999917870841004052) (lf 14832804045) (lf 14832804045)) (lf 3162439)) (node (node (lf 12215050386) (lf 981879282807259180) (lf 12215050386) (lf 12215050386)) (node (lf 8412634141899923931268) (lf 1130494776941264932) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1044961022799544484) (lf 127555698294832) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3252619)) (node (node (lf 1351717) (lf 8486457139288823463994) (lf 1351717) (lf 1351717)) (node (lf 51132458688525) (lf 1130525566220091472) (lf 51132458688525) (lf 51132458688525)) (lf 2056439) (lf 94568469331996)) (node (node (lf 1062946280693858444) (lf 9150611993433217990732) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 121510599237829) (lf 936825693675880460) (lf 121510599237829) (lf 121510599237829)) (lf 3195139) (lf 125358553464916))) (node (node (node (lf 42334217805837) (lf 8265123215508996046876) (lf 42334217805837) (lf 42334217805837)) (node (lf 17248493745) (lf 1130512367516958732) (lf 17248493745) (lf 17248493745)) (node (lf 53332690018385) (lf 7010483408616565243930) (lf 53332690018385) (lf 53332690018385)) (lf 3244369)) (node (node (lf 119859250946194) (lf 1035922479409578028) (lf 119859250946194) (lf 119859250946194)) (node (lf 48933166964805) (lf 130853024735270) (lf 48933166964805) (lf 48933166964805)) (node (lf 9076870068535266394310) (lf 909834889216999492) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3539325)) (node (node (lf 12215181474) (lf 9150593969139103825978) (lf 12215181474) (lf 12215181474)) (node (lf 8707854109071898132676) (lf 891787497707831304) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 8121147495) (lf 112161729380396)) (node (node (lf 1532083) (lf 8486529211176512684116) (lf 1532083) (lf 1532083)) (node (lf 66526426882133) (lf 1044926382410612748) (lf 66526426882133) (lf 66526426882133)) (lf 3326221) (lf 126458870415456))) (node (node (node (lf 1140957193) (lf 8486322023603420708908) (lf 1140957193) (lf 1140957193)) (node (lf 14161600707) (lf 1130494776001740822) (lf 14161600707) (lf 14161600707)) (node (lf 9445746397716005191888) (lf 1044926384021225508) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3318163)) (node (node (lf 2214846487) (lf 8412670160794827784246) (lf 2214846487) (lf 2214846487)) (node (lf 128107132035271) (lf 1130514568956166192) (lf 128107132035271) (lf 128107132035271)) (node (lf 58830516477995) (lf 127557845844056) (lf 58830516477995) (lf 58830516477995)) (lf 15033171979)) (node (node (lf 90068884532267570048622602) (lf 981894675970048072) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1071978771065159878) (lf 1044931879700398088) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 1693419988264583256) (lf 12214681654)) (node (node (lf 11437512784544503578662) (lf 1008926170412744794) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136354476007624) (lf 891795194289242132) (lf 136354476007624) (lf 136354476007624)) (lf 3178785) (lf 8412490002516081475612))))) (node (node (node (node (node (lf 155659) (lf 7527091322972686172188) (lf 155659) (lf 155659)) (node (lf 135802102669479) (lf 1035947768177016922) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232909840411) (lf 127553415331860) (lf 52232909840411) (lf 52232909840411)) (lf 3457321)) (node (node (lf 3288473609) (lf 7822257251347178405932) (lf 3288473609) (lf 3288473609)) (node (lf 55531042021443) (lf 1130512368188047382) (lf 55531042021443) (lf 55531042021443)) (node (lf 9445746396616225063072) (lf 130854233079844) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3514795)) (node (node (lf 6375596059) (lf 1008906378532274230) (lf 6375596059) (lf 6375596059)) (node (lf 114912455598217) (lf 138001461477438) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941613) (lf 7969885260326791331908) (lf 1941613) (lf 1941613)) (lf 94565113888779)) (node (node (lf 102266125508770) (lf 981894677043822664) (lf 102266125508770) (lf 102266125508770)) (node (lf 6510223433) (lf 1044939576281907208) (lf 6510223433) (lf 6510223433)) (lf 1153058410315186360) (lf 12482953274))) (node (node (node (lf 1409392645) (lf 7527172387765978988572) (lf 1409392645) (lf 1409392645)) (node (lf 34638710399019) (lf 16846274677) (lf 34638710399019) (lf 34638710399019)) (node (lf 6510321693) (lf 101166210138132) (lf 6510321693) (lf 6510321693)) (lf 3506491)) (node (node (lf 1243008891726479364) (lf 8265060173910305767468) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 125907840344261) (lf 138004279803930) (lf 125907840344261) (lf 125907840344261)) (node (lf 13134604257418382180388) (lf 7969876236634862157862) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3506539)) (node (node (lf 3422904355) (lf 7822338323837052616762) (lf 3422904355) (lf 3422904355)) (node (lf 12175256454401242972170) (lf 1130512371275055172) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 24696946768) (lf 1044957173300052048) (lf 24696946768) (lf 24696946768)) (lf 1035944469373550599)) (node (node (lf 97318390292621) (lf 112157300277324) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569923) (lf 693631310173995020) (lf 14698569923) (lf 14698569923)) (lf 140754267504860) (lf 116561923440716))) (node (node (node (lf 1122436) (lf 8043735265026314502172) (lf 1122436) (lf 1122436)) (node (lf 4228341815) (lf 1130522262853320712) (lf 4228341815) (lf 4228341815)) (node (lf 6510338139) (lf 882806692101259286) (lf 6510338139) (lf 6510338139)) (lf 3408201)) (node (node (lf 85232590831888008332066826) (lf 8265123224305089069100) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 56630687899719) (lf 1130514568150859812) (lf 56630687899719) (lf 56630687899719)) (node (lf 1612353544697692198) (lf 7969885249331675054128) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3473785)) (node (node (lf 125905692565667) (lf 1026922976333447226) (lf 125905692565667) (lf 125905692565667)) (node (lf 100344827939107644646129676) (lf 138004280311896) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 2056403) (lf 116558702215196)) (node (node (lf 4228243499) (lf 116555346788436) (lf 4228243499) (lf 4228243499)) (node (lf 120960776315076) (lf 6051225687487578062860) (lf 120960776315076) (lf 120960776315076)) (lf 3514795) (lf 15033172054))) (node (node (node (lf 112711552966797) (lf 8412724189696705167388) (lf 112711552966797) (lf 112711552966797)) (node (lf 140750240546976) (lf 138000118136852) (lf 140750240546976) (lf 140750240546976)) (node (lf 12986944728738600517664) (lf 130857454223386) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3473749)) (node (node (lf 15944730714125) (lf 8043618185729653817398) (lf 15944730714125) (lf 15944730714125)) (node (lf 48933703852101) (lf 1130511270018580522) (lf 48933703852101) (lf 48933703852101)) (node (lf 9076870067985174806694) (lf 130855038550084) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3473791)) (node (node (lf 2617548809) (lf 918844280918343752) (lf 2617548809) (lf 2617548809)) (node (lf 8707854109071898083468) (lf 127552475791368) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 974903) (lf 125355869110316)) (node (node (lf 12282388627) (lf 1008926169741606998) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769429) (lf 882806691430170636) (lf 66526963769429) (lf 66526963769429)) (lf 3293455) (lf 136354743648356)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8412535038512355262492) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 135802505322647) (lf 9150612004428334268512) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245066907) (lf 792718200033984532) (lf 122610245066907) (lf 122610245066907)) (lf 3309867)) (node (node (lf 1204243) (lf 8412553061706957799468) (lf 1204243) (lf 1204243)) (node (lf 55531042086981) (lf 138004682424342) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913024067) (lf 828755801064947750) (lf 6913024067) (lf 6913024067)) (lf 3457381)) (node (node (lf 1318945) (lf 1116992771199778870) (lf 1318945) (lf 1318945)) (node (lf 128107668971721) (lf 118759604789336) (lf 128107668971721) (lf 128107668971721)) (node (lf 7315742765) (lf 1044949475913236548) (lf 7315742765) (lf 7315742765)) (lf 900819985864507403)) (node (node (lf 33538393350187) (lf 1026930673317609544) (lf 33538393350187) (lf 33538393350187)) (node (lf 15101206729) (lf 1044942874816839688) (lf 15101206729) (lf 15101206729)) (lf 2056379) (lf 126456320278586))) (node (node (node (lf 4630814725) (lf 8265042150715703230492) (lf 4630814725) (lf 4630814725)) (node (lf 11584834534455804051498) (lf 1130485978969063432) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 15101305051) (lf 127556100014100) (lf 15101305051) (lf 15101305051)) (lf 3277119)) (node (node (lf 10256777031044682629126) (lf 9150503889449974857772) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 125907571875973) (lf 138001058627616) (lf 125907571875973) (lf 125907571875973)) (node (lf 125909316706469) (lf 1044949473899970598) (lf 125909316706469) (lf 125909316706469)) (lf 3408241)) (node (node (lf 12013838499) (lf 8412634134196832010298) (lf 12013838499) (lf 12013838499)) (node (lf 120410282221763) (lf 1130517868967493702) (lf 120410282221763) (lf 120410282221763)) (lf 958547) (lf 1026940568519524359)) (node (node (lf 130304007577765) (lf 9150566957436944203852) (lf 130304007577765) (lf 130304007577765)) (node (lf 51132995625029) (lf 765688905285664780) (lf 51132995625029) (lf 51132995625029)) (lf 210014640521278) (lf 125358016593996))) (node (node (node (lf 1638537) (lf 954848890023739420) (lf 1638537) (lf 1638537)) (node (lf 12819325111) (lf 137998104690700) (lf 12819325111) (lf 12819325111)) (node (lf 6376087583) (lf 1044942875756363798) (lf 6376087583) (lf 6376087583)) (lf 3244363)) (node (node (lf 120407060603027) (lf 9150566939844758159404) (lf 120407060603027) (lf 120407060603027)) (node (lf 12027736550504384708614) (lf 1130500274633703462) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 135805324288199) (lf 1044953872617635888) (lf 135805324288199) (lf 135805324288199)) (lf 3219847)) (node (node (lf 125905692565637) (lf 8412697184591615311930) (lf 125905692565637) (lf 125905692565637)) (node (lf 112713566560397) (lf 630578715964833800) (lf 112713566560397) (lf 112713566560397)) (lf 1728691) (lf 125354795368476)) (node (node (lf 3288702993) (lf 8486484175180238897236) (lf 3288702993) (lf 3288702993)) (node (lf 52232641372183) (lf 6051252709085342334988) (lf 52232641372183) (lf 52232641372183)) (lf 3211529) (lf 16643981398))) (node (node (node (lf 112161730035853) (lf 1026906484061798428) (lf 112161730035853) (lf 112161730035853)) (node (lf 4765294659) (lf 138002265882644) (lf 4765294659) (lf 4765294659)) (node (lf 123709890961617) (lf 999900283084193824) (lf 123709890961617) (lf 123709890961617)) (lf 3490135)) (node (node (lf 33537050976269) (lf 7527172402059630149686) (lf 33537050976269) (lf 33537050976269)) (node (lf 12101460473106039095364) (lf 1130522265135022122) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 136904835899593) (lf 936859785516154954) (lf 136904835899593) (lf 136904835899593)) (lf 12214255627)) (node (node (lf 162730271342600) (lf 9150503904843137646664) (lf 162730271342600) (lf 162730271342600)) (node (lf 1958097) (lf 1044923083607244808) (lf 1958097) (lf 1958097)) (lf 16712130791) (lf 102266795671606)) (node (node (lf 12349489316) (lf 1026943867054456918) (lf 12349489316) (lf 12349489316)) (node (lf 136904298930389) (lf 127555697999884) (lf 136904298930389) (lf 136904298930389)) (lf 3162391) (lf 6715389547731715719196)))) (node (node (node (node (lf 1335443) (lf 7822257242551085383708) (lf 1335443) (lf 1335443)) (node (lf 9076626847213796245654) (lf 1035953265735155812) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224362949183415074970) (lf 936833390257324052) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3457325)) (node (node (lf 3422740499) (lf 7822320301741961707564) (lf 3422740499) (lf 3422740499)) (node (lf 97926681079912863791333380) (lf 1130496975293464602) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369789635) (lf 891813892429758502) (lf 15369789635) (lf 15369789635)) (lf 3408231)) (node (node (lf 1297089471455674384) (lf 8412724203990356328502) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 8560262142083443769540) (lf 15973417077) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315693645) (lf 1044949476047454278) (lf 7315693645) (lf 7315693645)) (lf 1116994970222805003)) (node (node (lf 33538393350181) (lf 8265096220299510841420) (lf 33538393350181) (lf 33538393350181)) (node (lf 5839167571) (lf 1044946173351772168) (lf 5839167571) (lf 5839167571)) (lf 761917) (lf 116561655005256))) (node (node (node (lf 11074117765) (lf 918820091662532636) (lf 11074117765) (lf 11074117765)) (node (lf 1126004372998078618) (lf 1130494775062216712) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101305045) (lf 127556905418772) (lf 15101305045) (lf 15101305045)) (lf 3178821)) (node (node (lf 1237138) (lf 8486457131592242069548) (lf 1237138) (lf 1237138)) (node (lf 125908377182341) (lf 999887086058979360) (lf 125908377182341) (lf 125908377182341)) (node (lf 130307497435301) (lf 1044931881982099498) (lf 130307497435301) (lf 130307497435301)) (lf 3359091)) (node (node (lf 15235080355) (lf 8043735281518988918842) (lf 15235080355) (lf 15235080355)) (node (lf 51132727140427) (lf 1130517869235929162) (lf 51132727140427) (lf 51132727140427)) (lf 811059) (lf 125351439925259)) (node (node (lf 1062946280693907620) (lf 9150593979034708475980) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 102762974726248130400632852) (lf 882782497342128140) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2105569) (lf 14227783764))) (node (node (node (lf 352267) (lf 1026906483659030556) (lf 352267) (lf 352267)) (node (lf 17248542905) (lf 1130500272888872972) (lf 17248542905) (lf 17248542905)) (node (lf 15034212570) (lf 130857454190614) (lf 15034212570) (lf 15034212570)) (lf 3490125)) (node (node (lf 119857237680274) (lf 9150593961442522431532) (lf 119857237680274) (lf 119857237680274)) (node (lf 126457260597442) (lf 1130514568285077542) (lf 126457260597442) (lf 126457260597442)) (node (lf 135805726941351) (lf 127556101013566) (lf 135805726941351) (lf 135805726941351)) (lf 3441021)) (node (node (lf 6912663591) (lf 8412724206189379584058) (lf 6912663591) (lf 6912663591)) (node (lf 130306155323533) (lf 747672307484491784) (lf 130306155323533) (lf 130306155323533)) (lf 958549) (lf 100067101294636)) (node (node (lf 1466419) (lf 8486511196778003169364) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 7969732107153134878732) (lf 1777753) (lf 1777753)) (lf 3178765) (lf 14630600794))) (node (node (node (lf 253963) (lf 7822239236948668891180) (lf 253963) (lf 253963)) (node (lf 13624713411) (lf 1130488178931875862) (lf 13624713411) (lf 13624713411)) (node (lf 123709622460577) (lf 8191327234213792120864) (lf 123709622460577) (lf 123709622460577)) (lf 3473755)) (node (node (lf 120956816408716) (lf 8265060179407863906358) (lf 120956816408716) (lf 120956816408716)) (node (lf 128106595147973) (lf 1130507971886301232) (lf 128106595147973) (lf 128106595147973)) (node (lf 136355080093896) (lf 127557308973136) (lf 136355080093896) (lf 136355080093896)) (lf 704523)) (node (node (lf 58827831877675) (lf 8412670170690432434248) (lf 58827831877675) (lf 58827831877675)) (node (lf 1827015) (lf 7969741112153366380552) (lf 1827015) (lf 1827015)) (lf 2039929) (lf 12214517814)) (node (node (lf 1499191) (lf 1117018059967332438) (lf 1499191) (lf 1499191)) (node (lf 123159866671304) (lf 1044953870201716748) (lf 123159866671304) (lf 123159866671304)) (lf 3326231) (lf 7822194192156302082076)))) (node (node (node (node (lf 872488965) (lf 8412553052910864777244) (lf 872488965) (lf 872488965)) (node (lf 16711622839) (lf 137999045009434) (lf 16711622839) (lf 16711622839)) (node (lf 6241869901) (lf 738678302235164692) (lf 6241869901) (lf 6241869901)) (lf 3359035)) (node (node (lf 12013723795) (lf 9150485875051465343020) (lf 12013723795) (lf 12013723795)) (node (lf 117111747289283) (lf 1130512368456482842) (lf 117111747289283) (lf 117111747289283)) (node (lf 1035953273856082082) (lf 999900283486847014) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3359083)) (node (node (lf 1335331) (lf 1026920777712959542) (lf 1335331) (lf 1335331)) (node (lf 8560262142083443753096) (lf 1130514569895690302) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906676909) (lf 1044953874362466378) (lf 15906676909) (lf 15906676909)) (lf 116554004594695)) (node (node (lf 90673421238059478307651596) (lf 9150539935839179931724) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5839151123) (lf 1071975467697504264) (lf 5839151123) (lf 5839151123)) (lf 2056413) (lf 125357748158536))) (node (node (node (lf 188423) (lf 8486421093999130017820) (lf 188423) (lf 188423)) (node (lf 4094009373) (lf 1130507969201946632) (lf 4094009373) (lf 4094009373)) (node (lf 14832803997) (lf 127557845057556) (lf 14832803997) (lf 14832803997)) (lf 3211591)) (node (node (lf 1269787) (lf 1008900880974135340) (lf 1269787) (lf 1269787)) (node (lf 8412670170696942895236) (lf 1130496975964553252) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1062975421309026468) (lf 130854233178160) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3375481)) (node (node (lf 6778298403) (lf 954865382698156090) (lf 6778298403) (lf 6778298403)) (node (lf 59928820162629) (lf 138004280246352) (lf 59928820162629) (lf 59928820162629)) (lf 2023651) (lf 100066027552796)) (node (node (lf 3288719403) (lf 1117004865827848268) (lf 3288719403) (lf 3288719403)) (node (lf 990910679573217476) (lf 972854491231715340) (lf 990910679573217476) (lf 990910679573217476)) (lf 3252619) (lf 126458065109076))) (node (node (node (lf 80999653353768227677749252) (lf 8412697168098940895260) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 17248493729) (lf 1130514566540247052) (lf 17248493729) (lf 17248493729)) (node (lf 53332690018337) (lf 7969714100451206758426) (lf 53332690018337) (lf 53332690018337)) (lf 3342673)) (node (node (lf 1286173) (lf 1116987273641803820) (lf 1286173) (lf 1286173)) (node (lf 40136939708425) (lf 138004682555430) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266394278) (lf 936856486981271620) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3359103)) (node (node (lf 15436406946) (lf 1026922976736215098) (lf 15436406946) (lf 15436406946)) (node (lf 8117504253868195217548) (lf 909801896485748744) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 8121147479) (lf 116559775957036)) (node (node (lf 1466531) (lf 1026937270387376212) (lf 1466531) (lf 1466531)) (node (lf 53332287348809) (lf 7969759128750899150860) (lf 53332287348809) (lf 53332287348809)) (lf 3162383) (lf 15033253984))) (node (node (node (lf 2214731789) (lf 819749697295401004) (lf 2214731789) (lf 2214731789)) (node (lf 15235342531) (lf 1130496975025029142) (lf 15235342531) (lf 15235342531)) (node (lf 8302034753247350751392) (lf 7969759141945038684196) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3375457)) (node (node (lf 4228128799) (lf 8486457137089800208438) (lf 4228128799) (lf 4228128799)) (node (lf 114912455614601) (lf 1130517867491098672) (lf 114912455614601) (lf 114912455614601)) (node (lf 1630362445917470794) (lf 130856380727384) (lf 1630362445917470794) (lf 1630362445917470794)) (lf 15435874315)) (node (node (lf 90068884532267569981440010) (lf 1008916274136924232) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1712209) (lf 882806691161735176) (lf 1712209) (lf 1712209)) (lf 206716307144792) (lf 136351656640566)) (node (node (lf 101717107957927) (lf 9150593986731289870426) (lf 101717107957927) (lf 101717107957927)) (node (lf 1117015867454554312) (lf 909809593067159572) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3211553) (lf 8486276978811053899804))))))
set_option maxRecDepth 524288 in
private def p23881 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x62456b812d02ce2b1a745cb4b079e2a3a744c36916813a1e2038b4a9d0b2bc4576840706d22baa741c3cf12853a0600280449cff371c57a45e98bd201ea73eca8d080e2a2273dce6f164939166e68e45019602545474e779cee2aaa73cc03d015d39de0708a669ceb130c0b181f7049939ce009815e9ce30f3c5444e6f838e2bd2736c1f702b939ae2e8865c9cd308fc6a84e67838e08b4005800d01960c940bf4e65854212fa731c3cf1c01398608782689bbb1af46ee4e5f8bbe01ea72ece4f03862b9272dcadf03922c92564c12d02ce2b221a7c167069d396654a816915311ae636a86b90a75395e091822d031605ea70bce1715313956116824c9ca7116422b4e5195ea06945654e4f838e06fc57b4e4d88c20f3c4a24e4b89a22d32724c4c302bd391e355862e9b87003c03d8dc30b79179e2f3817b0c1f19f4307434f8b1e2b041a78ae09c8b391455441a5825a0692722c22d15e918ee35e863a9c8718cc32241a78b1e069c0c24ded9bda01ea720c5e100f511ee03d838908f6177a2f5c5eb014d06962c781a5030d37260958dc89c7f00f403e805f008a38f62e885da9c7702540564e39845a05ea71bc41b073a111420549b994020c8c4dc4e3580ae05ea22fc55308bd371e2c78dc68c431b543104e33807a021407e8111015a37543004e318c6617726f9c1ad1be538be12c8a989c5b04f40f94e2b8796152410e81f09c5315ec6d4c5990d821b5436946078d6a181a6cbc2e3144301ec6d4804487970f2c6cb8a209c4b011c008803101f2036a6cbc2470ef928862c787908b8f171c334461f82ca2b121e5c58f0f220f2c3be445f8ab615ea1e5cdd91c4a159c2c6859b0b1e088c7138a21153a1fb43eb83cb04d2036408d87df088e365c6c643cb9c3a07642cf859b04b62ac471482310c3e18a437086350d7e1bac2be8d8d07ae117c1e58443090227c2714c59f047608f43b58753035a03e2713c58f04a138962a481f29c471b8c339c6d50ce538863eb844d0f991b0e36286c29c3f179c03d4e1d953a36ac5424a839506386e6d58a9a9c3319bc34386e88cc71b543314e1784a62a6a70ac11b04d1384e2b284490b5d38360108a6a9b6f076412382308bd717ac36785ce958736e46db8e0d15a205940b48ac3147a384601980469aaf355c5184e0f870a0c8c59b4e0d9b6e14942668b149bb706fc0e08acc9b9700fc5788ae91bb6042c6e54dfd8b1e080c1284abd82d62af26dbc58f1b6d2afe6fe8a7701f629e2528cabf14a229526b6c0331ad9382e575837115d138260568a7e9c0f021c0408a289c0b05940b48a34957f06640c88abe9c0718042e8c6bd0ba1380601f807b1ba602ca6ffc6e10c3d37f607e8103152129460c68a509bf7163c2a4853d04aa085c1284df98d9e17626a8c53b0b32354435b4df78b5e1b7e2cc8d510dbd37d669c86889b6b14ec6da86889be700dc0344df18d9e182a6f7c11b04d537b62ef86cd0bad37ae01880689bd3167c01880f68b87191403d85c30bd1379e2f1807a9bcb1af43204de38082010c56a4de184e60f3c1674ddf802e0622556c0f1155937762f980ac9bb7023c04a8d99152d37662a481f09baf374c03d4dd19ba201ea6eac6bd0be5374e2f986bd0bc537462f28d690159373e08181071519373602a8057152d17be36685ee9b5336a42e64dcb879e02ca6e4c20102b9371e09981889b8b040c05640f181e236fa31ec169160916ee36785f8869f04b40c4434b86660dc41a7834b166a2cac5a0826f05b616ec1b98b4a8b7f1b3431e45bb8086041c03d85df0bc616ec2df86590c820e2422282ca9b871b3c2f04dc18bfa044a6dfc58f0b1a03626dec16915bd36ee08880a70bfe1b3c2f54db98b1e2c646dbc21d04a136d637086b69b67163c0c24db18062011a6d7c6e31b5b1b543504dab8b1e163404e80dc9b531b342ef4da7966a0dc459d4da582560572359c12b02bd17162e286b29b47156c6d0c5ad1a7615e26cfc035060d36762cf854705560efa6cdc37f06b936662c7858d01b934f62ad8d3c9b2f34ec2bd4d9587d60e1c6bc4d93854a187621e83be8b93172430e4137826a04dc2a84d9189da16122e3c5c70d91363e35f85cb8b961b7c6c6c55b0b5d362e0ed81f09b1315c42da82210b11361e096803702a536162b385ae9b07119433186d50d01360621985a68ccb1b1433246278cf21a1c31346718dc219c26bfc11b090d19ae370866a9afb15146a94d7b8b56149c36f86e10d5935e62bc84650d071b0c36286829aef12e42d283be9aeb155c1ed8397076935ce0088019057535c611c8d6f825a060a6b6c315009908e62c782389ad70b845ca4d698d5617d26b3c1dd03dd35962cc868d0d8a1b5a097c12f026215426b1c311009135862da858a9abf0c2c0244d5d88720d9a6adc5210b4d3566186804a88f71b3432c447388f611cc2d34d579486101c5244307860e01226aac151029200726a9c4410b4d354637086d09a9f143419185029a9b154c2bd84a51a971b04345c6d50d1535260cd86178b32185c35a86d89a8f151c6a2c5211a8710e42d34d41883e0c8c2064d3f8836102a69ec57b0b5a34ee35f8d398dc21b7a69bc0a501ad34d62a5854102ba138a2bec5530ac215f2699c3a3074a0072698c41b088a0e74204416d82ae05b22bcc5530af134be1c18387136d) (q (ReplayFast.packedGroup 6 0x346e380c300aa00f42cf859b021e120c557807b15a2118459181c715e12b462c6858f129a27f40bc824915c92abe74a85e30d7a19042f086cf0bf237f471d8eb1163d29662a98d3c8427094c12c8aae801b00346dc8212801b084c129836f161a084c12c837b14b20de4129800d1611296608380fb15710036109825315a2084c1ba825300aa00340e28e95161609cc6fe82530186015431f86cf0c9a0c9c19c8ae3034e2962006c58f04a207dc01e807b0bc61af432086051d2a38ec00681588baf10b46a842138bae084c590836f1649084e10985d71ca5084e2eb82131cb62c9a722cb3506d62d02593cadf020a015401e807b0bc21b3c326860b0bf2030c2c6858f1696289c5a0834b06d22cec11681231cce254c06480cb02f6196e19384fb09fa16a4216809b013239a2109c1050bae030c02a803d0a9214f41ba836f06f22cdc59e8ad9165e072403d85e10bc61b3c35e85f90c823a546f08a8b04263aca2ebcb270cb6175a595c6cf0c992c9e2eb837b1cb60dec02a8105007a01ec2f086cf0bf2030c1a58645845a032c0478095016e2a3a2ebc6450bae2c741bc8b248baf19140618055007a04142eb8e5b00f62b262f086cf0c1617e408280551b4e0d2c73385e10d9e19342fc8105018601546d3834b064e08b41998335067203245958a6501be297601c806a8baf041402a858f06ea0de45968ad5039201ec2ef85e10d9a1b3c2eb85f90c1619345648327000a399c57481a7030a29740c580629593072402a8333066a0ce45938a5d034e00e45748e5700d919163228b2315a6041c59280c300aa00f41ba8b1f04e629ec53ece951bf929ee31f86410d9e1af432685e3064e01ec19c81c514b6069c572464580aa00f408286451cb601ec2f086cf0bf23a7453d8a5301863aca53dc055020a00f403d85e10d9e17e406180bf1c8a2b240d283cf14f6059c53e4e9d8bc61af432085df0d9a1734718c2e3007a3ab2322c10500aa00f42c786451d6a01ec0e381c915b62b341e7818914fa005c05b4a538a9214f4109c0bb04b6084a322c375020a0b8c02a803d0b1e3adc03d81c703922b1c5668273034e06141658a530316191419c8e311d393ade01e85e10bc61b3c35e85f90c823ac41654eb586ea17842f186cf0d7a17e43208eb11d2a38ea759c0b71cef041402a858f002e023c0c480cb018e08b473b4eb1820a030c02a800b04e6032c1168ac69d5f01ec6e980ae9d5b011400282ca9d570db45904abf817e163c07d8abf15623aa610682509d4f0db412c8b209ca305a456a417d82d22b62061c17d0186196e1bd8b248bb3007c19c80610bb21b3c32d8e509d4b29840d38aec9d472bd40d38a6482fb05f40448e53018505f6061837302f93a6e174838882fb05f40618e7386ee0dec59a46a18d421b5431ec6e30b5505f60618e9b1d4618f40e38055020a00f403d85e30d7a19042f086cf0c16177c3668659045a030c7298dfd1ca2130c1998323067239cc0be818b06f601b45324e9b81863a6c751c37b16753a6e31e81c700aa041401e807b0bc21b3c30585df0d9a196411680c31ca63944191817f02460dec56f4e5386da0dec5a04e518b1a0b8c72983888c7b030c1bd8af51b8e2b7c31e834b95ea371c56f81671ca109b60e181c9159d030e0618b4b01862c940618e9b0696041c02a826d01123a22136c1c7007a01ec2ef85e30d9a1af432c864106e22cd4744803d05c61634226844705960e24136833306610d2e061834b16493a865698e9f82d22bda592cdb916493a1631e8ade86973a6c0618e851cfe0d2a742c08700fa0224742836915fe069c530434b8186090c72d8e9b020e015401e807b0bbe1b342eb834a9d3b007c031434b80aa16342c78af5030a06240c5801b025a0cc456583330696008c0318a649d37030c2038b3a9d3305a4585825315f9030e1ba836f01853a5e581816915b537f601e82731bf938ee01e8dfd85c60b32061c0c316722cf41bc8b311d322c8c5648af11c7637f46e74e3b8b1e094417180c3167209cc01e8e9703ee022402a803d0c82190c35e86ab0bc617d403d81c515b6083471d8e7c9d33030c1bc8b3105c609cc0448055007a04145648af1038e01ec2f186bd0c823a5e1668e9589861492564c58f15913a4e043807d14ad3a46570816915993a3e0c78d509d1b2b640b48afe9c932bf40b48ad681870dbc0618e491d1a101c08380550b3e166c2c7837906ea2cb458f8e91166e094473e808903ee02541e784471c0225140df848304b22bf2724c36f06ea3a340e38e93080e041c0618055007a39f459b8095011201ec2ef85e10bc61b3436786bd0cb217e43058641018a2cdc0448379165a0b8c7248e8f02f53a4e1b780c31d1a071c1ba8055080e2cdc0448107007a01ec2f186bd0c821784367860b0bf2177c366865906f22cb41718e4902f63a3c062808f016d392601e811f001a048c1668e4915ad3a3e06f859f0b3a062c747806900de00e41ae4e8f966e297c02e84470711030e06080c31d263a3c546858f1d2a2c8c12881f71c662ae412a8b129d1f0dd474784071d26030c060858f1cfa2c7c12881f71c662acc12a8b0a9d273a4c74a8b231bfb37f45894e958b1e08b45788ac99b8e06245648ada9d27101c74783751d232c7c6fe8b0a9d1f08b4746c40706ea2b1e2c78aeb1b8e) (ReplayFast.packedGroup 6 0x71c513c1c9159919161b785bd02f9170e006837b058a0dbc2de8a95039205f2192c36f0b7a0c94590800d1c3a3834715803d06ea0dec1bc8b1f1646289c58e432586de0c942dec00d010a01f40448ab514c203c45514325801a0dec162837906ea170c0e3805706de00f42c6858f00f6178c35e85f3064a29b43228aa30bae36ac06e85bd151529b6006803d0b1a163c54f8dab01ba2a1c00b808f1cda02b2322c00d007a16342c7817d15422ce46d580dd151216f60478ac8864b170c02b81c7001a0dec162803d00f6178436785bd06f20dd41b7832514e2191459b432580ae0034715803d0b1a163c54f8ad5165a03740918325011e003c0108a6c94e300341bd82c506ea16342c7817d15422ce456b89e79b560374544808f03f6398a2e1c36f13ce170c6e38aed001a2a5c6d58a7f14ce0084715803d06ea0dec1bc8ac715e20d2c513c325144b0b8c1e780450596288e2df85cc8b87279c006837506f60de42e1834b158e0b140e4864493cf01f40448ea48c8b0164006803d00f6178c35e864102fa2a8c2eb8e951b563784545434b801a16342c78a9f06962ba22e1c00d0b1a163c54a8acd0697377c06e42c5821204345468dab154905f674a80c3807a01642e18dfc801b00340438089018605f457f821386de36e20bec0c3001a021410940c382fa2c94061800d010e05f4582800d00fa3a8c0bec36f001a022403e808715fe2c8475280c3845a030c05ec58d0b1e1e2204dc191111500360068db9001a026c2c78251017a05f40df8a2306de07dc02a8ad9041a2a2c4f385d7012a040c731417d817a026c1b78aed1b8e05f2006ca25164a289c512809b0696015401e80bd001a0b146e38e5d00f6178436785f901861912513ca251cfe0b12512c09b0696015401e80bd001a0b146e38e5d00f6178436785f9144a289c1b78b20944f026c0618055045a032c049836f14e128966e3836f15d90b161628adf144705a405e434b820a3aac58542c586de02f404d817c817b0034582800d01360dbc57f40b3845a07ec473409b813636e4059809b058a371c73d8b25020a015401e807b0bc21b3c30585f91b8e026c05e42c58166026c6de40b3801a2c1404dc0b30b1e026c128834b04022b8a04dc0b3001a030c02a803d0b1a163c1628a251b8e39741bd837506f22c2c5118b2d16622c74574807b045a17844a986cf09f613f42d485f90c16193473380cb064e002404d8099066e3a3c0bd4a2581660d2e16283791ca10b16006810786f22bea05ecaf5045a02f2059c0b3069e00340838dc7016636e45828e7b00aa00f403d85e10d9e17e43058af5017a08b459240bd81860154065800903a205ea059c1070b1e0dec0598b0b1d52373a059c37506f6041c6e382e3001a030c01e858d0b1e02f412881f70402083416280b3037e0d2c4f58179128502ce1718055007a01ec2f186bd0c8217cc0598b13144e39c21a5cb03079e2a02162c2c515e22bac53f82731b960f3c2fb8e43059502f61ba800d00aa00f41a58375020e371c0068055007a2b9457081c301790d3e0828b24820f0034742800d06f60d3c0838e96869f00341a78173144a29f66ed81c5159d28965128375144e3a6456b4a2780aa00f453e807a869f163c00680551d2206240968a27069e070455e434f801a0d3a513c375007a01ec2f186bd0c820d3c29284c302d237f456b434f869e2b3a512c375001a3a840068055007a09b405e434b9c9e02f6557807a801b003405e834b020a2afc12c8ea716150d2e1a580bd1c8a279e1b78379165d0d2e1a5800d0b1e094410681f704b202f46e380c31b7201542cf858d0b360dec1b785d709062bb45458b27012a0f3c4f581791c010d2e1a580bd0bae394c5a545d786f60dbc59e434b817a00346e380c3007a279c73d8b2500aa00f403d85e10d9e193430585f9017a030c2c6858f069608b44a980cb019216a40058009013602645138b4106d205ec59d823f0a1e13f42eb832693cf01542c6858f06ea0dbc59b8b21144a2bb413981c7045a01ec4a985e109f613f42d486cf0bf2182c32680cb161a032205ec0bd04a6279c6dc8ae386f22c224f3c0bd13ce36e2059c2cb001609cc0598a8893cf02f4129837b162602f4006858f04a208341bd837f04b2166c2cf848304862afc6e380c300aa00f42c689e715c601ec59381791caf27f422489ea964f16342c7894d0892250a571c375017a00342c78251041a090c12c8abf007a178c35e85f314fa2a2404a8ac9879e02ba53ec5e30d7a190453e49e786fe166c2cf84830b1a2aac53f8461079e279a05ec0bd15920414585837716392b265718b25001a371c5718e7b00aa00f403d8ac9017b00345938105020602f45424b2795c62c940068dc715c639ec02a803d00f61794355862f0bc61af432085e10d9e17e4061834b045a032c0058e751c7502f6583820502ba005c05e4ae3801a371c0618055007a16342c7837b06ea0de45858ae3163a288c5748b31165a08b40e3895300f613ec27e85a90bc21b3c2fc860b0c9a03240658e67161b0c9c216800901360264734817a961704140838b2295c7015401e8b0d00f62c2c57181c7160d2b8e0068dc716162b8a568c37f0b3e166c087846109062b42586c375155d2c2e1ba837b001a371c02a803d16162abc03d825b1562071c5554b0b86fe))) (q (ReplayFast.packedGroup 6 0x2912083c10715e9014601a8050820f0dbc5768acd0082003451c80871b9a0dec1bc810700f6020c6d88a54820f2bac5748273152e2bc4203800d147237342f086cf0c9a0c9c19a8ae7018700d40234087810e071c0e28ad2810f289c572407986f2378c1bd8dcd00f617842f185e50d9e1af435585f90c0a18bc0438078801305ec004812301962b5c2038ada810f0dec006808703ee030c0838a30818700340618a3f020f011c00880b48187003405a80111cee011c6ab408786f2378c0618e55010e2a52061c3791bc62b4c043c1231d2a056203cc5e10d9e17e45728aeb152e2bc42038eb2801b030c006858f04a208046ec400d82fa030c6dc80c31b56163c1288dfb03ee0dec2c6858f01ba023c6df80df1b56003403c8e3302162ae203cca7902022a32006c0c3001a0dd46dc400d8186003410985bc801b030c043858f04a208341008dc70b3607041928dbf01be05e46dc826b01e20dbc5618079001a38ac5348ae114ae041c57f802102ea0b8c71f41798b1a163c19280dd011e36fc06f80c304a207dc0068e2b0b3e166c12c864101f205e40ba8db90f121d641b7837b00ce120c3c18e0f0f150c96061800d1c560d2c54b81bf02f22a6412c836f15462a4453b859f0b36163c1bd8379154a120c7268a9e8383021c2c7803d0b1a070406e808f064a01ec02b8059158d0c96061858f04a207dc01e85e30d7a17cc05680c30b1e0944100800d1505070606180870b1e0944100800d1535021e06185490a7a07040438dab06fa389c1298216810f021c04280c3001a38bc54841c1818616342a4853d0b1e0c9412881f7038236ac6df80dd1bf6085c06f8017011e094c0c48a7d0c810706061800d152a070470b432582fa16342c780dd011e005c6df80df1b56030c01e82511bf606240fb864100ae01ec2ef85e30d9a1af42fe85f3022202b453c417d82fa030c00685490a7a163c12882531c36085a061c0c3064a2c7c1ba8b24864b00340618e1d153a16342c780dd011e005c192837d00b2170c5698dc70c8a2c942fa810b06f62c8a2fac03d00f600f451245c3864a3a7c061c325001a030c2e18dc70c8a0dd42fa8373058917d61908da706960df41b4803d15ea29d45a080570042365a2e1c32501860dd40be89431d11030e061834b1b56279c06185c31b4e030c2fa8dc7069616342c780dd00320c941be8e6f0b8600f402c807b0bbe1b342e6803d14ea2cd4010804505b22d342ecc4d105ad170e06183250bea371c1a58dab06fa279c1a58e6f007a28842e18aeb14de015c010807b0bbe1b342e6804505c6394a2e1ce6f007a016403d85df0d9a17f46df80df1ca6176408885c294430d2c2c6858f01ba023c6d5803d1442016403d85e30d7a17cc5478e8b015d288601e8aeb15122ce402b83cf1d5d17d6061800d069617d416289431ca517d619280c31cb60d2c2c6858f01ba023c00b8dab06fa163c0c485f4880710142018d5086fb02140438aad1d2505f60068e5881870c94006803d0b1a163c1b7837b06f216f4162817d1b56037400b808f031219140618afb165a2a1c02c807b0bc61af42f98169015a39b456a40c3864a163c2c6817d01ba005c0c48645001a0dec162836f06fa057c26184cd018519167278e5d15c1030e0618b3e86fb0c941b78e8d1c920c94136800d06f60b14322417d801a0dec162836f0b7a0de454c8aa115462a7c0e1817c864b0c94592837d064a0d2c6d5858d0b1e037400b808f1b7e037c2a4853d02ba07dc10a825b151e38cc55d464194fe38cc555437d86fa394c192837d1d12003416283251cb616342c7834b1b56037400b808f031217d4042807d0b850df6192800d007a16342c780890c8239cc1628a211b8e39bc1a58dab01ba005c047815f06fa0c841b88e0b150e015c03d8a2582ba178c0fb8ddc86fb0dfc725837c944300343208e73058a0c9472d8089007a16342c7834b1b56037400b808f031217d419083711c162b54543805703f637422fac03d0bea00f45638acd14fe01640fd807b1ba63822320c3250b1a163c1a58dab01ba005c0c48e6f1286057c261864106e6279c061c2e3011200f40618ac714de015c0108a208c830c941a589430b1a163c06e801702be130c0c48e6f05c60224006803d058a2bd402b807b0bbe178c36686bd0b9a190474082cc9287163c2c680dd002e06240478dab1286279e0848a8e928739bc044803d15ea17d602b807b0bc61af42f98adf007a2a3c0fd80ac8b872aec0788a6486970034554432586de16f41928b21001a3874706803d06ea0dec1bc8b1f16462c741398a24864b0c941b785bd001a16342c7837506f60b141a585c31546175c59b8dab01ba0164545808f079e250c12485f4869700341bd82c506f20dbc2de803d0b1a163c1a58a9f00ae071c6d580dd00f62a1c04785e30d7a17cc0568a6d03f62b522e1c00d06f60b141ba832506de16f42c6858f0b862b1c5508b3900ae071c6d580dd1512023c1e789430beb091c70045c38b86371c006837b058a0dbc2de803d0b1a163c4f38dab01ba005c047815f098637f40618643038e1aac5788a7f0bea2b224f3c5c31b8e00341bd82c506de16f454b81c702f9170e006837b058a0dd41b785bd0b1a163c2e18ad7158e2a8459c81c900ae279a2e1c00d06f60b142c6858f0b86037400b81890c8a) (q (ReplayFast.packedGroup 6 0x19ea20ac6ab0c05104e367863888231b742cc44038db616621bec6d30b310d3e368859886971b642cc43258dae1662183c6bb0a750b1635b853a848318ac120400f8b82003a136c5b9001d08de04a8235807e3712116c58f046d086e2c684128427163420a41cf8b1a105a0e2c58d082107062c78234806700cc02541a7806a357a0d2c00d148d05fe0068a3a82fb0034516417b801a28c20bcc601022105d628e85a682b316dc6a141078b6e3512078c47108f2169a065c46d0239030e33e8630817b112445e40b38c661942014c04904a600260148009001a16342c780b301ba00440238a43147e01646df80df01e236ac0068a3b145e381c5148a2d038600fc0848027017a37b402f40bd801a062c0c88db3147102ce2cd802904d101ee04880ac805300a40048dab0b1a152429e858f00f6037400b815d04b6085203dc59b04ce00a4004821d02ba005c6cc407980320b02014c0290a92096c0f84049801a28f2014c009005200340248a3e8053002401480498b3e16342c78e24805336ac0068a37148628cc51781c901fe07ec5268059008200342c7836f02ea01ec2f186bd0c0a3a540ac811f0246062451c4009801200a45548525099a2a9a014c029001201e457b800d147e371c5728b1f0b3e16747088047158a06dc0188de9006a06345358a5b00922c6a03cc00d00f228fa014c0290a9238440f94029816608b401481070012166c1328dc7001a28ec2c6859d0b1e02f40958a35036e0634445837b1aad02f60068379148216342c7815d040a0dec5178d571d062922059c0091b8e00a40068a3915d62b842cf859d1c22011c0db80311bd200d45338a5514a22b9c024c36501ce0cec3fa4029805200246e3859d0166384402440b3801a096c51e40298b3600a413440818256054a014c00901020dec014409b801a292a014c0091b8e37345858029163e2c8c2038b251646003451f8ab11b8e0dbc1bc8b2102f22c74568804304e601ec2f086cf0c9a0c9c19a80c3163500a60048029010301e408340298012371c1b7802900f338446e3859d009307546d881ba8053003451c822d00f100260048029152a2a640068a311c2205945494009805200245698af7001a28fc708861e801300a4004800d149a2c147088adf02ca2b2a004c0290012163c0c480130102011c2c78189025a0122040c00d008e28ea024c00d1c0a28da004c02904da041402a800d0012290c56b8aeb0082048c1168db115d62bf452f8191010205ec30586cf1c81002601480bd02fa0db40d28049013636c41b6802904da041402a800d146e02cc6ab8a490082048c00486cf0bc218b403d822d020a015472a81f7016a023c06585fb0d5618340e7817a813708b4014826d020a01542c6859d0b1e06e404d817f032202044458705080e2b6c03d81230bcd026e006858d0b1e355c04d8a28809308b42c6836d001a16742c7854714762c0c2038e11036e2b04445819514ae00c40368049060e358c6c98a6915f22c041d98936834b0db41368105001a28e45708acd15e201042038db1001a28e41b68af100aa2954040807b0bca1aac33d81a5023a116423b845315de0f241b58ae8834b37a402341858bca01ea05ec029017a0dec6d8859f0b1a16742c781b906c60614116817f034a2bfc59e8191080e222a0bfc59d037216342c78a5714c6101c0bf888a834b16342c78339110a24ac0c88407160506162ce81b90b1a2b8452a8af115da101c19c88a502ff3844528417d8052166c13440bd84da041402a800d146e291451c8a3b00820234116812300f6178436785f90c1605ec0c58191031a28a451a8037145a01a404980df018901e62cd859f090600342c6858f1aae29245228a3308c22532014c58f00f206240148063020d00a62c78079031200340148063146100a603c83790b1e0624006802900c628fa014c055017a0dbc03c858f030a062c0d381a51bc600a42c78063031100a600680291485018e00980468053003451b8a45146a28a40e480290672020c6f6806280f301e405e834f155102f605e8a9d06f60b1205ec37b161501e60be8b2502fa2cec0bf817d1552152429e8079043602f41b6822d0b1a163c0e081c511cd070611681070382071656f81fb151d07062cf859d0b1e23b419188e106c60d745a680311ab102f61168e87017905fe57a817d8a9214f403c821b02fa2a745508a9706f22a5453b81fb1c5613f427d8a1f0b1a163c1bd8a9f154a0f3c47289050b52089c115840282fb01e40be837906de152429e821b1b9a16346f1837b016605fc58f8ad3163a2c8c5428b2104e60f3c2038905160e055c1678a7b04b605e20bfc37b06de163c11680bd1cfa05fc56b8b2d167207ec1e788e482ff167c2ce858f1cfa101c56d8b3103f623b44728323079a23845a1836306ba00c46af40b38a9214f410d800d0b1a163c51b8a2f147e355c059417d8a9214f410d8ae515d62b3453f81fb06f229fc2c6837b15d22bc41e78407120901e603c8087020f0034526407994a601e2043c0b70022011a004c64d0c1617e4203800d146e28fc50e8123045a399c0bf80090196196c064407986de021c0838aa31522022c03c410786de041c043837b00f205e40e0817d1572022c2eb41c1966e022c559417d845a16342c784070f1105e6590808b156105d60068a330116) (ReplayFast.packedGroup 6 0x2d2e0b48cba968734241758d1896830b7c1728d10967f0b941718d22967b363c22f4a458af2291435f4b3b9a2e0bb468c4b3981fa045a59bc5c70af12cd6245850b09492cc624a84ba85e315fc17885bd8b7a1b22597c4f909ee125425f44e582ce3222270c4e50a7e1382596c2e519d52c9e2ad85aa964b1484033836696470ac427c4b21887e0f1258fc273064d2c7621885a6963712c415e4abf8a322afa31fc63f00c12c4e2b88221158d2c361718ba09617147c2d34b09872e0ed2583c16502ce2dea582c41305292c0e21a85a69603147c0a68aff943e07ba57ec315009d2bee2e986431c612be621a80f884df09bc16e82ca95ef00c40254af5866a0c9c14a863b0c9d2bc6636816918d52bbe0d481d4881f103c06e4aed826e0572575c25503812ba61a585b909fd2b9e2c785a695cb122c2514ae38876120a56fc509088e2b7c29a85330d431a8427f4ae18a4a36e256fc4470a1219dc56c4a35884628d21a4c23f06912b162d280f28b33125456243498a3601741a585990691288e288848b144613fa56dc1e103e52b6620d844708112b5e24684fe95ab148403381b895a70a74157801c80f3004403c4ad184ca072c2944acf99ce2e1416f8cec959b1294565c5fb0d612b262b78ac78b6a161a562c4eb09712b060ab8c8e957f05042534abd8706149a55dc24719a92ae6522834e801f003c03d4ab58a9e07c2559cd390b592ac62e183b4955f11041b14aad8d8215fa555c4110bce36da553c55b15312a961f683be95471b042bd46ab87ba1aaa54fcc1f01c62eaa54ec553048e34f254dc54f03e52a662a98e28952f0c9454ac6c30afd2a4e191840895232fe45d280e317f52a3e221840a8c4b16e43124a8d8916129236fc6df0b5904ee11d813a950715340f94a8195062a0461180e717a52a0e5418c5c8d9717243654a8b888e102a544c5c7076d2a1e2e2834a943b28741da4a858aa61aaa541cc1101d22f2a540c0e101c62ed253fc0e717a929f6099815e94f700e4036413b8a1e05dc1a78dff045d04e609c813b0aa129e602b81bf1c3d29de02c85f494eb07240868de694e3158c2d64a6f88720d342d34a6d99c20ba467a4a6b8a222902534c4a714cf352c2bd4a6586720cd45db4a638a5229862e286c68d0b1a141654a5f9c46102a52dc01f06720182062c103012a031224dc49b14af15cc2a84a55897e147428f807094a703f46eb80b094a31404526c24302e6070233bc5df0dd219dc2dc84ff0a6216aa525c1b100d9292612781e3038115f6123857d1a7616ba523c44100ce03e2522cd390b55290e1b68486948312242524a3f872e0f641db4a3d898e13ec3444a35872e28d251dc4491c2628e62338a378bc21ba251ac3d91c260edc33286e4946710dc34a4a31886e0efa517c223145b07740f84a29877e152c25c4a278742364a512c3a1077d288e25182c38bf61a8a15cc2b9002a0b0a510c5b50b4d287e2a684be943b170c20149e78836119a4a1c43107420f02282c50b0a0924ae331868b094614d41da490587420f12476c14d03e523960ee81f2917b10cc03380d101ed140e287834f09fa140a3c4c5b708f91b8627e86108dbb147436c46db856212fa36cc42f0b1a1a5236bc5b70236099a36ac24304591b4621a86d08da71a0423246d181a2086a367c2ab1aed1b3624c801c82eb10cc0ba43458a260d12362c499092e007235ec3a103891aee02c80570d6f1424281440d883a103235ac5070b4d1aae6d485788d4b07740e0450580b2015c28241a18282068234fc6c30d451a6e71b86750d331b0c2bc45058916141234ac5b70b4d10361cc840c8d1f10cc0e74307898e16a4183463f9bf218fa346ce1f01860932343c43b01f11a1651180448cfb19f466382eb198519f616f82e5198902d604e80b48cf714841b24485881e34da23fc4850b4611fa33cc0a303ba0352337c0351ab119b60a981df03e119a606a80d9014a0712188c311009d09fe13f827d0aa1197e13085a68cb7076c0f746579c7a018212ec25d0b4d19562f78dc08ca310f42d3446388c60e22326cdf90bfd192e13d82be8c930d04030411388c6044a007cd69001d19162c184f8836706cc2d346419bfe0d3a31cc01b057918d609781528c6714441be46318cb20e22317c2a70a3a35f425c462d8bb617b4053462b84ea0af2314c35300d909ee13d82790aa1187e01b81b306b601b210cc4030bc21192108c2110a860862306c60d1c8e093230dc0571c7118660448e9a80f703f403d461381fa39e2305c2ed1ad5011601e8044818b015406240c780aa031a166c0430599017e029805e8597010c16542cf80860b3a064c055019102be01f80ae816300fc05840ad807e02b2193c059064d018602980608773155c1dc43b78aae0eda194c059065115ee2a9857a8aff154c2bf43b58aae0ed2253c555094d128e2aa84a2894b155425246098d8a1a62302c6c50cd9180e362861a8bf71b14346437d8daa0df22fcc6d50c2517b635e85ec8beb1b3472f426d8d9a09b22f9c6cd0c95179e31a86288bcb18d430c45e38c6a18222f0c6870d09177e34386788baf1a1c33745c38d0e19a22e0c6870cad16f634386488b731ad435245a98d6a1a6a2ccc6b50ca914ee35a868e858b1b8416244fd8dc21a7a27dc6e10d2911e6319865e848319f412044178d56)))) (q (q (ReplayFast.packedGroup 6 0x87c6c54ef58ce2102a779c3db0f8d3bc61ef87b69b0705440f9458b87ee162a1c0c28907020f946c18c6c9ddf11247064eed95a612e2775c2af09793ba60e888a69dcf29442944e9b8256138a528c6af0d5a36b469c85ab0b6214c45284a4d8d5e1ab46d68d390d6e293474d4ee58ace16aa31bc2891ae909b61368637052d3b7624a84bc8d57157c3554e5b867214aa56cce5b1db91b4e22386d315b13b8e03680f69dc30e646a04edf8026006c15d4edd9dba109420d89949dbb265c20f89ca9da33b446b884ba94af125452b4edb92ca10944ba4eab9d56143428788a495170e645454ed99db2143428788a69db326d428d88d49d73126424b8eb898bf142462f4ed78ace16b276ac1d11d513b462a684991d013b3e211841d13fd3b364ff839913b53b2e1b68dcb865a0d724b8cecd1b9625c476541e983d20702766ced11d9e3b32769c41b13a53b464e189db07c625d2767c3dd07d225fa766c98d07b627ca5a5cc9d16962e02765c9c907be25ea764c24f016e0842763cebf056e0a8c0ee81f302923ae2762c43f0742358c0688ec386e6073a760c48d0a013afe21f83c50a9e0e8c1d28d5503e53af60f4822c9d770f841f587989d7307a400e8eb7819a3a0275ac79d07c61f1a0f4c1e903d60072717ce2f06c93ace1918ade9a6311143698d309d1714247454eb1891a29445384eaf8a1214544664e938a123a4a756cead0a1a143c4574ead91be146c4df4eab919a146c4d64ea994c6117a753c4e306f2137a752c51d1c353a8e28e8e669d4311241f08a449d3f19dc2044e9d889a16aa74dc4ff0a6216b274cc68904862aca74bc6650d613a4e28a88de9d23108c20d89d09d1f109c21288409d1b09dc1984e8b8a2614544564e898a2a144446c4e87884e106c4314e2b888e38aa742c573093a1542741c44d088e27ca740c183047127be22689ee9cff0a141e24e7d9a9615e254bc553152d39ee73d8843084a21b273dc42d084e26da73cce79084a109c41e4e79936210b44334e7788620e8401d83c48dab363405f86d49ceb22c420d88b29ce739cc20d8421109139ce4e58427108d299e2858a6715c936be56b8daf1c1939c628c837c9cdf2b94558cab10d2139a62158e6892db0a3c146896c9cdb107421189fc9cd31074211885c9ccf163c6a94e638732287272fc28f125539760a08d4c9cb710742148423135139665dc83cf1781395622485aa9ca710a41a5480d88462032702c4fb0d7d1b362d484c48983130425d82b50d99175e2f085d70b8615941cb84491c0928762ab8a1c9ca329342d64e4f806e01c26d4c4351b5122a628588a89c9b078c127822c9c97392c28c85171159392e46c851b137522a6287850d115139267248e4b106a10944244e4b884e10b44cb4e498852108c215883a80d700dc0354e4790a210b44cf4e4586d211f2556cd4b0afd127e4958aac85030a0424f4e3f8752034c10d4e3d8916142c71ccd6509492ba6245850b15d138ce69983c09c6315942268df69c5f0da41b349f1889a27c2341c4670d0615e2715c44913d138a621e82b30789389635185fb15c91b4e33986d29c470e1c2934aa3891a157435c8aa28d3f157434f8aa89c3b38346f1cde30dc9386e1538598842b085404ec09d01ad385e6d68e0f8d5e149a706c5630b55382e535852902ca131a704c447089227024b8c3e107d625c2703c39915b138161da83d305b61192536ca6d17013806338867e9b1f363c2bc4dfb858e13126f6c6c90afd37a615384be829f0ad40a784be9bc71b0c22f4de186fa1b0422f4a53807e294a6eec5111531376e2458dd085870b0c2524dd787ca0f9c4c94dd3851a29a26e8c55b1a99373e36085789b9b0e1c2964dcb87ca0f9c1ec89829b8f0f941ec87988a6f158c0ab85369b8b0f843db4dc189fa1ada6dec51114310d2621683488afb159c2be4237810a08da5a1c56309892bee0448afa95eb09c457a4a75808229d259dc37f16752d065a08b428cef142433b46498106192230dc1c70c3536e60218de0954b10dc5524dab886a36aa6b1c4311ac52f4e0138bd2964b11045924db3813a02da554c50915ad28fe2118a3e80f700fc03d4aa180aa01645508375155136ae06882129b53034410d854f0471369e2d285a11aed365e1c284649afb072c1344d7787da11f26b5c11b15c5358e0688cc29abf185c0cf4d5987da0e845184d57828214645204d51825605826a1c51109451a7e34f85789a7b14b4530857e9a7707741164bcd883a2f3268cc5090a2614444dd4c5f8a2a22e25e6c42b085220e253fcbcd14fe317a5fdc43707812cfe3dc84210e8d2cee1718bfa8c172cec5cd860b17392cee59f8b3a9a132b2c294440f814a103a673c7f50ffa0a3c3fb4cc9825a054a663c42f19870e8410d4a458ab6291232ac271066a0c9a301c133030508de0818655046d14de2d686e50c0618240fe8537098d28f62448a3d14d532ee28b84a29957145c6a64c8f887a0f12636c41d07320ed25bec5110a4d2de625884f896e72de45be816516e529e671a860f14f131ae300811698bb096c6654bcd81d203845e644758a3a354a237c47508de169a085c10b079e02ba611ccab02d233225fdcd0905d2345a5eac43306c52f4e074807f00c12f2e2a583c496f715fc530852696c30e0c5b045bd8b7a0bba5a6c55f0af1) (q (ReplayFast.packedGroup 6 0x311c1218d7c988f298c2bf423983ba08e2571c28f188d2a2e20e8a8a94bf10ec2d3835715c51a6e2db869a93931a2c7074239870208e42db843b1bad1a6e29185a6847336443f683810b6e37b4725869b0472272420e8d8f13060e446b5844314bd2a2677a834e94bf10746a58a890dc202fc52f42398aca37b43e1841d0471392e62787d89bc715946f185aa8dc315942b3890e833f1b840cf4dab8446099a6c8cdab070116ce2b785b29b1f0a3473745b38b660fcc6c84239889a38b42d580bf0dc6363c11c4e2d8aca11341ce8a5f94be16aa6d5c11b0b66088c6c3c1d504d5313e1c0832d08aa36aa623c28d12dd1f4e6238583189d1a6e1cc839d13910e0634d87d3070228bc5078a0d11a2226e2878ed48fa7077434d838111363b146c3841b0fa5361e44d8ec5087e38b434d838103e6361c71ec3e10f91361e2ad8e2b0af21afc3648d390bc216bc2338243021e1a946c380f89137226c1c0869b1c5a1f4c77c87bc9c5b1a6c51783810fcd1a6e0ee869a9c4b3a1400e49f38ab607cc09e8d4c8d371a6c4f987de9c47034411649f393e6156c34d8acd0ec922fe22688be8dab113436a4e1b853e0f1270cc03b057a381e00d815293e707cc6b880d1145e1a6c09e89ff142a37b44f985651d060b0a6f1ce1907a937366f18b268dab1b0435f86731a721b542054d8f82e636b46b24acd8916142c72e4ab38ab6363a556caad09492a567098a950dc91a6e1c081f3027a35c40688acd1566366c6b880bf0d361f342ad813d1c352ace6e6855b1c0e14643eb855b1b9a2aca70dc48b1a99381e4668e018a162aca34dc3e10d3537361f087c4959b28bc56687ed145e1db420d818e959b28bc6f681f31ae2034409e88cf1416122c5664d4b83ba37346a5417183a205c26f6c5190a16237a6a5ca49043a180c7644a8983ba35c40f94193951215fa0c7c5190aaa063c1be834f1c7a1abc27e8529031a35920c7c18f0d5e1a2c6d68a8d0326359253cce251ac906fe0df8a78956715e46a58a8c8bc70f743e344538d1638b4546416d8d26178c0b6441795661ab20c2c185082e114a6ebc52315cd373600b8eb6947328e42d741eb83d63a02161c5ab1bea2a320cbc13d03dd063e2458529031e065c1618d64959b2b3444c4d9b8a123a226cac5651571360e2118e74817b111c05e4d67888e11243e24d6589161402685cd6515c92fc6211841b13992b16565852c95170a347314a51891a29362b58157098d284e13d82bc915322a47254a098aaa38f24cbc2891a1a342c19c8bf093173bc43cb498788862cf24bccef30f390e061c0889b83ba03446b88d671a7610d4068825704aa2b14573469b8abe1a6a295c2430d490fae12181730d490e061c083eb0a56235430ac5151da914ae2848ed50ec90ffe1908d9a870314ac1c083eb1d8e0ffc30a88cd1d5e3b521ffc51d1c360ffc757889b1daa22c244dceaf03ba0f9c2bf86c10d8e1afc6d685c51a723ac444c88ca87ff1474153844103ba111c77c8c5f07fd14ae1f58ec70a56225e3eb86159df21f02295cec707d63a2c29587b907ce3b544cb88a48a573b1c1f58ef915be0c8c3d343eb87d628bc3f643eb87d61f441f583810a563a8c28e8e1b0b6a233c4bc8a088a570fac7558a2f135e233c0ee838503a2225c29543eb87020fac30a851d1c36226c46b8a1312f30774287897383a214a43578ef70d59226e2da8ea28c2b0fac7638ad9145e26dc76683231d063a7a1f5c38107d6077475185b51d2614741538441088e0ffe56f832114a20d741bf852687d728bc56f83e586461ed21c0cec7145e0fac1c083e513fa27444c388cd1bae156c2bc86c70b8a3abc4b943e587020fac0ee8ec70ab60f944c589d911aa0fa42bf86990d8218543318c6d051226d40f881f308823a8c12f8257027a03e4352805b0a2a07440b9819c87cb156c20d84471df236544bc438187d628bc76389e51326282c50a842307ca111c1c043eb87fe226c76383eb130a231c4e5850f07d2293244cc1d10a510fae76383eb113125ce0e88dcc87d73abc1f5857f0d8e17147114899913225cc28783e7149b15fc0e88a62932f0e145bd489b87fe28bc0ee88cf131227fc2878e23112f2944369c44913d919c61c2866183a234f21ffcec707fe198428e86710a121b4c76a88b28da71b4c28484410ab60fa434c86750d62368c293857904860dfc3608d3b0cc602fc6368ed108191b4e2848ed5113519c62ad81dd0836111c77c8c5f1b2a3b9c44b466183ba3b1c56c86611db21b4c4598671132d1b4e76c855b0da60fa434c86b107d229341448c6d0b8637b2526cee90a511b4e76c81dd12d6226c338c32303a2293429446618ab6111c6ca8ec71df23acc4b243ff945e077474983ff11ae07442948e8314a10ffe74981dd088e3bec1c38a510a4d0f9620d8ea30a3a11040ee8d831d8e0f9475c83ff06421b4c14284b518da359c33082570ce234ec05f8a8a8da7111c20d8b2f06ba35c41bf80bf08ca380454543ff87ca0e6420d851d1c0e1b4c33a837f0cca07cc63684b505b60ba41ff804d06ba0dc45c94efb9d26077444f8ee783a23b9a77cc4470846156c1f386990cea1b945458d8d017e090c69d4ed186420a141ae4eb987ca108c0ee8d831da202fc54586750cca31b41428eb909710e061c089be9def36b469c8eb0843f) (ReplayFast.packedGroup 6 0x1ad424083bb130629dc12e835106d2071433480d7002e004400c80a3057a070428f818294ef16dc730498381be038c0bd80e900fe016c0878c1b16aa0da45408983182926265bc825c930700f408081170bfa29dc44fc1c3038e303c6068aef04b91ad61b6845482f736fc0bd45d3839217d2166c273059903b600f804481d703a402585b7086e05f42d385d317f60fb41eb86b50a0e03ac0768a968ba7043c03f804b01d2038c06f805b0b6e10dc22c83bb074a12042428b55003e01142e98415167202dc54846b588aa03a407180df021e16dc21b86b507de362424083c1017612141b58c1317f230641e687988d6b11541a880e901d603b407180df021e16dc21b896f00ba227c4c983690d6a12041e08943090a26241918c148d6b260c21b83bb08d6147c4c8855513263654226898915d20c840e2445581d603b4025810f0b6e10dc241848708860fb41f786b51e0e141c22a89831b2a227c02e896f0562342a6cac5070a3e342e4c885551b29115621b804b021e16dc24383ed1e0e120c1bb80e901c6037c60b84550096043c2db8437090e0fbc35a8f070a0e03ac07682851e0a0ac43f387ed0aaa342a784cb7916cd3c1e074817d0d293c163da805d0ed93c0e1718bfc9e030354185c0110615305e6098c1705c62d526cfc1d904611ad602580e9021e16dc21b848702fa0f5c07580ed0d6a2a5a22ac51f0a42367c15e801908a9367e008845588aa035a185c0190579012e08785b7086e00d46cf804b0616121a089c08b02253b9e099815c88c70b842314e738a4e19541cc4e4588aa39140e24e35839614b24f3c44513cd171e2e38b4c952b0f8454a4193872e0f740c94df58eca0f9c3af4a4194be1db2306ca410c1a1a2c568c2430d5e2b42145c3830516149c5658cba9bc3255c123891694d729645358ea8954729ac2d64a7194ce0e6419a852694d7090c739468d821a1a322dec5bd0af118365388df514d5101610e8d8a866f08f41be422b8aa608f42168de0824f087432d41238ab6154c246845f14b2373475486150d821b1c08681cd03a636b42d485c50d762aa428084c5098e149c021827302ae17a409181270166089c5518de1080a0cdc19341278456049c3068e34894b122c29d85b91dce1292324c64904d2072c7544d818b1a360270bce1709fd3bfe01d8eba8c4f189c2054edb87ba3b6c2bf4efd826e0582137c3cd04dd3bee13982ca852b0ecc14a4cc38862330a323c6630c8d334e155851f0b31311662283cf19a50e7e048839f07a9365e2128d969def030471b4ef583b207f2779c39707a5380e04281111c060112687c2df1a1d1a0e21183e70d053bc6530857a9dd3075c1624ee79aca04f40b981b69db71b0476cc663161139ce0e582649c17122428886e30dca1b9c34586090b8a382a091c55d0a12123428085271d52131c0918e69811a06fa6b5c2ab0b3128f62b18a3c8cf7019c33d43998a160e626b2c50b1ac92bee2db8d6a95cb39a4739414f8a42053a512c50b15c91b6e28e86da93ff147c4ff4361886228921afc3610b4a0d7a012c2e9004a0112342cafb05c635a4309800b00061a12738c5551ce13b3620f83248c6f10a431b4ec983c207c2763c13d094d26fe2848513137d3a0e0c481ba9a63111c6c24b4196822e7226bc4d70aa11a1e08d868699833b6c211842912d532d62b984e298ff0adc66049ff8932051c25d46d39d061b4c4ff40cd803a033475e4be399162e740b38cb08433112410c49f9827627e2561c1511d3d126e0ed849a833705dc0cd417f958605fa5efc41b1a6126de15183a30789267e4db89db084a267a4dbc423085226da5ebcbd7196a2f8c0ca8c8297af2f5c0c6819917bd2f5e5eb819118fd19261218a58805700ac3244ec584aa34ea75dc27700393ae6198849704ee12fa75bc15713ad3ad604880ae842f02dc10b4eb3847636da755c32f06b93a8e21a83a9019e3b0c21a821b019e007274fce4b03e13a262b98ca50aa13a1601080449cdf13f42804e6384ea392a72ecebb1d69349e10b8d1b81421542586cd1b161a349a725c1df03c20072660c2a31b8d32960f28ca48c5300e43144ca583ce00725c3ccc1170e05a46524b6b96d60f3c5ca4e098a660ed24e1ce091385383e2218dd69b8f2b6c0f981df003932f65c18cbd02d23282557c43f1c65272e0338aae9387270c22689ca9acf359c3e8844d0f8d262e6e3898a9bdb24d422689368dc3156c370467b888219ea6ebc4350389160e2c18cde9b23107c7184d7d8a262a626a5c43b0d291ee63dc83dd0f8908e611c838108760f5c2db811b071a121a1d8c55b0aaa299c1d88de0989f090c2d64a8f8ab62b32546c7c107ba1f3250dca1b0f81261e4c387c287d30fa43db4a5f8ebe0f743b04a1b8f9a0f6c3d149878f4a0f6c3e748df89f233f233ac44d164d191627c84dc8b5f09d416b4399891613fa11cc239070210ec2c781dd03e207cc08d8a2f0b6e366c2d38d4b01f2369401b8153025a0704121852306b60f1c52f898707da090c21d80f9027a148c3228a5f08860dec1bb84e10dc216bc371868b0732237c6ab8a1a8b6332c4667816917390e665468df50b6108e66be83810b6e08e421d858f0b4e148c627855b0f821f5c20e83990d3219d42db811b087603cc07c80bf151e297a6bec3810b6e046c11c850b1b46))) (q (q (ReplayFast.packedGroup 6 0x2e9c10280b485f30be4028498994fa2eba44fcb4f0d6605ac5d542db85b62e341718d0c85b70b6c16f8b988e8f1d1c3a683e70ea90446042811090db37d43b6483388820d72416cdf10c3520ae53e86b30375017e5f2805f16a120765788b6e8db730ac5b3816918510ca621183288d970b8c16d8b8e8d6b10ac216899a88d30e14234469d872e0f741db40b194fe02c2347c3ed17f519362ab8ab88c7f163421785a68c23066c0bb8e6f0c2118e61f68d928c272a7c60440e7979e31640738c1e8207039c5e840af885e073a04ac103012a0f3c6dc86431ad202ba260c51d098117fe2a181ee8bfb147425c45c9887a0ac45e586da8b7b1434216837c8b7716ec40e8423102d16ee213842b1271160e00c83a701aa1a3a255ce7d14491296428842310d91216213842310950d9e1b38363050a0c8451141e9890a06040f44485803a034c75e446f8a3e1a52235c499028e1b6a22ace8710d610844fe440b847e109c1be43d1851e28921dfc5110a510e363f083850f690d4e2888a68867b172434e40d181a23932114c22908150ca621287a6864f046c24042f39b6a128a178c35314b9098e0418efb067218fa124c089004909162b38247047a1b7a11bc1cb0949083e0a08b34833708ec0cd420d8b063432104c92b1b9d04de2a884e7026e0822105c0130c710826104815c8407077c0f741fd8a3e053459841c985d233120bec43d05620efa0bdcac5094d05560ab8ef482772dcc09d816902ce321209dcc7d02d6324a08cc58d1639045e2238b26822b091c0ec822e81f70e7454940eb8ac215ea064c0e901c22f22063c43d078d03162ab842b06f9026604c8bac81632efc60c80e31849026660580e31841025e778852c80ff01fc0748bd30c9a046202fc16917b9012e03f80970096009c1d68459023218042f680aa8097043c02580970b6e10dc04c848707da0fbc05880c50b6e043c241837700b61a1c0be801f019201fc22c81150bfe37e4063805e819303ec07e8c171b663c0c60040c78b6e043c241848706ee0f5c14287490eaa157c2bc86c10d162afc3a785a7096230ec1718c34818b10dc0258097021e02642db848707da0fbc0588b6700b61a1c5b08b230e8902c602d86870e850266025805b0d0e025c2db80990162007c06280c701f604040aa8db31835031e2db807f0096025c02d8687021e02640588437003e031424083ed07de20cc1eb837f08b204542ff8df900c2017c28d8660818b031408785b708d6082c2428bf901f6380a062c0fd1c0502c608780b108d6082c1c68b5d05e61d0a058c43709022d941f6836b10562d741e78b531b662d546638369041e20b204cc37f021e012c02d8687012e16dc142843708b202646d9848507ae0fbc1dd846b018a05540588b5316ca0f3c178885a8163007c03f81150bfe37e402f818b0e9236cc16c836b02fa02c4063811703f9031e08b8c06818b36cc1b5837f050a2ff461987490eaa0f442de409986d6043c03f804b00b61a1c04b85b7086e116407580fb022a17fc2dd8df901322d7400f806100be146c1b68481198e30cc1eb83ef06d205ec618409980fe025c22c8437009603ac07d81150bfe37e459585bb00b61a1c0e48243018a0264235820b071902665158b6506d22d7c13984070652031c06483270006026419e813b00bd03160e4807f012e116421b804b021e03ac07d81150bfe37e42dd86011baa0b640be805b0d0e16dc00f82e500c2017c1b68481198e0fbc1b480c5046e080c10680b7011e031a11bc51b01f630140bd8bfe818b146c17280fb018a025411b823b018e184c2b68755083e2a120e4c04300fe025c22c8437009603ac07d81150bfe16ec2fe82d900b61a1c029824904c60724235838d05ca30b460180c5046e09142fa438d96c62d4c1e6874884c7301c04a80c706d208342358b6705ca30fa124c04300fe025c22c8437009603ac07d81150bfe16ec2fe82d900a6082c0e48369185e083406482490be9083e2038b5e841b31042038c36841710dc23583c1074a02da0e4c09708b2012c08785b7086e12041f7804300fe03ec08a85fd02fa014c2fa820b16b607240e38b5716d22d6409984cd02bd082e03f80fb022a17fc6fc801f00be062c08b417b880e0cf443280c904762a5a08bc10f022e26241344117821e075413140eb85b20dac0be805b0d0e01fc029810f0b6e11645aa8c13007a0b9460c8c1d08d6306c08081150bfa17d407582031822227c13340eb97f20f3c3a44097821e16dc06f80e301d21154075836b08de025c2428c1905ca304a04bc46f08aa03ac16c836b00961ad412180df01c605ec07485b7086e11641eb83ef077611ac08b8c131836040460e820317f20f3c04b4203817602dc101820d0416083c00880191a4e0e3425582bc822f03a46d9811702ab040407e8c04822f037c07480b19b660b641b58155022e02c40fecc41079e30d208bc2d9022d05566d982d90486025c08bcc07016302c41b481c48163036406b8ae7002200641a88b1a812f00f403f8053022e1f3c30085fd1baa17d405780b102aa025c2b085790d9607f2237c45501d6043c02580df01c605ec07485b716aa12141f7846f05b23c22242c4370909260e2bb84f88d6b043c2db86b504cd1216240848507811ad602580df01c605ec07582d908aa043c2db843708b2) (ReplayFast.packedGroup 6 0x123c1364a2987ba2c22439c16b16ed200e11d823d10051b2e3658b9b1a1e345a271c54d0a8615242a78aed09c519b601d866c8fe708ec11e87f28d972cec3658b94900b21cc11f88048b0b13bc15583f10b0a16842d18a2890ab10fc1e3433f867e149a367c53f0a820fc436746138a262af2073c0e70c2517c642e844d10a9039e07380e901c22f1a1d5c42f086e0eaa209c97119f904462f2811081c731bc5f680e318c50a5e2f88413052d2d7e2028da496bb15542ab89e096b70fb45acc437078d2d5e69983c496ab16342a886ab87520e9c00e4501906a210c41b8bcd0d5506362bd86c11b5a298c0c6850086b30d6452e4b5396d62e825a7c37103890cfe19f833509fd2ce62168429105113c62788cfc937b391c21584291085236e11f8886915f1dd43bf83dd0eed064665c8bf303223332323ce5d0f49137e2a1854d09bd0f6e1ed89bd0a36236a1edc5190a2e22ba177c3db1aea191c17745398aaa144419b42318c4219cc11885391a7d2cc64038517101d2cae1c2852c964713ac5984b1d93fe3bb2313c6271b3d2c6e2a681e71dd9073e28885090fc9036e06a81ce8147028c06d4af1848e384a577c2471b0929de28b8a768baf0f6c2eb4ae98aca39522c1c32f0b05066e28485008223143c0cd40fb883e03ea07ec0fd02212b162178e44930f005c4c34239894208e2193c5b7064d29e62908d80949f10f470d40ed80fa03b235ec4310d790ec628583b08d57155c35549e78a16363a161c50b058519c628d8670930f0044751498588663aaa1f4c3e9130d25f622c8d8288c7142c53c436388663b2a13ec27504fa0f12175c97d08922612172c37106d60d8a16ec2eb05b70b6c17282e105ba2e2a175c46313ce0bac1738b9093cf34141768b8888c7118c683469d887214741c882a706b91a0e2da8a4e86270c4c1868b248413109414783e704111026232840906fe0c844194469884a11a2248c3810a42399a136c489092209b21eac449048e37da072ce3701ca279a0bcc3970abe0f9c21185790d061b0435f86c90cc619ac2f0869d16120f541cf8465005a03f4053808b0bda05e254fc4ed15912a4e1f88a268baf108c2eb45d98a261762548c1d70d712a267058e0c948716dc21d8a42950310840608a8894c7298c2bd4a7f887635fa53bc4291cbd29d61428598864f10ec1934a698b2a38d41354a65847e1454192446388c6345231ac58d074239dc31a49c989d22c4a30bc509188d03fe08080ff1565017611f805d085a185c0d145ef83a217ba4bbc5550aae25da4c5c5111392289220bc4170a4d0fa64c583e307d1262e3cb83dd0f3125e64c589790f75294e25884f4949f088c0f785430b1128ae21387f6943f076435c49fd87c22d324e5c5b51b55225611f823d1129262600b801b1dbe130415f489f8b6e2b9a19ec03701ed09be0bb826e82ab055419e8a4c8c4b1404312822e905b076c24dc49b1c4920ae362814d04091b560a686d38b4a31fc50f81f28c230ea41d38d548bef14446e945f5802e00440a945ef8a2a34246ab45e3847a2a122ecc3850a4d17366598c8d02ce2e8a2dfca83097916ae1478cba89b712542758eea807f00fc5f28bd9031a2f8226bc3911ab9135626987e10f860f643e744d389a6178c3dd44d387ce3712252c7a70f5a0f9c3da446385b60ba45c9427b83c223b2137c5091d81081e15280c6840b147c25f4201873a1b520b2c2ab02c907fe1eb8942838f097c52341a9850a0c8433d419983e606561428ec682cb0ff41e04135872e0a3c21483b482670a941fe411f9cee2392084c14b03e50416252842b084e276a05ac521070102b67678ed313b502262d185a100d20d92031c5211395013636985aa808f14542468610808704342fa403f807e32dc0ca8c84807f06640c88c80800b168c07c4003800600145d68047007d00165e181330006011c44f4003976200145dc800300c6011c5a78043175a04145d48085178a0dec1ba804d17822eec6f2805914ea047a026c047169e0dbc1ba804d1779010e0ea85a5178604cc4154003977207540238b4f011206a40d78baf1756059c5d68bb304b6094c5d48bb50006010c0ae4089949e09745d94063898614945e2404797862f1402383791771011e5e280ad177a018c5d48047011102b6189804e80072ecc0e38057010a07dc1028003174a2ef4529836d06d63962001c1f7040a080410381ff174a000c5da408986ea2eea026cdfd177500fe0b48b4e804b135426d85508017134c26b400586f22f12001c109007e022400180050b9a17442df85ef015a002c5e28379177238ec02684c3131100160448a4f004a2edc13d804505b20b8c5dc85d91785000e08480050006008c0568bab0bee1acc72184c31c7602d45dc411f823e2ed2044c089011604d209cc139031104d65d48063169d04ce2668bc4816b13645e240639786018c5d680b502ca27f205ace111755027e04f8d1a809b015c0e38de6808f19bc5328bb701162bf40238bbf0022118c32e8de504de02dc5d24035806a0b64026404380862ef41b78bc480870dfc099812b036a2ef4021818b020a2ea404581bb0b42169407c80b5023f094c5d940b582662ebc02b8135023e005c5da81c104ce02d40e380d51c8220b45d34063978a1334031815e93fb2ec4082c25b176502d60848105174a)) (q (ReplayFast.packedGroup 6 0x5562b581549313142470b401380262622145c51705152eae2b48baa95872b0c0fa48db847e22e240bc817047a236a40bc81704761fda623cec9017130ee61d823f0476208a620c23d0fdd30ee449823d100130de24583971dd2114a61ac78507ba1e1a619c8410d26213a618c2df174530be3d9842d0ea5293e2a78a4e89cf15342a1854f05060dd42734c2d95b22a5a615c45f046e1b1a509c109142530a61568aa4984b2c8447b81f298432764213884e983f04f473f84a69383211421089c0983b106c213885e949f293c60b4c1b901e10844884c19903e10844a748fd91fa108c48b48b591a2108c45a4c119cda304260bce291c9530561eb848709a924de49b841b1271304e5f889d498233a444ec4aa38d5e1b8c5518528915f22bc54b49ad935a218c20f8840935b108421689ac981f2a642af85610eed30067478c01085a26d2156c2ad0d1f34cc3474c0d90ce08fc4684c0b9816207c11f888e981708ec11e87fc981322d411f884a97fb38f43ed4bf98f7a10ac3a74be1829230125adc2a517612ce61f6843f171a2fec5ad85b70d0e151c30f85a695db2d7c540c1ad00d927be15583c293af0e742268a8089b7054426d42d389c60b4c72549b197fa10b45fc499588521d1248cc4330a42372a280cbcd0a0210b4434c421132920fe41f8423085621a241fc9d7084e2132410c41b10751ad641086b5107d211e423884f08522102423c42b085a2672280c597179a211c28044df847a2aaa18ec74f085a1eba160c54f0a862bb426f40e39ace038c67887450e960c8c3a941039c5627ba064c31d063e0b4c1604099813203240818c5a9113222448c490b8aba242a4cccb3917c226c248cc9991095208635a884c8fff20843ff823d1121208611f823b104123fe48c83e711fd07ae06981ea980f2d940f888f7855a0a6c72548f391e623dc21488fa9237246c211890091e7109421188f2948b1dd4215873e901b203447d8427101122262158429107920662ad8da3148a222440c823b048e1fba444c5950bc608fc6f685c7111130160ef81f298073a6c69a4c019d1e21aa4bac97511e610b44044975885610a44034485890a25d44ea490b8abe1584485406b80d606da5ffc43f136e2e341e083a51aa923d6216842111e92ff642f841f10792fe621089aa97e714746c0462994fe18a43434bed8a12145444e40db885e036a406c42b10192fae1e18b5717d310dc1fe497d92fa39d420e88c68bfb0a842fe4b5f806e03e24d9c5090a2a23724cdc99b136610a44eb4b1d8a3e2c7225ecb5f09792f9e0bf8008837324d41f0893880d701ac0dc4bd197a21f2241fc429107d266e2118425133526e64dc8a1697cb1f6c1f387bc8037006c00a8152933310b44cc49ef93de27ea5f0c42913a92f764828f011985211e20f884697b316341d0855093e327c472b4bd39db21b8a40cc819089a206a4a6c41d084625322dec5bd1d9a211a10ac1e3049e08547264179889205e202ec51b00b92f461ee87bc979f10ac20e885e9797056c65a4b39884a108c4cc4975890a10ac433482f847e0312346c45f0d821a34417879e87d71afc69c86c11b5a35941f585ac905f1a2c41781410eb520be59a87a2905305745f14827905e25d44144719904e2ce44b2470f823610ec2db855b1726121c121837f1786072c04b470d83962f2a346c79f08be1b1c3468521046e1e8a346c7710f3e117c36385c50a221a3435f8d390d8236b4345818b044a1e8c288855b14ce2cd46b285ad07320efc29381210496023419a8719037d1a36112870d0e1e0efc52c8dcd0a4e070c046868c9797090c5e14231847a091c6988447018208c43714975905e109c4ba497f847639c2175c2eb088e11344bf4bc980ce110407a4bc7848e34e46ff8d8508862f1c6cf47718ee21e925e3c0bf19852f160708db6955703042108aaa8ee31dc454e8780978716dc70a4bc18bce1bae37585ac977f046c2db8648977b14445534bbb848e15846d04a438236290c1934b9397262cf20b6c16d1aad2ee62138a98976f00ec6994bb582ee35921a9c28506a52ece2a78a3097630f145c783a50746052c0a2801c975f138c0f84a7794ee2ebc19c833517cd2ebe66e834117d129de5f58cef0676337a06ec0dd01ed263606b85f511c925be6d686968da325bc3688a7713191a662af83dd0d31209e2158429104d2ac657a8526905f10ac211882e842719a410945338b2e0a3c34985310a662ac46a14bad8a422882104c429051e08242988533156232ea53bc3851a191a4e53b8dce8223044459a41bb8a42019c0dd42378b8a144411b8528822304443494a238646288a571c13d0d0525ee11d8a988da325ec5718990830336a436881810d55298628e8d5c8c3b0a7c30e40b78af22984309409f813e02da5d5c48d1bf52ea62da8ba78b122e962a181f0974314740ac4b9b8b6e37ba5cac4f902752e4e22183269723144c69e4b8f945207ca590c1f30a9e2c825c6c1f30a9e0f025c5c23d15012e2612b85a696d32da40f94b7983661a1a5b9c3f31b112dae1cb89e696d3153c5fd490588622412514c54f078906f60338521037901d603a80448413145c10445c787ba171c2158a2896cf07747114b65956a2c825b1c56f0b112d8621b8d7688fb10dc23e44538a16114a59dc5090a4d2af6210833684db) (ReplayFast.packedGroup 6 0xb022c3c09f0b6e10dc31180490b0e169a29dc9f7089a2812266c29f1511027e04f84c98fc20f7c3e7409f87fa14ec10e84e9013e11ae146860b06f234b2146c36f1a59027e1fe828d0a12069427c849508d60e4c69786370992133404f8cad0dc2105c62881fb0efd18de1c98d2f1a4914ee1fe8c1719fa13e43118b810a7633a42658cfe8c4700cc0fa453b85c60b7c67a8ce105620e4a274c03300a207cc2a783c287ab2d04305839306a21942177c2230b6a0f54163822307de2c4417742c7858e088c238ca2d080a0942163c11d13950a265c18cf705c633aa122c54d050505564b685b702aa0f5c1f4819784462e9a0aac96d02aa1e944b68155051208740cb85090eaa1f3c3e1842b0aae09142c78ba10f6a18dc74b8612851b149427b8d2c832f065c3e142898a1225b40aa83fb1622237c5d08a2d080a26f458782458eaa1dfc1228792832f1d543e787e708562daa0aac2230692055411185b7051213a44bb87970a121e643cf8565032d0a2611184050b6e149467f8b1909ea25e45f0853b170a05846c38ca308e228842598167190d0556111834904461014311815509d216dc516850905121d243bb87870ace08f40628aa285130e5c144877b148a279a144c3970aae14242b6828d17f21d3c122878c82ab188c111840509ea2f8429d8161145a061c02780491742155c2848839051205543a482450f0d055641c8155058d0a262ab873f0ee60a243ab4155848e0552311c223080a16dc311856f09d216244bc80490a1216dc3db87bd0aca122c551828b0d161e9c59a84391ab605043af4623945a1dd43c287bf05e7091c29b415582aa0bcc0bb8ac10ea10b1e3c182c70f1d0bce11e81d902aa05dc11782f30c4505560aa876885e719943048994851b155c284848b051a279c179842b03b21d024bccd6d03e925b64b6821d04461e943e786e10fc20e1c28484491af525b64b687a512da25e41fb8cff06de33d41c387e092db0fdc5d4492b86f60dbc23f490d82ee22ea434c42b083a21920cbc397032e2a8a0aac48d02a91f4e1bd8136839f073c3e94685855613ac26d8d6b1dba169460941cf8fda088c2da81cf07ab0f5c5d341cf84462a7c60b875304462a7c1f983f10fbe073c2778349974a2b1a0e7c1cf0692155c61084050fd228bc3e6877d0f2215a41ea434993b2271c4f189df08921a12144c38305120d221eac23d07a91f4e3e987ed07ae21761118ba88fa708343f64667896612c45d981ee8b0f217427c420d880a088c51682230b6a083408e825104cd14ee0a681f4841b16d4111820d174d0bbe11185b50b1215bc2a08d61086e28c452985a6841b0fbc10687c0858f0e0c163420d844616d429d820d0446161c1f788470cce0bbc20285b50fa611c457e80490b4e217625981f48fa7099c121877d0a6e1fa2177c9bb13ea263c5d5838305120bba333c4a112da13d415c8ce48b0f088c21c85870a3a1a542928b188b0f16d411184f50a772e942c3420d87de1f041118ac909d2217468c87e504462b2427483ef10ba0ae44238405188e16d44b687d310d225b427483ef057211dc2368afd041a338c5bf853b134e0e0c4c0453b96120f3c3338cdb0a7613442538167192921a64b6892b0d5e1f343d187b3072e0e0c5348a1c90bb088c56484e90fca144421c855704462b2420285b510ba11b457e80491ab607c42a781dd0cf230ec10d8869151625244868aab13d52a2e1cb88690856287414687a290d320c4545886290bb088c56485b504d62bf40248d5b03a90b1e14482c705dd20de2c68435161517264d08421106d11ae23585c8906b109420f842d10b911ae158843d0a3a38bc01b8b5708d601a22dec5970b7a21a441a4ca58fee10b44504bcf979e10b420f87f8979f1fd421088a4966f1a2c6d68a251da20e6256bcbcf139a108442549c5938a10ac42b483b8842107c41d41bb83c6160c6524139827206ea0dec59315ae38341908e0e8267250c0998904819b06f456a8b2500c604b401d82771dfe03346ef48f58abe2cda403c8f5100e107c4054cdf90ee108c43d4cc3915a22e44618637113930866108423085621aa609c14916ad26764ce8429084626d259bc3dd166e304a1dcc68b0cc6128c29a83b89523053429081f3152215347324a91829a07cc6e3854d029d114e2a985790d82122c54884528b7b14342de45018b261402609c14d19852fc66098bf1083a27ea661ccc3161126de4db8b8f056e371a66ec9fb0842219a663c429114d249e2128926998b053458081ef053a0abc7254cc3850a20aa0cbc48b0d161ae459a81d7032d23b61b883188dab1b540a6882b11da26dc15b8e4a898314740f98b2f0542392a24bc4971aaa1302544ca8903e132e61d08ec3198532de1588ebe992714245534c8d870224e2642c74d07c21d22640c2b106c131f65b282a3158531be0fa866d16c926764ce842513b130ce619886e98c7257c3498932982f149467f4bab942e0b1c4c749958c6e2eac3d8483988562652205c50f08152086410883890572b6c41582050a9a0422544c54f182d1a362bb868c84130f9c10446858ac62a22042c0850d09048e28481228983125c2604c5b98fe3afa53fc5b714fd2e3621f8b8c8d9f13bc36749878032261a2fec59f01f1125e24b85fc96bb154c5ae44098836102262cc5111ce5))))) (q (q (q (ReplayFast.packedGroup 6 0x7c1eb820d07f5027e70382be80ff08f44eb401f809e007a037c2bb072609d4305401f80de05542bb83e907f6007c5ce809f191607d403f81f30a9a12ec2d2820502d6096c667407f813e05542bb83fb07d2007c0378be1024e057c0fa807f11ca11ac203415f9dba05845f1409f82aa10142bb83e907f6007c5ce8da5196205a430b406f813e007c0aa857707f60fa40d2815f024e1a3403782b902b210e41a8828882bf027c2db81550aee0fec1f481a500de00ec15c82bf1a8a381a04fc1550aee0fa41fd801f013e049c346855b04d215e43608663050a12ac24287bd16121f2204fc01f02aa15dc1fd83e9034a0a340ee806f00760afc3258275080a1a346d2857502be182a037c1550aee0fa41fd801f173a3444037821d013e1a32146c1550aee007c1f483fb051a101401d82690d190a360aa8577003e0fa41fd806f043a1a3413482bf0572160c13fc4571ace34aa134cb9d1a22027e174828d1a4501be00f81550aee0fa41fd8cfc803f007c47281550aee0fa4178821d0ab615e4361898307f6069404f8ba10b6e007c27b849517c2154c0388e8b030e01bc14284b10b4e10642178819064901be745857707d2156c2bc86c70b8a1b041fd8b2f0b4a081412d806f17ae09a42cb871912ea3294062861317762052134c57707d20fec5eb873d0bc61d62102c5b70582121a038c2050a3e01c434a409f823a007c47281550aee0fa4178857f0d82198c361855b04fe0a144c184f7003e027c2a983551d16392416d8a97161209a43a44355930615dc16fc2b509810b6e40b832484ff05542bb801f165e16842838648813f1254102807f8a3e05542bb83fb07d2069403f825d036e23945f0818880ff147c5f088e500e30d64741401f85e205544c1857709ee12541fd83e9034a07b425a84b302a2053403f8ba10d2a01c420c842f003e0954239855b0af21b04339809f1a7602fc69b8551099e0b743ca879b1dc21e5a04fc57707d215e43618e8b07f6154c04f82dd06e20c9440b8269132e1d12134c5e3026f08fc3ac409f8aa60c943f98780803f01fc0aa8983096615dc1fd83e9034a1a542178419029a2e8474585b7096a027c23f857707f60ddc0ea82dd04d2090c00f409f82aa15dc1f482f107f601fc4c184b3034a1a540a68ba11d1616dc25a809f04d237241b585b704d2090c21784190aee0fa41fd801f125602c616f8b9e80ff047413f8155130605340a884b3096a0bc40f6857709ee12545f0807f06aa09a42d180b103060702058c57707d215fc35f866b0ab613dc1fd81a5080e0b6c16e8371099e04dc1ae855116aa01c47458c2d014a205c0588d671de61d22203c57707d215fc3608553104e2fb41be87f30c2a220a1aac1550aee0fa41218da280ff05340a881550aee0fec1f481a5072601fc134836901110b7e33e8169194e0b7c654407f87260ccc1bf825717122fcc20c83550ab60db46b38c7717ea30f46bc807e85e307d413f815513062f842bb83fb07d210140ae8b4a84ff05542bb809e832308f43ac415f86de138209bc4cf04fe007204fc4f9029a075200fc7430f2e1e643ad879b047e155c71840038042007c0014095807607d201fc15505de027c21b809507ae04dc1e383d7043a10dc019815f05120bc40c883d70512101c09d8ee7036a00fc3b644078b6e096c160c36d09010a263c483770c15057e10e84370b6e13e415884b10d2a04645738e8d04a2002209bc09f0c460a2402481370c460dac5968b82812b0554177809f086e12a4005809502be2e3c21b8033043a009416042d78a96150460142c186de09f66898c311a39057e04a82f1032231fc10e836b086e00cc2db809b0b4e0d44105815f09c607ca0afc15f06de17320c8c369086e00cc0c884b7029a07545f38694832300ec21b80330b6e026c2d383510a46082c0d78d33078211dc1348dc900972074025805e812b10dc31b84f8810310dc25983c50a8e1a52005c15505de027c21b84a900660874328800b0d962e3c012c3c504fa15042a582d71b4a3a9a005c4370066026c21b8033043a16dc00585af06f20ddc160847d09060eec12d8025174632cc0b48cd0801716dc21b85a700160a8c15b84b71b8d002e21b80330c160eec2db85a7043a002c0f9854309c63bf45278523010202540d8813a812b199c2928d1d05c634a2040c25b0275002e21b80330c160eec2db85a7043a07b401d8665010235140d781ab028a0c2c75d80b90016120c134837b1b921382005c4c30c1611b457580d5161a1af4203800b1a3a315c690809518cd020601d84370b6e148c2fa8cc901020d6c53780b909c206441bd84828323182c2368aeb01aa1af40c8466583da10dc01985b7043a1cfc6a285751425101e305846d161a101c3328caf02d2333239fc21d0076182c1dd81530aea04ba333cb6f00962d420c8c60b04b611b458684070cca314c0c88d17079e2312203cb9716a62db420389ec8ccb0b8c6114033806601445c7465189f2027c21b86378b0e18dc2a383c48c6f10dc2db85a709662e3a2c3c2a3056e12d46e344a9813e0a241b5862309520dbc56744a98c46012409b82f119fa2fbc23b804b18e104de2db84370b4e13dc27c8667096612a423b81ef04ce153c2a1836f06d604da144c6230092161c144863719ee2e0c1748ce48c6f16bc1bc81f11b16) (q (ReplayFast.packedGroup 6 0xdbc0ae80b0806713e4005885500be16dc4b88099057600fc4b887710d1a00cc59283808133002c42a805f0b6e25c427c836b16820c9410e841281030cac1c9405f801621541f481a500be354c0408a7f06ae1a1a040c4f90016017c248885507d209a4202877080bf002c521800b10aa0fa41c984f9057600cc346803f843a33f2019c3930da1007e21f84410571002e00f800b044600fc2748be9006500fe0058223043a017c01f808102920c92025c23f154d00fe00f800b00be088c0408149026204ac27c809b0132082c21e803f0782150475385af0c160d440ac825d01c616c201fc01f00be02040a48099041610f4005822309f2026c0a2821d03be0f5c1dd82eb025e141c1a6835b007e15642bc86c10d16307c1fe84f9025a04ac0ea804b04aa11b45758b870d7a302c5538c1b048e306204cc00b0446017c040814909f2007c04c83c704d210dc071409980160204111805f029213e40a2826a8103301402fc00b0446087402f8325003e002c040805f013200ec69982d704460ac425b809b05d62fec07183931a461e541c2879c8133002c111821d0409017e00f800b01020b5c11182a30136026401d8d3300be2fec1e080e30b4610f431583d480bf007c04c800b010200ec69983bd05ae088c151809b05d6141c0f681530a42284c2ac83d7007e15e4360868b183e08741fe85b7036606ac0d78da507ae017c36d804b08da2bac5ee89b1153202dc077883c8133007c005808105ae2b6c54d809901ce16bc305813b003a2fec15983928277026400f800b01020b5c07385af0c162a6c14f8bfb0725039e00f800b01020b5c10e82f103e5026600f800b043a020416b822301360f5c1fe82eb03e6293c073803905e2058409d81cb04b6199c16d86790131039e0f98a4f11ca087456d82231cc6035427181610276072c12d8a4b0cce0b6c04cc0e702ce0262151c081003e002c15182b71b8e12dc69982b105ae088c04d82eb17f6038c1c982c11a450bae0058223003e0ff41de869485af088c2c384f884fb0dfc69e420591ca1dc2040c081153602040058223003e0bac5c740818016088c00f890501020bbc008801504fa0f0c06383c707560e4c07182bb040909f6040800b0446007c1778151029609ae00f800b04460ff421b821d004a0f1416b826b0016087400f822307fa10dc01283c505ae149413e403f807e073a177cd3317d50bae5f483c28103002c111801f09f205440408d3307fa0f0a005c62300150ba604a82771d3d0b1e6d9821085830e1c1c187ac84d71e7c3d085ef0eb5002e00581f480d70b045ba400b803e01ac01d82eb001619b4035c01f00d610dc13542bd8f9e11343ec406b80d607d215dcd11173a0ba469140a388ae0b7415d406b858e007c03582bd014600ec17580e309e10af600f82c706aa038c15e803b05d60d5446f40e381c6191a175c2a31d3d0af600f82c70145002e00581f480d70bbc00f400b803e01ac005814d09ea026c51981af0d6632f2035c00b0296053400f84f500d60a3415e85af06b2182c175839286b3191c2928d2c857b0a3415e42eb853e3a7a15ec361040a038c13442058c8e0bac22b8d2a80d70d241fe400b8016007c0a58e9f04ee05140a58d3306e2101448281f1191e057427383308017002c0a58145029a007c03582050b3a1684290830b057a34cc41682751b4a0d641b2835509f213841b7837b08f90d961f784f9175d0d66005806b040a007c2ce814b029a148418581451a6620b46d282c706aa13e465e42c7858e0ff2102c01f040a3764519420582960534102835509f210140f88e6309c501ae00f806b0b4a09ae55a83c480d7002c0a2801f06b216dc21b8a3304d6227c2a38189146201ac23b835c86b3002c00f820501450d562da8b62840b0ff408e820480170514005840503e20bc60ae85430a9a3a9a071ce5d0991028e55a83c2801706bc0a6801f09f216d42b7858900160ef40f885491441002e6f9801f035e053427c85b50ade16241f7835506be0f5c08c898308ae101451680a304b229dc178800b039d028e0f880a308ae0d7c0714355872610f42668364864b1a343d242f191de249455d8969089a259a16dc7550e8a0e0c5c842c1992e0b8c64d42bb85d633ea144c2230691081611185b504d507ee11185ff158d07260e48b0716e205a464141c9992221cc63d41978392332a0afcb77194e0ba4656415592e229b2038ccd5189207ec64f401f809e007c0aa8a1b02be049c6028829003e05540af8683024e286c0d284f9039e01c40cb8ba1108e3a2c472820c832f30844728c3b181e13e42838e8b05be2cba038c15502be1a0c27c84f7092a301400f8a1b034a065c4728070832f007c0e78a1b0afe1b2414487a282bf007c50d8155027a057c5a281cf0ea61e8c3e687c10856157c34c85f714ca1f940a6876a82bf057c0aa801f143606940cb84f9029a2e840e78e8b108e286c2bf8a970d82198c661823f0ea5065e0af85b702aa065a0afc01f143605546108205080a0a3415d814d02be09a414281cf0ea61f342e387c085770554102828d027a007c3f687a30f821f942ad85f6851b088c6b04205803e081427c814d1842286c202815f039e15fc36482898f9a1f042eb87de841b30ec54b420582aa21720afc831130222745f688f1132608fc2b68a9882ab) (ReplayFast.packedGroup 6 0x30ea13fc54d03c2077c0028ad3097e1694514419384fe156c0c98e490b6e148c31f427f8a02156c0c9c8a9154e205c605857b03261b041dc828f0f51008e13f802310e22194409885b108615541238d908047008c2aa82c7121e275c48a42c795561f62011c0231242281429d852f048e03043134137826e1d02160c6b50246211a15fc51d057e12ea12dc25b0ed90a661f287d8846307a414c8230857f37a427b419d83a2067215dc51504a90a7e19e8ee284d7109421188a08407242c26a85790d8e1714135823b0eca1dac10185d910e9080e135823b04061da20b2c29f02ca0aec10188910ce224c215dc8930ce224ca0b2c2c112b1037621f8165057603740368a7b057d0b06101895a806f00dc54042bf806e2c8215dc5f515b50ae64ab820f12b50ade59c800485630ac449e416598b610fc0b242b392f622e2158c93f0406238a0a9ca9702a62a62151c8050476310214fc8e90bb22382141c15712a109fe13f8865083e210a13fc42d084226ba13cc5790d7e1b042a98533186e24ca13bc9350a6624a20fec4eb03f909d626d84eb05a509ae2a9837d0d8203ac45742698ac2178c4bf873c84c3318c49f425d955225bc528420381d63814528416182c23544101415d96620574475425b8eca0f843b0425583a2298a128c369062d08367458e4909aa0832122c501121609441228a4084a33a2c106c90b0af21b1c2e285a9041a2a143ff8a5111321d5a122c51512f630d211ccc1d19b905960a4815116ae34cc0b242318a4207a41c58984845b14246de40f58aae03d4579420b908e2f3436086c30b790816163822c813314c404c41b996760ffc34f41978a4e059e1bf8b36826304c421584211161057e476835c82bb244477b890882ab06e41ee83e71289054e2ae856111fd04ee349878282631fdc20e87f8825b108c4ab412b885224e207ec755084e1f8207cc41d0856214a07ac9e5121a2502073c99b133a06f456c40e38a9e091205cc58d160502de43489d308422142058c5190a2e1fd44428875114e08c445240ab929627e446240a38aaa155c3de409f884e26a204cc5551c71025659f842b083a1d2a040c95f04762362037c84d047e22da02fc5a304c203d201fc23f04761d0201dc1f502963a7a01cc23b0c823aca019c803112a2092011c871140a258426f8920803f163c1288bc2802726346b8400b8da626da002c04f001600140098223003e008c1fb84710dad00965168250804713345b2401f8016004c111801f173610ec08d81f515da1a1a00fc00b002616d4111800507ee10fc5b2834903ea31f451681f107760c2c2c0854905d2169c30f80dd0d7a10fc2da822303e215242d38b65012a398c2a68c7d03ea0d2463784f5035e1f4c1324013800a002c00983fd023610ec5cd86d707f62d946c580f9012a389c6a584cd1495004e002800b07f6004c65b800b000a0fec0098a4f03e60ff408d8a47087e03cc34385b7043a13e404d8d4b06b60d5c647802509061b2c207868d04722642009c00b000a0fec1fe8687087e004c36a89b702a201b2009c00b000a0fec21f83fd02361a1c2db821d09f2026c6a580130072082c525815d172a06cc70c4013887e2c845d88b5f00d9001642e8005003e00cc00982a11585004e0058005003e00cc2668a4301c60694009803b057e006413c8023105a13c2011c005002600ec005801f0066133415f827704ea09e452180e300460c94305836d1a56375c6b34033803e00140058033023616dc52386288067004c10e800b003e1104011800501c6069401f803308ea125c12f80f3019e09fa019c0e30076027c0198324807f1104523825f1ab500ce5ce8c3f0042069401d844101be0eb41e080ab155e15042a583a50bda04ac75380b90c0216bc62a80fd07aa097c63c401380162e341f480050046004c0938828803f002c002801f17fe008c019803b07d2069425b8d4b00de02da019c00b000a007c5ff812700463b7c1f48828803f007c15c820b171a2edc1e040238046001427c84b503e9008e00284f9096a0b7c00284f90962002c5ff83e9034a352c0118cc107d202c43d2879711ea1e62011c00b043a13e45ff80051ae602e425883e9034a352c1c984b501be0b045cc8c51191230e40118091014e17b430080fd02d6317463a4005880a00cc002800b10aa0fa40d282690b7e053401f8ba107021dc201fc00b006600142df814d10aa0fa4134803f14fe02c201fc05f072500160058855007e29fc4b88033000a2b0c04c85a1010220cc4c2837101450206040800b10aa00fc53f800500662c044b880b08103002c002803f10aa29fc0aa40058016215401f8a7f0066037c04c85a104be2cbc0a68151000a01b4419837105ba020204cc00b10aa00fc53f8971034a00cc23a80330016215401f8a7f12e2069404c80e7161602c2073c0990016215401f8a7f12e200cc2d28b2f016f0534058c7950f4a1e74338875a813300cc27b800b10aa00fc53f8971034a0b74268815f0132169c25982c109ca2e6204cc85512e213dc16e84d102be132c2d28b2f029a07545cf8169032d00fe0058a43007d017e1b68326807f101400588550066037c02f803f01031e943cb879d02f21e6202fc3930a3a0dac57f8ac3095a020455a8282807f002c42a8971034a0e4c22080330a3a0dac12e8b2f0292))) (q (ReplayFast.packedGroup 6 0x1b1c2e286c11b5a3aa42938c59011a17cc31842758c2a1daa134c3ed040d06362ad818c84a7117c2ad825304d20fac4004269951e1d4a129c55b04a609a45478a9d102109a654e87ee84a7208c56687f0848b023423d40998132106c21087fa8133231c21387f88027002c09e80990b2a128412280130ab6353424589b51d42269a04cc4a1001604f400985110132002c09e8ddb18010916005813d0026156c22f8cab0d92122c2f087df03be365c22487cc8427112442940138026002c09e85110ab6353424587b28027004c2b080050a2e002c09e8cab0af6122c360868b094e0a141478213013209140a2814b0d1e1f02122c005187607746b880d91ab2090646d884e8427211c6ac89ac8027001428b800b027a084c04c8013028a052c28b855b08be32ac360848b0d16129c347828f1201004e29182a30db207740094213801604f44ba880707da0d84108c55b06a5082e0ee8d7084133294214842b0fe9081641a8820840710c465c41e5883620ea0f0c14d1055073e1d1861c836b1b3c2c241938b36167c2c68457071e121a0c6c50f0319061e284864882d7144430640d9931a036207ac1e5163501760e8805c8017001409380f50016036c2bb845f0d821b1c3458dad0b8a34640c98c2511ca08140e78a25166a0a140c384d507f235947548173039605ac29381b506fe36c45cf831f09960c620c3c45f0d821a2c512848b1a321afc69c86c70b8a16a46d6855b030e2a9c6b285ad067e089c4708a4d1261073e07a8193040a001461280df0ab615dc26a87c10d2606de4da8179134d064e06d80f508be1b0434586c70016064c47281e1036e289411b82850b4a2e3a0dbc0db1a32064c22f86c70b8a1b0400585531802073c0db8aa681cb077c3a986730a72256c4a980e51291077e3ef83e10f9906de00281f303be23dc5c785a5036e072c595878b047a21aa0dbc189036d078668c845f0d7e34e436385c50d8236b4345855b1c922a9c0f0848b144a16b46b2833f044e1e0a0f0ce4908be1b042bb8553039e07843a3853912b6082449f41e18ab609842f18c328327001447281e101b6346422f86bf1a721b1c2e286c11b5a1a2c2ad820b0326080c2458a250b5a37346b2833f044e04dc6f6827904ed082e22f86c11b5a156c21782030916373427f84430642084a101c847151a30cc29c826081ff2ac41cc40f5824e036c3d780f5000a03fc612820281ff03d422f86c90bc21b1c2e2800b0316036c4cc820301be23945f28d19154e03fc2ec8bbb122d03fe4ab87150e2609045958469039a074c07f8e1e8407239422f86bf1a72036c28982030456203c4338af110ad080e06d878c81eb03d4002820503c2080a102c5b701b6046c68c86488407036c22f86c10aa6222441e88e5125e346419b40f58a2616dc07a851301b62394101880f153a207a101c22b0f19026604c8a98834710a41478e090d25002e09380050346309400541a38406081410882450f4e117c360868b04222afc28c81410bf2082c2cb834303a2068a105c45f0d82084428c86c70b8a25fc10588e51271091622f86c10d162afc147800b048a108c3d6424581be117c360897f11ca24b40bc8928843715dc25242118ebe15dc436855b0d261d72102c203040a036c5f28999042222a4553823b11ca24ba108c20301b6146c553823b0ce223944ab420b83a22caa101c203041508362958b3c84171854102875f0eba156c52f8692840b036c3b34203800a07861f68b68801715dc472800a83af1b145ec41cf9802210419b89328327154c2bd820b1531061e4ce8123133502765248e4d14fa02720c1c5091d5105960f1824f1492180c102409d813a0842057c0af06e6086a0aeceb9001104ee09187fe826f1e9c1ee87a8826b0aac2758edc8233116c29340f3885a0d1a073c30907e9036e01180db105500ce193830f15f5008e47281270046001413a81f28047049c0198c5b0aee2a0c15f80231d160462011c0db0066316c25f85a10b4a07cc09a854f0afe1b0435f86211b5a34e407385971d16046c01180f3085202fc30a88751b6e221209ace8b0ab6192408d85790d8e171474585770406059208ccbbf0ab60aec6fa40f58236192206dc005055e0a746e340238ab60954011887681633a2c54b4033824e239401940ab8306094c0e040338aee002c0028ea515060afa011ca9d0561002e058800b01b607cc3c981d70a9e00cc5ae83db137a100c2e184110bce1b8401187c30efe091c6db8df70fce02fc22187b501ea135409a80aa81eb10bc10d40db801602c40f981df0a9e001461483db0066036c2aa87e681b739ec1a7879300462f1c3bf400b8162002c4de86e1006607cc0ef800504ea3ab40e781870a4a03d43c9834b0b72036c12386de81b722041378922816307cc06d80b11152152408c845f0d8e171436085f90d1622a40c98137148230d40a08abf03a208ec1d9852d03460d043d341379152156c09b84190d36392209bca97102e127c09d823d0476339a08ccc0b11122f4454b40b183e6036c002854f03be30a447b855b171e0f0c2d1841907ae02c408c82a3181604dc2bc82690d81046620c8a988163141c08c80b117fa156c05885790f1a040c3608ab30afa19cc0ae8de081b707cc0f0854f000a09d413f820d05823a2c12280db06422a9c15187ff04ba) (q (ReplayFast.packedGroup 6 0x22f406e4115825a24ea075c58d0a4204546db8173017e2b5432f8bc881bb002400a815b070203742028a9d19bd039e2c98119164d002600481a301d606442da801512fa163423a88b50802124406e80e7044606f416c8143043e337a0a1c48b0b2616440ec825d0ad6055c52883070d2e182434586b1166a128c2938143075e2bd20dec5b509ea162a004c0090347088c54f80048013064410a801508322eb45488bf100ce14845708009064230442458419034626220c8c191056a23cc20c8ad90b1a005415085b5161626644ce85930ace088c002803b15462a7c1d38dad1336382c0de42b5843e0a864cf8405003e0ac44cc42919856304210dc9e10846283a0e4c941084625720adc8bb0846235a095c15b025624b20adc423124d053e19487ba820b253449b40eb91a6108c45b40e791aa108c45c40dd910e108c446401581ce00542428013020a2b942c68e49083230845d680dd008b0a4407540159c92147420c8015020a2b942c68a20802b1064073880d029e091c2dd804515ca2c9c2218e3f02b600540ddcd5501b5056e0ad841915ca3924073880d029e091c2dd851d008a2c9c2218e3f15ce1b1425f82b101133554197808882b72b9472480e7101a053c12385bb0486159c15082b503d20aec06e414f81ce20342b385ad008b039c40680450dc9039e16a810505b60b54082859301ce1214093813d0ab635342458c2081cf15cc16a81051c922b94752849505ae072c0e880dd029e06ec5aa821b028e056c4ff80e712e219bc0e442db907e048c61042d78b263aa216acb1305aa121416b84ed00090b5e572858d1c92106416b8bad01b90b5e2f7883e85ab1064572858d1c92147451042d3808618c2031c44100c60db40e242c789de001215fc38b00c50ae62b28e9c849f25c41fa84f0813b093c10e809c8567145444c42b1829a036a075c5191131011636180ea80070b8c0018044855f091c3c942a987e60012151c10f13950a76481842312390a5e0fe800485232b2c10741ad851e262a03dc3970ac6108c22483d915d206b46f186e30dca1ba433186050bc228fc1e98467005a01ec1648296850f155c729427785563afa135c76d02ee1e4a130c3350c31026e279809a84bf053432d4213888e084a129c4ef1625086e28f8499028e12fa10bcaf706bd08562c68433175906e62bc86c70b8a06e2108c5631471081628a8a871131079622481e388ca28dc7064047827a011a04ec09d0ae608520e3c9e5084628520d2c2a5164a19ec1bf81a48353262c0d4898881bb0374459842b0ff506de2fa86b3042d06ce2aa8511032d06b65e98ae8832f15a40cb41a586422f7a0d1c37f06cd065e2248ab8832309ac66388b2813f20d404f413f83c6080201fc03f03221cf206ec4231455027e10281e5013d01b62888196803f004c09f800b00da03742db843b0d0e06cc0d6801e82ab046c21d85b70b1a06cc57c40dd827e002c036814b028a04f400980dd087e08445ab40dd8aee135409f800b027a15fc360868b166a198c00980df0f82068c0db406d827e002c00980dd0876046c5af806d0d0d03762bb813f00260e040d283d702aa250c06e415580260e042bb84a11152086c43681550ab6094c11d899d1531069600983810aee04fc25088a9001604f4556857f0a62122c360868b094e0a140d2890501b906962bf86c100260e0425088a9133a098454c829d12fe14cc456413f8aee004c09f8255000a071c26a8255000a071c0d2425580ce16dc6a2811b0bf9071e2208b5a834b1484220800507f2071c18981a50b4e291c32f825f15aa3b9c5a541c78a4211045a38cfd038e169a09fc013000a04fc0bcc39115f6110c6e6413f8026001409f83d709a60a9442a413f8942366c009845f0d821a2c002813f184a156c09e8b3504aa1daa09fc4a11b36004c1c0845f0d821a2c06f829d027e226c13b897f057205e44a4427788461f7a09fc00505b20ccc22f80130d821afc69c8dad01be09dc09f88d502f2230a09fc49f05220a1c2ad84531d52368c7008505164e0e6c0e981cd021a04fc3768dc284ef108c20e827711a90a762ad829d1136198448089d9127e15f422d82b2853b21dc5dd888684ff258c11d88dc82cf16b420b81670dc509e627c84f305aa0c6213ac36f06ea018a129c45f0d8e17143608dad0ab629c2118c6c70b8a1762072c2a50461004e009845f0d8e094c290823701c908c62db8d4715490396129845f002600143a9827501ca077411882a504ae11543eb82010f99095e13c8918846308c444b87de8463001453c827912320aa41188257145909e61c5800481cb004c129875304ea1df422f86c90bc21b042ad827908aa03946ee427988be1afc13c8791047a2f1a13ccc2108be1b0429c879084eb0014290845f0d8210e42db8d451a8e1b6444f83cb0c7209d4060879084eb254c4e8842b0a71094e22f86bf1a721b042ad8013066615542508d9b04a6001416c861504ea09e41f5827f157a045c446427f9b9a117c36385c50a4e156c35f8d390b5a043475481c3011a1b046d6850514ce155413b8c59084e02cc19b87050bd109e622f86c10d1609d459a848b0c2a001412984a11b361b1c2e28dad0ab6155413c8abd1b9a3aa41f5819b0a4e113c0468705024206fa13cc01308b20b642508d9b066609de2ad8a6708be) (ReplayFast.packedGroup 6 0x34e457440a981260a9412b40a78dc62ba2049c05d07e201343f385110aaa1d541f687e10f9e1f641ce844517161e4c2b288e5027a0b0c3f6404d87da0fc402e87e10f9e02443ec8445055603f43aa81e108ae1db428a823f009a19cc1be8e3714e6038408e8ab6809b1f3c2b286e300990246155890480bb0fb404887df07ae1f1c5a686bf1a721b046d6855f0dfa1bec16c867500ce2c9c30b85ad0fa2110c0e1808d0d7a010c190865907320e24199805c81230f5c2ad80910af21afc69c809315d20aac1eb87a90f9a10f428e8ea503721f2a049c05f07ae156c2bc86bf1a722ba43e4405d8aa60fb43d687db0556036c09e81e11d7e1d9402e874c81230f5c118857e811707942c98d7a810f35746d8815e81070da4334407d85321fb203ac01703d5008e2208521004501ae002843707da367434a40678a122dea030c1570005016e202880e80a30b2424784c4806b2e140b48cbe804f009c10f88fb006a3adc0138223009f05840014049858e07ea01ac1a3004f009c4ea805f13b5009e4ed8027056222ca015c2210ae2001409381db0346094c0db40278056276c00480270a2a2a9a015c027005608844ec8009031e27544e48525162e0812013c18b004d00ae47d80090346088c2928eb702c22b741024027847e08ec6468848804310e40054003800a000c01080b9192900860248c9d000a0b64613803516ea0084001802719320ecc056802b1935012600280eb000500d600182f9000603446138c95004e326401a8c9b066a012464e83b305ce013c10b8964809f32540138c99006a326c0248c9d05ce0cd400180c716b202d44b54049820a000a01ac0350007019c64b804918d2310c0278051079e0f3464f8c9d0196037c6d88bdb0622000a028cc97004e32641398c4300a20b3c74a8ca280a3309c04886431ad2042c028404f9886325c0138c99184e2dd4010805b00c2013c77d406180c201aa02dcc43192e0f3c028404f8c86390c6b485d500ea3ad2024c05b01ee0124030804f17b6325c03e8af700d501f60138c9904e617446f280611936022c61382cb00fa3a145ba405b80c2014464d846101160404635404980a2018464d84610116009c64c8c2705b2012464b805b192a00b4138833501ba0e245ba865d060618ec14a8c9c80b7012405c8c9680930b64030804f17b6014464d8461011604040138c9904e6020c64a8049193a0f2416586431bca105432e805b0225020e0138c9904e601440308c9b08c2022c19a80dd07122dd432e807d1bca0b2a03ec051079e021a030c36f1945016e06f80cf14b9014664f837b1945013e61380e9000501261848ca0806b0bfc027402b85fa3282013c3751945000e61380491936309c0138003193a00d402d802b16ea17ac076402b805601441868ca080b70b841b88c96806b000c64e802b1936020c613802719320ce403085db0bda02a402d8b75006a00ac61380271936327464c833900b62dd404180610bba11e41c483d904c60be464b405b85da01f2001cc9b0106309c013809316ea000c64c862d14b5000e0498b751936020c613802700b60dc464b85eb0005024e0d3802b9936325401585db0bda309c01380a7184e0126048809300910416181804e810f021c62140f786f2328a075c301194103761248e6b04c103461828ca0819f0ccc1c4407d81da01f432b40b985ee328205ac45d06ee327a056c249066a09c458285ce80cf362c05d404998c236cc62140478aaa14441a740238916019c1b3837f0351005675280048013005430a8008802b008c4cf8005002a002402387eb1d4a086c03181c6808f002415986af1b5a09bc0e34023802a0024011800504462a7c4cd804909de26740fd81d1008d01261118005153e266c00485911332087c2448d5711e61a240ec856b058a0ca40a78429072e268a011c223043e005420c80230b1a288428e8009000a2a7c02480cf123602e40e8814102d9012620c80230b1a288428e800900c623f40ec841900461634510851d01a10056011858d002a00240c5841901ba288407583810a3a02b408a80050446087c54f8049041e1a2427d8a51016903ae517812a81bb00240c5801507020722068c0150012062c1c08115019e05dc2da80d10486075413240d18b26165c11786250bce14c437540cf941a108c4ef40b99422108c4f140b5927a108c4ac40ad802a00240c58381127e108c4ad404991c6108c47440238012062c20c8049024e02d405c80ad003e008c5f840b9844628842a481ee816b2b6400480150a3a02d46088bf1020a018e0e881410221012656c8009002a04f4024851d016a30445f8810503a20442024c00515b2002400a859300922fc40318ed50159018e2da84ef0c5d012620c805f015a088c5108e110091017e202801e8013064400480dd1522148402f80ad05222fc202fc419002a03ac068858d032203740338521152202e407b854b0a9a14fc09c812f03122b5402f865f00c6033c5af849b050103de20c801501ba0644290806701d6087413a8a9100120cb415f824f05ca15cc32240eb81d6064406e8a91001202b400f8bf081d700242cb80eb003e0a742b381190392091c07b80bf178236da07bc419002a064406e806701ed03ae00a819101ba2a4400484190b2e086c47e855b17ca15e4360862101d6045408cc191002a)))) (q (q (ReplayFast.packedGroup 6 0x741ee802f003a157c2bd86c10d162cd424586c70b8a15dc2808419031a01b42908130805f2744210884e8033005c008807f07ae00642af802f0ea6299c1428b58805f10843eb84210abe15ec3608dad07c6165c28286f90169006600880d0802f00441eb8017003a00bc4298857083e00642e4402f803a10b421089a1003227a200ec0f91381005e00b801107ae0f8c00e84210f7210842cb802f00321cbc018c731016900be210842d0f5500763a58095083e1d143a78019839e05f41d281ba802f00443eb84210ea5004600283d70032157c0088361144e0a141558c2f14ce0c72008c0190abe0f7403f858d003a00bc0188889002e117c0088dcd0d8e1ad41e485a9091a2d0a00bc41912ea11bc0514011892a15cc04580170022079c5aa403187ba157c01782d90b2e00c4041872510961c8c05a408385b23a94393884d0dfe02d2018c48d0abe117c6e686c707921b32017c2d90b26165c4ef88470e521cac42783331d4a02b44f1401d80322a3422f86c70b8a1b046d6868b0abe0f7416c84010b26299c59a802f01fd006616c83d7128600644e2801d10b210ac4e3401d8b2e0ec442287210e3e02d200cc3d7128601fc2c68083003a004400c83a900620b0424a85991d12147c4ba80a3818e0822018c58d08320e4428e8a6102be11bc6f5401d810601fc20c83d701461a741c8832f0a3a29840af80311bd60074362814714a9028e1eb89430117022c27582c08117211c04584950581020e03f83d712861064153800b108e12d4257808301172c7444d820881070ea405780d31b9a110c041878880ff01fc1eb8943001101fe6b38dcc80f701ec04c889b08a901ee2a9857f0d8201ec2f8807f047e2a5c28789f080ff22fc463407b8426112422380bd081627aa028c14d03dd00b60168513070a11242b28d7a805b00b403d808b00a2029a016c1a3005901ee11e842708921594051802d011608f475084270892159403d81a3045a2d7455c407b81163a843f380c500f500b6060802d1d421fac03d807f018b2a4c00240c1805a022c11e84270892159406089dd01be285a060c23d084e11242b280a38aaa144455c407f805a022c3f185550a2201fc3ea4051847a3a84213867301ee3bdc502402d805a3bbc37186630c42109c11e81b30dd2178402886731dee022c00284c300f63a842248525018214246d7819716920ddc59982c9163e193c31d829316520a9405140c193be280c5498a18811701ec11e84270942147400282d9054e3a9404581b50a4a03040758eef0dc61ba431086630bc201443e084490a1203140cb40eb9d4a1494153851d047a109c2248ae90dc61fa4284837d018b0d8c5a440c1800a022c0da807b1d4a08f421384490aca031407580c11c5903ae50389cf01bf142432640c588b2115c03d80051d4a022c29281b505b2128411e842708923bbc5a486e30dd234e41a786210cc619cc2f085091dee01444e8408b80f6001475282d909423a843f58eef0dc61ba431086630bc201447528ea10fd63bbc37186731dee1f643e18047190101ee04580c5047a109c224800500f6037c57786e301ee1eba06fc7b109da2c4c3b9408b800a01ec3d880c5011606d43d340c59d421ed2045c23d084e11242b283d90c7a198c0628b090a0e29d203dceef0dca1b0c4fe87b505b2109c11e81b31dde1b8c31086630dd2178402887a7036a1eba028c23d084e11241ec839700f60edc5e28466805b0f7c045400f801e068c06f400f8f1e03ac3c580fb0ac603b41eb80eb0f161bcc3788e0d0dc61b9437386e90cc6181430485c50bc217640808005008e1e1400487870aae28fc2338397161201441cf802d1bc609b435c84c7024a07e400741018ac60e1c6bd859303c503de2aa863281db037c07b85b501d903ee224878681ef0a3406f40ed800a088c34181a309de04f43c7816b0f1903ae06f80050b660fcc3c78b730ede055c07584ef0f1a2b8c51e40eb81be00141f9828c81d3011c55740e1886e0ab41e340df81c21e3406f86bf1a721b1c2e286c11b5a1a2c3c387930de21e442458b27166a35941df8b7d08a206340908e6881c31e4c07080df0d8e171415940e185621d6206fc45f0f25037609e812681a31f142108748816b142422f855b03062a9c3638bb914b237340e1842d0b8a02d429340cf848e3b5a065cc25180e21540f6819881170e1c2b28449011501462b48050818f158415d40b9893a2f2a057c42f015d02b622f86c70b8a296470e8ea90a4e2ee405640b5811a0b4a056c10d03860912054c67701f5024e35e802680bb117c360867304522a9a023c3ed07e201743f083d7009a024c02380ad0f6a144c6cb86810d1609dc61280a9032a1f9a056c04707da0a94054c90508ad011e1f8805d0fda024c02683ed07e201743f087cf07ae02a419086bd0fb201f41ce841b034a0a941c0876d0f2608ec05686a709fa177c2f08047081214743f340ad84de1fac7528bb50fcd02a602e83f10a12024c02683ed0fc21f3c2b28ae915be36bc35086e30fb21fac2458dad1ac61f9c35b8cd304d5024e02e83f10f9e0fb422487e0809b01741f887cf07da1f84224809300ba0fc402687e70a2215541f680fd0eaa1f843e783d701521db411f80ad071a0862056c3ed07e204ca054c05d07e20fb43f087cf07ae02a43da8d970cfe) (q (ReplayFast.packedGroup 6 0x2182035c8cd0246232a031c6a30dca39446b240618ece143c3f2405986e2094202bc22300a101160468044803b226c4d6400180020072029c0010169010e0008042809f00040c24047800217a2022c0011c3d01060208045092a036c27580b9196a33ac25e84eb096e011c1ba8cf2808f13ac16c84c3059a190c6b480f509d62c5452b8ad303ee023c05080a5189608d4632404589d6010424a84d90006004467e82f5060612e45c185070afe1b1c2e281690a5101062758d02805f147c548815c805b111c22689068047088c0d1804e803f011401782af0ace008c3f3801f0f6a145c002800f019e105c371838d005a122c3f6402d8d16155450f8cbb0b560e541428aa50f85008e017800f005a1db402080230fd50116202877e8083007c3da802d0eda146c002802f008204d43e1806b0fd90106002802d0eda0744017801f0f6a146c09e814900821f0c2ab842900b21fb2020c4db008e34cc4f7402d800a00bc036800e803f0014017800f003e1f9c75287eb005a1db40a6812705e61dfa016c005003e1f9c75287eb005e003c011c2b30d5e36b413787ec803f00bc00780530a22155400f8755005e003c2908023027a049c3bf8567055e137c3ec843302ce1fb2011c02f001e007c3aa80230fc200b43e740238a4200bc007801f0eaa08f400280e50db202dc50487ec803f007c3e18557005e003c02287d90b1a008c5d08a91008201f2011c02f001e1f9c01180538eda018c3f6402380461fb2022c02f003e1f0c20e8060805f077401787e70fda122c022876d00a61ed414587a500fe1f0c08480470f9e015c1b08565050a0a6c5128e9903d101fe02987b5005e1fb43f381dd07a20a3c34484631a7205cc0e08a490dc2313a029c02f0fce1fb4022876d0b1e148411b86e702b2014c3f0404181fa007c004402f805e087412f8164805f00143bf85670fda01fc01781dd00aa1fac0fe876d05661abc3568dad1a7216b412186a502e601045b386850eaa20bc3e1405580aa294203fc02f03ba1fb40028ea50fd61014246877f149a015634b85a91b5a1b9c758401f80fe01cc3f38005003e015203fc00500ef011c103407384ee001200fcc25180e07b400f4061805e1fb42ab80770f6a01ac03987e7051e06b4511838d0fb210ec0aa806080e705340394077801e01dc3f38a9100fb1db411d820480ef063c011876c80c300bc3f687b500e61f9c245828b0f4a30943e1828f085206b41e8837f071a1a442e1811b0b6e01843e74073801e316c3e1806b000a01b666281fd0fd60bcc10e877e80d710a42ab800f0eda09ac0e8823b1abe0a1c28185c51cb5018660a8b0880b31db4007826b0476352202bc7cf0fda1ed43ec807d057a02a202ac76d02821ed428d8055056e10ec08d85b70f8610a414781d102f6129c1bf8691182a170c58487ce80ab00143b68057008e2154142805480af1ed43e1828f00ab05043da851b071a07440bd405395d21f3a00fc10903e6051407440078a120df2000c001000e15ec2ad8000800f101436080530002007c39b80010562001a029cdad0d75001e3608dad00b2015c35b8001003e1b042fc87370e0e145400080db027a014c02b819c80030004003801785522172003c05900ae1cec00b80070e5a018435386b6800f00040038739002e01aa003c0170e76000428286a90d4e179c00380610e2e1cb42c78a32802f16942ce85070e76005c381800100b2014c02b80550e7211bc384823f0d6e07440cf4055800a141c39d80170e06000402c80530a0a1a8c35486a70b7217ec2f285c10dce015438485210e3a10b40798345051e2cd41bf872d027a369c09384431dca1c4202ac05300ae08fc0d04007802e1c0c02a8057047a08cc0ec800680c300042db805500b2177c206863f0e65005e03080010876016402982b704aa1cb438e873b002e10a42868653068e0a3c39c846f04f6366455040618e121cec00b86ad0565005e02c80571b81001e202871080031c04517885d07ae01cc003800100ee001411181a3043e0fc40b186ff0012018437786f50dee1bf400b8449005a091c6dd821080c30184385404b880a004a020c7ed00fa1ada017c22d137e2a447494021918a007c460401d8082174a00cc6df06fa2b4200bca3f0cc61a0421183d9089228d423382430545004600883d70aee006400e8021002e2ff45ff82b1190a096c287804a802f0f5c00c801701b610dc0a481511c65005e01080111926006400e8021005e046c002801700da039400583d7028a0382036c2691816036402ec20b001500be2db8186804300640ef83d7000a00743f282ab14620e941d181ba803b00445de801d000a005c3eb81df003e006400885950042157c1ce8e210af62cf402e813f0f21008622f86c10d16165400f83d7024e032c0708859028a08fc461401d8916142c00f81db13e50066546801917a2122c285857709aa374409e802100390066546889b0562297a00bc1ff0aee135400c8017026e1434217801d88be1afc69c86c70b8a15dc26a83d7164e149c221837f0f1100661eb89431519005e1eb8019002e10cc1eb857709aa0fa41c8801d17a214741538086803b00742ad80130a16122c06e8d4c803b15dc26a83e907220f5c53f401787ae005a00cca8d002f289c002401180fe0f5c00885930e1d004600880170032) (ReplayFast.packedGroup 6 0x1b1c2e28e8b00360744296837f15f6110c59e8243178600dc343401b8ed6117c35f8d390ab6060c38685ac803305e4002400b800e002c06d86d9096612dc745842f08be1afc69c86c70b8a00143088527164e38441bf8443169e0c6a005c6dd000f00140108023000e006400d800b0405006e02f8077115226c4553400b8022001c01180770032002c2fa801b0886035406c86351cee156466485790d4a1afc12185ca8037001c00c802300361af406c401b800e006401180770016006c454802100be0cc40248e79154d008601180070032017c2bb8c0b000a01dc202800b00ba0364024811f181a33243528243152a008411f885680470064003805f000a0b64011884b1812277c39180528047017c011886f11361ff2011c05f08561d9c11f8061154d001e003805f0fc9001e015858f000e117c35f8d390d8e17143608dad0ab6006402f8577164e142409185270b5a110c1bf8243000a16dc0c3810714d62d840058ec50046052c352817303561adc36c80f11372035c064807904f100ae00c8007000a00ac02f878d1a320b6422f86bf1a72017c067805b00be08f4115871b00a500ae22f86bf1a721b0429086d9002600ac15c80128057017c2a98857128e142455e40078062117c35f8d39000e045c009400780be117c35f8d390d8e17143608dad0ab6154c59381830a12149c2d680e70082110c22581d306fe001c1218509031600ac19086b709fe05cc11381290d4a1c4c0df402b8a4210cc5ea81c500ca00ac355403188be1afc69c86c70b8a1b046d6855b0032017c39a850910ce2c9c0c185270b5a110c08681d3039a010c12180470cb202cc01880051bc20b6402983890b2e1a940b986b71a9e0c8432a8013009e3b6c049403188be1afc69c8b270306073402f87350ab616b408686c70b8a149c02280c303a6010c32c81f7049a08ac01883888033017c3f280330032014422f86bf1a721b1c2e2855b00be060c2848527164e16b40e5837f0886090c066800b029601043c581810205010602f804080a300cc00c805f00a22834202845f0d7e34e402f891f15e227d2028c22508be1afc69c86c70b8a156c00c805f0306142429385ad03960dfc54e8243019a10146f085d911f100ce02f845f0d7e34e4019805100ae07444688ae91181015e02b822508be1afc69c855b1b36017c5778183012e2834040845b154d015e02f8183080a247a028c05f0066366c028840500ae091c0c1891e80af117c35f8d39172636341eb844304fa2bea028c5b70236017c0c381d111b100ce02f803300a20e04447405180be00cc1c0889b12bd00ce2db811b00be061c3f2402f82a2036a014c20110b1006600285b7003220dc21d846f0a3e00a45918ae1005d00a60a68019803236c43434019800a006412a80290016007a014c029006616dc21d8b78806705fc5e14029800a0064028853d0a8a026c02b802915f600cc17d836f09b900a61b9802880af046c0c9832680a310ec34a81b10d0d01261d085b7000a0fb456240419d4200444d2838500cd00c616c80048057051460240239c22002a00ec9011012102c43b401987e62172009c013043e004c0d1877900aa1f52009c01f00be0064009801f08be1afc69c855b0b5a091c00f845f0d8e171400e82b3005601ac002821d0081004e00c801d003e004c011838112a6226c4454023803e117c36385c5003a004c2db811b030e0acc466401d8562007a00cc01f002600642db811b030e280a00cc019129e004c1c089fb003e156c2bd86c70d7e171469c801f0ab6004c50185090bb2060c2d685271356072c121837f0199006600f840500a1004e00981a3003a004c0028023044621742da83f107e600243ea85110aaa158c00c401d8026007410f89110346015450040138026007a00ec013003e001427782888027004c011801d1d5e2a9a00ec01d0026017c01880051d4a0122018c01d04722b5c1348004803b004c018801d179d00c60188023154d00c600980230b26156c6be85151149004e20282b10062004c4a78051953a2442025c099179e09a4098403180a2008c00282d900961cbc42f80311405012e15880050aee008c7578aa700923a94342850080933abc76a806a8057244c44d88788047015c0158023009208fc464804b140a163c22f86bf1a72018c005852102b227ec7158b2680c7012411f802b00ae23240a2814b0096281422f86bf1a721b1c2e286c11b5a198c2ca80231406027448880050ab61cbc2cb81830b5a149c59381cd03a6090c12580470d4a02cc0b9819b0d6e14d432a801102060ed434789cc80af008c47280570096282c011809d122a159c0ee813d166a17ec03140578046014604e8012809728bc011c049047a012c4aa821f0046068c14188e68097012411e802b0096253a024c02b10be012402588648093087c01181a31016055c430402b80560144158814d00ae08f4024886480af01244aa405180a21fe411e888a80a308ec11f881a805700ac028886280ab055c011405180a200ac11f88cc80a300ac0ee82b100a2088c505402b80560a5c015807d03ba165402b87eb080a015448a405783ba015a015c07d03ba165403f806d005625cc3fc402b847e233c015802302ae21e203fc07f047e068c467407f8346219203ec2b100fa226c3fc407d847e1d8a036c8cb047e))) (q (q (ReplayFast.packedGroup 5 0x15400840078002001c2da824304ca005c00a800a802f000400785b504860474133401583aa06bc0fa4013800216d4121800504ca004c168803b03a9004e00085b5048609940ea8001000a217401d81f10a86038c1848ac68017002c2d34011889a1f2a007c0170001003642e8000801710d400940078b1a004a000c01f080a001c1588007001a01cc003800d000a01dc007855b00020044048809f1d16002c54c4011801e001c00680db0aee004403a8e770aea07740eb4011800e003400280db0556000401781491a660f0c1eb807b1ade0832007c007001a00140008cd309d60044007809100f6115c0268d2a801f001c039800d800e0ac4003800d000200542ad857b0d82198c00280db0022052400c800f0702090400d828515a631b403a80128037036c1c08ea51c9e052400884eb0aee07741c08a2d07f202ac02c8d1117ee30fc6678d1f067603bc0e887f4801f00642ca8007080a003400080150aee156c00280db0292004475284eb0af61b0433180090aa630ec00d85990b4a0a7c05f800f0ed600e43be401b850a2b4c4c383f90026115c6958c6d13850066003800d000200140088ea5001202c200ac45f0d7e34e42ad8015000e036c2d682431ade1a9200ac00d0002001c22f889b0d8e171400c878b0bb20054442401988be1afc69c86c70b8a226c000800d080a001c54e887b000a2ba42ec8ea51145003620280010012003400c801b1366117c0a986bf04fe34e444d8891019e21f200cc00d080a001c1588615024621fc54e8892801b001c158800d0002001c1c080190042185400e88d480430e04091801d1136234a00ec58f000a036c0178ef9054e004c0ba80750111006622f86c70b8a006430a88ad0bb2235200cc45f0d8e1714091889b11a61764455400d880a00040048553004e117c36086c70b52006c1c0801d18be0df40378a510481002e09d8c3a8003006c00580130ab6001c00c801b001a001401780211d162a6422f8001047e226c61d81dd0051000600980070032006c0068005005e008474580db029200040c1876a8003156c09e800505b216dc22f86bf1a721b1c2e286070d8236b4339845903a607343b585ad164e149c535810d03da00040b7803d0086011432c860f07120c8c0158d4f09fe124c30d400188be1afc69c855b0ed62c9c2d6810d0d8e171429386c11b5a19cc00086590712008c01580bf1d0100ae1918d410a6a13fa011c55b007e2a62010c51d054e01a426b400d81b604f400285b708be1b1c30380210a3a05645f9800d02e2012a010c0db029200bc002868f0412226c423401b8562001a00cc0070562001c00c80db08be) (ReplayFast.packedGroup 2 0xe74a80bb0986058c001800b001a31341b6837719f2340c6768315170a0214008400b8986058c0018007001e340c680800b001a0c54187801108c233e2008c00719b231cc12c803480171f2c29b8906800f003c202801306e6001c005802d06ea3402005c0010486004c1b98007080a02ec0d1816300e2)) (q (ReplayFast.packedGroup 1 0x99c1eb83f1021e002451d400d8016000c00787dc80170004002800709da335a001c005000600940038cd88007000c003802506f60de405d8c4519a9) (ReplayFast.packedGroup 0 0x1044610140128001001a002c00187cb000a001c00785b510ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23881 : (runProg 6 (evenMask 217) (s23881,get4 s23881 0) p23881).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3981 := (m.poolC true [11, 21] [2] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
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
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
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
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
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
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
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
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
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
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6157 := (m.poolC false [9, 46] [57] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [33, 54] [57] 0 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [34, 54] [57] 0 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [43, 51] [57] 0 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h52 h55 h56 h63 h64 h74 h76 h84 h90 h94 h96 h103 h107 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s23881 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4933 u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1372,Z5823,Z1372,Z1372⟩,⟨Z2295,(R Z7048 u74 74),Z2295,Z2295⟩,Z3471⟩,⟨⟨(R u7 Z337 7),Z5220,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u65 Z1704 65),Z6192,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2503,(R Z7510 u52 52),Z2503,Z2503⟩,Z3759⟩,⟨⟨(R u7 Z714 7),(R Z5469 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1852,Z6520,Z1852,Z1852⟩,⟨(R (R Z2741 u55 55) u61 61),(R (R Z7767 u28 28) u55 55),(R (R Z2741 u55 55) u61 61),(R (R Z2741 u55 55) u61 61)⟩,(R (R Z4043 u12 12) u76 76)⟩,⟨⟨Z1054,(R (R Z5676 u107 107) u117 117),Z1054,Z1054⟩,⟨Z2041,(R Z6844 u28 28),Z2041,Z2041⟩,Z3105,(R (R Z4814 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4974,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u96 Z1427 96),Z5918,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u62 Z2358 62),(R Z7069 u74 74),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3591⟩,⟨⟨(R u65 Z428 65),Z5258,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1744,Z6272,Z1744,Z1744⟩,⟨Z2560,(R (R Z7595 u28 28) u52 52),Z2560,Z2560⟩,Z3803⟩,⟨⟨(R u1 Z817 1),Z5497,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1871,Z6584,Z1871,Z1871⟩,⟨(R u126 Z2818 126),(R (R Z7842 u52 52) u55 55),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4555 u107 107)⟩,⟨⟨Z1101,(R Z5717 u107 107),Z1101,Z1101⟩,⟨(R u121 Z2115 121),(R Z6881 u52 52),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z3201 126),(R (R Z4844 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5008 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1521 u26 26) u32 32),Z6004,(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,⟨(R u126 Z2394 126),(R (R Z7170 u52 52) u74 74),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3645⟩,⟨⟨Z609,(R Z5279 u107 107),Z609,Z609⟩,⟨Z1763,Z6360,Z1763,Z1763⟩,⟨(R Z2612 u122 122),(R Z7703 u52 52),(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3859⟩,⟨⟨(R u20 Z877 20),Z5549,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1937,(R Z6688 u55 55),Z1937,Z1937⟩,(R u121 Z2956 121),(R (R Z4737 u12 12) u76 76)⟩,⟨⟨(R u7 Z1135 7),(R Z5753 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2185 u74 74) u122 122),(R Z6898 u74 74),(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,Z3323,(R (R (R Z4864 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨Z269,Z5031,Z269,Z269⟩,⟨(R u96 Z1652 96),Z6084,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2463,(R Z7322 u28 28),Z2463,Z2463⟩,Z3707⟩,⟨⟨Z653,Z5420,Z653,Z653⟩,⟨Z1823,Z6452,Z1823,Z1823⟩,⟨Z2662,(R Z7744 u28 28),Z2662,Z2662⟩,Z3881⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5575,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1973,(R Z6743 u74 74),Z1973,Z1973⟩,(R u57 Z3022 57),(R (R (R Z4775 u12 12) u76 76) u107 107)⟩,⟨⟨(R u121 (R u90 Z1271 90) 121),Z5777,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2248,(R Z6980 u52 52),Z2248,Z2248⟩,Z3384,(R (R Z4887 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4956,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1378,Z5830,Z1378,Z1378⟩,⟨(R Z2316 u61 61),(R Z7054 u74 74),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3515⟩,⟨⟨(R u7 Z341 7),(R Z5226 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1723,Z6212,Z1723,Z1723⟩,⟨(R u57 Z2509 57),Z7557,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3775⟩,⟨⟨(R u7 Z722 7),(R Z5475 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1858,(R Z6544 u28 28),Z1858,Z1858⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z7801 u52 52),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,Z4247⟩,⟨⟨(R (R (R Z1075 u69 69) u87 87) u117 117),Z5685,(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨(R Z2052 u39 39),Z6856,(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R Z3120 u122 122),(R (R Z4818 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4992,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1450,Z5956,Z1450,Z1450⟩,⟨(R u62 Z2365 62),(R (R Z7105 u52 52) u74 74),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3596⟩,⟨⟨(R Z462 u12 12),Z5262,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1751,(R Z6292 u55 55),Z1751,Z1751⟩,⟨Z2587,Z7614,Z2587,Z2587⟩,Z3809⟩,⟨⟨(R u1 Z830 1),(R Z5533 u107 107),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1897 u39 39),(R Z6625 u55 55),(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨(R (R u56 (R (R Z2900 u52 52) u55 55) 56) u64 64),(R (R Z7848 u52 52) u55 55),(R (R u56 (R (R Z2900 u52 52) u55 55) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u55 55) 56) u64 64)⟩,(R Z4573 u117 117)⟩,⟨⟨Z1106,Z5725,Z1106,Z1106⟩,⟨(R u121 Z2128 121),(R Z6886 u74 74),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u63 Z3230 63),(R (R (R Z4850 u12 12) u76 76) u107 107)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),Z5014,(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨(R u63 Z1568 63),Z6020,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u63 Z2407 63),(R Z7254 u28 28),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3658⟩,⟨⟨Z623,Z5286,Z623,Z623⟩,⟨Z1779,Z6392,Z1779,Z1779⟩,⟨Z2644,(R Z7716 u52 52),Z2644,Z2644⟩,Z3863⟩,⟨⟨(R u90 Z899 90),(R (R Z5555 u107 107) u117 117),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1950,(R Z6705 u55 55),Z1950,Z1950⟩,(R u121 Z2960 121),(R (R (R Z4742 u12 12) u76 76) u107 107)⟩,⟨⟨(R u7 Z1146 7),(R Z5759 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2194,Z6919,Z2194,Z2194⟩,Z3339,(R (R (R Z4870 u12 12) u76 76) u107 107)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5037,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u96 (R Z1656 u94 94) 96),(R Z6128 u74 74),(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨(R Z2480 u64 64),(R Z7413 u28 28),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3713⟩,⟨⟨Z663,Z5424,Z663,Z663⟩,⟨Z1831,Z6468,Z1831,Z1831⟩,⟨Z2694,(R Z7750 u28 28),Z2694,Z2694⟩,Z3885⟩,⟨⟨(R u20 Z976 20),Z5655,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u103 (R u71 Z2007 71) 103),(R (R Z6747 u55 55) u74 74),(R u103 (R u71 Z2007 71) 103),(R u103 (R u71 Z2007 71) 103)⟩,(R u57 Z3032 57),(R (R Z4779 u12 12) u76 76)⟩,⟨⟨(R u121 Z1279 121),(R Z5790 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2256,(R Z6995 u28 28),Z2256,Z2256⟩,Z3390,(R (R (R Z4894 u12 12) u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4962 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1388,(R Z5843 u117 117),Z1388,Z1388⟩,⟨Z2342,(R Z7059 u74 74),Z2342,Z2342⟩,Z3527⟩,⟨⟨(R u1 Z389 1),Z5230,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1732,Z6236,Z1732,Z1732⟩,⟨(R u57 Z2522 57),Z7584,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3782⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z5482,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1862,(R Z6556 u28 28),Z1862,Z1862⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z7813 u52 52),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,Z4363⟩,⟨⟨Z1079,Z5696,Z1079,Z1079⟩,⟨Z2067,Z6864,Z2067,Z2067⟩,(R u62 Z3189 62),(R (R (R Z4822 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4998 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1470 u61 61),Z5968,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u126 Z2380 126),(R Z7152 u74 74),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3611⟩,⟨⟨(R Z518 u12 12),Z5269,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1755,Z6316,Z1755,Z1755⟩,⟨Z2598,(R Z7628 u52 52),Z2598,Z2598⟩,Z3828⟩,⟨⟨(R u65 Z847 65),Z5537,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6644,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,(R u57 Z2939 57),Z4627⟩,⟨⟨Z1118,Z5732,Z1118,Z1118⟩,⟨Z2147,(R Z6890 u74 74),Z2147,Z2147⟩,(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R (R Z4854 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z5019,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),Z6048,(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,⟨(R u63 Z2420 63),Z7283,(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3670⟩,⟨⟨Z635,Z5292,Z635,Z635⟩,⟨(R u103 Z1792 103),(R Z6412 u28 28),(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨Z2649,(R (R Z7732 u52 52) u55 55),Z2649,Z2649⟩,Z3873⟩,⟨⟨(R u90 Z910 90),Z5561,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1962,(R Z6729 u52 52),Z1962,Z1962⟩,(R (R u121 Z2964 121) u122 122),(R (R Z4746 u12 12) u76 76)⟩,⟨⟨(R u56 (R u20 Z1195 20) 56),(R Z5764 u117 117),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2208,Z6933,Z2208,Z2208⟩,Z3353,(R (R Z4876 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5045,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u1 Z1666 1),(R Z6152 u74 74),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2493,(R (R Z7451 u28 28) u52 52),Z2493,Z2493⟩,Z3733⟩,⟨⟨Z680,(R Z5450 u117 117),Z680,Z680⟩,⟨(R Z1844 u52 52),Z6484,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R Z2713 u120 120),(R Z7756 u28 28),(R Z2713 u120 120),(R Z2713 u120 120)⟩,(R (R Z3993 u12 12) u76 76)⟩,⟨⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R Z5663 u107 107),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨(R u103 (R u71 Z2016 71) 103),Z6802,(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,(R u121 Z3048 121),(R (R Z4801 u12 12) u76 76)⟩,⟨⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R Z5798 u107 107) u117 117),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨Z2282,Z7012,Z2282,Z2282⟩,Z3424,Z4923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4970 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1392,(R Z5858 u117 117),Z1392,Z1392⟩,⟨Z2348,(R Z7064 u74 74),Z2348,Z2348⟩,Z3534⟩,⟨⟨(R u1 Z404 1),Z5250,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1739,Z6252,Z1739,Z1739⟩,⟨(R u121 Z2542 121),(R Z7591 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3787⟩,⟨⟨(R (R Z784 u12 12) u32 32),Z5489,(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨Z1866,(R (R Z6568 u28 28) u55 55),Z1866,Z1866⟩,⟨(R u62 Z2790 62),(R Z7828 u52 52),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z4469⟩,⟨⟨Z1088,Z5711,Z1088,Z1088⟩,⟨(R u57 Z2089 57),Z6874,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R (R Z4840 u12 12) u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5004,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1498 u94 94),Z5984,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u126 Z2388 126),(R Z7163 u74 74),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3633⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R Z5273 u117 117),(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨Z1759,Z6340,Z1759,Z1759⟩,⟨(R Z2607 u122 122),(R Z7680 u52 52),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3835⟩,⟨⟨(R u65 Z854 65),Z5544,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1928,Z6664,Z1928,Z1928⟩,(R u57 Z2947 57),Z4687⟩,⟨⟨(R Z1126 u94 94),Z5738,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2161,(R Z6894 u74 74),Z2161,Z2161⟩,Z3317,(R (R Z4860 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5025 u107 107) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u96 Z1640 96),(R Z6064 u28 28),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2454,Z7293,Z2454,Z2454⟩,Z3689⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z5299 u117 117),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1818,Z6432,Z1818,Z1818⟩,⟨Z2658,(R (R Z7740 u28 28) u55 55),Z2658,Z2658⟩,Z3877⟩,⟨⟨Z943,Z5567,Z943,Z943⟩,⟨Z1968,(R Z6736 u74 74),Z1968,Z1968⟩,Z3018,(R (R Z4770 u12 12) u76 76)⟩,⟨⟨(R u57 Z1248 57),(R Z5770 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2243,(R Z6957 u52 52),Z2243,Z2243⟩,Z3373,(R (R Z4881 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z309 7),Z5214,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u65 Z1694 65),Z6176,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2499,(R Z7484 u52 52),Z2499,Z2499⟩,Z3739⟩,⟨⟨(R (R Z704 u74 74) u94 94),Z5458,(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨Z1848,Z6504,Z1848,Z1848⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z7762 u28 28) u55 55),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,(R (R Z4017 u12 12) u76 76)⟩,⟨⟨Z1038,(R Z5668 u117 117),Z1038,Z1038⟩,⟨(R u103 (R u71 Z2022 71) 103),(R Z6816 u52 52),(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,(R (R Z3092 u52 52) u64 64),(R (R Z4805 u12 12) u76 76)⟩,⟨⟨Z1355,(R (R Z5812 u107 107) u117 117),Z1355,Z1355⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z7037 u74 74),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3443,Z4929⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4935,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1373,(R Z5824 u117 117),Z1373,Z1373⟩,⟨Z2297,(R Z7049 u74 74),Z2297,Z2297⟩,Z3472⟩,⟨⟨(R u7 Z338 7),Z5223,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1706,(R Z6196 u28 28),Z1706,Z1706⟩,⟨Z2504,Z7518,Z2504,Z2504⟩,Z3760⟩,⟨⟨(R u7 Z716 7),Z5471,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1853,Z6524,Z1853,Z1853⟩,⟨(R (R Z2743 u55 55) u61 61),(R (R (R Z7768 u28 28) u52 52) u55 55),(R (R Z2743 u55 55) u61 61),(R (R Z2743 u55 55) u61 61)⟩,Z4115⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z5678 u107 107),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R u56 Z2042 56),(R (R Z6846 u28 28) u52 52),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3117,(R (R Z4815 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4975 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u96 (R u90 Z1433 90) 96),Z5926,(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨(R u62 Z2360 62),(R Z7073 u74 74),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3593⟩,⟨⟨(R u65 Z430 65),(R Z5259 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1746,Z6276,Z1746,Z1746⟩,⟨(R Z2581 u52 52),(R (R Z7596 u28 28) u55 55),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3805⟩,⟨⟨(R u1 Z823 1),Z5501,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1879,Z6592,Z1879,Z1879⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7844 u52 52),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,Z4565⟩,⟨⟨Z1102,(R Z5718 u107 107),Z1102,Z1102⟩,⟨(R u121 Z2117 121),(R (R Z6883 u52 52) u55 55),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3202 126),(R (R (R Z4845 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5010,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1553,Z6008,Z1553,Z1553⟩,⟨Z2401,(R Z7217 u28 28),Z2401,Z2401⟩,Z3647⟩,⟨⟨Z618,(R (R Z5281 u107 107) u117 117),Z618,Z618⟩,⟨Z1764,(R Z6364 u28 28),Z1764,Z1764⟩,⟨Z2613,Z7705,Z2613,Z2613⟩,Z3860⟩,⟨⟨(R u20 Z880 20),(R Z5551 u107 107),(R u20 Z880 20),(R u20 Z880 20)⟩,⟨Z1942,Z6692,Z1942,Z1942⟩,(R u121 Z2957 121),(R (R Z4739 u12 12) u76 76)⟩,⟨⟨(R u7 Z1137 7),(R Z5754 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2186 u74 74) u122 122),(R (R Z6899 u52 52) u74 74),(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,Z3328,(R (R Z4866 u12 12) u76 76)⟩⟩,⟨⟨⟨Z270,(R Z5032 u117 117),Z270,Z270⟩,⟨(R u96 (R Z1653 u94 94) 96),Z6092,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2472,(R Z7359 u28 28),Z2472,Z2472⟩,Z3708⟩,⟨⟨Z654,Z5421,Z654,Z654⟩,⟨Z1825,(R Z6456 u28 28),Z1825,Z1825⟩,⟨Z2663,(R Z7745 u28 28),Z2663,Z2663⟩,Z3882⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R Z5577 u117 117),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z1974,(R Z6744 u74 74),Z1974,Z1974⟩,(R u63 (R u57 Z3029 57) 63),(R (R Z4776 u12 12) u76 76)⟩,⟨⟨(R u121 Z1274 121),(R Z5779 u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2250,Z6988,Z2250,Z2250⟩,Z3385,(R (R Z4889 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4958,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1379,(R Z5833 u117 117),Z1379,Z1379⟩,⟨(R Z2318 u61 61),(R Z7055 u74 74),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3519⟩,⟨⟨(R u7 Z343 7),Z5227,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1724,Z6216,Z1724,Z1724⟩,⟨(R u57 Z2512 57),(R Z7562 u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3776⟩,⟨⟨(R u7 Z723 7),(R Z5476 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1859,(R Z6548 u28 28),Z1859,Z1859⟩,⟨(R u62 Z2777 62),Z7804,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z4315⟩,⟨⟨Z1076,(R Z5689 u117 117),Z1076,Z1076⟩,⟨(R u103 Z2057 103),Z6858,(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R Z3123 u122 122),(R (R Z4819 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4993 u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1458,(R Z5957 u74 74),Z1458,Z1458⟩,⟨(R u62 Z2367 62),(R (R Z7126 u52 52) u74 74),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3603⟩,⟨⟨(R (R Z466 u12 12) u26 26),Z5263,(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨Z1752,Z6304,Z1752,Z1752⟩,⟨Z2589,(R Z7616 u52 52),Z2589,Z2589⟩,Z3823⟩,⟨⟨(R u65 Z840 65),Z5534,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u103 Z1898 103),(R Z6628 u55 55),(R u103 Z1898 103),(R u103 Z1898 103)⟩,⟨(R (R u56 (R Z2902 u55 55) 56) u64 64),(R Z7849 u52 52),(R (R u56 (R Z2902 u55 55) 56) u64 64),(R (R u56 (R Z2902 u55 55) 56) u64 64)⟩,(R Z4575 u117 117)⟩,⟨⟨Z1109,Z5726,Z1109,Z1109⟩,⟨(R Z2131 u107 107),(R Z6887 u74 74),(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R (R Z4851 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),Z5015,(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R u63 Z1572 63),(R Z6024 u52 52),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u63 Z2411 63),(R (R Z7255 u28 28) u52 52),(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3661⟩,⟨⟨Z625,Z5287,Z625,Z625⟩,⟨(R Z1787 u39 39),(R Z6400 u55 55),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2645,Z7723,Z2645,Z2645⟩,Z3864⟩,⟨⟨(R u90 Z907 90),(R Z5557 u107 107),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1954,(R Z6708 u55 55),Z1954,Z1954⟩,(R u121 Z2961 121),(R (R Z4743 u12 12) u76 76)⟩,⟨⟨Z1182,Z5761,Z1182,Z1182⟩,⟨Z2196,Z6923,Z2196,Z2196⟩,Z3341,(R (R (R Z4871 u12 12) u76 76) u107 107)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z5038 u117 117),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u96 (R Z1658 u94 94) 96),(R Z6136 u74 74),(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨Z2485,(R Z7421 u52 52),Z2485,Z2485⟩,Z3716⟩,⟨⟨Z666,Z5425,Z666,Z666⟩,⟨Z1833,Z6472,Z1833,Z1833⟩,⟨Z2695,(R (R Z7752 u28 28) u52 52),Z2695,Z2695⟩,Z3886⟩,⟨⟨(R u20 Z982 20),Z5656,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u103 (R u71 Z2010 71) 103),(R Z6762 u52 52),(R u103 (R u71 Z2010 71) 103),(R u103 (R u71 Z2010 71) 103)⟩,(R u57 Z3033 57),(R (R (R Z4780 u12 12) u76 76) u117 117)⟩,⟨⟨(R u121 Z1280 121),(R (R Z5792 u107 107) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2259,(R Z6996 u28 28),Z2259,Z2259⟩,Z3413,(R (R Z4896 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4964,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1389,Z5845,Z1389,Z1389⟩,⟨Z2344,(R Z7061 u74 74),Z2344,Z2344⟩,Z3528⟩,⟨⟨(R u1 Z392 1),(R Z5231 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1733,Z6240,Z1733,Z1733⟩,⟨(R u57 Z2525 57),(R Z7586 u52 52),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3783⟩,⟨⟨(R Z780 u12 12),(R Z5484 u117 117),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1863,(R Z6560 u28 28),Z1863,Z1863⟩,⟨(R u62 (R u56 Z2786 56) 62),(R (R Z7817 u52 52) u55 55),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z4397⟩,⟨⟨Z1081,(R Z5703 u117 117),Z1081,Z1081⟩,⟨(R (R Z2082 u72 72) u120 120),Z6865,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,(R u62 Z3191 62),(R (R Z4824 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5000,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1472 u61 61),Z5972,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u126 Z2382 126),(R Z7155 u74 74),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3613⟩,⟨⟨Z519,Z5270,Z519,Z519⟩,⟨Z1756,Z6328,Z1756,Z1756⟩,⟨Z2599,(R (R Z7632 u52 52) u55 55),Z2599,Z2599⟩,Z3829⟩,⟨⟨(R u65 Z849 65),(R Z5538 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1924,(R Z6649 u55 55),Z1924,Z1924⟩,(R u57 Z2940 57),Z4643⟩,⟨⟨Z1121,Z5733,Z1121,Z1121⟩,⟨Z2151,(R (R Z6891 u28 28) u74 74),Z2151,Z2151⟩,(R u126 Z3302 126),(R (R (R Z4855 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5021 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u96 Z1637 96),Z6052,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2423 u39 39),(R Z7285 u52 52),(R Z2423 u39 39),(R Z2423 u39 39)⟩,Z3671⟩,⟨⟨Z644,Z5293,Z644,Z644⟩,⟨Z1794,Z6416,Z1794,Z1794⟩,⟨Z2652,(R Z7734 u28 28),Z2652,Z2652⟩,Z3874⟩,⟨⟨(R Z913 u84 84),(R Z5562 u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1963,(R Z6731 u74 74),Z1963,Z1963⟩,(R u62 (R u57 Z2966 57) 62),(R (R (R Z4747 u12 12) u76 76) u117 117)⟩,⟨⟨(R u56 (R u20 Z1201 20) 56),Z5766,(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨Z2210,Z6937,Z2210,Z2210⟩,Z3355,(R (R Z4877 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z302 7),Z5208,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u1 Z1672 1),(R Z6157 u74 74),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2495,(R (R Z7452 u28 28) u55 55),Z2495,Z2495⟩,Z3735⟩,⟨⟨(R (R Z701 u74 74) u94 94),Z5454,(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨Z1845,(R Z6489 u55 55),Z1845,Z1845⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z7757 u28 28) u52 52),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,(R (R Z3995 u12 12) u76 76)⟩,⟨⟨Z1023,Z5664,Z1023,Z1023⟩,⟨(R u103 (R u71 Z2018 71) 103),(R Z6804 u52 52),(R u103 (R u71 Z2018 71) 103),(R u103 (R u71 Z2018 71) 103)⟩,(R u121 Z3059 121),(R (R Z4802 u12 12) u76 76)⟩,⟨⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R Z5800 u107 107),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨Z2285,(R Z7029 u52 52),Z2285,Z2285⟩,Z3425,Z4925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4971,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1393,(R Z5864 u117 117),Z1393,Z1393⟩,⟨(R u62 Z2351 62),(R Z7065 u74 74),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3575⟩,⟨⟨(R u1 Z405 1),Z5251,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1740,(R Z6256 u28 28),Z1740,Z1740⟩,⟨(R u121 Z2547 121),(R Z7592 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3789⟩,⟨⟨(R u96 Z800 96),(R Z5490 u117 117),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1867,Z6572,Z1867,Z1867⟩,⟨(R u62 Z2792 62),(R Z7830 u52 52),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z4529⟩,⟨⟨Z1098,Z5712,Z1098,Z1098⟩,⟨(R u57 Z2093 57),(R Z6876 u52 52),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u126 Z3195 126),(R (R Z4841 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5005,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u62 Z1509 62),Z5988,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2390 126),(R (R Z7165 u52 52) u74 74),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3635⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),Z5275,(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107)⟩,⟨Z1760,(R Z6348 u55 55),Z1760,Z1760⟩,⟨(R Z2608 u122 122),(R Z7693 u28 28),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3839⟩,⟨⟨(R u65 Z856 65),Z5545,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1931,(R Z6672 u55 55),Z1931,Z1931⟩,(R (R u57 Z2948 57) u61 61),(R Z4715 u117 117)⟩,⟨⟨(R Z1127 u94 94),(R Z5739 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2164,(R Z6895 u74 74),Z2164,Z2164⟩,Z3318,(R (R Z4861 u12 12) u76 76)⟩⟩,⟨⟨⟨Z247,(R Z5027 u107 107),Z247,Z247⟩,⟨(R u96 Z1649 96),Z6068,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2456,Z7294,Z2456,Z2456⟩,Z3690⟩,⟨⟨(R Z650 u69 69),Z5301,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1819,Z6440,Z1819,Z1819⟩,⟨Z2659,(R Z7741 u28 28),Z2659,Z2659⟩,Z3878⟩,⟨⟨Z958,(R Z5568 u117 117),Z958,Z958⟩,⟨Z1969,(R Z6739 u74 74),Z1969,Z1969⟩,(R u63 (R u57 Z3019 57) 63),(R (R Z4772 u12 12) u76 76)⟩,⟨⟨(R u121 (R u90 Z1265 90) 121),Z5772,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2244,(R Z6961 u28 28),Z2244,Z2244⟩,Z3375,(R (R Z4883 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u39 39),Z5215,(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨(R u65 Z1695 65),Z6180,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2500,Z7497,Z2500,Z2500⟩,Z3754⟩,⟨⟨(R u7 Z707 7),Z5466,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1849,Z6508,Z1849,Z1849⟩,⟨Z2729,(R Z7763 u28 28),Z2729,Z2729⟩,(R (R Z4021 u12 12) u76 76)⟩,⟨⟨Z1044,Z5670,Z1044,Z1044⟩,⟨(R u103 (R u71 Z2023 71) 103),Z6835,(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z4807 u12 12) u76 76)⟩,⟨⟨Z1358,Z5817,Z1358,Z1358⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z7038 u74 74),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3446,Z4930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4952,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1375,Z5826,Z1375,Z1375⟩,⟨Z2306,(R Z7050 u74 74),Z2306,Z2306⟩,Z3501⟩,⟨⟨(R u7 Z339 7),Z5224,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1712,Z6200,Z1712,Z1712⟩,⟨Z2505,(R Z7520 u52 52),Z2505,Z2505⟩,Z3762⟩,⟨⟨(R u7 Z719 7),(R Z5473 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1854,(R Z6532 u55 55),Z1854,Z1854⟩,⟨(R Z2744 u61 61),Z7798,(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z4197⟩,⟨⟨(R (R (R Z1073 u69 69) u87 87) u117 117),Z5680,(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨(R u56 Z2044 56),(R (R Z6847 u28 28) u55 55),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R Z3118 u122 122),(R (R Z4816 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4977,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1447,Z5934,Z1447,Z1447⟩,⟨(R u62 Z2362 62),(R Z7078 u74 74),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3594⟩,⟨⟨(R u65 Z431 65),Z5260,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1749,Z6284,Z1749,Z1749⟩,⟨(R Z2582 u52 52),(R Z7603 u52 52),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3806⟩,⟨⟨(R u1 Z825 1),Z5521,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1888,(R Z6600 u55 55),Z1888,Z1888⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R Z7845 u55 55),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩,Z4567⟩,⟨⟨Z1103,(R Z5719 u107 107),Z1103,Z1103⟩,⟨(R u121 Z2119 121),(R Z6884 u74 74),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3207 126),(R (R Z4847 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5012 u107 107),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1564,Z6012,Z1564,Z1564⟩,⟨Z2402,(R Z7248 u28 28),Z2402,Z2402⟩,Z3651⟩,⟨⟨Z620,(R Z5283 u107 107),Z620,Z620⟩,⟨Z1765,Z6368,Z1765,Z1765⟩,⟨(R (R Z2634 u52 52) u55 55),Z7708,(R (R Z2634 u52 52) u55 55),(R (R Z2634 u52 52) u55 55)⟩,Z3861⟩,⟨⟨(R u90 Z895 90),(R Z5552 u107 107),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1948,(R Z6693 u52 52),Z1948,Z1948⟩,(R u121 Z2958 121),(R (R Z4740 u12 12) u76 76)⟩,⟨⟨(R u7 Z1141 7),(R Z5755 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2187 u74 74) u122 122),(R (R Z6900 u55 55) u74 74),(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,Z3335,(R (R (R Z4868 u12 12) u76 76) u107 107)⟩⟩,⟨⟨⟨Z292,Z5034,Z292,Z292⟩,⟨(R u96 (R Z1654 u94 94) 96),(R Z6100 u55 55),(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨(R Z2475 u64 64),(R (R Z7360 u28 28) u52 52),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3710⟩,⟨⟨Z655,(R Z5422 u107 107),Z655,Z655⟩,⟨Z1827,Z6460,Z1827,Z1827⟩,⟨Z2664,(R (R Z7746 u28 28) u52 52),Z2664,Z2664⟩,Z3883⟩,⟨⟨(R u20 Z971 20),Z5653,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1975,(R Z6745 u74 74),Z1975,Z1975⟩,(R u63 (R u57 Z3030 57) 63),(R (R Z4777 u12 12) u76 76)⟩,⟨⟨(R u121 Z1276 121),(R Z5784 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2253,(R Z6990 u52 52),Z2253,Z2253⟩,Z3386,(R (R (R Z4890 u12 12) u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4959,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1384,(R Z5839 u117 117),Z1384,Z1384⟩,⟨(R Z2320 u61 61),(R Z7056 u74 74),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3522⟩,⟨⟨(R u7 Z344 7),Z5228,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1726,Z6224,Z1726,Z1726⟩,⟨(R u57 Z2518 57),(R (R Z7566 u52 52) u55 55),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3778⟩,⟨⟨(R u7 Z725 7),(R (R Z5477 u107 107) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1860,(R Z6552 u28 28),Z1860,Z1860⟩,⟨(R u62 Z2780 62),Z7808,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z4321⟩,⟨⟨Z1077,Z5691,Z1077,Z1077⟩,⟨(R u103 Z2058 103),Z6859,(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u126 (R u121 Z3156 121) 126),(R (R Z4820 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4994,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1461,(R Z5960 u74 74),Z1461,Z1461⟩,⟨(R u62 Z2368 62),(R Z7141 u74 74),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3608⟩,⟨⟨(R Z514 u12 12),(R Z5264 u117 117),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1753,Z6308,Z1753,Z1753⟩,⟨Z2590,Z7623,Z2590,Z2590⟩,Z3826⟩,⟨⟨(R u65 Z843 65),Z5535,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u103 Z1899 103),Z6632,(R u103 Z1899 103),(R u103 Z1899 103)⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R Z7851 u52 52) u55 55),(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩,Z4583⟩,⟨⟨Z1114,(R Z5728 u117 117),Z1114,Z1114⟩,⟨Z2136,(R Z6888 u74 74),Z2136,Z2136⟩,(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R Z4852 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z5016,(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R Z1574 u32 32),(R Z6028 u55 55),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u63 Z2413 63),(R (R Z7256 u28 28) u55 55),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3663⟩,⟨⟨Z631,(R Z5288 u117 117),Z631,Z631⟩,⟨(R Z1788 u39 39),Z6404,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2646,(R Z7725 u52 52),Z2646,Z2646⟩,Z3866⟩,⟨⟨(R u90 Z908 90),Z5559,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1956,(R (R Z6712 u52 52) u55 55),Z1956,Z1956⟩,(R u121 Z2962 121),(R (R Z4744 u12 12) u76 76)⟩,⟨⟨(R u56 (R u20 Z1189 20) 56),Z5762,(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨Z2198,Z6928,Z2198,Z2198⟩,Z3351,(R (R (R (R Z4872 u12 12) u76 76) u107 107) u117 117)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z5040,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1659,(R Z6144 u74 74),Z1659,Z1659⟩,⟨Z2487,(R Z7442 u52 52),Z2487,Z2487⟩,Z3719⟩,⟨⟨Z667,(R Z5427 u117 117),Z667,Z667⟩,⟨Z1836,Z6476,Z1836,Z1836⟩,⟨Z2700,(R (R Z7753 u28 28) u55 55),Z2700,Z2700⟩,(R (R Z3981 u12 12) u76 76)⟩,⟨⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z5659 u117 117),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R u103 (R u71 Z2012 71) 103),(R Z6777 u52 52),(R u103 (R u71 Z2012 71) 103),(R u103 (R u71 Z2012 71) 103)⟩,(R u57 Z3034 57),(R (R Z4782 u12 12) u76 76)⟩,⟨⟨(R u90 Z1316 90),(R Z5794 u107 107),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2279,(R Z6998 u28 28),Z2279,Z2279⟩,Z3415,(R (R (R Z4899 u12 12) u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4968,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1390,(R Z5848 u117 117),Z1390,Z1390⟩,⟨Z2345,(R Z7062 u74 74),Z2345,Z2345⟩,Z3530⟩,⟨⟨(R u1 Z398 1),Z5233,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1734,Z6244,Z1734,Z1734⟩,⟨(R u121 Z2535 121),(R Z7589 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3784⟩,⟨⟨(R Z782 u32 32),Z5486,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1864,(R (R Z6564 u28 28) u52 52),Z1864,Z1864⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7823,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z4399⟩,⟨⟨Z1082,Z5709,Z1082,Z1082⟩,⟨Z2083,(R Z6867 u52 52),Z2083,Z2083⟩,(R u62 Z3192 62),(R (R Z4838 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5002,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1495 u94 94),Z5976,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u126 Z2384 126),(R (R Z7156 u52 52) u74 74),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3620⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),Z5271,(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨Z1757,Z6332,Z1757,Z1757⟩,⟨Z2602,Z7639,Z2602,Z2602⟩,Z3830⟩,⟨⟨(R u65 Z851 65),(R Z5542 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1925,(R Z6652 u55 55),Z1925,Z1925⟩,(R u57 Z2945 57),Z4649⟩,⟨⟨(R Z1123 u94 94),(R Z5734 u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2157,(R Z6892 u74 74),Z2157,Z2157⟩,(R u126 (R u96 Z3303 96) 126),(R (R Z4857 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5022 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u96 Z1638 96),Z6056,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u103 Z2429 103),(R Z7288 u52 52),(R u103 Z2429 103),(R u103 Z2429 103)⟩,Z3675⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z5294 u117 117),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u103 Z1797 103),Z6424,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2655,(R Z7738 u28 28),Z2655,Z2655⟩,Z3875⟩,⟨⟨(R u20 Z922 20),Z5564,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1965,(R Z6732 u74 74),Z1965,Z1965⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4749 u12 12) u76 76)⟩,⟨⟨(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120),Z5768,(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120),(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120)⟩,⟨Z2212,Z6942,Z2212,Z2212⟩,Z3359,(R (R Z4878 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5211,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u65 Z1689 65),(R (R Z6168 u55 55) u74 74),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2497,Z7479,Z2497,Z2497⟩,Z3737⟩,⟨⟨(R Z702 u94 94),Z5456,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1846,(R Z6492 u55 55),Z1846,Z1846⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7759 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,(R (R Z4011 u12 12) u76 76)⟩,⟨⟨Z1027,Z5665,Z1027,Z1027⟩,⟨(R u103 (R u71 Z2019 71) 103),(R Z6808 u28 28),(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩,(R (R Z3069 u107 107) u127 127),(R (R Z4803 u12 12) u76 76)⟩,⟨⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R Z5803 u107 107) u117 117),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨(R Z2289 u107 107),Z7031,(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3427,Z4926⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4972,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u96 (R u90 Z1421 90) 96),Z5874,(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨(R u62 Z2354 62),(R (R Z7066 u52 52) u74 74),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3579⟩,⟨⟨(R u65 Z424 65),(R Z5254 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1741,Z6260,Z1741,Z1741⟩,⟨(R u121 Z2548 121),(R Z7593 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3792⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u79 79),Z5492,(R (R (R Z806 u72 72) u76 76) u79 79),(R (R (R Z806 u72 72) u76 76) u79 79)⟩,⟨Z1869,Z6576,Z1869,Z1869⟩,⟨(R u126 Z2815 126),(R (R Z7832 u52 52) u55 55),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4547⟩,⟨⟨Z1099,(R Z5713 u117 117),Z1099,Z1099⟩,⟨(R u57 Z2095 57),(R Z6879 u52 52),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 Z3197 126),(R (R Z4842 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5006,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u62 Z1510 62),(R Z5992 u28 28),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2391 126),(R Z7167 u74 74),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3642⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u107 107),(R Z5277 u107 107),(R (R (R Z545 u67 67) u79 79) u107 107),(R (R (R Z545 u67 67) u79 79) u107 107)⟩,⟨Z1761,Z6352,Z1761,Z1761⟩,⟨(R Z2610 u122 122),(R (R Z7695 u28 28) u52 52),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3854⟩,⟨⟨Z864,Z5546,Z864,Z864⟩,⟨Z1933,Z6680,Z1933,Z1933⟩,(R u121 Z2954 121),(R (R Z4734 u12 12) u76 76)⟩,⟨⟨(R Z1128 u94 94),Z5741,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2173,(R Z6896 u74 74),Z2173,Z2173⟩,Z3319,(R (R Z4862 u12 12) u76 76)⟩⟩,⟨⟨⟨Z267,Z5029,Z267,Z267⟩,⟨(R u96 Z1650 96),Z6076,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2459,Z7298,Z2459,Z2459⟩,Z3691⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z5303 u117 117),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1820,(R Z6445 u55 55),Z1820,Z1820⟩,⟨Z2660,(R Z7742 u28 28),Z2660,Z2660⟩,Z3879⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),Z5570,(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z1971,(R Z6741 u74 74),Z1971,Z1971⟩,(R u57 Z3020 57),(R (R Z4773 u12 12) u76 76)⟩,⟨⟨(R u121 (R u90 Z1268 90) 121),Z5774,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2245,(R Z6969 u52 52),Z2245,Z2245⟩,Z3380,(R (R Z4884 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5217,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u65 Z1700 65),Z6184,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2501,(R Z7499 u52 52),Z2501,Z2501⟩,Z3756⟩,⟨⟨(R u7 Z710 7),Z5467,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1850,Z6512,Z1850,Z1850⟩,⟨Z2738,(R (R Z7764 u28 28) u52 52),Z2738,Z2738⟩,(R (R Z4023 u12 12) u76 76)⟩,⟨⟨Z1047,(R Z5672 u107 107),Z1047,Z1047⟩,⟨(R u103 Z2024 103),(R Z6837 u52 52),(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R (R Z3094 u28 28) u64 64),(R (R (R Z4809 u12 12) u76 76) u117 117)⟩,⟨⟨(R Z1363 u28 28),(R Z5819 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z7046 u74 74),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3469,Z4931⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4955,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1376,(R Z5828 u117 117),Z1376,Z1376⟩,⟨Z2310,(R (R Z7051 u52 52) u74 74),Z2310,Z2310⟩,Z3512⟩,⟨⟨(R u7 Z340 7),Z5225,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1720,Z6208,Z1720,Z1720⟩,⟨Z2506,(R (R Z7530 u28 28) u55 55),Z2506,Z2506⟩,Z3763⟩,⟨⟨(R u7 Z720 7),(R Z5474 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1857,(R Z6536 u28 28),Z1857,Z1857⟩,⟨Z2772,Z7799,Z2772,Z2772⟩,(R Z4239 u117 117)⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R Z5683 u117 117),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u56 Z2047 56),(R Z6854 u52 52),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R Z3119 u122 122),(R (R (R Z4817 u12 12) u76 76) u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4991,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1449,(R Z5950 u55 55),Z1449,Z1449⟩,⟨(R u62 Z2364 62),(R (R Z7097 u28 28) u74 74),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3595⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z5261,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1750,(R Z6288 u52 52),Z1750,Z1750⟩,⟨(R Z2586 u52 52),Z7608,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3808⟩,⟨⟨(R u1 Z828 1),Z5532,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1893 u39 39),Z6604,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R (R u56 (R (R Z2899 u52 52) u55 55) 56) u64 64),(R Z7846 u52 52),(R (R u56 (R (R Z2899 u52 52) u55 55) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u55 55) 56) u64 64)⟩,Z4569⟩,⟨⟨Z1105,(R (R Z5721 u107 107) u117 117),Z1105,Z1105⟩,⟨(R u121 Z2126 121),(R Z6885 u74 74),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R (R Z4849 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),Z5013,(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R u63 Z1566 63),Z6016,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u63 Z2404 63),(R Z7249 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3653⟩,⟨⟨Z621,Z5285,Z621,Z621⟩,⟨Z1773,Z6380,Z1773,Z1773⟩,⟨(R (R Z2635 u52 52) u55 55),Z7714,(R (R Z2635 u52 52) u55 55),(R (R Z2635 u52 52) u55 55)⟩,Z3862⟩,⟨⟨Z897,(R Z5553 u107 107),Z897,Z897⟩,⟨Z1949,(R Z6696 u52 52),Z1949,Z1949⟩,(R u121 Z2959 121),(R (R Z4741 u12 12) u76 76)⟩,⟨⟨(R u7 Z1143 7),(R (R Z5757 u107 107) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2188 u74 74) u122 122),Z6918,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,Z3337,(R (R (R Z4869 u12 12) u76 76) u107 107)⟩⟩,⟨⟨⟨Z293,Z5036,Z293,Z293⟩,⟨(R u96 (R Z1655 u94 94) 96),(R Z6124 u74 74),(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨(R Z2477 u64 64),(R (R Z7397 u52 52) u55 55),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3712⟩,⟨⟨Z657,Z5423,Z657,Z657⟩,⟨Z1829,Z6464,Z1829,Z1829⟩,⟨Z2665,(R (R Z7747 u28 28) u55 55),Z2665,Z2665⟩,Z3884⟩,⟨⟨(R u20 Z973 20),(R Z5654 u107 107),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1976,(R (R Z6746 u52 52) u74 74),Z1976,Z1976⟩,(R u63 (R u57 Z3031 57) 63),(R (R Z4778 u12 12) u76 76)⟩,⟨⟨(R u121 Z1277 121),(R Z5789 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2254,(R Z6993 u28 28),Z2254,Z2254⟩,Z3388,(R (R Z4892 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4960,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1386,Z5841,Z1386,Z1386⟩,⟨Z2334,(R Z7057 u74 74),Z2334,Z2334⟩,Z3524⟩,⟨⟨Z387,Z5229,Z387,Z387⟩,⟨Z1729,(R Z6232 u55 55),Z1729,Z1729⟩,⟨(R u57 Z2521 57),(R Z7568 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3780⟩,⟨⟨Z758,(R Z5479 u107 107),Z758,Z758⟩,⟨Z1861,(R Z6553 u28 28),Z1861,Z1861⟩,⟨(R u62 Z2781 62),(R Z7810 u52 52),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z4323⟩,⟨⟨Z1078,(R Z5694 u117 117),Z1078,Z1078⟩,⟨(R u103 Z2061 103),(R Z6861 u52 52),(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R u126 (R u121 Z3157 121) 126),(R (R Z4821 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4995,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1469 u61 61),Z5964,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u126 Z2377 126),(R (R Z7143 u52 52) u74 74),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3610⟩,⟨⟨(R Z515 u12 12),Z5266,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1754,(R Z6312 u28 28),Z1754,Z1754⟩,⟨Z2596,(R Z7625 u52 52),Z2596,Z2596⟩,Z3827⟩,⟨⟨(R u65 Z845 65),Z5536,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1902,Z6636,Z1902,Z1902⟩,(R u57 Z2936 57),Z4625⟩,⟨⟨Z1115,Z5730,Z1115,Z1115⟩,⟨Z2141,(R Z6889 u74 74),Z2141,Z2141⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z4853 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R Z5017 u117 117),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R u96 Z1580 96),(R Z6032 u74 74),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u63 Z2417 63),(R Z7270 u52 52),(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3665⟩,⟨⟨Z632,Z5290,Z632,Z632⟩,⟨(R Z1791 u39 39),Z6408,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2647,(R Z7728 u52 52),Z2647,Z2647⟩,Z3868⟩,⟨⟨Z909,Z5560,Z909,Z909⟩,⟨Z1957,(R Z6713 u74 74),Z1957,Z1957⟩,(R u121 Z2963 121),(R (R Z4745 u12 12) u76 76)⟩,⟨⟨(R u20 Z1194 20),Z5763,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2207,Z6932,Z2207,Z2207⟩,Z3352,(R (R (R Z4874 u12 12) u76 76) u107 107)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R Z5043 u117 117),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u1 Z1663 1),(R Z6148 u74 74),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2491,(R Z7450 u28 28),Z2491,Z2491⟩,Z3722⟩,⟨⟨Z669,Z5443,Z669,Z669⟩,⟨(R Z1839 u52 52),Z6480,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2706,(R Z7754 u28 28),Z2706,Z2706⟩,(R (R Z3991 u12 12) u76 76)⟩,⟨⟨(R (R (R u20 Z994 20) u28 28) u52 52),Z5661,(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨(R u103 (R u71 Z2013 71) 103),(R Z6791 u52 52),(R u103 (R u71 Z2013 71) 103),(R u103 (R u71 Z2013 71) 103)⟩,(R u121 Z3046 121),(R (R Z4799 u12 12) u76 76)⟩,⟨⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5796 u107 107),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2280,(R (R Z6999 u28 28) u52 52),Z2280,Z2280⟩,Z3422,Z4922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4969,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1391,(R Z5853 u117 117),Z1391,Z1391⟩,⟨Z2346,(R Z7063 u74 74),Z2346,Z2346⟩,Z3531⟩,⟨⟨(R u1 Z401 1),Z5248,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1735,Z6248,Z1735,Z1735⟩,⟨(R u121 Z2541 121),(R Z7590 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3786⟩,⟨⟨(R (R Z783 u12 12) u32 32),Z5488,(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z1865,(R (R Z6565 u28 28) u55 55),Z1865,Z1865⟩,⟨(R u62 Z2789 62),(R Z7825 u52 52),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z4415⟩,⟨⟨Z1087,Z5710,Z1087,Z1087⟩,⟨(R u57 Z2086 57),(R Z6872 u52 52),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u62 Z3193 62),(R (R Z4839 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5003 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1496 u94 94),Z5980,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u126 Z2386 126),(R (R Z7161 u52 52) u74 74),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3632⟩,⟨⟨(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),Z5272,(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107)⟩,⟨Z1758,Z6337,Z1758,Z1758⟩,⟨Z2605,(R Z7641 u52 52),Z2605,Z2605⟩,Z3833⟩,⟨⟨(R u65 Z853 65),Z5543,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1926,Z6656,Z1926,Z1926⟩,(R u57 Z2946 57),(R Z4679 u117 117)⟩,⟨⟨(R Z1124 u94 94),Z5736,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2159,(R Z6893 u74 74),Z2159,Z2159⟩,(R u126 (R u96 Z3306 96) 126),(R (R (R Z4859 u12 12) u76 76) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5023 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u96 Z1639 96),Z6060,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R (R (R Z2450 u79 79) u107 107) u127 127),(R (R Z7292 u52 52) u55 55),(R (R (R Z2450 u79 79) u107 107) u127 127),(R (R (R Z2450 u79 79) u107 107) u127 127)⟩,Z3677⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z5296,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R (R Z1815 u67 67) u107 107),Z6428,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨Z2657,(R (R Z7739 u28 28) u52 52),Z2657,Z2657⟩,Z3876⟩,⟨⟨(R u20 Z926 20),Z5566,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1966,(R Z6735 u74 74),Z1966,Z1966⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z4769 u12 12) u76 76)⟩,⟨⟨Z1235,Z5769,Z1235,Z1235⟩,⟨Z2242,Z6955,Z2242,Z2242⟩,Z3372,(R (R (R Z4879 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u7 Z308 7),Z5212,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u65 Z1692 65),Z6172,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2498,Z7483,Z2498,Z2498⟩,Z3738⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z5457,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1847,Z6500,Z1847,Z1847⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z7761 u28 28) u52 52),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,(R (R (R Z4015 u12 12) u76 76) u107 107)⟩,⟨⟨Z1032,Z5666,Z1032,Z1032⟩,⟨(R u103 (R u71 Z2021 71) 103),Z6814,(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,Z3071,(R (R (R Z4804 u12 12) u76 76) u107 107)⟩,⟨⟨Z1341,(R Z5805 u107 107),Z1341,Z1341⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z7032 u52 52),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3430,Z4927⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4973,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u90 Z1424 90),Z5890,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u62 Z2356 62),(R Z7068 u74 74),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3589⟩,⟨⟨(R u65 Z427 65),Z5256,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1743,Z6268,Z1743,Z1743⟩,⟨(R Z2556 u117 117),(R Z7594 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3801⟩,⟨⟨Z811,(R Z5495 u117 117),Z811,Z811⟩,⟨Z1870,Z6580,Z1870,Z1870⟩,⟨(R u126 Z2816 126),(R Z7838 u52 52),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4553 u107 107)⟩,⟨⟨Z1100,Z5715,Z1100,Z1100⟩,⟨(R u57 Z2099 57),(R Z6880 u55 55),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u126 Z3198 126),(R (R Z4843 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5007,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u62 Z1520 62),Z5996,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2393 126),(R (R Z7168 u52 52) u74 74),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3644⟩,⟨⟨Z599,(R Z5278 u107 107),Z599,Z599⟩,⟨Z1762,Z6356,Z1762,Z1762⟩,⟨(R Z2611 u122 122),(R (R Z7696 u28 28) u55 55),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3858⟩,⟨⟨(R u20 Z868 20),(R Z5547 u117 117),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1936,(R Z6684 u52 52),Z1936,Z1936⟩,(R u121 Z2955 121),(R (R Z4736 u12 12) u76 76)⟩,⟨⟨(R u7 Z1132 7),(R Z5748 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2183 u122 122),(R Z6897 u74 74),(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3322,(R (R Z4863 u12 12) u76 76)⟩⟩,⟨⟨⟨Z268,Z5030,Z268,Z268⟩,⟨(R u96 Z1651 96),Z6080,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2461,Z7303,Z2461,Z2461⟩,Z3696⟩,⟨⟨Z652,(R Z5308 u117 117),Z652,Z652⟩,⟨Z1822,(R Z6448 u55 55),Z1822,Z1822⟩,⟨Z2661,(R Z7743 u28 28),Z2661,Z2661⟩,Z3880⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z5573 u117 117),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z1972,(R Z6742 u74 74),Z1972,Z1972⟩,(R u57 Z3021 57),(R (R Z4774 u12 12) u76 76)⟩,⟨⟨(R u121 (R u90 Z1270 90) 121),(R Z5775 u117 117),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2247,Z6978,Z2247,Z2247⟩,Z3382,(R (R (R Z4885 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z5218 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u65 Z1701 65),Z6188,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2502,Z7508,Z2502,Z2502⟩,Z3758⟩,⟨⟨(R u7 Z713 7),Z5468,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1851,Z6516,Z1851,Z1851⟩,⟨(R (R Z2740 u55 55) u61 61),(R (R Z7765 u28 28) u55 55),(R (R Z2740 u55 55) u61 61),(R (R Z2740 u55 55) u61 61)⟩,(R (R Z4031 u12 12) u76 76)⟩,⟨⟨Z1049,(R Z5673 u107 107),Z1049,Z1049⟩,⟨Z2030,(R Z6840 u28 28),Z2030,Z2030⟩,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z4811 u12 12) u76 76)⟩,⟨⟨Z1369,Z5821,Z1369,Z1369⟩,⟨(R Z2294 u76 76),(R Z7047 u74 74),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3470,Z4932⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23881 ok23881)
